import OMAStatements.S_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon
import Mathlib
-- 改编自 lefttosolve2/open-math-agents @ 9a3fcaa9，Apache-2.0。
-- 原文件为 Erdos462.erdos_462.R1.H1.R2.lean，沿用 @laurilehtinen 对 OpenAI 证明的移植。
-- 本题将数域上的比较定理与临界线上的分析估计相接。
-- 分析部分取自本题上游 R1 和 R1.H2。将两个级数定义局部化，直接证明所需的解析估计。
-- 数域比较给出 RH，随后在右半带估计 log ζ，利用函数方程和最大模原理移至临界线。

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology NumberField
noncomputable section
public structure IsContinuation (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ g
  one_ne_zero : g 1 ≠ 0
  eqOn : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s
public def meromorphicZeta (g : ℂ → ℂ) (s : ℂ) : ℂ := g s / (s - 1)
theorem meromorphicZeta_zero_iff {g : ℂ → ℂ} {s : ℂ} (hs : s ≠ 1) :
    meromorphicZeta g s = 0 ↔ g s = 0 := by
  simp [meromorphicZeta, sub_ne_zero.mpr hs]
lemma eventually_one_lt_re : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
  Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds (by norm_num))
namespace IsContinuation
variable {K : Type} [Field K] [NumberField K] {f g : ℂ → ℂ} {s : ℂ}
variable (hg : IsContinuation K g)
include hg
theorem eq_of_agrees (hf : Differentiable ℂ f)
    (hf' : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * dedekindZeta K s) : g = f := by
  apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun z _ ↦ hg.entire.analyticAt z)
    (fun z _ ↦ hf.analyticAt z) (z₀ := 2)
  filter_upwards [eventually_one_lt_re] with z hz
  rw [hg.eqOn z hz, hf' z hz]
theorem unique (hf : IsContinuation K f) : g = f :=
  hg.eq_of_agrees hf.entire hf.eqOn
theorem meromorphicZeta_eq (hs : 1 < s.re) :
    meromorphicZeta g s = dedekindZeta K s := by
  have hne : s ≠ 1 := by rintro rfl; simp at hs
  rw [meromorphicZeta, hg.eqOn s hs, mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]
theorem analyticAt (hs : s ≠ 1) : AnalyticAt ℂ (meromorphicZeta g) s :=
  (hg.entire.analyticAt s).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs)
theorem meromorphicNFAt (s : ℂ) : MeromorphicNFAt (meromorphicZeta g) s := by
  rcases eq_or_ne s 1 with rfl | hs
  · exact MeromorphicNFOn.div (hg.entire.analyticAt 1)
      (analyticAt_id.sub analyticAt_const).meromorphicNFAt (Or.inr hg.one_ne_zero)
  · exact (hg.analyticAt hs).meromorphicNFAt
theorem meromorphicOn : MeromorphicOn (meromorphicZeta g) Set.univ :=
  fun s _ ↦ (hg.meromorphicNFAt s).meromorphicAt
theorem order_one : meromorphicOrderAt (meromorphicZeta g) 1 = ↑(-1 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (hg.meromorphicOn 1 (Set.mem_univ _))]
  refine ⟨g, hg.entire.analyticAt 1, hg.one_ne_zero, Eventually.of_forall fun z ↦ ?_⟩
  rw [meromorphicZeta, div_eq_mul_inv, mul_comm, smul_eq_mul, zpow_neg, zpow_one]
theorem order_ne_top (s : ℂ) : meromorphicOrderAt (meromorphicZeta g) s ≠ ⊤ :=
  hg.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 1) (Set.mem_univ s) (by simp [hg.order_one])
theorem order_pos_iff : 0 < meromorphicOrderAt (meromorphicZeta g) s ↔ g s = 0 := by
  rcases eq_or_ne s 1 with rfl | hs
  · rw [hg.order_one, iff_false_intro hg.one_ne_zero]
    simp
  · rw [lt_iff_le_and_ne, and_iff_right (hg.analyticAt hs).meromorphicOrderAt_nonneg,
      ne_comm, Ne, (hg.meromorphicNFAt s).meromorphicOrderAt_eq_zero_iff,
      not_ne_iff, meromorphicZeta_zero_iff hs]
end IsContinuation
theorem dedekindZeta_meromorphicContinuation :
  ∀ (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ), IsContinuation K g →
    (∀ h, IsContinuation K h → g = h) ∧
    let f := fun s : ℂ => g s / (s - 1)
    MeromorphicNFOn f Set.univ ∧
    (∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s) ∧
    meromorphicOrderAt f 1 = ↑(-1 : ℤ) ∧
    (∀ s, s ≠ 1 → AnalyticAt ℂ f s) ∧
    (∀ s, 0 < meromorphicOrderAt f s ↔ g s = 0) :=
  fun _ _ _ _ hg =>
    ⟨fun _ => hg.unique, fun s _ => hg.meromorphicNFAt s, fun _ => hg.meromorphicZeta_eq,
      hg.order_one, fun _ => hg.analyticAt, fun _ => hg.order_pos_iff⟩
end
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band ===
section
noncomputable section
open Set
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
public structure Band where
  intervals : Finset (ℝ × ℝ)
  pos : ∀ i ∈ intervals, 0 < i.1
  lt : ∀ i ∈ intervals, i.1 < i.2
  separated : ∀ i ∈ intervals, ∀ j ∈ intervals, i ≠ j → i.2 ≤ j.1 ∨ j.2 ≤ i.1
namespace Band
variable (B : Band)
public def carrier : Set ℝ := ⋃ i ∈ B.intervals, Icc i.1 i.2
public def card : ℕ := B.intervals.card
public def logLength : ℝ := ∑ i ∈ B.intervals, (Real.log i.2 - Real.log i.1)
public def Covers (r : ℝ) : Prop := ∀ x : ℝ, 0 < x → ∃ n : ℤ, x * r ^ n ∈ B.carrier
public structure Fundamental (r : ℝ) : Prop where
  covers : B.Covers r
  length : B.logLength = Real.log r
lemma mem_carrier {x : ℝ} : x ∈ B.carrier ↔ ∃ i ∈ B.intervals, x ∈ Icc i.1 i.2 := by
  simp only [carrier, mem_iUnion, exists_prop]
lemma interval_subset {i} (hi : i ∈ B.intervals) : Icc i.1 i.2 ⊆ B.carrier :=
  fun _ hx ↦ B.mem_carrier.mpr ⟨i, hi, hx⟩
lemma pos_of_mem {x} (hx : x ∈ B.carrier) : 0 < x := by
  obtain ⟨i, hi, h⟩ := B.mem_carrier.mp hx
  exact (B.pos i hi).trans_le h.1
lemma isCompact : IsCompact B.carrier :=
  B.intervals.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc
lemma finite_primes (s : ℝ) : {p : Nat.Primes | s * p.val ∈ B.carrier}.Finite := by
  by_cases hs : 0 < s
  · obtain ⟨a, ha⟩ := B.isCompact.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt (a / s)
    refine ((Set.finite_Iic n).preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
    intro p hp
    change p.val ≤ n
    exact_mod_cast ((le_div_iff₀' hs).mpr (ha hp)).trans hn.le
  · refine Set.finite_empty.subset ?_
    intro p hp
    exact ((B.pos_of_mem hp).not_ge
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hs) (Nat.cast_nonneg _))).elim
public def primes (s : ℝ) : Finset Nat.Primes := (B.finite_primes s).toFinset
lemma mem_primes {s : ℝ} {p : Nat.Primes} :
    p ∈ B.primes s ↔ s * p.val ∈ B.carrier := by
  simp [primes]
public def weight (s : ℝ) (w : Nat.Primes → ℝ) : ℝ := ∑ p ∈ B.primes s, w p
end Band
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField IsDedekindDomain
public def WidthLE {R : Type*} [Semiring R] (x : R) (h : ℝ) : Prop :=
  ∀ σ : R →+* ℂ, ‖σ x‖ ≤ Real.exp h
public def digitCost (K : Type) [Field K] [NumberField K] (q : ℕ) : ℝ :=
  Real.log q / Module.finrank ℚ K
public structure DigitPrime (K : Type) [Field K] [NumberField K] where
  q : ℕ
  prime_q : Nat.Prime q
  p : HeightOneSpectrum (𝓞 K)
  β : ℕ → 𝓞 K
  β_zero : β 0 = 1
  span_β (j) : Ideal.span {β j} = p.asIdeal ^ j
  red (j : ℕ) : 𝓞 K →+* ZMod (q ^ j)
  ker_red (j) : RingHom.ker (red j) = p.asIdeal ^ j
  rep (j : ℕ) : ZMod (q ^ j) → 𝓞 K
  red_rep (j) (x) : red j (rep j x) = x
  C : ℝ
  C_pos : 0 < C
  width_rep' (j) (x) : WidthLE (rep j x) (j * digitCost K q + C)
  width_β' (j) : WidthLE (β j) (j * digitCost K q + C)
  β_lower' (j : ℕ) (σ : 𝓞 K →+* ℂ) :
    Real.exp ((j : ℝ) * digitCost K q - C) ≤ ‖σ (β j)‖
public abbrev HasDigitPrimes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ P : DigitPrime K, n < P.q
namespace DigitPrime
@[simp] theorem β_zero_simp {K : Type} [Field K] [NumberField K] (P : DigitPrime K) : P.β 0 = 1 := P.β_zero
@[simp] theorem red_rep_simp {K : Type} [Field K] [NumberField K] (P : DigitPrime K) (j : ℕ) (x : ZMod (P.q ^ j)) : P.red j (P.rep j x) = x := P.red_rep j x
variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)
public instance : Fact (Nat.Prime P.q) := ⟨P.prime_q⟩
public abbrev c : ℝ := digitCost K P.q
public abbrev α : 𝓞 K := P.β 1
public def res : 𝓞 K →+* ZMod P.q :=
  (ZMod.ringEquivCongr (pow_one P.q)).toRingHom.comp (P.red 1)
public def repOne : ZMod P.q → 𝓞 K :=
  fun x => P.rep 1 ((ZMod.ringEquivCongr (pow_one P.q)).symm x)
end DigitPrime
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Dirichlet ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
public def HasResidues (w : Nat.Primes → ℂ) (r : ℂ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ,
    (∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ (fun s => F s - r z / (s - z)) z) ∧
    (∀ z : ℂ, 1 < z.re → r z = 0 ∧
      HasSum (fun p => w p * Complex.exp ((1 - z) * ↑(Real.log p.val))) (F z))
open scoped Classical in
public structure PrimeAnalytic (w : Nat.Primes → ℝ) (r : ℂ → ℂ) (d : ℕ) : Prop where
  hasResidues : HasResidues (fun p => w p) r
  boundary (z : ℂ) (hz : z.re = 1) : r z = if z = 1 then 1 / (d : ℂ) else 0
  nonneg (p) : 0 ≤ w p
  le (p) : w p ≤ Real.log p.val / p.val
public def dLog (p : Nat.Primes) : ℝ := ((p.val : ℝ) - 1) / p.val ^ 2 * Real.log p.val
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale ===
section
noncomputable section
open Filter Real Set
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
public def Xval (b m : ℕ) : ℝ := (m : ℝ)^2 * (b : ℝ)^100
public structure RegularL (b m q : ℕ) (L core : Band) : Prop where
  subset : L.carrier ⊆ Icc (1 / (b : ℝ)) (b : ℝ)
  card_le : L.card ≤ m^100
  fundamental : L.Fundamental q
  core_subset : core.carrier ⊆ L.carrier
  buffer : ∀ x ∈ core.carrier, ∀ y : ℝ, |y - x| ≤ 1 / (m : ℝ)^100 → y ∈ interior L.carrier
  core_length : log q - 1 / (m : ℝ)^3 ≤ core.logLength
public structure RegularH (b m : ℕ) (c : ℝ) (H : Band) : Prop where
  subset : H.carrier ⊆ Icc (1 / (b : ℝ)) (b : ℝ)
  le_card : c * log m ≤ H.card
  card_le : (H.card : ℝ) ≤ c⁻¹ * log m
  length : ∀ i ∈ H.intervals, c ≤ log i.2 - log i.1
public def BandExcess (b m q : ℕ) (H core : Band) (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ s ∈ H.carrier, log q / d + (b : ℝ) / m ≤ core.weight (s / Xval b m) w
public structure ScaleParams where
  J : ℕ
  J_large : 100000 ≤ J
  c : ℝ
  c_pos : 0 < c
public structure Scale (q : ℕ) (P : ScaleParams) where
  b : ℕ
  m : ℕ
  u : ℕ
  b_ge : 2 ≤ b
  m_eq : m = b ^ P.J
  m_pow : m = q ^ u
  L : Band
  core : Band
  H : Band
  regL : RegularL b m q L core
  regH : RegularH b m P.c H
namespace Scale
public def large (q : ℕ) (P : ScaleParams) : Filter (Scale q P) :=
  comap b atTop
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)
public def X : ℝ := Xval s.b s.m
lemma X_eq : s.X = (s.m : ℝ)^2 * (s.b : ℝ)^100 := rfl
lemma b_pos : 0 < s.b := lt_of_lt_of_le (by decide) s.b_ge
lemma b_le_m : s.b ≤ s.m := by
  rw [s.m_eq]
  simpa using Nat.pow_le_pow_right s.b_pos (show 1 ≤ P.J from le_trans (by decide) P.J_large)
lemma m_ge : 2 ≤ s.m := s.b_ge.trans s.b_le_m
lemma m_pos : 0 < s.m := s.b_pos.trans_le s.b_le_m
lemma u_pos : 0 < s.u := by
  by_contra! h
  exact absurd s.m_ge (by rw [s.m_pow, Nat.eq_zero_of_le_zero h]; simp)
lemma X_pos : 0 < s.X := by
  rw [s.X_eq]
  have := s.b_pos
  have := s.m_pos
  positivity
lemma tendsto_b : Tendsto b (large q P) atTop := tendsto_comap
lemma tendsto_m : Tendsto m (large q P) atTop :=
  tendsto_atTop_mono b_le_m tendsto_b
lemma tendsto_b_real : Tendsto (fun s ↦ (s.b : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_b
lemma tendsto_m_real : Tendsto (fun s ↦ (s.m : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_m
lemma tendsto_X : Tendsto X (large q P) atTop :=
  ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_m_real).atTop_mul_atTop₀
    ((tendsto_pow_atTop (by decide : 100 ≠ 0)).comp tendsto_b_real)
end Scale
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Rational ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
public def CriticalLine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)
theorem cardinality_ideals_rat (n : ℕ) :
    Nat.card {I : Ideal (𝓞 ℚ) // I.absNorm = n} = 1 := by
  let A : Ideal (𝓞 ℚ) := Ideal.span {↑n}
  have hA : A.absNorm = n := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨A, hA⟩, ?_⟩
  rintro ⟨I, hI⟩
  suffices A = I from Subtype.ext this.symm
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Ideal.absNorm_eq_zero_iff.mp hA, Ideal.absNorm_eq_zero_iff.mp hI]
  have h : A ≤ I := by simpa only [hI] using I.span_singleton_absNorm_le
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr h
  rw [hJ, map_mul, hI] at hA
  have : J = ⊤ :=
    Ideal.absNorm_eq_one_iff.mp (mul_left_cancel₀ hn (hA.trans (mul_one n).symm))
  rw [hJ, this, ← Ideal.one_eq_top, mul_one]
variable {s : ℂ}
theorem dedekindZeta_rat (hs : 1 < s.re) :
    dedekindZeta ℚ s = riemannZeta s := by
  rw [dedekindZeta, ← LSeries_one_eq_riemannZeta hs]
  simp only [cardinality_ideals_rat, Nat.cast_one]
  rfl
theorem IsContinuation.meromorphicZeta_eq_riemannZeta {g : ℂ → ℂ}
    (hg : IsContinuation ℚ g) (hs : s ≠ 1) :
    meromorphicZeta g s = riemannZeta s := by
  have heq : g = riemannZeta₁ := by
    refine hg.eq_of_agrees differentiable_riemannZeta₁ (fun z hz ↦ ?_)
    have hz' : z ≠ 1 := by rintro rfl; simp at hz
    rw [dedekindZeta_rat hz, riemannZeta_eq_inv_sub_mul hz',
      mul_inv_cancel_left₀ (sub_ne_zero.mpr hz')]
  rw [heq, meromorphicZeta, riemannZeta_eq_inv_sub_mul hs, div_eq_mul_inv, mul_comm]
theorem nontrivial_zero_in_strip (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re ∧ s.re < 1 := by
  have hlt : s.re < 1 :=
    lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h hz
  refine ⟨lt_of_not_ge fun h ↦ ?_, hlt⟩
  have hzero : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  have hone : 1 - s ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hlt)
  have hGamma : Complex.Gammaℝ s ≠ 0 := by
    intro hbad
    obtain ⟨_ | n, heq⟩ := Complex.Gammaℝ_eq_zero_iff.mp hbad
    · exact hzero (by simpa using heq)
    · exact hnt ⟨n, by simpa [neg_mul] using heq⟩
  rw [riemannZeta_def_of_ne_zero hzero, div_eq_zero_iff] at hz
  apply riemannZeta_ne_zero_of_one_le_re (s := 1 - s) (by simpa using h)
  rw [riemannZeta_def_of_ne_zero hone, completedRiemannZeta_one_sub,
    hz.resolve_right hGamma, zero_div]
theorem CriticalLine.riemannHypothesis (h : CriticalLine) : RiemannHypothesis := by
  obtain ⟨g, hg, hg1, hgeq, hgz⟩ := h ℚ
  have hcont : IsContinuation ℚ g := ⟨hg, hg1, hgeq⟩
  intro s hz hnt hs
  obtain ⟨h0, h1⟩ := nontrivial_zero_in_strip hz hnt
  apply hgz s h0 h1
  rw [← meromorphicZeta_zero_iff hs, hcont.meromorphicZeta_eq_riemannZeta hs, hz]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adelic.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
section
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
noncomputable local instance _linst_92ea_primes_fact_1 : ∀ (p : Nat.Primes), Fact (Nat.Prime ↑p) := @_root_.OAI.NumberTheory.Transcendence.Arith.primes_fact
public abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val
public abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]
section
variable (p : Option Nat.Primes)
public instance : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
public instance : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance
public instance : CharZero (closureAt p) := by cases p <;> infer_instance
public instance : CharZero (completedAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (completedAt p) := by cases p <;> infer_instance
public instance : CompleteSpace (completedAt p) := by cases p <;> infer_instance
public instance : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance
lemma closureAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (closureAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma closureAt.denseRange_algebraMap : DenseRange (algebraMap (closureAt p) (completedAt p)) := by
  cases p with
  | none => exact denseRange_id
  | some _ => exact UniformSpace.Completion.denseRange_coe
end
public structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base
namespace Emb
variable {K L : Type*} [Field K] [Field L] (v : Emb K)
public def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom
lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl
public def abv : AbsoluteValue K ℝ := NumberField.place v.hom
@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl
@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]
lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..
public def arch (c : ℝ) : ℝ := if v.base = none then c else 0
@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]
lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl
lemma arch_le {c : ℝ} (h : 0 ≤ c) : v.arch c ≤ c := by
  unfold arch
  split
  · exact le_rfl
  · exact h
lemma arch_add (a b : ℝ) : v.arch (a + b) = v.arch a + v.arch b := by
  unfold arch
  split <;> simp
lemma arch_mono : Monotone v.arch := by
  intro a b h
  unfold arch
  split
  · exact h
  · exact le_rfl
public def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩
section
variable (f : K →+* L) (w : Emb L)
@[simp] lemma base_comap : (w.comap f).base = w.base := rfl
lemma hom_comap : (w.comap f).hom = w.hom.comp f := rfl
lemma cHom_comap : (w.comap f).cHom = w.cHom.comp f := rfl
@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl
@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl
end
public def light (f : Emb K → ℝ) : Prop :=
  ∃ g : Option Nat.Primes → ℝ, Summable g ∧ ∀ w, |f w| ≤ g w.base
end Emb
end
namespace Emb
open Filter Topology
section
variable {ι : Type*} (l : Filter ι) [l.NeBot]
lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)
public def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose
lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h
lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx
end
open scoped BigOperators
section
variable {E F A : Type*} [Field E] [Field F] [Field A]
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩
lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]
variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]
lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]
end
variable (K : Type*) [Field K] [CharZero K]
public structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field
namespace Stage
variable {K}
public instance (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd
public instance : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩
public instance : Preorder (Stage K) := Preorder.lift field
public instance : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩
lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)
variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]
public def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose
lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x
variable [CharZero A]
public def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm
lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩
lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)
end Stage
variable [Algebra.IsAlgebraic ℚ K]
public def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))
variable {K} {p : Option Nat.Primes}
lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm
public def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))
lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl
variable (K) in
public def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))
lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)
end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Defs ===
section
section
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
public abbrev FinPlace := HeightOneSpectrum (𝓞 K)
public inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)
variable {K}
variable {L : Type*} [Field L] [NumberField L]
namespace FinPlace
variable (v : FinPlace K)
public def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩
lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _
lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff
lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]
lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]
lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm
public abbrev place : Place K := .fin v
public def e : ℕ := v.asIdeal.ramificationIdx ℤ
public def f : ℕ := v.asIdeal.inertiaDeg ℤ
public def deg : ℕ := v.e * v.f
lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..
lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..
lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos
public def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
public def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)
lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'
lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'
public def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w
omit [NumberField K] [NumberField L] in
lemma comap_asIdeal (g : K →+* L) (w : FinPlace L) :
    (w.comap g).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom g) := rfl
omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl
@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm
end FinPlace
public abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}
variable {p : ℕ}
namespace PPlace
public def place (v : PPlace K p) : Place K := .fin v.val
public def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩
end PPlace
namespace Place
variable (v : Place K)
public def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv
public def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg
public def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime
public def IsInf : Prop := v.base = none
public def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)
section
variable (w : InfinitePlace K) (z : FinPlace K)
@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl
end
lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos
lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity
lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean
public def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)
omit [NumberField K] [NumberField L] in
lemma comap_inf (f : K →+* L) (z : InfinitePlace L) :
    (inf z).comap f = inf (z.comap f) := rfl
omit [NumberField K] [NumberField L] in
lemma comap_fin (f : K →+* L) (z : FinPlace L) :
    (fin z).comap f = fin (z.comap f) := rfl
@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]
@[simp] lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]
end Place
lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x
namespace Place
variable (v : Place K)
lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)
public structure Completion where
  toRaw : AbsoluteValue.Completion v.abv
public def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl
public instance : NormedField v.Completion :=
  letI : NormedField v.Completion := fast_instance% v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }
public def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }
public instance : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }
public instance : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl
public instance : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance
@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)
lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : v.abv.Completion ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩
public instance : NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by simpa⟩⟩
lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b
public instance (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
public instance (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)
section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)
include hf
omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)
public def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp v.completionEquiv.toRingHom
lemma extend_isometry : Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp v.completionEquiv_isometry
@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)
@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0
end
end Place
namespace PPlace
variable (v : PPlace K p)
@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Value ===
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}
namespace FinPlace
variable (v : FinPlace K)
public def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹
lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))
lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step
lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'
lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]
lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step
public def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)
lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _
lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h
private lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp [WithZero.exp]
@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl
@[simp] lemma valToReal_one : v.valToReal 1 = 1 := by simp [valToReal]
@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n
lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]
lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]
lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]
lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]
lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _
lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]
lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1
lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)
lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]
lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property
lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]
lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]
lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)
lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩
end FinPlace
lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top
namespace FinPlace
variable (v : FinPlace K)
lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw
lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))
lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let I : Ideal (𝓞 K) :=
    { carrier := {x | w x < 1}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime : I.IsPrime := by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K) : K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot : I ≠ ⊥ := by
    intro he
    have aux (x : 𝓞 K) (hx : x ≠ 0) : w x = 1 := by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he, Ideal.mem_bot]
    obtain ⟨z, hz, wz⟩ := hn
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      aux, aux, div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v : FinPlace K := ⟨I, prime, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩
lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x
@[simp] lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl
end FinPlace
namespace PPlace
lemma abv_p (v : PPlace K p) : v.val.abv p = (p : ℝ)⁻¹ := by
  simpa only [v.property] using v.val.abv_resPrime
@[simp] lemma abv_comap (f : K →+* L) (w : PPlace L p) (x : K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..
lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩
lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective
end PPlace
lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]
public instance : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩
namespace Place
variable (v : Place K)
@[simp] lemma abv_comap (f : K →+* L) (w : Place L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..
lemma isNontrivial : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, v.abv.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩
lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)
lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)
lemma abv_injective : Function.Injective (abv (K := K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  abv_injective (AbsoluteValue.ext h)
@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  ext (by simp)
lemma comap_comp {M : Type*} [Field M] [NumberField M]
    (f : L →+* K) (g : M →+* L) : v.comap (f.comp g) = (v.comap f).comap g :=
  ext (by simp)
lemma rat_base_injective : Function.Injective (base (K := ℚ)) := by
  intro v w h
  cases v <;> cases w <;> simp at h
  · exact congrArg inf (Subsingleton.elim ..)
  · exact congrArg fin (FinPlace.rat_resPrime_injective h)
lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)
open Filter
lemma eventually_not_isInf : ∀ᶠ v : Place K in cofinite, ¬v.IsInf := by
  simpa [eventually_cofinite] using finite_isInf (K := K)
lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩
lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]
lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)
lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le
lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]
lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)
end Place
lemma FinPlace.abv_lt_step_iff (v : FinPlace K) (x : K) :
    v.abv x < v.step ↔ v.abv x ≤ 1 := by
  refine ⟨?_, fun h => h.trans_lt v.one_lt_step⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [v.abv_eq_step hx]
  generalize log (v.valuation K x) = n
  intro h
  rw [← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  exact Int.le_of_lt_add_one ((zpow_lt_zpow_iff_right₀ v.one_lt_step).mp (by simpa using h))
lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim
public instance : Fintype (PPlace K p) :=
  (FinPlace.finite_resPrime K p).fintype
lemma Place.finite_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w, congrArg Subtype.val (Option.some.inj h), rfl⟩
public instance (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype
lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm
public instance : Countable (Place K) :=
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Padic ===
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace PPlace
variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]
lemma exists_place (σ : K →+* F) :
    ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
public def ofHom (σ : K →+* F) : PPlace K p :=
  (exists_place p σ).choose
@[simp] lemma abv_ofHom (σ : K →+* F) (x) :
    (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, (exists_place p σ).choose_spec]
variable {p}
lemma ofHom_eq_iff (σ : K →+* F) (v : PPlace K p) :
    ofHom p σ = v ↔ ∀ x, ‖σ x‖ = v.val.abv x := by
  refine ⟨?_, fun h => abv_injective (AbsoluteValue.ext (by simpa))⟩
  rintro rfl
  simp
@[simp] lemma comap_ofHom (σ : L →+* F) (f : K →+* L) :
    (ofHom p σ).comap f = ofHom p (σ.comp f) :=
  ((ofHom_eq_iff _ _).mpr (by simp)).symm
public abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ
public instance : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩
variable (v : PPlace K p)
lemma abv_ratCast (x : ℚ) : v.val.abv x = ‖(x : ℚ_[p])‖ := by
  have h : v.comap (Rat.castHom K) = ofHom p (Rat.castHom ℚ_[p]) := Subsingleton.elim ..
  simpa using ((ofHom_eq_iff _ _).mp h.symm x).symm
lemma exists_padicMap :
    ∃ f : ℚ_[p] →+* v.place.Completion, ∀ x, ‖f x‖ = ‖x‖ := by
  let w := v.comap (Rat.castHom K)
  let f := Rat.castHom ℚ_[p]
  let g := (algebraMap K v.place.Completion).comp (Rat.castHom K)
  have hf (x : ℚ) : ‖f x‖ = w.place.abv x := (v.abv_ratCast x).symm.trans
    (v.abv_comap (Rat.castHom K) x).symm
  have hg (x : ℚ) : ‖g x‖ = w.place.abv x := by simp only [w, g, RingHom.comp_apply,
    Place.norm_algebraMap, abv_place, abv_comap]
  have surj : Function.Surjective (w.place.extend f hf) := by
    intro x
    apply (w.place.extend_isometry f hf).isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (Padic.denseRange_ratCast p x)
    rintro _ ⟨q, rfl⟩
    exact ⟨_, w.place.extend_apply f hf q⟩
  let e := RingEquiv.ofBijective _ ⟨(w.place.extend f hf).injective, surj⟩
  refine ⟨(w.place.extend g hg).comp e.symm.toRingHom, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change ‖w.place.extend g hg (e.symm (e y))‖ = _
  rw [RingEquiv.symm_apply_apply, Place.norm_extend]
  exact (w.place.norm_extend f hf y).symm
public instance : NormedAlgebra ℚ_[p] v.place.Completion where
  toAlgebra := v.exists_padicMap.choose.toAlgebra
  norm_smul_le x y := by
    change ‖v.exists_padicMap.choose x * y‖ ≤ _
    rw [norm_mul, v.exists_padicMap.choose_spec]
variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
lemma exists_intermediate (σ : K →+* F) :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x, σ x ∈ E := by
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have h : IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) α).map σ.toRatAlgHom).tower_top
  let E := ℚ_[p]⟮σ α⟯
  refine ⟨E, adjoin.finiteDimensional h, fun x => ?_⟩
  have he : ⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom := by
    rw [← hα, adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤ : IntermediateField ℚ K) from mem_top)
public instance : FiniteDimensional ℚ_[p] v.place.Completion := by
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩
public instance proper : ProperSpace v.place.Completion :=
  FiniteDimensional.proper ℚ_[p] _
lemma continuous_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) : Continuous τ :=
  τ.toLinearMap.continuous_of_finiteDimensional
lemma exists_extension (σ : K →+* F) (h : ofHom p σ = v) :
    ∃ τ : v.place.Completion →ₐ[ℚ_[p]] F, ∀ x, τ (algebraMap K _ x) = σ x := by
  obtain ⟨E, fd, hE⟩ := exists_intermediate p σ
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] _
  let f := σ.codRestrict E hE
  have hf (x) : ‖f x‖ = v.place.abv x := ((ofHom_eq_iff σ v).mp h x)
  let g := E.val.toRingHom.comp (v.place.extend f hf)
  have hg : Continuous g :=
    continuous_subtype_val.comp (v.place.extend_isometry f hf).continuous
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  have comm (r : ℚ_[p]) : g (algebraMap ℚ_[p] _ r) = algebraMap ℚ_[p] F r := by
    refine (Padic.denseRange_ratCast p).induction_on r ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
    · intro q
      simp
  refine ⟨{ g with commutes' := comm }, fun x => ?_⟩
  exact congrArg Subtype.val (v.place.extend_apply f hf x)
lemma ofHom_restrict (τ : v.place.Completion →ₐ[ℚ_[p]] F) :
    ofHom p (τ.toRingHom.comp (algebraMap K _)) = v := by
  symm
  apply Subtype.ext
  apply FinPlace.eq_of_equiv
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.val.isNontrivial
  intro x hx
  have hy : ‖algebraMap K v.place.Completion x‖ < 1 := by simpa
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hy
  rw [abv_ofHom, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using ((v.continuous_algHom τ).tendsto 0).comp hy
lemma norm_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) (y) : ‖τ y‖ = ‖y‖ := by
  refine v.place.denseRange_algebraMap.induction_on y ?_ ?_
  · exact isClosed_eq (v.continuous_algHom τ).norm continuous_norm
  · intro x
    rw [Place.norm_algebraMap]
    exact (ofHom_eq_iff _ _).mp (v.ofHom_restrict τ) x
lemma algHom_ext {τ₁ τ₂ : v.place.Completion →ₐ[ℚ_[p]] F}
    (h : ∀ x : K, τ₁ (algebraMap K _ x) = τ₂ (algebraMap K _ x)) :
    τ₁ = τ₂ :=
  DFunLike.coe_injective <| v.place.denseRange_algebraMap.equalizer
    (v.continuous_algHom _) (v.continuous_algHom _) (funext h)
public def extension (σ : K →+* F) (h : ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose
@[simp] lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x
variable (F) in
public def extensionEquiv :
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ := v.extension σ.val σ.property
  invFun τ := ⟨_, v.ofHom_restrict τ⟩
  left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _ := v.algHom_ext (v.extension_apply _ _)
public def embedding : K →+* PadicAlgCl p :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).val
@[simp] lemma ofHom_embedding : ofHom p v.embedding = v :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).property
@[simp] lemma ofEmb_embedding : ofEmb v.embedding = v := v.ofHom_embedding
@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.val.abv x :=
  (ofHom_eq_iff _ _).mp v.ofHom_embedding x
lemma ofHom_postcomp {F' : Type*} [NormedField F'] [NormedAlgebra ℚ_[p] F']
    [IsUltrametricDist F'] (σ : K →+* F) (f : F →ₐ[ℚ_[p]] F') :
    ofHom p (f.toRingHom.comp σ) = ofHom p σ := by
  let u := ofHom p σ
  let τ := f.comp (u.extension σ rfl)
  have : f.toRingHom.comp σ = τ.toRingHom.comp (algebraMap K _) := by
    ext x
    change f (σ x) = f (u.extension σ _ _)
    rw [extension_apply]
  rw [this]
  exact u.ofHom_restrict τ
lemma ofHom_eq_iff_exists_aut [Normal ℚ_[p] F] (σ τ : K →+* F) :
    ofHom p σ = ofHom p τ ↔ ∃ g : Gal(F/ℚ_[p]), ∀ x, g (σ x) = τ x := by
  refine ⟨fun h => ?_, ?_⟩
  · let u := ofHom p τ
    let a := u.extension σ h
    let b := u.extension τ rfl
    let : Algebra u.place.Completion F := a.toRingHom.toAlgebra
    let : IsScalarTower ℚ_[p] u.place.Completion F :=
      IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
    let f := b.liftNormal F
    refine ⟨AlgEquiv.ofBijective f (AlgHom.normal_bijective _ _ _ _), fun x => ?_⟩
    have e := b.liftNormal_commutes F (algebraMap K _ x)
    change f (a _) = b _ at e
    rw [show a _ = σ x from u.extension_apply .., show b _ = τ x from u.extension_apply ..] at e
    exact e
  · rintro ⟨g,h⟩
    rw [show τ = g.toAlgHom.toRingHom.comp σ from (RingHom.ext h).symm,
      ofHom_postcomp]
end PPlace
namespace FinPlace
open scoped nonZeroDivisors
theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩
open IsDedekindDomain
lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]
lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))
end FinPlace
namespace PPlace
variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)
lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]
lemma finrank : Module.finrank ℚ_[p] v.place.Completion = v.val.deg := by
  rw [← v.card_fiber (PadicAlgCl p), Nat.card_congr (v.extensionEquiv _),
    Nat.card_eq_fintype_card, AlgHom.card]
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Below ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]
variable {L : Type*} [Field L] [NumberField L]
public def pPlaces (p : ℕ) : Finset (FinPlace K) :=
  (FinPlace.finite_resPrime K p).toFinset
variable {K}
@[simp] lemma mem_pPlaces {v : FinPlace K} {p : ℕ} :
    v ∈ pPlaces K p ↔ v.resPrime.val = p :=
  Set.Finite.mem_toFinset _
variable (K) in
lemma pPlaces_nonempty (p : ℕ) [Fact p.Prime] : (pPlaces K p).Nonempty := by
  let v : PPlace K p := Classical.ofNonempty
  exact ⟨v.1, mem_pPlaces.mpr v.2⟩
variable (K) in
lemma card_pPlaces_le (p : ℕ) [Fact p.Prime] : (pPlaces K p).card ≤ Module.finrank ℚ K := by
  rw [← Embeddings.card K (PadicAlgCl p), ← Finset.card_univ]
  refine Finset.card_le_card_of_surjOn (fun σ => (PPlace.ofEmb σ).val) fun v hv => ?_
  let w : PPlace K p := ⟨v, mem_pPlaces.mp hv⟩
  exact ⟨w.embedding, Finset.mem_univ _, congrArg Subtype.val w.ofEmb_embedding⟩
public def overPlaces (f : K →+* L) (S : Finset (FinPlace K)) : Finset (FinPlace L) :=
  (S.biUnion fun v => pPlaces L v.resPrime.val).filter fun w => w.comap f ∈ S
@[simp] lemma mem_overPlaces {f : K →+* L} {S : Finset (FinPlace K)} {w : FinPlace L} :
    w ∈ overPlaces f S ↔ w.comap f ∈ S := by
  rw [overPlaces, Finset.mem_filter, Finset.mem_biUnion]
  exact and_iff_right_of_imp fun h => ⟨_, h, by simp⟩
lemma overPlaces_mono (f : K →+* L) : Monotone (overPlaces f) := by
  intro S T h w
  rw [mem_overPlaces, mem_overPlaces]
  exact fun hw => h hw
@[simp] lemma overPlaces_pPlaces (f : K →+* L) (p : ℕ) :
    overPlaces f (pPlaces K p) = pPlaces L p := by
  ext
  simp
lemma card_overPlaces_le (f : K →+* L) (S : Finset (FinPlace K)) :
    (overPlaces f S).card ≤ S.card * Module.finrank ℚ L := by
  unfold overPlaces
  refine (Finset.card_filter_le ..).trans (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => ?_)
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  exact card_pPlaces_le L v.resPrime.val
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
public def IsFrob (v : FinPlace K) (g : Gal(K/ℚ)) : Prop :=
  v.e = 1 ∧ ∀ x : 𝓞 K, g • x - x ^ v.resPrime.val ∈ v.asIdeal
public def frobPlaces (g : Gal(K/ℚ)) (p : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (IsFrob · g)
theorem mem_frobPlaces {g : Gal(K/ℚ)} {p : Nat.Primes} {v : FinPlace K} :
    v ∈ frobPlaces g p ↔ v.resPrime = p ∧ IsFrob v g := by
  rw [frobPlaces, Finset.mem_filter, mem_pPlaces]
  exact and_congr_left fun _ => Nat.Primes.coe_nat_injective.eq_iff
public def mass (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  ∑ v ∈ frobPlaces g p, v.place.weight
public def primeWeight (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  mass g p * dLog p
variable (K)
public def Splits (p : Nat.Primes) : Prop :=
  ∀ v : FinPlace K, v.resPrime = p → v.deg = 1
public def FrobAnalytic : Prop :=
  ∀ g : Gal(K/ℚ), ∃ r : ℂ → ℂ, PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Chebotarev ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter
open scoped Topology
public structure Chebotarev (K : Type*) [Field K] [NumberField K] : Prop where
  band (g : Gal(K/ℚ)) (B : Band) {c : ℝ} :
    c < B.logLength / Module.finrank ℚ K →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ B.weight s (primeWeight g)
  auxPrime :
    ∀ᶠ m : ℝ in atTop, ∃ p : Nat.Primes,
      m ^ 2 ≤ Real.log p.val ∧ Real.log p.val ≤ 2 * m ^ 2 ∧ Splits K p
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
public def Scale.Excess {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
    (s : Scale q P) (h : Gal(K/ℚ)) : Prop :=
  BandExcess s.b s.m q s.H s.core (Module.finrank ℚ K) (primeWeight h⁻¹)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Target ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter
public def PrimeTarget : Prop :=
  ¬ CriticalLine →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      Chebotarev K ∧
        ∀ q : ℕ, q.Prime → ∃ (h : Gal(K/ℚ)) (P : ScaleParams),
          ∃ᶠ s in Scale.large q P, s.Excess h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
public structure Layout (S X : Type) where
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  separate : ∀ {x y}, (∀ s, rel s x y) → x = y
  glue : ∀ (_ : X) (f : S → X), ∃ x, ∀ s, rel s x (f s)
variable {S S' X Y Z I K : Type}
namespace Layout
theorem ext {L M : Layout S X} (h : ∀ s x y, L.rel s x y ↔ M.rel s x y) : L = M := by
  have : L.rel = M.rel := by funext s x y; exact propext (h s x y)
  cases L; cases M; cases this; rfl
@[simp]
theorem refl (L : Layout S X) (s : S) (x : X) : L.rel s x x :=
  (L.equivalence s).refl x
theorem symm (L : Layout S X) {s : S} {x y : X} (h : L.rel s x y) : L.rel s y x :=
  (L.equivalence s).symm h
theorem trans (L : Layout S X) {s : S} {x y z : X}
    (h : L.rel s x y) (k : L.rel s y z) : L.rel s x z :=
  (L.equivalence s).trans h k
public def atom (s : S) (X : Type) : Layout S X where
  rel t x y := t = s → x = y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  separate h := h s rfl
  glue _ f := ⟨_, fun _ e => congrArg f e.symm⟩
@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl
public def subsingle (S X : Type) [Subsingleton X] : Layout S X where
  rel _ _ _ := True
  equivalence _ := ⟨fun _ => ⟨⟩, id, fun _ => id⟩
  separate _ := Subsingleton.elim ..
  glue x _ := ⟨x, fun _ => ⟨⟩⟩
public def prod (L : Layout S X) (M : Layout S Y) : Layout S (X × Y) where
  rel s a b := L.rel s a.1 b.1 ∧ M.rel s a.2 b.2
  equivalence s :=
    ⟨fun a => ⟨L.refl s a.1, M.refl s a.2⟩,
      fun h => ⟨L.symm h.1, M.symm h.2⟩,
      fun h k => ⟨L.trans h.1 k.1, M.trans h.2 k.2⟩⟩
  separate h := Prod.ext (L.separate fun s => (h s).1) (M.separate fun s => (h s).2)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue a.1 fun s => (f s).1
    obtain ⟨y,hy⟩ := M.glue a.2 fun s => (f s).2
    exact ⟨(x,y), fun s => ⟨hx s, hy s⟩⟩
public def pi {A : I → Type} (L : ∀ i, Layout S (A i)) : Layout S (∀ i, A i) where
  rel s a b := ∀ i, (L i).rel s (a i) (b i)
  equivalence s :=
    ⟨fun a i => (L i).refl s (a i),
      fun h i => (L i).symm (h i),
      fun h k i => (L i).trans (h i) (k i)⟩
  separate h := funext fun i => (L i).separate fun s => h s i
  glue a f := by
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice fun i => (L i).glue (a i) fun s => f s i
    exact ⟨x, fun s i => hx i s⟩
public def comap (L : Layout S X) (e : Y ≃ X) : Layout S Y where
  rel s a b := L.rel s (e a) (e b)
  equivalence s := ⟨fun a => L.refl s (e a), fun h => L.symm h, fun h k => L.trans h k⟩
  separate h := e.injective (L.separate h)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue (e a) fun s => e (f s)
    exact ⟨e.symm x, by simpa only [Equiv.apply_symm_apply]⟩
public def map (L : Layout S X) (f : S → S') : Layout S' X where
  rel t x y := ∀ s, f s = t → L.rel s x y
  equivalence t :=
    ⟨fun x s _ => L.refl s x,
      fun h s e => L.symm (h s e),
      fun h k s e => L.trans (h s e) (k s e)⟩
  separate h := L.separate fun s => h (f s) s rfl
  glue x g := by
    obtain ⟨y,hy⟩ := L.glue x fun s => g (f s)
    exact ⟨y, fun t s e => e ▸ hy s⟩
public abbrev pow (L : Layout S X) (n : ℕ) : Layout S (Fin n → X) := pi (fun _ => L)
public abbrev wire (s t : S) (X : Type) := (atom s X).prod (atom t X)
public abbrev triple (s t u : S) (X : Type) := (atom s X).prod (wire t u X)
public abbrev shared (f : I → S) (X : Type) := pi (fun i => atom (f i) X)
variable (L : Layout S X) (M : Layout S Y)
@[simp]
theorem rel_subsingle [Subsingleton X] (s : S) (x y : X) :
    (subsingle S X).rel s x y := trivial
@[simp]
theorem rel_prod (s : S) (a b : X × Y) :
    (L.prod M).rel s a b ↔ L.rel s a.1 b.1 ∧ M.rel s a.2 b.2 := Iff.rfl
@[simp]
theorem rel_pi {A : I → Type} (Ls : ∀ i, Layout S (A i)) (s : S) (a b : ∀ i, A i) :
    (pi Ls).rel s a b ↔ ∀ i, (Ls i).rel s (a i) (b i) := Iff.rfl
@[simp]
theorem rel_comap (e : Y ≃ X) (s : S) (a b : Y) :
    (L.comap e).rel s a b ↔ L.rel s (e a) (e b) := Iff.rfl
@[simp]
theorem rel_map (f : S → S') (t : S') (x y : X) :
    (L.map f).rel t x y ↔ ∀ s, f s = t → L.rel s x y := Iff.rfl
public def supp : Set S := {s | ∃ x y, ¬ L.rel s x y}
theorem rel_of_notMem {s : S} (h : s ∉ L.supp) (x y : X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩
public def At (s : S) (f : X → K) : Prop :=
  ∀ x y, L.rel s x y → f x = f y
public def Local (f : X → Y) : Prop :=
  ∀ s, ∀ ⦃x y⦄, L.rel s x y → M.rel s (f x) (f y)
public def Pure [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x
public def Res (L : Layout S X) [CommSemiring K] (T : X → K)
    (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x,y)
theorem res_iff [Fintype X] [CommSemiring K] (T : X → K) (U : Y → K) :
    L.Res T M U ↔ ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x,y) := by
  simp only [Res, finsum_eq_sum_of_fintype]
end Layout
public def tmul [Mul K] (T : X → K) (U : Y → K) : X × Y → K :=
  fun p => T p.1 * U p.2
public def tpi [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) : (∀ i, A i) → K :=
  fun x => ∏ i, T i (x i)
public abbrev tpow [CommMonoid K] (T : X → K) (n : ℕ) : (Fin n → X) → K :=
  tpi (fun _ => T)
@[simp] theorem tmul_apply [Mul K] (T : X → K) (U : Y → K) (p : X × Y) :
    tmul T U p = T p.1 * U p.2 := rfl
@[simp] theorem tpi_apply [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) (x : ∀ i, A i) :
    tpi T x = ∏ i, T i (x i) := rfl
theorem tpow_apply [CommMonoid K] (T : X → K) (n : ℕ) (x : Fin n → X) :
    tpow T n x = ∏ i, T (x i) := rfl
open Classical
public def wire (X K : Type) [Zero K] [One K] : X × X → K :=
  fun p => if p.1 = p.2 then 1 else 0
public def triple (X K : Type) [Zero K] [One K] : X × X × X → K :=
  fun p => if p.1 = p.2.1 ∧ p.1 = p.2.2 then 1 else 0
public def shared (I X K : Type) [Zero K] [One K] : (I → X) → K :=
  fun p => if ∀ i j, p i = p j then 1 else 0
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.IRes ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
public def IRes {K S X Y : Type} [CommRing K] (R : Subring K)
    (L : Layout S X) (T : X → K) (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → R, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x, y)
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))
theorem supp_atom (s : S) (X : Type) : (atom s X).supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  change t = s
  exact Classical.byContradiction fun h' => h fun e => (h' e).elim
theorem supp_prod : (L.prod M).supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1 : L.rel s x.1 y.1
  · exact Or.inr ⟨x.2, y.2, fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1, y.1, h1⟩
theorem supp_pi : (pi D).supp ⊆ ⋃ i, (D i).supp := by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i, x i, y i, hi⟩
theorem supp_pow (n : ℕ) : (L.pow n).supp ⊆ L.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.rfl)
@[simp]
theorem supp_comap (e : Y ≃ X) : (L.comap e).supp = L.supp := by
  ext s
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x, e.symm y, by simpa⟩
@[simp]
theorem supp_map (f : S → S') : (L.map f).supp = f '' L.supp := by
  ext t
  constructor
  · rintro ⟨x,y,h⟩
    rw [rel_map] at h
    obtain ⟨s,hs⟩ := not_forall.mp h
    obtain ⟨he, hn⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x,y,hn⟩, he⟩
  · rintro ⟨s,⟨x,y,h⟩,rfl⟩
    exact ⟨x,y, fun h' => h (h' s rfl)⟩
theorem subsingleton_of_supp {L : Layout S X} (h : L.supp = ∅) : Subsingleton X :=
  ⟨fun x y => L.separate fun _ => L.rel_of_notMem (by simp [h]) x y⟩
theorem injOn_rel : Set.InjOn L.rel L.supp := by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x fun i => if i = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have ht : L.rel s z y := by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)
theorem finite_supp [Finite X] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel
@[simp] theorem map_id : L.map id = L := by
  apply Layout.ext; intro s x y
  simp
theorem map_comp (f : S → S') (g : S' → S'') : L.map (g ∘ f) = (L.map f).map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro h t ht u hu
    exact h u ((congrArg g hu).trans ht)
  · intro h u hu
    exact h (f u) hu u rfl
@[simp]
theorem map_atom (s : S) (X : Type) (f : S → S') :
    (atom s X).map f = atom (f s) X := by
  apply Layout.ext; intro t x y
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))
@[simp]
theorem map_prod (f : S → S') :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h => ⟨fun t e => (h t e).1, fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e, h.2 t e⟩⟩
@[simp]
theorem map_pi (f : S → S') :
    (pi D).map f = pi (fun i => (D i).map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h i t e => h t e i, fun h t e i => h i t e⟩
@[simp]
theorem map_comap (f : S → S') (e : Y ≃ X) :
    (L.comap e).map f = (L.map f).comap e := by
  apply Layout.ext; intro _ _ _; exact Iff.rfl
theorem map_congr {f g : S → S'} (h : Set.EqOn f g L.supp) : L.map f = L.map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).trans e)
    · exact L.rel_of_notMem ht x y
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).symm.trans e)
    · exact L.rel_of_notMem ht x y
theorem rel_map_of_injective (f : S → S') (hf : Function.Injective f) (s : S) (x y : X) :
    (L.map f).rel (f s) x y ↔ L.rel s x y :=
  ⟨fun h => h s rfl, fun h _ e => (hf e).symm ▸ h⟩
theorem local_id : L.Local L id := fun _ _ _ => id
theorem local_const (y : Y) : L.Local M (fun _ => y) := fun s _ _ _ => M.refl s y
theorem local_fst : (L.prod M).Local L Prod.fst := fun _ _ _ h => h.1
theorem local_snd : (L.prod M).Local M Prod.snd := fun _ _ _ h => h.2
theorem local_eval (i : I) : (pi D).Local (D i) (fun x => x i) := fun _ _ _ h => h i
theorem local_comap (e : Y ≃ X) : (L.comap e).Local L e := fun _ _ _ => id
theorem local_comap_symm (e : Y ≃ X) : L.Local (L.comap e) e.symm := by
  intro s x y h
  simpa
theorem local_atom_iff (s : S) (f : X → Y) : L.Local (atom s Y) f ↔ L.At s f := by
  constructor
  · exact fun h x y e => h s e rfl
  · rintro h _ _ _ e rfl
    exact h _ _ e
theorem at_atom (s : S) (f : X → Y) : (atom s X).At s f :=
  fun _ _ e => congrArg f (e rfl)
section
variable {L M N D}
theorem At.local_atom {s : S} {f : X → Y} (h : L.At s f) : L.Local (atom s Y) f :=
  (L.local_atom_iff s f).mpr h
theorem Local.comp {g : Y → Z} {f : X → Y} (hg : M.Local N g) (hf : L.Local M f) :
    L.Local N (fun x => g (f x)) :=
  fun s _ _ e => hg s (hf s e)
theorem At.pull {s : S} {g : Y → K} {f : X → Y} (hg : M.At s g) (hf : L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)
theorem At.then_apply {s : S} {f : X → Y} (hf : L.At s f) (g : Y → Z) :
    L.At s (fun x => g (f x)) := fun _ _ e => congrArg g (hf _ _ e)
theorem Local.prod {f : X → Y} {g : X → Z} (hf : L.Local M f) (hg : L.Local N g) :
    L.Local (M.prod N) (fun x => (f x, g x)) :=
  fun s _ _ e => ⟨hf s e, hg s e⟩
theorem local_pi {f : X → ∀ i, A i} (h : ∀ i, L.Local (D i) (fun x => f x i)) :
    L.Local (pi D) f :=
  fun s _ _ e i => h i s e
theorem Local.map {f : X → Y} (h : L.Local M f) (g : S → S') :
    (L.map g).Local (M.map g) f := fun _ _ _ e s es => h s (e s es)
theorem At.map {s : S} {f : X → K} (h : L.At s f) (g : S → S') :
    (L.map g).At (g s) f := fun _ _ e => h _ _ (e s rfl)
theorem Local.rel_iff {f : X → Y} (h : L.Local M f) (hf : Function.Injective f)
    (s : S) (x y : X) :
    M.rel s (f x) (f y) ↔ L.rel s x y := by
  refine ⟨?_, fun e => h s e⟩
  intro e
  classical
  obtain ⟨z,hz⟩ := L.glue x fun t => if t = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have he : f z = f y := by
    apply M.separate
    intro t
    by_cases et : t = s
    · subst t
      exact M.trans (h s hs) e
    · apply h t
      simpa [et] using hz t
  rw [← hf he]
  exact L.symm hs
theorem Local.symm {e : X ≃ Y} (h : L.Local M e) : M.Local L e.symm := by
  intro s x y he
  simpa [← h.rel_iff e.injective]
theorem local_equiv_iff (e : X ≃ Y) : L.Local M e ↔ L = M.comap e := by
  constructor
  · intro h
    apply Layout.ext; intro s x y
    exact (h.rel_iff e.injective s x y).symm
  · rintro rfl
    exact M.local_comap e
end
public def setoid (s : S) : Setoid X := ⟨_, L.equivalence s⟩
public abbrev Leg (s : S) := Quotient (L.setoid s)
public def coord (s : S) (x : X) : L.Leg s := Quotient.mk _ x
@[simp]
theorem coord_eq_iff (s : S) (x y : X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩
theorem coord_surjective (s : S) : Function.Surjective (L.coord s) :=
  Quotient.mk_surjective
theorem at_coord (s : S) : L.At s (L.coord s) := fun x y => (L.coord_eq_iff s x y).mpr
variable {L} in
public def At.lift {s : S} {f : X → K} (h : L.At s f) : L.Leg s → K :=
  Quotient.lift f h
variable {L} in
@[simp]
theorem At.lift_coord {s : S} {f : X → K} (h : L.At s f) (x : X) :
    h.lift (L.coord s x) = f x := rfl
theorem coord_out (s : S) (x : L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _
public instance [Nonempty X] (s : S) : Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩
public def legEquiv [Nonempty X] : X ≃ ∀ s, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩ := L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x, funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)
@[simp] theorem legEquiv_apply [Nonempty X] (x : X) (s : S) :
    L.legEquiv x s = L.coord s x := rfl
public def legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    X ≃ ∀ s : B, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs : s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s : S) : L.Leg s := if hs : s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩ := L.legEquiv.surjective g
      exact ⟨x, funext fun s => by simpa [g, s.property] using congrFun e s.val⟩)
@[simp] theorem legEquivOn_apply [Nonempty X] (B : Set S) (hB : L.supp ⊆ B)
    (x : X) (s : B) :
    L.legEquivOn B hB x s = L.coord s x := rfl
theorem local_legEquiv [Nonempty X] :
    L.Local (pi fun s => atom s (L.Leg s)) L.legEquiv :=
  local_pi (fun s => (L.at_coord s).local_atom)
theorem local_legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    L.Local (pi fun s : B => atom (s:S) (L.Leg s)) (L.legEquivOn B hB) :=
  local_pi (fun s => (L.at_coord s).local_atom)
end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public structure View (S X : Type) where
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  fin : Set.Finite {s | ∃ x y, ¬ rel s x y}
namespace View
variable {S S' X Y : Type} {A : Type*}
theorem ext {V W : View S X} (h : ∀ s x y, V.rel s x y ↔ W.rel s x y) : V = W := by
  have e : V.rel = W.rel := by funext s x y; exact propext (h ..)
  cases V; cases W; cases e; rfl
public def supp (V : View S X) : Set S := {s | ∃ x y, ¬ V.rel s x y}
theorem finite_supp (V : View S X) : V.supp.Finite := V.fin
theorem rel_of_notMem (V : View S X) {s : S} (h : s ∉ V.supp) (x y : X) :
    V.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x, y, hn⟩
@[simp]
theorem refl (V : View S X) (s : S) (x : X) : V.rel s x x :=
  (V.equivalence s).refl x
theorem symm (V : View S X) {s : S} {x y : X} (h : V.rel s x y) : V.rel s y x :=
  (V.equivalence s).symm h
theorem trans (V : View S X) {s : S} {x y z : X}
    (h : V.rel s x y) (k : V.rel s y z) : V.rel s x z :=
  (V.equivalence s).trans h k
public def Has (V : View S X) (s : S) (f : X → A) : Prop :=
  ∀ ⦃x y⦄, V.rel s x y → f x = f y
public def Separates (V : View S X) : Prop :=
  ∀ ⦃x y⦄, (∀ s, V.rel s x y) → x = y
public instance : PartialOrder (View S X) where
  le V W := ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y
  le_refl _ _ _ _ := id
  le_trans _ _ _ h k _ _ _ l := h (k l)
  le_antisymm _ _ h k := ext fun _ _ _ => ⟨fun l => k l, fun l => h l⟩
theorem le_def {V W : View S X} :
    V ≤ W ↔ ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y := Iff.rfl
public instance : OrderBot (View S X) where
  bot :=
    { rel := fun _ _ _ => True
      equivalence := fun _ => ⟨fun _ => ⟨⟩, fun _ => ⟨⟩, fun _ _ => ⟨⟩⟩
      fin := by simp }
  bot_le _ _ _ _ _ := trivial
@[simp]
theorem rel_bot (s : S) (x y : X) : (⊥ : View S X).rel s x y := trivial
public instance : Inhabited (View S X) := ⟨⊥⟩
public instance : SemilatticeSup (View S X) where
  sup V W :=
    { rel := fun s x y => V.rel s x y ∧ W.rel s x y
      equivalence := fun _ =>
        ⟨fun x => ⟨V.refl _ x, W.refl _ x⟩,
         fun h => ⟨V.symm h.1, W.symm h.2⟩,
         fun h k => ⟨V.trans h.1 k.1, W.trans h.2 k.2⟩⟩
      fin := (V.fin.union W.fin).subset (by
        rintro s ⟨x, y, h⟩
        rcases not_and_or.mp h with h | h
        · exact Or.inl ⟨x, y, h⟩
        · exact Or.inr ⟨x, y, h⟩) }
  le_sup_left _ _ _ _ _ := And.left
  le_sup_right _ _ _ _ _ := And.right
  sup_le _ _ _ h k _ _ _ l := ⟨h l, k l⟩
@[simp]
theorem rel_sup (V W : View S X) (s : S) (x y : X) :
    (V ⊔ W).rel s x y ↔ V.rel s x y ∧ W.rel s x y := Iff.rfl
public def join {I : Sort*} [Finite I] (V : I → View S X) : View S X where
  rel s x y := ∀ i, (V i).rel s x y
  equivalence _ :=
    ⟨fun _ i => (V i).refl ..,
     fun h i => (V i).symm (h i),
     fun h k i => (V i).trans (h i) (k i)⟩
  fin := (Set.finite_iUnion fun i => (V i).fin).subset (by
    rintro s ⟨x, y, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Set.mem_iUnion.mpr ⟨i, x, y, hi⟩)
@[simp]
theorem rel_join {I : Sort*} [Finite I] (V : I → View S X) (s : S) (x y : X) :
    (join V).rel s x y ↔ ∀ i, (V i).rel s x y := Iff.rfl
public def copy (s : S) (f : X → A) : View S X where
  rel t x y := t = s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := (Set.finite_singleton s).subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)
@[simp]
theorem rel_copy (s : S) (f : X → A) (t : S) (x y : X) :
    (copy s f).rel t x y ↔ (t = s → f x = f y) := Iff.rfl
public def copies (s : Finset S) (f : X → A) : View S X where
  rel t x y := t ∈ s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := s.finite_toSet.subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)
@[simp]
theorem rel_copies (s : Finset S) (f : X → A) (t : S) (x y : X) :
    (copies s f).rel t x y ↔ (t ∈ s → f x = f y) := Iff.rfl
public def atom (s : S) (X : Type) : View S X := copy s id
@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl
public def center [Zero S] (V : View S X) : View S X := V ⊔ atom 0 X
@[simp]
theorem rel_center [Zero S] (V : View S X) (s : S) (x y : X) :
    V.center.rel s x y ↔ V.rel s x y ∧ (s = 0 → x = y) := Iff.rfl
public def comap (V : View S X) (f : Y → X) : View S Y where
  rel s x y := V.rel s (f x) (f y)
  equivalence _ :=
    ⟨fun _ => V.refl .., fun h => V.symm h, fun h k => V.trans h k⟩
  fin := V.fin.subset (by
    rintro s ⟨x, y, h⟩
    exact ⟨_, _, h⟩)
@[simp]
theorem rel_comap (V : View S X) (f : Y → X) (s : S) (x y : Y) :
    (V.comap f).rel s x y ↔ V.rel s (f x) (f y) := Iff.rfl
public def map (V : View S X) (f : S → S') : View S' X where
  rel t x y := ∀ s, f s = t → V.rel s x y
  equivalence _ :=
    ⟨fun _ _ _ => V.refl .., fun h s e => V.symm (h s e),
     fun h k s e => V.trans (h s e) (k s e)⟩
  fin := (V.fin.image f).subset (by
    rintro t ⟨x, y, h⟩
    obtain ⟨s, hs⟩ := not_forall.mp h
    obtain ⟨e, n⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x, y, n⟩, e⟩)
@[simp]
theorem rel_map (V : View S X) (f : S → S') (t : S') (x y : X) :
    (V.map f).rel t x y ↔ ∀ s, f s = t → V.rel s x y := Iff.rfl
public def prod (V : View S X) (W : View S Y) : View S (X × Y) :=
  V.comap Prod.fst ⊔ W.comap Prod.snd
@[simp]
theorem rel_prod (V : View S X) (W : View S Y) (s : S) (x y : X × Y) :
    (V.prod W).rel s x y ↔ V.rel s x.1 y.1 ∧ W.rel s x.2 y.2 := Iff.rfl
public def pi {I : Type} [Finite I] {B : I → Type} (V : ∀ i, View S (B i)) :
    View S (∀ i, B i) :=
  join fun i => (V i).comap (· i)
@[simp]
theorem rel_pi {I : Type} [Finite I] {B : I → Type} (V : ∀ i, View S (B i)) (s : S)
    (x y : ∀ i, B i) :
    (pi V).rel s x y ↔ ∀ i, (V i).rel s (x i) (y i) := Iff.rfl
public def pow (V : View S X) (n : ℕ) : View S (Fin n → X) :=
  pi fun _ => V
@[simp]
theorem rel_pow (V : View S X) (n : ℕ) (s : S) (x y : Fin n → X) :
    (V.pow n).rel s x y ↔ ∀ i, V.rel s (x i) (y i) := Iff.rfl
public def Pure (V : View S X) {K : Type} [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, V.Has i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x
end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S X : Type}
public def view [Finite X] (L : Layout S X) : OAI.NumberTheory.ExtendedRiemannHypothesis.View S X where
  rel := L.rel
  equivalence := L.equivalence
  fin := L.finite_supp
@[simp]
theorem rel_view [Finite X] (L : Layout S X) (s : S) (x y : X) :
    L.view.rel s x y ↔ L.rel s x y := Iff.rfl
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S X Y K : Type}
public def push [AddCommMonoid K] (f : X → Y) (T : X → K) (y : Y) : K :=
  ∑ᶠ x : {x // f x = y}, T x
variable (V : View S X)
public def setoid (s : S) : Setoid X := ⟨V.rel s, V.equivalence s⟩
public def Space : Type := ∀ s, Quotient (V.setoid s)
public instance [Finite X] : Finite V.Space := by
  let g : V.Space → (∀ s : V.supp, Quotient (V.setoid s)) :=
    fun x s => x s
  have := V.finite_supp.fintype
  apply Finite.of_injective g
  intro x y h
  funext s
  by_cases hs : s ∈ V.supp
  · exact congrFun h ⟨s, hs⟩
  exact Quotient.inductionOn₂ (x s) (y s) fun _ _ => Quotient.sound (V.rel_of_notMem hs _ _)
public def encode (x : X) : V.Space := fun s => Quotient.mk (V.setoid s) x
public def layout : Layout S V.Space where
  rel s x y := x s = y s
  equivalence _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  separate h := funext h
  glue _ f := ⟨fun s => f s s, fun _ => rfl⟩
@[simp]
theorem rel_layout_encode (s : S) (x y : X) :
    V.layout.rel s (V.encode x) (V.encode y) ↔ V.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound X (V.setoid s) x y⟩
public def expand [AddCommMonoid K] (T : X → K) : V.Space → K :=
  push V.encode T
variable {V}
public def IRes [CommRing K] (R : Subring K) (V : View S X) (T : X → K)
    (W : View S Y) (U : Y → K) : Prop :=
  V.layout.IRes R (V.expand T) W.layout (W.expand U)
public abbrev Res [CommRing K] (V : View S X) (T : X → K) (W : View S Y) (U : Y → K) : Prop :=
  V.IRes ⊤ T W U
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
public abbrev Plane := EuclideanSpace ℝ (Fin 2)
variable {S X : Type}
public def bits (X : Type) : ℝ := Real.logb 2 (Nat.card X)
public def perim3 [Dist S] (a b c : S) := (dist a b + dist b c + dist c a)/2
public structure Wires (S : Type) where
  E : Type
  [finE : Fintype E]
  src : E → S
  dst : E → S
  alphabet : E → Type
  [finA : ∀ i, Fintype (alphabet i)]
  [nonempty : ∀ i, Nonempty (alphabet i)]
public noncomputable instance _inst_3ac4_finE_1 : {S : Type} → (self : OAI.NumberTheory.Transcendence.Tensor.Wires S) → Fintype.{0} self.E := @_root_.OAI.NumberTheory.Transcendence.Tensor.Wires.finE
public noncomputable instance _inst_3ac4_finA_2 : {S : Type} → (self : OAI.NumberTheory.Transcendence.Tensor.Wires S) → (i : self.E) → Fintype.{0} (self.alphabet i) := @_root_.OAI.NumberTheory.Transcendence.Tensor.Wires.finA
public noncomputable instance _inst_3ac4_nonempty_3 : ∀ {S : Type} (self : OAI.NumberTheory.Transcendence.Tensor.Wires S) (i : self.E), Nonempty.{1} (self.alphabet i) := @_root_.OAI.NumberTheory.Transcendence.Tensor.Wires.nonempty
namespace Wires
variable (W : Wires S)
public abbrev Index := ∀ i, W.alphabet i × W.alphabet i
public def layout : Layout S W.Index :=
  Layout.pi fun i => Layout.wire (W.src i) (W.dst i) (W.alphabet i)
public def tensor (K : Type) [CommSemiring K] : W.Index → K :=
  tpi fun i => wire (W.alphabet i) K
public def cost [Dist S] : ℝ :=
  ∑ i, dist (W.src i) (W.dst i) * bits (W.alphabet i)
end Wires
variable [Dist S]
public def Supply (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∃ W : Wires S, W.cost ≤ p ∧ W.layout.Res (W.tensor ℂ) L T
public def ShortSupply (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → X → ℂ),
    (Fintype.card I : ℝ) ≤ (2 : ℝ)^r ∧ (∀ i, Supply L (U i) p) ∧ T = ∑ i, U i
public def TP (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ShortSupply (L.pow n) (tpow T n) ((p + ε) * n) (ε * n)
public structure Width (A : Set S) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  tp {I : Type} [Finite I] (f : I → S) (hf : ∀ i, f i ∈ A)
    (X : Type) [Finite X] :
    TP (Layout.shared f X) (shared I X ℂ) (w * bits X)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace
public def evalMomentum (x : Plane) : Plane → EReal :=
  fun u => ↑⟪u, x⟫
public def Momentum : Type := ↥(closure (range evalMomentum))
namespace Momentum
public instance : TopologicalSpace Momentum := inferInstanceAs (TopologicalSpace ↥(closure _))
public def of (x : Plane) : Momentum :=
  ⟨evalMomentum x, subset_closure (mem_range_self x)⟩
public instance : Zero Momentum := ⟨of 0⟩
public def coord (P : Momentum) : Plane → EReal := P.1
public abbrev s (P : Momentum) : EReal := P.coord (EuclideanSpace.single 0 1)
public abbrev r (P : Momentum) : EReal := P.coord (EuclideanSpace.single 1 1)
public def SumsTo (X Y Z : Momentum) : Prop :=
  (X,Y,Z) ∈ closure (range (fun xy : Plane × Plane => (of xy.1, of xy.2, of (xy.1 + xy.2))))
end Momentum
public structure SpectralAlgebra (k : Type) [Field k] (m : ℕ) where
  carrier : Type
  [ring : CommRing carrier]
  [algebra : Algebra k carrier]
  spec : ℕ → carrier → Set Momentum
  isClosed_spec (i : ℕ) (x : carrier) : IsClosed (spec i x)
  spec_bot (x : carrier) : spec 0 x = ∅
  spec_mono {i j : ℕ} (h : i ≤ j) {x : carrier} : spec i x ⊆ spec j x
  spec_subset_last (i : ℕ) {x : carrier} : spec i x ⊆ spec m x
  spec_last_eq_empty {x : carrier} : spec m x = ∅ ↔ x = 0
  spec_one_subset : spec m 1 ⊆ {0}
  spec_add (i : ℕ) (x y : carrier) : spec i (x + y) ⊆ spec i x ∪ spec i y
  spec_smul_subset (i : ℕ) (c : k) (x : carrier) : spec i (c • x) ⊆ spec i x
  product {i : ℕ} {x y : carrier} {P : Momentum} (h : P ∈ spec i (x * y)) :
    ∃ (X Y : Momentum) (a b : ℕ),
      X.SumsTo Y P ∧ X ∈ spec (a + 1) x ∧ Y ∈ spec (b + 1) y ∧
      a < i ∧ b < i ∧ (X ≠ 0 ∨ Y ≠ 0 → a + b < i)
  split (u : Plane) (b : ℝ) : ∃ L R : carrier →ₗ[k] carrier,
    (∀ x, L x + R x = x) ∧
    (∀ i x, spec i (L x) ⊆ spec i x ∩ {P | P.coord u ≤ b}) ∧
    (∀ i x, spec i (R x) ⊆ spec i x ∩ {P | (b : EReal) ≤ P.coord u})
namespace SpectralAlgebra
public noncomputable instance _inst_sa_ring {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m) : CommRing A.carrier := A.ring
public noncomputable instance _inst_sa_alg {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m) : Algebra k A.carrier := A.algebra
variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)
public instance : CoeSort (SpectralAlgebra k m) Type := ⟨carrier⟩
public def Pass (i : ℕ) (x : A) (P : Momentum) : Prop := P ∉ A.spec i x
public def tau (x : A) (P : Momentum) : ℕ :=
  open scoped Classical in Nat.findGreatest (A.Pass · x P) m
end SpectralAlgebra
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
public def angular : Measure Plane :=
  (2 : ENNReal)⁻¹ • (volume : Measure Plane).toSphere.map Subtype.val
lemma angular_def :
    angular = (2 : ENNReal)⁻¹ • (volume : Measure Plane).toSphere.map Subtype.val := by
  unfold angular
  rfl
public instance : IsFiniteMeasure angular :=
  Measure.smul_finite _ (by simp)
public def rayMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun r => ENNReal.ofReal ((r ^ 2)⁻¹))
public def radial : Measure Plane :=
  (angular.prod rayMeasure).map (fun x => x.2 • x.1)
lemma radial_def : radial = (angular.prod rayMeasure).map (fun x => x.2 • x.1) := by
  unfold radial
  rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
namespace View
variable {E : Type}
public inductive Holds (V : View Plane E) : Plane → {X : Type} → (E → X) → Prop
  | actual {s : Plane} {X : Type} {x : E → X} (h : V.Has s x) : V.Holds s x
  | combine {s : Plane} {X Y Z : Type} {x : E → X} {y : E → Y} {z : E → Z}
      (hx : V.Holds s x) (hy : V.Holds s y)
      (h : ∀ e e', x e = x e' → y e = y e' → z e = z e') : V.Holds s z
  | segment {s t : Plane} {X : Type} {x : E → X}
      (hs : V.Holds s x) (ht : V.Holds t x)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      V.Holds (a • s + b • t) x
variable {E' X Y Z : Type}
public def HoldsOn (V : View Plane E) (S : Set Plane) (x : E → X) : Prop :=
  ∀ s ∈ S, V.Holds s x
variable {V W : View Plane E} {s : Plane} {x : E → X} {y : E → Y}
lemma Has.holds (h : V.Has s x) : V.Holds s x :=
  .actual h
namespace Holds
lemma pair (hx : V.Holds s x) (hy : V.Holds s y) :
    V.Holds s (fun e => (x e, y e)) :=
  hx.combine hy fun _ _ ex ey => Prod.ext ex ey
lemma of_fiber (hx : V.Holds s x) (h : ∀ e e', x e = x e' → y e = y e') :
    V.Holds s y :=
  hx.combine hx fun _ _ e _ => h _ _ e
lemma map (hx : V.Holds s x) (f : X → Y) : V.Holds s (fun e => f (x e)) :=
  hx.of_fiber fun _ _ e => congrArg f e
lemma map₂ (hx : V.Holds s x) (hy : V.Holds s y) (f : X → Y → Z) :
    V.Holds s (fun e => f (x e) (y e)) :=
  (hx.pair hy).map (fun z => f z.1 z.2)
lemma congr (hx : V.Holds s x) {x' : E → X} (h : ∀ e, x e = x' e) :
    V.Holds s x' :=
  funext h ▸ hx
lemma mono (hx : V.Holds s x) (h : V ≤ W) : W.Holds s x := by
  induction hx with
  | actual hx => exact .actual fun _ _ e => hx (h e)
  | combine _ _ hz hx hy => exact hx.combine hy hz
  | segment _ _ ha hb hab hs ht => exact hs.segment ht ha hb hab
lemma comap (hx : V.Holds s x) (f : E' → E) :
    (V.comap f).Holds s (fun e => x (f e)) := by
  induction hx with
  | actual hx => exact .actual fun _ _ e => hx e
  | combine _ _ hz hx hy => exact hx.combine hy fun _ _ => hz _ _
  | segment _ _ ha hb hab hs ht => exact hs.segment ht ha hb hab
lemma pull {f : E' → E} {W : View Plane E'}
    (hx : V.Holds s x) (h : V.comap f ≤ W) :
    W.Holds s (fun e => x (f e)) :=
  (hx.comap f).mono h
lemma pi {ι : Type} [Finite ι] {X : ι → Type} {x : ∀ i, E → X i}
    (hx : ∀ i, V.Holds s (x i)) :
    V.Holds s (fun e i => x i e) := by
  classical
  cases nonempty_fintype ι
  have aux (t : Finset ι) : V.Holds s (fun e (i : t) => x i e) := by
    induction t using Finset.induction_on with
    | empty =>
      apply actual
      intro _ _ _
      funext i
      exact (Finset.notMem_empty _ i.property).elim
    | @insert i t _ ih =>
      apply combine (hx i) ih
      intro e e' hi ht
      funext j
      obtain ⟨j, hj⟩ := j
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hi
      · exact congrFun ht ⟨j, h⟩
  exact (aux Finset.univ).map fun u i => u ⟨i, Finset.mem_univ _⟩
lemma pull_center {f : E' → E} {W : View Plane E'}
    (hx : V.center.Holds s x) (h : V.comap f ≤ W.center) :
    W.center.Holds s (fun e => x (f e)) :=
  hx.pull fun _ _ _ hw => ⟨h hw, fun hs => congrArg f (hw.2 hs)⟩
end Holds
lemma holds_const (V : View Plane E) (s : Plane) (x : X) : V.Holds s (fun _ => x) :=
  .actual fun _ _ _ => rfl
lemma holds_zero (V : View Plane E) (x : E → X) : V.center.Holds 0 x :=
  .actual fun _ _ h => congrArg x (h.2 rfl)
lemma convex_holds (V : View Plane E) (x : E → X) :
    Convex ℝ {s | V.Holds s x} :=
  fun _ hs _ ht _ _ => Holds.segment hs ht
namespace HoldsOn
variable {S : Set Plane}
lemma pair (hx : V.HoldsOn S x) (hy : V.HoldsOn S y) :
    V.HoldsOn S (fun e => (x e, y e)) :=
  fun s hs => (hx s hs).pair (hy s hs)
lemma of_fiber (hx : V.HoldsOn S x) (h : ∀ e e', x e = x e' → y e = y e') :
    V.HoldsOn S y :=
  fun s hs => (hx s hs).of_fiber h
lemma map (hx : V.HoldsOn S x) (f : X → Y) : V.HoldsOn S (fun e => f (x e)) :=
  fun s hs => (hx s hs).map f
lemma map₂ (hx : V.HoldsOn S x) (hy : V.HoldsOn S y) (f : X → Y → Z) :
    V.HoldsOn S (fun e => f (x e) (y e)) :=
  fun s hs => (hx s hs).map₂ (hy s hs) f
lemma congr (hx : V.HoldsOn S x) {x' : E → X} (h : ∀ e, x e = x' e) :
    V.HoldsOn S x' :=
  funext h ▸ hx
lemma mono (hx : V.HoldsOn S x) (h : V ≤ W) : W.HoldsOn S x :=
  fun s hs => (hx s hs).mono h
lemma comap (hx : V.HoldsOn S x) (f : E' → E) :
    (V.comap f).HoldsOn S (fun e => x (f e)) :=
  fun s hs => (hx s hs).comap f
lemma pull {f : E' → E} {W : View Plane E'}
    (hx : V.HoldsOn S x) (h : V.comap f ≤ W) :
    W.HoldsOn S (fun e => x (f e)) :=
  (hx.comap f).mono h
lemma subset {T : Set Plane} (hx : V.HoldsOn S x) (h : T ⊆ S) : V.HoldsOn T x :=
  fun s hs => hx s (h hs)
lemma union {T : Set Plane} (hs : V.HoldsOn S x) (ht : V.HoldsOn T x) :
    V.HoldsOn (S ∪ T) x :=
  fun s h => Or.elim h (hs s) (ht s)
lemma convexHull (hx : V.HoldsOn S x) : V.HoldsOn (convexHull ℝ S) x :=
  fun _ hs => convexHull_min (fun {_} h => hx _ h) (V.convex_holds x) hs
lemma pi {ι : Type} [Finite ι] {X : ι → Type} {x : ∀ i, E → X i}
    (hx : ∀ i, V.HoldsOn S (x i)) :
    V.HoldsOn S (fun e i => x i e) :=
  fun s hs => Holds.pi fun i => hx i s hs
lemma pull_center {f : E' → E} {W : View Plane E'}
    (hx : V.center.HoldsOn S x) (h : V.comap f ≤ W.center) :
    W.center.HoldsOn S (fun e => x (f e)) :=
  fun _ hs => (hx _ hs).pull_center h
lemma insert_zero (hx : V.center.HoldsOn S x) :
    V.center.HoldsOn (insert 0 S) x := by
  rintro s (rfl | hs)
  · exact V.holds_zero _
  · exact hx s hs
end HoldsOn
end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CoreTest ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
public structure CoreTest (K : Type) [Field K] [NumberField K]
    {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m) (E : Type) where
  red : 𝓞 K →+* k
  φ : (E → k) →ₐ[k] A
namespace CoreTest
variable {K k : Type} [Field K] [NumberField K] [Field k] {m : ℕ}
variable {A : SpectralAlgebra k m} {E : Type} (t : CoreTest K A E)
public def eval : (E → 𝓞 K) →+* A :=
  t.φ.toRingHom.comp (RingHom.pi fun e => t.red.comp (Pi.evalRingHom _ e))
public def Available (V : View Plane E) : Prop :=
  ∀ ⦃u : Plane⦄ ⦃x : E → k⦄, V.center.Holds u x →
    ∀ ⦃P : Momentum⦄, ((3 / 4 : ℝ) : EReal) < P.coord u →
      A.Pass m (t.φ x) P
lemma eval_apply (x : E → 𝓞 K) : t.eval x = t.φ (t.red ∘ x) := rfl
lemma eval_const (c : 𝓞 K) : t.eval (fun _ => c) = algebraMap k A (t.red c) :=
  t.φ.commutes (t.red c)
lemma eval_smul (c : 𝓞 K) (x : E → 𝓞 K) :
    t.eval (c • x) = (t.red c) • t.eval x := by
  change t.eval ((fun _ => c) * x) = _
  rw [map_mul, eval_const, Algebra.smul_def]
variable {F : Type}
public def project (f : E → F) : CoreTest K A F where
  red := t.red
  φ := t.φ.comp (AlgHom.pi (fun e => Pi.evalAlgHom k _ (f e)))
@[simp]
lemma project_eval (f : E → F) (x : F → 𝓞 K) :
    (t.project f).eval x = t.eval (x ∘ f) := rfl
variable {t : CoreTest K A E} {V : View Plane E}
lemma Available.pass (h : t.Available V) {u : Plane} {x : E → 𝓞 K}
    (hx : V.center.Holds u x)
    {P : Momentum} (hP : ((3 / 4 : ℝ) : EReal) < P.coord u) :
    A.Pass m (t.eval x) P :=
  h (hx.map t.red) hP
lemma Available.project (h : t.Available V) {W : View Plane F} {f : E → F}
    (hf : W.comap f ≤ V.center) : (t.project f).Available W :=
  fun _ _ hx _ hP => h (hx.pull_center hf) hP
lemma Available.mono (h : t.Available V) {W : View Plane E} (hw : W ≤ V.center) :
    t.Available W :=
  fun _ _ hx _ hP => h (hx.pull_center (f := id) hw) hP
end CoreTest
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Pair ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public structure Pair where
  site : Plane
  b : ℝ
namespace Pair
theorem ext {a b : Pair} (h1 : a.site = b.site) (h2 : a.b = b.b) : a = b := by
  cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl
public def toProd : Pair ≃ Plane × ℝ where
  toFun p := (p.site, p.b)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public instance : NormedAddCommGroup Pair := toProd.normedAddCommGroup
public instance : NormedSpace ℝ Pair := toProd.addEquiv.normedSpace ℝ
public def prodIso : Pair ≃ₗᵢ[ℝ] Plane × ℝ where
  toLinearEquiv := toProd.addEquiv.linearEquiv ℝ
  norm_map' _ := rfl
public instance : FiniteDimensional ℝ Pair :=
  prodIso.symm.toLinearEquiv.finiteDimensional
@[simp] lemma prodIso_apply (p : Pair) : prodIso p = (p.site, p.b) := rfl
@[simp] lemma prodIso_symm_apply (x) : prodIso.symm x = ⟨x.1,x.2⟩ := rfl
variable (p q : Pair) (r : ℝ) (P : Plane)
@[simp] lemma zero_site : (0 : Pair).site = 0 := rfl
@[simp] lemma zero_b : (0 : Pair).b = 0 := rfl
@[simp] lemma add_site : (p + q).site = p.site + q.site := rfl
@[simp] lemma add_b : (p + q).b = p.b + q.b := rfl
@[simp] lemma neg_site : (-p).site = -p.site := rfl
@[simp] lemma neg_b : (-p).b = -p.b := rfl
@[simp] lemma sub_site : (p - q).site = p.site - q.site := rfl
@[simp] lemma sub_b : (p - q).b = p.b - q.b := rfl
@[simp] lemma smul_site : (r • p).site = r • p.site := rfl
@[simp] lemma smul_b : (r • p).b = r • p.b := rfl
section
variable {X : Type*} [TopologicalSpace X]
lemma continuous_site {f : X → Pair} (hf : Continuous f) :
    Continuous (fun x => (f x).site) := (prodIso.continuous.comp hf).fst
lemma continuous_b {f : X → Pair} (hf : Continuous f) :
    Continuous (fun x => (f x).b) := (prodIso.continuous.comp hf).snd
lemma continuous_mk {f : X → Plane} {g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => Pair.mk (f x) (g x)) :=
  prodIso.symm.continuous.comp (hf.prodMk hg)
end
public def eval (p : Pair) (P : Plane) : ℝ := ⟪p.site, P⟫ + p.b
public instance : CoeFun Pair (fun _ => Plane → ℝ) := ⟨eval⟩
lemma apply_def : p P = ⟪p.site, P⟫ + p.b := rfl
@[simp] lemma mk_apply (x : Plane) (b : ℝ) (P : Plane) :
    Pair.mk x b P = ⟪x, P⟫ + b := rfl
@[simp] lemma apply_zero : p 0 = p.b := by simp [apply_def]
@[simp] lemma zero_apply : (0 : Pair) P = 0 := by simp [apply_def]
@[simp] lemma add_apply : (p + q) P = p P + q P := by
  simp only [apply_def, add_site, add_b, inner_add_left]
  ring
@[simp] lemma neg_apply : (-p) P = -p P := by
  simp only [apply_def, neg_site, neg_b, inner_neg_left]
  ring
@[simp] lemma sub_apply : (p - q) P = p P - q P := by simp [sub_eq_add_neg]
@[simp] lemma smul_apply : (r • p) P = r * p P := by
  simp [apply_def, real_inner_smul_left, mul_add]
lemma continuous_apply {X : Type*} [TopologicalSpace X]
    {f : X → Pair} {g : X → Plane} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x (g x)) := by
  simp_rw [apply_def]
  exact ((continuous_site hf).inner hg).add (continuous_b hf)
public def evalLinear (P : Plane) : Pair →ₗ[ℝ] ℝ where
  toFun p := p P
  map_add' _ _ := add_apply ..
  map_smul' _ _ := smul_apply ..
public def siteLinear : Pair →ₗ[ℝ] Plane where
  toFun := site
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public def bLinear : Pair →ₗ[ℝ] ℝ where
  toFun := b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] lemma evalLinear_apply : evalLinear P p = p P := rfl
@[simp] lemma siteLinear_apply : siteLinear p = p.site := rfl
@[simp] lemma bLinear_apply : bLinear p = p.b := rfl
variable {ι : Type*}
@[simp] lemma sum_apply (s : Finset ι) (p : ι → Pair) (P : Plane) :
    (∑ i ∈ s, p i) P = ∑ i ∈ s, p i P := map_sum (evalLinear P) p s
@[simp] lemma sum_site (s : Finset ι) (p : ι → Pair) :
    (∑ i ∈ s, p i).site = ∑ i ∈ s, (p i).site := map_sum siteLinear p s
@[simp] lemma sum_b (s : Finset ι) (p : ι → Pair) :
    (∑ i ∈ s, p i).b = ∑ i ∈ s, (p i).b := map_sum bLinear p s
public def rescale (p : Pair) (t : ℝ) : Pair := ⟨p.site, p.b / t⟩
@[simp] lemma rescale_site : (p.rescale r).site = p.site := rfl
@[simp] lemma rescale_b : (p.rescale r).b = p.b / r := rfl
lemma rescale_apply {t : ℝ} (ht : t ≠ 0) (P : Plane) :
    p.rescale t P = p (t • P) / t := by
  simp only [apply_def, rescale_site, rescale_b, real_inner_smul_right]
  field_simp
@[simp] lemma rescale_one : p.rescale 1 = p := by
  exact Pair.ext rfl (div_one _)
lemma rescale_rescale (s t : ℝ) :
    (p.rescale s).rescale t = p.rescale (s * t) :=
  Pair.ext rfl (div_div ..)
lemma lipschitz : LipschitzWith ‖p.site‖₊ p := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [apply_def, add_sub_add_right_eq_sub, ← inner_sub_right,
    dist_eq_norm]
  exact abs_real_inner_le_norm ..
end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Basic ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public inductive IsPL : (Plane → ℝ) → Prop
  | pair (p : Pair) : IsPL p
  | sup {f g} : IsPL f → IsPL g → IsPL (f ⊔ g)
  | inf {f g} : IsPL f → IsPL g → IsPL (f ⊓ g)
namespace IsPL
variable {f g : Plane → ℝ}
lemma zero : IsPL 0 := by
  convert pair 0
  ext; simp
lemma add (hf : IsPL f) (hg : IsPL g) : IsPL (f + g) := by
  induction hf with
  | pair p =>
    induction hg with
    | pair q =>
      convert pair (p + q)
      ext; simp
    | sup _ _ h k => rw [add_sup]; exact h.sup k
    | inf _ _ h k => rw [add_inf]; exact h.inf k
  | sup _ _ h k => rw [sup_add]; exact h.sup k
  | inf _ _ h k => rw [inf_add]; exact h.inf k
lemma neg (hf : IsPL f) : IsPL (-f) := by
  induction hf with
  | pair p =>
    convert pair (-p)
    ext; simp
  | sup _ _ h k => rw [neg_sup]; exact h.inf k
  | inf _ _ h k => rw [neg_inf]; exact h.sup k
lemma smul_nonneg (hf : IsPL f) {c : ℝ} (hc : 0 ≤ c) : IsPL (c • f) := by
  induction hf with
  | pair p =>
    convert pair (c • p)
    ext; simp
  | sup _ _ h k =>
    convert h.sup k
    ext; exact mul_max_of_nonneg _ _ hc
  | inf _ _ h k =>
    convert h.inf k
    ext; exact mul_min_of_nonneg _ _ hc
lemma smul (hf : IsPL f) (c : ℝ) : IsPL (c • f) := by
  rcases le_total 0 c with h | h
  · exact hf.smul_nonneg h
  · simpa using (hf.smul_nonneg (neg_nonneg.mpr h)).neg
lemma sub (hf : IsPL f) (hg : IsPL g) : IsPL (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg
lemma exists_lipschitz (hf : IsPL f) : ∃ K, LipschitzWith K f := by
  induction hf with
  | pair p => exact ⟨_, p.lipschitz⟩
  | sup _ _ h k => exact ⟨_, h.choose_spec.max k.choose_spec⟩
  | inf _ _ h k => exact ⟨_, h.choose_spec.min k.choose_spec⟩
end IsPL
public structure PL where
  toFun : Plane → ℝ
  prop : IsPL toFun
public instance : FunLike PL Plane ℝ where
  coe := PL.toFun
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl
public def Pair.pl (p : Pair) : PL := ⟨p, .pair p⟩
@[simp] lemma Pair.pl_apply (p : Pair) (P : Plane) : p.pl P = p P := rfl
namespace PL
variable (f g : PL) (c : ℝ) (P : Plane)
lemma ext {f g : PL} (h : ∀ P, f P = g P) : f = g := DFunLike.ext _ _ h
@[simp] lemma mk_apply (g : Plane → ℝ) (h) (P) : PL.mk g h P = g P := rfl
lemma isPL : IsPL f := f.prop
public instance : Zero PL := ⟨⟨0, .zero⟩⟩
public instance : Add PL := ⟨fun f g => ⟨_, f.isPL.add g.isPL⟩⟩
public instance : Neg PL := ⟨fun f => ⟨_, f.isPL.neg⟩⟩
public instance : Sub PL := ⟨fun f g => ⟨_, f.isPL.sub g.isPL⟩⟩
public instance : SMul ℝ PL := ⟨fun c f => ⟨_, f.isPL.smul c⟩⟩
public instance : SMul ℕ PL :=
  ⟨fun n f => ⟨n • ⇑f, by simpa only [Nat.cast_smul_eq_nsmul] using f.isPL.smul n⟩⟩
public instance : SMul ℤ PL :=
  ⟨fun n f => ⟨n • ⇑f, by simpa only [Int.cast_smul_eq_zsmul] using f.isPL.smul n⟩⟩
public instance : AddCommGroup PL :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
public instance : Module ℝ PL :=
  Function.Injective.module ℝ
    (⟨⟨DFunLike.coe, rfl⟩, fun _ _ => rfl⟩ : PL →+ (Plane → ℝ))
    DFunLike.coe_injective (fun _ _ => rfl)
public instance : Max PL := ⟨fun f g => ⟨_, f.isPL.sup g.isPL⟩⟩
public instance : Min PL := ⟨fun f g => ⟨_, f.isPL.inf g.isPL⟩⟩
public instance : LE PL := ⟨fun f g => ∀ P, f P ≤ g P⟩
public instance : LT PL := ⟨fun f g => ⇑f < ⇑g⟩
public instance : DistribLattice PL :=
  DFunLike.coe_injective.distribLattice DFunLike.coe Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl)
lemma le_def : f ≤ g ↔ ∀ P, f P ≤ g P := Iff.rfl
@[simp] lemma zero_apply : (0 : PL) P = 0 := rfl
@[simp] lemma add_apply : (f + g) P = f P + g P := rfl
@[simp] lemma neg_apply : (-f) P = -f P := rfl
@[simp] lemma sub_apply : (f - g) P = f P - g P := rfl
@[simp] lemma smul_apply : (c • f) P = c * f P := rfl
@[simp] lemma nsmul_apply (n : ℕ) : (n • f) P = n • f P := rfl
@[simp] lemma zsmul_apply (n : ℤ) : (n • f) P = n • f P := rfl
@[simp] lemma sup_apply : (f ⊔ g) P = max (f P) (g P) := rfl
@[simp] lemma inf_apply : (f ⊓ g) P = min (f P) (g P) := rfl
public instance : IsOrderedAddMonoid PL where
  add_le_add_left _ _ h c P := add_le_add_left (h P) (c P)
public instance : IsOrderedModule ℝ PL where
  smul_le_smul_of_nonneg_left _ ha _ _ h P := mul_le_mul_of_nonneg_left (h P) ha
  smul_le_smul_of_nonneg_right _ hf _ _ h P := mul_le_mul_of_nonneg_right h (hf P)
public def evalLinear (P : Plane) : PL →ₗ[ℝ] ℝ where
  toFun f := f P
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public def evalLat (P : Plane) : LatticeHom PL ℝ where
  toFun f := f P
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
@[simp] lemma evalLinear_apply : evalLinear P f = f P := rfl
@[simp] lemma evalLat_apply : evalLat P f = f P := rfl
section
variable {ι : Type*}
@[simp] lemma sum_apply (s : Finset ι) (f : ι → PL) (P : Plane) :
    (∑ i ∈ s, f i) P = ∑ i ∈ s, f i P := map_sum (evalLinear P) f s
@[simp] lemma sup'_apply (s : Finset ι) (hs : s.Nonempty) (f : ι → PL) (P : Plane) :
    s.sup' hs f P = s.sup' hs (fun i => f i P) := map_finset_sup' (evalLat P) hs f
@[simp] lemma inf'_apply (s : Finset ι) (hs : s.Nonempty) (f : ι → PL) (P : Plane) :
    s.inf' hs f P = s.inf' hs (fun i => f i P) := map_finset_inf' (evalLat P) hs f
end
public def const (c : ℝ) : PL := ⟨fun _ => c, by
  convert IsPL.pair ⟨0, c⟩ using 1
  ext; simp⟩
@[simp] lemma const_apply : const c P = c := rfl
@[simp] lemma const_zero : const 0 = 0 := rfl
lemma exists_lipschitz : ∃ K, LipschitzWith K f := f.isPL.exists_lipschitz
lemma continuous : Continuous f := f.exists_lipschitz.choose_spec.continuous
public instance : ContinuousMapClass PL Plane ℝ where
  map_continuous := continuous
lemma induction {motive : PL → Prop} (f : PL)
    (pair : ∀ p : Pair, motive p.pl)
    (sup : ∀ f g, motive f → motive g → motive (f ⊔ g))
    (inf : ∀ f g, motive f → motive g → motive (f ⊓ g)) : motive f := by
  rcases f with ⟨f, h⟩
  induction h with
  | pair p => exact pair p
  | sup _ _ h k => exact sup _ _ h k
  | inf _ _ h k => exact inf _ _ h k
public def preScale (f : PL) (t : ℝ) : PL := ⟨fun P => f (t • P), by
  induction f using PL.induction with
  | pair p =>
    convert IsPL.pair ⟨t • p.site, p.b⟩ using 1
    ext; simp [Pair.apply_def, real_inner_smul_right, real_inner_smul_left]
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k⟩
@[simp] lemma preScale_apply : f.preScale c P = f (c • P) := rfl
public def rescale (f : PL) (t : ℝ) : PL := t⁻¹ • f.preScale t
@[simp] lemma rescale_apply : f.rescale c P = f (c • P) / c :=
  (div_eq_inv_mul ..).symm
@[simp] lemma rescale_one : f.rescale 1 = f := by apply PL.ext; intro _; simp
lemma rescale_rescale (s t : ℝ) : (f.rescale s).rescale t = f.rescale (s * t) := by
  apply PL.ext; intro _
  simp only [rescale_apply, smul_smul, div_div]
lemma rescale_mono (hc : 0 ≤ c) : Monotone (fun f : PL => f.rescale c) := by
  intro f g h P
  simp only [rescale_apply]
  exact div_le_div_of_nonneg_right (h _) hc
public def Cvx (f : PL) : Prop :=
  ∃ (s : Finset Pair) (hs : s.Nonempty), f = s.sup' hs Pair.pl
public def Homog (f : PL) : Prop :=
  ∀ (a : ℝ), 0 ≤ a → ∀ P, f (a • P) = a * f P
public def FiniteConv (f g : PL) : Prop :=
  ∃ M, ∀ P, M ≤ f P + g (-P)
public instance : Inhabited PL := ⟨0⟩
public def «conv» (f g : PL) : PL :=
  Classical.epsilon fun h =>
    (∀ P Q, h (P + Q) ≤ f P + g Q) ∧
    (∀ X, ∃ P Q, P + Q = X ∧ h X = f P + g Q)
end PL
namespace Pair
variable (p q : Pair) (r : ℝ)
lemma cvx : p.pl.Cvx :=
  ⟨{p}, Finset.singleton_nonempty _, by simp⟩
lemma homog (h : p.b = 0) : p.pl.Homog := by
  intro a _ P
  simp [apply_def, h, real_inner_smul_right]
@[simp] lemma pl_zero : (0 : Pair).pl = 0 := by apply PL.ext; intro _; simp
lemma pl_add : (p + q).pl = p.pl + q.pl := by apply PL.ext; intro _; simp
lemma pl_neg : (-p).pl = -p.pl := by apply PL.ext; intro _; simp
lemma pl_sub : (p - q).pl = p.pl - q.pl := by apply PL.ext; intro _; simp
lemma pl_smul : (r • p).pl = r • p.pl := by apply PL.ext; intro _; simp
lemma pl_rescale {r : ℝ} (hr : r ≠ 0) : (p.rescale r).pl = p.pl.rescale r := by
  apply PL.ext; intro _; simp [rescale_apply p hr]
end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Axis ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
public def axis : Plane := !₂[1, 0]
@[simp] lemma axis_zero : axis 0 = 1 := rfl
@[simp] lemma axis_one : axis 1 = 0 := rfl
lemma plane_inner (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
lemma plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  simpa [real_inner_self_eq_norm_sq, ← sq] using plane_inner x x
@[simp] lemma axis_inner (x : Plane) : ⟪axis, x⟫ = x 0 := by simp [plane_inner]
@[simp] lemma inner_axis (x : Plane) : ⟪x, axis⟫ = x 0 := by simp [plane_inner]
@[simp] lemma norm_axis : ‖axis‖ = 1 := by
  have h : ‖axis‖ ^ 2 = 1 := by rw [plane_norm_sq]; simp
  nlinarith [norm_nonneg axis]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Base ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise NNReal Classical
public structure Cell where
  carrier : Set Plane
  zero_mem' : 0 ∈ carrier
  fg' : ∃ s : Finset Plane, convexHull ℝ (s : Set Plane) = carrier
namespace Cell
public instance : SetLike Cell Plane where
  coe := carrier
  coe_injective K L h := by cases K; cases L; congr
public instance : PartialOrder Cell := .ofSetLike _ _
variable (K L : Cell)
lemma ext {K L : Cell} (h : ∀ x, x ∈ K ↔ x ∈ L) : K = L :=
  SetLike.ext h
@[simp] lemma zero_mem : 0 ∈ K := K.zero_mem'
lemma nonempty : (K : Set Plane).Nonempty := ⟨_, K.zero_mem⟩
lemma fg : ∃ s : Finset Plane, convexHull ℝ (s : Set Plane) = K := K.fg'
lemma convex : Convex ℝ (K : Set Plane) := by
  obtain ⟨_, h⟩ := K.fg
  exact h ▸ convex_convexHull ..
lemma isCompact : IsCompact (K : Set Plane) := by
  obtain ⟨s, h⟩ := K.fg
  exact h ▸ s.finite_toSet.isCompact_convexHull ℝ
lemma isClosed : IsClosed (K : Set Plane) := K.isCompact.isClosed
lemma finite_extremePoints : ((K : Set Plane).extremePoints ℝ).Finite := by
  obtain ⟨s, h⟩ := K.fg
  rw [← h]
  exact s.finite_toSet.subset extremePoints_convexHull_subset
public def vertices : Finset Plane := K.finite_extremePoints.toFinset
lemma coe_vertices : (K.vertices : Set Plane) = (K : Set Plane).extremePoints ℝ :=
  Set.Finite.coe_toFinset _
lemma vertices_subset : (K.vertices : Set Plane) ⊆ K := by
  rw [K.coe_vertices]
  exact extremePoints_subset
lemma convexHull_vertices : convexHull ℝ (K.vertices : Set Plane) = K := by
  rw [K.coe_vertices, ← (K.finite_extremePoints.isClosed_convexHull ℝ).closure_eq]
  exact closure_convexHull_extremePoints K.isCompact K.convex
lemma vertices_nonempty : K.vertices.Nonempty := by
  rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ), K.convexHull_vertices]
  exact K.nonempty
lemma vertices_min {s : Finset Plane} (h : convexHull ℝ (s : Set Plane) = K) :
    K.vertices ⊆ s := by
  rw [← Finset.coe_subset, K.coe_vertices, ← h]
  exact extremePoints_convexHull_subset
lemma vertices_subset_iff {S : Set Plane} (hS : Convex ℝ S) :
    (K.vertices : Set Plane) ⊆ S ↔ (K : Set Plane) ⊆ S :=
  ⟨fun h => K.convexHull_vertices ▸ convexHull_min h hS, K.vertices_subset.trans⟩
public def radius : ℝ := K.vertices.sup' K.vertices_nonempty (‖·‖)
lemma radius_le {R : ℝ} : K.radius ≤ R ↔ ∀ x ∈ K, ‖x‖ ≤ R := by
  simpa [radius, Finset.sup'_le_iff, Set.subset_def, Metric.mem_closedBall] using
    K.vertices_subset_iff (convex_closedBall (0 : Plane) R)
lemma norm_le_radius {x : Plane} (hx : x ∈ K) : ‖x‖ ≤ K.radius := K.radius_le.mp le_rfl _ hx
lemma radius_mono : Monotone radius :=
  fun _ L h => (radius_le _).mpr fun _ hx => L.norm_le_radius (h hx)
lemma radius_nonneg : 0 ≤ K.radius := by simpa using K.norm_le_radius K.zero_mem
public instance : Zero Cell := ⟨⟨{0}, rfl, {0}, by simp⟩⟩
@[simp] lemma coe_zero : ((0 : Cell) : Set Plane) = {0} := rfl
@[simp] lemma mem_zero {x : Plane} : x ∈ (0 : Cell) ↔ x = 0 := Iff.rfl
lemma zero_le : 0 ≤ K := Set.singleton_subset_iff.mpr K.zero_mem
public instance : OrderBot Cell where
  bot := 0
  bot_le := zero_le
public instance : Inhabited Cell := ⟨0⟩
@[simp] lemma bot_eq_zero : (⊥ : Cell) = 0 := rfl
@[simp] lemma radius_zero : radius 0 = 0 :=
  le_antisymm (by simp [radius_le]) (radius_nonneg _)
lemma merge_vertices :
    convexHull ℝ ((K.vertices ∪ L.vertices : Finset Plane) : Set Plane) =
      convexHull ℝ ((K : Set Plane) ∪ L) := by
  rw [Finset.coe_union]
  conv_rhs => rw [← K.convexHull_vertices, ← L.convexHull_vertices]
  exact ((convexHull ℝ).closure_sup_closure ..).symm
public instance : SemilatticeSup Cell where
  sup K L := {
    carrier := convexHull ℝ ((K : Set Plane) ∪ L)
    zero_mem' := subset_convexHull _ _ (Or.inl K.zero_mem)
    fg' := ⟨_, merge_vertices K L⟩
  }
  le_sup_left _ _ _ h := subset_convexHull _ _ (Or.inl h)
  le_sup_right _ _ _ h := subset_convexHull _ _ (Or.inr h)
  sup_le _ _ M h h' := convexHull_min (Set.union_subset h h') M.convex
lemma coe_sup : ((K ⊔ L : Cell) : Set Plane) = convexHull ℝ ((K : Set Plane) ∪ L) := rfl
lemma radius_sup : (K ⊔ L).radius = max K.radius L.radius := by
  refine le_antisymm ?_ (max_le (radius_mono le_sup_left) (radius_mono le_sup_right))
  rw [radius_le]
  simp only [← mem_closedBall_zero_iff, ← SetLike.mem_coe, ← Set.subset_def, coe_sup]
  refine convexHull_min (Set.union_subset ?_ ?_) (convex_closedBall ..)
  · exact fun _ hx => mem_closedBall_zero_iff.mpr ((K.norm_le_radius hx).trans (le_max_left ..))
  · exact fun _ hx => mem_closedBall_zero_iff.mpr ((L.norm_le_radius hx).trans (le_max_right ..))
lemma vertices_sup_subset : (K ⊔ L).vertices ⊆ K.vertices ∪ L.vertices :=
  vertices_min _ (merge_vertices K L)
public def hull (s : Finset Plane) : Cell where
  carrier := convexHull ℝ (insert 0 (s : Set Plane))
  zero_mem' := subset_convexHull _ _ (Set.mem_insert _ _)
  fg' := ⟨insert 0 s, by rw [Finset.coe_insert]⟩
lemma coe_hull (s : Finset Plane) :
    (hull s : Set Plane) = convexHull ℝ (insert 0 (s : Set Plane)) := rfl
lemma mem_hull {s : Finset Plane} {x} (hx : x ∈ s) : x ∈ hull s :=
  subset_convexHull ℝ _ (Set.mem_insert_of_mem _ hx)
lemma vertices_hull_subset (s : Finset Plane) : (hull s).vertices ⊆ insert 0 s :=
  vertices_min _ (by rw [Finset.coe_insert, coe_hull])
lemma hull_le {s : Finset Plane} {K : Cell} : hull s ≤ K ↔ ∀ x ∈ s, x ∈ K :=
  ⟨fun h _ hx => h (mem_hull hx),
   fun h => convexHull_min (Set.insert_subset K.zero_mem fun _ => h _) K.convex⟩
@[simp] lemma hull_vertices : hull K.vertices = K :=
  le_antisymm (hull_le.mpr fun _ hx => K.vertices_subset hx)
    ((K.vertices_subset_iff (hull _).convex).mp (fun _ hx => mem_hull hx))
public def seg (x : Plane) : Cell := hull {x}
lemma coe_seg (x : Plane) : (seg x : Set Plane) = segment ℝ 0 x := by
  rw [seg, coe_hull, Finset.coe_singleton, convexHull_pair]
@[simp] lemma mem_seg (x : Plane) : x ∈ seg x := mem_hull (Finset.mem_singleton_self _)
@[simp] lemma seg_le {x : Plane} {K : Cell} : seg x ≤ K ↔ x ∈ K := by simp [seg, hull_le]
lemma hull_eq_sup (s : Finset Plane) : hull s = s.sup seg :=
  eq_of_forall_ge_iff fun _ => by simp [hull_le]
@[simp] lemma hull_insert (x : Plane) (s : Finset Plane) : hull (insert x s) = seg x ⊔ hull s := by
  rw [hull_eq_sup, Finset.sup_insert, hull_eq_sup]
@[simp] lemma hull_singleton (x : Plane) : hull {x} = seg x := rfl
@[simp] lemma hull_empty : hull ∅ = 0 := by simp [hull_eq_sup]
@[simp] lemma seg_zero : seg 0 = 0 := le_antisymm (by simp) (Cell.zero_le _)
@[simp] lemma radius_seg (x : Plane) : (seg x).radius = ‖x‖ := by
  refine le_antisymm (Finset.sup'_le _ _ ?_) ((seg x).norm_le_radius (mem_seg x))
  intro y hy
  have := vertices_hull_subset {x} hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl|rfl <;> simp
lemma sum_vertices :
    convexHull ℝ ((K.vertices + L.vertices : Finset Plane) : Set Plane) =
      (K : Set Plane) + L := by
  rw [Finset.coe_add, convexHull_add, convexHull_vertices, convexHull_vertices]
public instance : Add Cell where
  add K L := {
    carrier := (K : Set Plane) + L
    zero_mem' := by simpa using Set.add_mem_add (s := (K : Set Plane)) (t := L) K.zero_mem L.zero_mem
    fg' := ⟨_, sum_vertices K L⟩
  }
lemma coe_add : ((K + L : Cell) : Set Plane) = (K : Set Plane) + L := rfl
public instance : AddCommMonoid Cell where
  nsmul := nsmulRec
  zero_add K := SetLike.ext' (zero_add (K : Set Plane))
  add_zero K := SetLike.ext' (add_zero (K : Set Plane))
  add_assoc K L M := SetLike.ext' (add_assoc (K : Set Plane) L M)
  add_comm K L := SetLike.ext' (add_comm (K : Set Plane) L)
public instance : IsOrderedAddMonoid Cell where
  add_le_add_left _ _ h _ := Set.add_subset_add_right h
lemma vertices_add_subset : (K + L).vertices ⊆ K.vertices + L.vertices :=
  vertices_min _ (sum_vertices K L)
lemma radius_add_le : (K + L).radius ≤ K.radius + L.radius := by
  rw [radius_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (norm_add_le ..).trans (add_le_add (K.norm_le_radius hx) (L.norm_le_radius hy))
lemma scaled_vertices (r : ℝ) :
    convexHull ℝ ((K.vertices.image (r • ·) : Finset Plane) : Set Plane) =
      r • (K : Set Plane) := by
  rw [Finset.coe_image]
  change convexHull ℝ (r • _) = _
  rw [convexHull_smul, convexHull_vertices]
public instance : SMul ℝ Cell where
  smul r K := {
    carrier := r • (K : Set Plane)
    zero_mem' := ⟨0, K.zero_mem, smul_zero _⟩
    fg' := ⟨_, K.scaled_vertices r⟩
  }
lemma coe_smul (r : ℝ) : ((r • K : Cell) : Set Plane) = r • (K : Set Plane) := rfl
public instance : DistribMulAction ℝ Cell where
  one_smul K := SetLike.ext' (one_smul ℝ (K : Set Plane))
  mul_smul a b K := SetLike.ext' (mul_smul a b (K : Set Plane))
  smul_add a K L := SetLike.ext' (smul_add a (K : Set Plane) L)
  smul_zero a := SetLike.ext' (smul_zero a (A := Set Plane))
public instance : SMulWithZero ℝ Cell where
  zero_smul K := SetLike.ext' (Set.zero_smul_set K.nonempty)
public instance : Module ℝ≥0 Cell where
  add_smul a b K := SetLike.ext' (K.convex.add_smul a.coe_nonneg b.coe_nonneg)
  zero_smul K := zero_smul ℝ K
lemma vertices_smul_subset (r : ℝ) : (r • K).vertices ⊆ K.vertices.image (r • ·) :=
  vertices_min _ (K.scaled_vertices r)
end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo
open OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker
public abbrev lg := Real.logb 2
public structure Levels where
  b : ℝ
  h : ℝ
  C : ℝ
  η : ℝ
  k : ℝ
  G : ℝ
  A : ℝ
  J : ℕ
namespace Levels
variable (p : Levels)
public def P : ℝ := 10^4 * (p.C + p.b + p.h)^2
public def γ : ℝ := p.G / lg p.k
public def s : ℝ := (2:ℝ)^(-12 * (p.P+10) * p.G)
public def R : ℝ := 10^6 * p.P * p.A / p.η
public structure Valid : Prop where
  bread : 1 ≤ p.b
  hexchange : 0 ≤ p.h
  dim : 2 ≤ p.C
  gap : 0 < p.η
  gap_le : p.η ≤ 1
  scale : 2 ≤ p.k
  gain : 10^6 * p.P / p.η ≤ p.G
  allowance : 2 ≤ p.A
  cat : 0 < p.J
  slope : p.γ ≤ 1/100
end Levels
public def ht (γ : ℝ) := Real.sqrt (γ + γ^2)
public inductive Site : Type where
  | chord (i : Bool)
  | rail (i : Bool)
  | hub
  deriving DecidableEq, Fintype
open Site
public def point (γ : ℝ) : Site → Plane
  | chord i => !₂[if i then 1 else 0, 0]
  | rail i => !₂[if i then 1 else 0, ht γ]
  | hub => !₂[1/2, ht γ]
public abbrev Label := { I : Finset Site // 2 ≤ I.card }
public abbrev Leg (I : Label) := { s // s ∈ I.val }
scoped instance (I : Label) : Nonempty (Leg I) :=
  I.val.nonempty_coe_sort.mpr (Finset.card_pos.mp (lt_of_lt_of_le (by decide) I.property))
public def perimeter (γ : ℝ) (I : Label) : ℝ :=
  if I.val.card ≤ 3 then
    Finset.univ.sup' Finset.univ_nonempty fun t : Leg I × Leg I × Leg I =>
      perim3 (point γ t.1) (point γ t.2.1) (point γ t.2.2)
  else if ∃ i, chord i ∉ I.val then
    (1 + ht γ + Real.sqrt (1 + (ht γ)^2)) / 2
  else if ∃ i, rail i ∉ I.val then
    (2 + ht γ + γ) / 2
  else
    1 + ht γ
public structure Shape (p : Levels) where
  N : ℝ
  M : ℝ
  alphabet : Label → ℕ
  alphabet_pos : ∀ I, 0 < alphabet I
  state : Bool → ℕ
  middle : ℕ
  memOut : Bool → ℕ
  memIn : Bool → ℕ
namespace Shape
variable {p : Levels} (s : Shape p)
public abbrev Symbol (I : Label) := Fin (s.alphabet I)
public abbrev Entry := ∀ I, Leg I → s.Symbol I
public abbrev Local (x : Site) := ∀ I : { I : Label // x ∈ I.val }, s.Symbol I.val
public def atSite (e : s.Entry) (x : Site) : s.Local x := fun I => e I.val ⟨x, I.property⟩
public def Y (e : s.Entry) : ℂ := ∏ I, if ∀ i j, e I i = e I j then 1 else 0
public def price : ℝ := ∑ I, perimeter p.γ I * lg (s.alphabet I)
public def baseline : ℝ := lg s.N + lg s.M + lg p.J
public structure Valid (m : ℕ) : Prop where
  N_one : 1 ≤ s.N
  M_one : 1 ≤ s.M
  N_le : s.N ≤ (2:ℝ)^(p.A*m)
  M_le : s.M ≤ p.C * p.k^(p.b+p.h)
  size_le : (Fintype.card s.Entry : ℝ) ≤ (2:ℝ)^(p.A*m)
  state_le (i) : s.state i ≤ s.N
  middle_le : s.middle ≤ s.N
  out_le (i) : s.memOut i ≤ s.M
  in_le (i) : s.memIn i ≤ s.M
  target : s.baseline + (p.b+2*p.h)*p.G - 10*lg p.C ≤ s.price
public abbrev State (i) := Fin (s.state i)
public abbrev Mid := Fin s.middle
public abbrev Out (i) := Fin (s.memOut i)
public abbrev In (i) := Fin (s.memIn i)
public abbrev Row (i) := s.State i × s.Out i
public abbrev Col (i) := s.Mid × s.In i
public abbrev StatePair := ∀ i, s.State i
public abbrev Memory := ∀ i, s.Out i × s.In i
public abbrev Seam := s.StatePair × s.Memory
public abbrev Route := s.Seam × (Bool → Fin p.J)
public def Plug : Site → Type
  | chord i => s.State i
  | rail i => s.Out i × Fin p.J
  | hub => ∀ i, s.In i × Fin p.J
public def plug (r : s.Route) : ∀ x, s.Plug x
  | chord i => r.1.1 i
  | rail i => ((r.1.2 i).1, r.2 i)
  | hub => fun i => ((r.1.2 i).2, r.2 i)
public abbrev Stops (R : Type) := ∀ x, s.Local x → s.Plug x → R
public abbrev Gates (R : Type) := ∀ i, Matrix (s.Row i) (s.Col i) R
section
variable {R : Type} [CommSemiring R]
public def seam (g : s.Gates R) (z : s.Seam) : R :=
  ∑ k : s.Mid, ∏ i, g i (z.1 i, (z.2 i).1) (k, (z.2 i).2)
public def close (v : s.Seam → R) (t : s.Stops R) (e : s.Entry) : R :=
  ∑ r : s.Route, v r.1 * ∏ x : Site, t x (s.atSite e x) (s.plug r x)
public def output (g : s.Gates R) (t : s.Stops R) : s.Entry → R :=
  s.close (s.seam g) t
end
public structure Cell where
  n : ℕ
  r : ℕ
  D : ℕ
  n_pos : 0 < n
  r_pos : 0 < r
  D_pos : 0 < D
public abbrev Cell.N (c : Cell) := Bool → Fin c.n
public abbrev Cell.U (c : Cell) := Bool → Fin c.r
public abbrev Cell.Plan (c : Cell) := (c.N × c.U) × Fin c.D
public structure Fill (c : Cell) (R : Type) where
  atEnd (i) : s.State i → Fin c.n → Fin c.r → R
  atMid : c.N → Fin c.D → R
  atHub : s.Memory → c.U → Fin c.D → R
public def cell {c : Cell} {R : Type} [CommSemiring R] (f : s.Fill c R) (z : s.Seam) : R :=
  ∑ h : c.Plan, f.atMid h.1.1 h.2 * f.atHub z.2 h.1.2 h.2 *
    ∏ i, f.atEnd i (z.1 i) (h.1.1 i) (h.1.2 i)
public structure Cells where
  ν : ℝ
  τ : ℝ
  num : ℕ
  c : Fin num → Cell
  ν_nonneg : 0 ≤ ν
  τ_nonneg : 0 ≤ τ
  gap : ν + 2*τ ≤ p.b + 2*p.h - p.η
  count : num ≤ p.C * p.k^ν
  slant (i) : (c i).r ≤ p.C * p.k^τ
  rise (i) : ht p.γ * lg (c i).D ≤ 1
  volume : ∑ i, ((c i).n : ℝ) * (c i).r ≤ p.C * s.N
public def cells (l : s.Cells) {R : Type} [CommSemiring R] (f : ∀ i, s.Fill (l.c i) R)
    (z : s.Seam) : R :=
  ∑ i, s.cell (f i) z
public def Terminal {K : Type} [Field K] (g : s.Gates K) : Prop :=
  ∃ l f, s.seam g = s.cells l f
public structure Family (E : Type) [Field E] where
  Param : Type
  [finite : Finite Param]
  gates : s.Gates (MvPolynomial Param E)
public noncomputable instance _inst_fam_fin {p : Levels} {s : Shape p} {E : Type} [Field E] (F : s.Family E) : Finite F.Param := F.finite
namespace Family
variable {s} {E : Type} [Field E] (F : s.Family E)
public def specialize {K : Type} [Field K] (σ : E →+* K) (x : F.Param → K) : s.Gates K :=
  fun i => (F.gates i).map (MvPolynomial.eval₂Hom σ x)
public def Degree (d : ℕ) : Prop :=
  ∀ i a b, (F.gates i a b).totalDegree ≤ d
public def Height (m : ℕ) (H : ℝ) : Prop :=
  ∃ h : Option Nat.Primes → ℝ,
    (∀ v, 0 ≤ h v) ∧ Summable h ∧ (∑' v, h v) ≤ H*m ∧
    ∀ (v : Emb E) i a b,
      if v.base = none then
        ∑ t ∈ (F.gates i a b).support, v.abv ((F.gates i a b).coeff t)
          ≤ (2:ℝ)^(h v.base)
      else ∀ t, v.abv ((F.gates i a b).coeff t) ≤ (2:ℝ)^(h v.base)
end Family
public structure Gauge (K : Type) [Field K] where
  outer (i) : (Matrix (s.State i) (s.State i) K)ˣ
  inner : (Matrix s.Mid s.Mid K)ˣ
public def right {K : Type} [Field K] (h : s.Gauge K) : Bool → Matrix s.Mid s.Mid K
  | false => h.inner.val
  | true => h.inner.inv.transpose
public def gauge {K : Type} [Field K] (h : s.Gauge K) (g : s.Gates K) : s.Gates K :=
  fun i =>
    ((h.outer i).val ⊗ₖ (1 : Matrix (s.Out i) (s.Out i) K)) * g i *
    (s.right h i ⊗ₖ (1 : Matrix (s.In i) (s.In i) K))
public def Cost {K : Type} [Field K] (r : ℝ) (g : s.Gates K) : Prop :=
  ∀ i, (g i).rank ≤ r * (s.N * s.M)
public def Close {K : Type} [NormedField K] (r prec : ℝ) (g g' : s.Gates K) : Prop :=
  ∃ c, s.Cost r c ∧ ∀ i a b, ‖g i a b - (g' i a b + c i a b)‖ ≤ (2:ℝ)^(-prec)
variable {E : Type} [Field E]
public def Good (r : ℝ) (F : s.Family E) : Prop :=
  ∃ (σ : E →+* ℂ)
    (x : Bool → F.Param → ℂ)
    (c : Bool → s.Gates ℂ)
    (t : Bool → s.Stops ℂ),
    (∀ i, s.Cost r (c i)) ∧
    4 * ∑ e, ‖s.Y e - (∑ i, s.output (F.specialize σ (x i) + c i) (t i) e)‖ ^ 2
      ≤ ∑ e, ‖s.Y e‖ ^ 2
public def Move {K : Type} [NormedField K] (more : ℝ → s.Family E → Prop)
    (j : ℕ) (pre prec : ℝ) (g : Bool → s.Gates K) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ pre + r ≤ p.s ∧ (
    (∀ i, ∃ g', s.Terminal g' ∧ s.Close r prec (g i) g')
    ∨ ∃ (F' : s.Family E) (σ : E →+* K),
        more (pre + r) F' ∧
        ∀ i, ∃ x h,
          s.Close r (prec * j^2) (g i) (s.gauge h (F'.specialize σ x)))
public def threshold (m : ℕ) : ℝ := (2:ℝ)^((m:ℝ)^((3:ℝ)/4))
variable [NumberField E]
public def Stage (m degree j : ℕ) (more : ℝ → s.Family E → Prop)
    (pre : ℝ) (F : s.Family E) : Prop :=
  F.Degree degree ∧
  ∀ x : Bool → F.Param → ℤ, (∀ i a, |(x i a : ℝ)| ≤ threshold m) →
    ∃ (H d : ℝ) (free : Finset (Place E)),
      1 ≤ H ∧ F.Height m H ∧
      0 < d ∧
      d ≤ ∑ w ∈ free, w.weight ∧
      ∀ w ∈ free, s.Move more j pre (p.R^20 * (1+H) / d * m)
        (fun i => F.specialize (algebraMap E w.Completion) (fun a => (x i a : ℤ)))
public def Tree (m degree : ℕ) : ℕ → ℕ → ℝ → s.Family E → Prop
  | 0 => fun _ _ _ => False
  | depth + 1 => fun j => s.Stage m degree j (Tree m degree depth (j+1))
end Shape
public def SensorPrinciple : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (degree depth : ℕ),
    ∀ᶠ m in Filter.atTop, ∀ (s : Shape p), s.Valid m →
      ∀ (E : Type) [Field E] [NumberField E] (r : ℝ) (F : s.Family E),
        s.Good r F → ¬ s.Tree m degree depth 1 r F
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatSpec ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo
open scoped Classical
public def blockTensor (s : Finset Plane) {I X : Type} [Fintype I] (t : I → X → ℂ)
    (p : X × (↥s → I)) : ℂ :=
  ∑ i, if p.2 = (fun _ => i) then t i p.1 else 0
public structure FlatTest where
  ρ {X : Type} (L : Layout Plane X) (t : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (t) : 0 ≤ ρ L t
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {t u} :
    L.Res t M u → ρ M u ≤ ρ L t
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (t) :
    ρ (Layout.pi L) (tpi t) = ∏ i, ρ (L i) (t i)
  directSum (s : Finset Plane) (hs : 2 ≤ s.card) :
    ∃ a : ℝ, 0 < a ∧ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X),
      L.supp ⊆ s → ∀ {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ),
        ρ (L.prod (Layout.shared Subtype.val I)) (blockTensor s t) ^ a⁻¹ =
          ∑ i, ρ L (t i) ^ a⁻¹
  bit (x y : Plane) :
    ρ (Layout.wire x y Bool) (wire Bool ℂ) = (2:ℝ) ^ dist x y
public def FlatBound : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (s : Shape p) (h : FlatTest),
    h.ρ (Layout.pi fun I =>
      Layout.shared (fun i : Leg I => point p.γ i.val) (s.Symbol I))
      s.Y ≤ 2 ^ s.price
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical
public def FTP {X : Type} (L : Layout Plane X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ v : SensorTwo.FlatTest, v.ρ L T ≤ (2 : ℝ) ^ p
public def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0
public structure Label where
  S : Finset Plane
  nonempty : S.Nonempty
  size : ℕ
  two : 2 ≤ size
namespace Label
variable (l : Label)
public instance : NeZero l.size := ⟨(lt_of_lt_of_le (by decide) l.two).ne'⟩
public abbrev Index := ↥l.S → Fin l.size
public def layout : Layout Plane l.Index :=
  Layout.shared Subtype.val _
public def tensor : l.Index → ℤ :=
  shared _ _ _
public def cost : ℝ :=
  width l.S * Real.logb 2 l.size
end Label
public structure Target where
  n : ℕ
  label : Fin n → Label
namespace Target
variable (t : Target)
public abbrev Index := ∀ i, (t.label i).Index
public def layout : Layout Plane t.Index :=
  Layout.pi fun i => (t.label i).layout
public def Y : t.Index → ℤ :=
  tpi fun i => (t.label i).tensor
public def cost : ℝ := ∑ i, (t.label i).cost
public def support : Finset Plane :=
  Finset.univ.biUnion (fun i => (t.label i).S)
end Target
lemma Target.Y_entry (t : Target) (x : t.Index) : t.Y x = 0 ∨ t.Y x = 1 := by
  unfold Target.Y tpi
  by_cases h : ∃ i, (t.label i).tensor (x i) = 0
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine Or.inr (Finset.prod_eq_one fun i _ => ?_)
  have hi : (t.label i).tensor (x i) ≠ 0 := fun he => h ⟨i, he⟩
  unfold Label.tensor shared at *
  dsimp only
  split at hi
  · exact if_pos ‹_›
  · exact (hi rfl).elim
lemma FTP.mono {X : Type} {L : Layout Plane X} {T : X → ℂ} {p q : ℝ}
    (h : FTP L T p) (hp : p ≤ q) : FTP L T q :=
  fun v => (h v).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
public def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x
public def expBot (x : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x
public def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (a * ·)
public def soft {I : Type*} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i, expBot (scaleBot w⁻¹ (c i))))
public def IsBlock {S X K : Type} [Zero K] {I : Type*} (s : Finset S)
    (L : Layout S X) (T : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j
public structure FlexPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = logBot (v c) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Finite Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
      (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    val M U ≤ val L T
public structure Price {S K : Type} [Field K] (W : Finset S → ℝ) (v : AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s : Finset S) (hs : s.Nonempty) : 0 ≤ W s
  width_singleton (a : S) : W {a} = 0
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    val L (∑ i, T i) = soft (W s) (fun i => val L (T i))
public def FlexPrice.real {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (P : FlexPrice S v) [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0
public abbrev PlanePrice {K : Type} [Field K] (v : AbsoluteValue K ℝ) := Price Flat.width v
public def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := .trivial
public structure ColdPrice (K : Type) [Field K] extends Price Flat.width (trivAV K) where
  hom {X : Type} [Finite X] (L : Layout Plane X) (T) {a : ℝ} (ha : 0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Cell ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace Classical
public def support (K : Cell) : PL :=
  K.vertices.sup' K.vertices_nonempty fun x => (Pair.mk x 0).pl
public def width (K : Cell) : ℝ := Flat.width K.vertices
variable (K L : Cell)
lemma cvx_support : K.support.Cvx :=
  ⟨K.vertices.image (fun x => Pair.mk x 0), K.vertices_nonempty.image _, by
    rw [support, Finset.sup'_image]
    rfl⟩
lemma support_eq (P : Plane) :
    K.support P = K.vertices.sup' K.vertices_nonempty fun x => ⟪x, P⟫ := by
  simp [support]
private lemma convex_half (P : Plane) (r : ℝ) : Convex ℝ {x | ⟪x, P⟫ ≤ r} := by
  simp_rw [real_inner_comm P]
  exact convex_halfSpace_le (innerSL ℝ P).toLinearMap.isLinear _
lemma support_le {P : Plane} {r : ℝ} :
    K.support P ≤ r ↔ ∀ x ∈ K, ⟪x, P⟫ ≤ r := by
  rw [support_eq, Finset.sup'_le_iff]
  exact K.vertices_subset_iff (convex_half ..)
lemma inner_le_support {x : Plane} (hx : x ∈ K) (P : Plane) :
    ⟪x, P⟫ ≤ K.support P :=
  K.support_le.mp le_rfl _ hx
lemma support_attained (P : Plane) : ∃ x ∈ K, K.support P = ⟪x, P⟫ := by
  obtain ⟨x, hx, h⟩ := Finset.exists_mem_eq_sup' K.vertices_nonempty (fun x => ⟪x, P⟫)
  exact ⟨x, K.vertices_subset hx, (K.support_eq _).trans h⟩
lemma support_nonneg : 0 ≤ K.support := by
  intro P
  change 0 ≤ _
  simpa using K.inner_le_support K.zero_mem P
lemma support_nonneg_apply (P : Plane) : 0 ≤ K.support P := K.support_nonneg P
lemma support_mono : Monotone support :=
  fun _ L h _ => (support_le _).mpr fun _ hx => L.inner_le_support (h hx) _
lemma support_le_radius (P : Plane) : K.support P ≤ K.radius * ‖P‖ :=
  K.support_le.mpr fun _ hx =>
    (real_inner_le_norm ..).trans <|
      mul_le_mul_of_nonneg_right (K.norm_le_radius hx) (norm_nonneg _)
lemma mem_iff {x : Plane} : x ∈ K ↔ ∀ P, ⟪x, P⟫ ≤ K.support P := by
  refine ⟨fun h => K.inner_le_support h, fun h => ?_⟩
  by_contra hx
  obtain ⟨f, c, hK, hx⟩ := geometric_hahn_banach_closed_point K.convex K.isClosed hx
  let P := (InnerProductSpace.toDual ℝ Plane).symm f
  obtain ⟨y, hy, hP⟩ := K.support_attained P
  have eq (z : Plane) : ⟪z, P⟫ = f z := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  specialize h P
  rw [hP, eq, eq] at h
  exact (hx.trans_le h).not_gt (hK y hy)
@[simp] lemma support_le_support : K.support ≤ L.support ↔ K ≤ L :=
  ⟨fun h _ hx => L.mem_iff.mpr fun P => (K.inner_le_support hx P).trans (h P),
   fun h => support_mono h⟩
@[simp] lemma support_zero : (0 : Cell).support = 0 := by
  apply le_antisymm _ (support_nonneg _)
  intro P
  change _ ≤ 0
  simp [support_le]
@[simp] lemma support_at_zero : K.support 0 = 0 := by
  apply le_antisymm _ (K.support_nonneg_apply _)
  simp [support_le]
@[simp] lemma support_sup : (K ⊔ L).support = K.support ⊔ L.support := by
  apply le_antisymm _ (sup_le (support_mono le_sup_left) (support_mono le_sup_right))
  intro P
  rw [support_le]
  change (((K ⊔ L : Cell) : Set Plane) ⊆ {x | ⟪x, P⟫ ≤ max (K.support P) (L.support P)})
  rw [coe_sup]
  refine convexHull_min (Set.union_subset ?_ ?_) (convex_half ..)
  · exact K.support_le.mp (le_max_left ..)
  · exact L.support_le.mp (le_max_right ..)
@[simp] lemma support_add : (K + L).support = K.support + L.support := by
  apply PL.ext; intro P
  change _ = K.support P + L.support P
  refine le_antisymm ((support_le _).mpr ?_) ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_left]
    exact add_le_add (K.inner_le_support hx _) (L.inner_le_support hy _)
  · obtain ⟨x, hx, hx'⟩ := K.support_attained P
    obtain ⟨y, hy, hy'⟩ := L.support_attained P
    rw [hx', hy', ← inner_add_left]
    exact (K + L).inner_le_support ⟨x, hx, y, hy, rfl⟩ _
lemma support_smul_eval (a : ℝ) (P : Plane) : (a • K).support P = K.support (a • P) := by
  refine le_antisymm ((support_le _).mpr ?_) (K.support_le.mpr ?_)
  · rintro _ ⟨x, hx, rfl⟩
    rw [real_inner_smul_left, ← real_inner_smul_right]
    exact K.inner_le_support hx _
  · intro x hx
    rw [real_inner_smul_right, ← real_inner_smul_left]
    exact (a • K).inner_le_support ⟨x, hx, rfl⟩ _
lemma homog_support : K.support.Homog := by
  intro a ha P
  refine le_antisymm (K.support_le.mpr ?_) ?_
  · intro x hx
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (K.inner_le_support hx _) ha
  · obtain ⟨x, hx, hx'⟩ := K.support_attained P
    rw [hx', ← real_inner_smul_right]
    exact K.inner_le_support hx _
lemma support_smul {a : ℝ} (ha : 0 ≤ a) : (a • K).support = a • K.support := by
  apply PL.ext; intro P
  rw [support_smul_eval]
  exact K.homog_support a ha _
lemma support_hull_le (s : Finset Plane) {P : Plane} {r : ℝ} :
    (hull s).support P ≤ r ↔ 0 ≤ r ∧ ∀ x ∈ s, ⟪x, P⟫ ≤ r := by
  refine ⟨fun h => ⟨((hull s).support_nonneg_apply _).trans h,
    fun _ hx => ((hull s).inner_le_support (mem_hull hx) _).trans h⟩, ?_⟩
  rintro ⟨h0, h⟩
  rw [support_le]
  change (hull s : Set Plane) ⊆ {x | ⟪x, P⟫ ≤ r}
  rw [coe_hull]
  exact convexHull_min (Set.insert_subset (by simpa using h0) h) (convex_half ..)
@[simp] lemma support_seg (x P : Plane) : (seg x).support P = max ⟪x, P⟫ 0 :=
  eq_of_forall_ge_iff fun _ => by rw [seg, support_hull_le, max_le_iff]; simp [and_comm]
lemma support_of_convexHull (s : Finset Plane) (hs : s.Nonempty)
    (h : convexHull ℝ (s : Set Plane) = K) (P : Plane) :
    K.support P = s.sup' hs (fun x => ⟪x, P⟫) := by
  apply le_antisymm
  · rw [support_le]
    change (K : Set Plane) ⊆ {x | ⟪x, P⟫ ≤ _}
    rw [← h]
    exact convexHull_min (fun _ hx => Finset.le_sup' (fun x => ⟪x, P⟫) hx) (convex_half ..)
  · rw [Finset.sup'_le_iff]
    exact fun x hx => K.inner_le_support (show x ∈ (K : Set Plane) from
      h ▸ subset_convexHull _ _ hx) P
end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.LowSignal ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes MeasureTheory
variable {K : Type} [Field K] [NumberField K]
public structure Low (Q : DigitPrime K) (E : Type) where
  x : E → 𝓞 K
  h : ℝ
  cell : Cell
  S : Band
  s : ℝ
  v : ℝ
  h_nonneg : 0 ≤ h
  width (e : E) : WidthLE (x e) h
  fundamental : S.Fundamental Q.q
  s_pos : 0 < s
  s_le {f : ℝ} : f ∈ S.carrier → s ≤ f
  v_pos : 0 < v
variable {Q : DigitPrime K} {E ι : Type}
namespace Low
variable (a : Low Q E)
public def dest : Plane := a.v • axis
public def res : E → ZMod Q.q := Q.res ∘ a.x
public def charge : ℝ :=
  (Real.log Q.q) * ∫ P : Plane, max (a.v * P 0 - a.cell.support P) 0 ∂angular
public def budget : ℝ :=
  (1 + a.h) / a.s *
    ((∫ P : Plane, max (2 * a.v * P 0 - a.cell.support P) 0 ∂angular) / a.v)
public def comap {E' : Type} (f : E' → E) : Low Q E' :=
  { a with x := a.x ∘ f, width := fun e => a.width (f e) }
end Low
public def View.withLows (V : View Plane E) [Finite ι] (lows : ι → Low Q E) : View Plane E :=
  V ⊔ View.join (fun i => View.copy (lows i).dest (lows i).res)
public def charge [Fintype ι] (lows : ι → Low Q E) : ℝ :=
  ∑ i, (lows i).charge
public structure LowOK (V : View Plane E) (n : ℕ) [Fintype ι] (lows : ι → Low Q E)
    (M B : ℝ) : Prop where
  holds (i : ι) : V.center.HoldsOn (lows i).cell (lows i).x
  budget : ∑ i, (lows i).budget ≤ n * M
  card : Fintype.card ι ≤ n * B
  v_le (i : ι) : (lows i).v ≤ B
  inv_s_le (i : ι) : (lows i).s⁻¹ ≤ B
  card_S_le (i : ι) : (lows i).S.card ≤ B
namespace Low
variable (a : Low Q E) {E' : Type} (f : E' → E)
lemma charge_nonneg : 0 ≤ a.charge := by
  apply mul_nonneg
  · exact Real.log_nonneg (by exact_mod_cast Q.prime_q.one_lt.le)
  · exact integral_nonneg (fun _ => le_max_right ..)
lemma budget_nonneg : 0 ≤ a.budget :=
  mul_nonneg
    (div_nonneg (add_nonneg zero_le_one a.h_nonneg) a.s_pos.le)
    (div_nonneg (integral_nonneg (fun _ => le_max_right ..)) a.v_pos.le)
@[simp] lemma x_comap : (a.comap f).x = a.x ∘ f := rfl
@[simp] lemma h_comap : (a.comap f).h = a.h := rfl
@[simp] lemma cell_comap : (a.comap f).cell = a.cell := rfl
@[simp] lemma S_comap : (a.comap f).S = a.S := rfl
@[simp] lemma s_comap : (a.comap f).s = a.s := rfl
@[simp] lemma v_comap : (a.comap f).v = a.v := rfl
@[simp] lemma dest_comap : (a.comap f).dest = a.dest := rfl
@[simp] lemma res_comap : (a.comap f).res = a.res ∘ f := rfl
@[simp] lemma charge_comap : (a.comap f).charge = a.charge := rfl
@[simp] lemma budget_comap : (a.comap f).budget = a.budget := rfl
end Low
@[simp]
lemma charge_comap [Fintype ι] (lows : ι → Low Q E) {E' : Type} (f : E' → E) :
    charge (fun i => (lows i).comap f) = charge lows := rfl
namespace LowOK
variable [Fintype ι] {lows : ι → Low Q E} {V : View Plane E} {M B : ℝ} {n : ℕ}
lemma mono (h : LowOK V n lows M B) {M' B' : ℝ} (hM : M ≤ M') (hB : B ≤ B') :
    LowOK V n lows M' B' where
  holds := h.holds
  budget := h.budget.trans (by gcongr)
  card := h.card.trans (by gcongr)
  v_le i := (h.v_le i).trans hB
  inv_s_le i := (h.inv_s_le i).trans hB
  card_S_le i := (h.card_S_le i).trans hB
lemma pull (h : LowOK V n lows M B) {E' : Type} {f : E' → E} {W : View Plane E'}
    (hw : V.comap f ≤ W.center) :
    LowOK W n (fun i => (lows i).comap f) M B where
  holds i := (h.holds i).pull_center hw
  budget := h.budget
  card := h.card
  v_le := h.v_le
  inv_s_le := h.inv_s_le
  card_S_le := h.card_S_le
lemma mono_view (h : LowOK V n lows M B) {W : View Plane E}
    (hw : V ≤ W.center) : LowOK W n lows M B :=
  h.pull (f := id) hw
end LowOK
namespace View
variable (V : View Plane E) [Finite ι] (lows : ι → Low Q E)
@[simp]
lemma rel_withLows (u : Plane) (x y : E) :
    (V.withLows lows).rel u x y ↔
      V.rel u x y ∧ (∀ i, u = (lows i).dest → (lows i).res x = (lows i).res y) :=
  Iff.rfl
lemma le_withLows : V ≤ V.withLows lows :=
  le_sup_left
lemma has_withLows (i : ι) :
    (V.withLows lows).Has (lows i).dest (lows i).res :=
  fun _ _ h => h.2 i rfl
lemma comap_withLows {E' : Type} (f : E' → E) :
    (V.withLows lows).comap f = (V.comap f).withLows (fun i => (lows i).comap f) :=
  rfl
lemma sup_withLows (W : View Plane E) :
    V ⊔ W.withLows lows = (V ⊔ W).withLows lows :=
  (sup_assoc ..).symm
lemma withLows_sup (W : View Plane E) :
    V.withLows lows ⊔ W = (V ⊔ W).withLows lows :=
  sup_right_comm ..
lemma center_withLows :
    (V.withLows lows).center = V.center.withLows lows :=
  withLows_sup ..
variable {V}
lemma withLows_mono {W : View Plane E} (h : V ≤ W) :
    V.withLows lows ≤ W.withLows lows :=
  sup_le_sup h le_rfl
end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.TagTest ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
public structure TagTest (Q : DigitPrime K) (s : Scale Q.q sa)
    {k : Type} [Field k] (A : SpectralAlgebra k s.m) (E : Type)
    extends CoreTest K A E where
  q_ne : (Q.q : k) ≠ 0
  l : ℝ
  mem : l ∈ s.core.carrier
variable {Q : DigitPrime K} {s : Scale Q.q sa}
variable {k : Type} [Field k] {A : SpectralAlgebra k s.m} {E ι : Type}
public structure TagTest.Good (t : TagTest Q s A E)
    (V : View Plane E) (lows : ι → Low Q E) : Prop where
  available : t.toCoreTest.Available V
  low (i : ι) {P : Momentum} {f : ℝ}
    (h : P.s = (f : EReal))
    (hmem : t.l * f ∈ (lows i).S.carrier)
    (hgap : ((3 / 4 : ℝ) : EReal) < P.coord (lows i).dest) :
    A.Pass 1 (t.eval (lows i).x) P
namespace TagTest
variable {F : Type}
public def project (t : TagTest Q s A E) (f : E → F) : TagTest Q s A F where
  toCoreTest := t.toCoreTest.project f
  q_ne := t.q_ne
  l := t.l
  mem := t.mem
@[simp] lemma project_l (t : TagTest Q s A E) (f : E → F) : (t.project f).l = t.l := rfl
@[simp] lemma project_toCoreTest (t : TagTest Q s A E) (f : E → F) :
    (t.project f).toCoreTest = t.toCoreTest.project f := rfl
variable {t : TagTest Q s A E} {f : E → F} {V : View Plane E} {W : View Plane F}
variable {lows : ι → Low Q E}
lemma Good.project_of_mem (h : t.Good V lows)
    (hf : W.comap f ≤ V.center) {ι' : Type} {base : ι' → Low Q F}
    (hlows : ∀ i, ∃ j, lows j = (base i).comap f) :
    (t.project f).Good W base where
  available := h.available.project hf
  low i := by
    obtain ⟨j, hj⟩ := hlows i
    intro P r hr hmem hgap
    have claim := h.low j hr
    rw [hj] at claim
    exact claim hmem hgap
lemma Good.project {base : ι → Low Q F} (h : t.Good V (fun i => (base i).comap f))
    (hf : W.comap f ≤ V.center) : (t.project f).Good W base :=
  h.project_of_mem hf (fun i => ⟨i, rfl⟩)
lemma Good.mono (h : t.Good V lows) {V' : View Plane E} (hV : V' ≤ V.center) :
    t.Good V' lows where
  available := h.available.mono hV
  low := h.low
end TagTest
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Cost ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
variable {S K X : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) [Finite X]
public def cost (V : View S X) (T : X → K) : WithBot ℝ :=
  p.val V.layout (V.expand T)
public def center [Zero S] (V : View S X) : ℝ :=
  (p.cost V.center 1).unbotD 0
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Gain ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {E ι : Type} {n : ℕ}
public def finalSite : Plane := (1 / 100 : ℝ) • axis
public def View.withFinal (V : View Plane E) [Finite ι] (lows : ι → Low Q E)
    (y : Fin n → E → 𝓞 K) : View Plane E :=
  V.withLows lows ⊔ View.copy finalSite (fun e i => y i e)
public structure Admissible (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ)
    (V : View Plane E) [Fintype ι] (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n lows ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 50) ((s.m : ℝ) ^ C)
  height (j : Fin n) (e : E) :
    WidthLE (y j e) (s.m * Q.c + C * Real.sqrt (Real.log s.m))
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (j : Fin n) (P : Momentum) (hP : P.s = 1) : A.Pass s.m (t.eval (y j)) P
public def gain [Finite E] (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (V : View Plane E) [Fintype ι] (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K) : ℝ :=
  (J.center (V.withFinal lows y) - H.center V - charge lows) / n
public def UnboundedGain (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ R : ℝ, ∀ᶠ s in Scale.large Q.q sa,
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
      (ι : Type) (_ : Fintype ι) (n : ℕ) (_ : NeZero n)
      (V : View Plane E) (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Admissible Q s C V lows y ∧ R ≤ gain H J V lows y
public def GainLowerBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Q : DigitPrime K),
    1000000 ≤ Q.q → ∀ sa H J, UnboundedGain Q sa H J
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Statement ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor NumberField Primes
public def ArithmeticBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (_ : Chebotarev K)
    (Q : DigitPrime K),
    ∃ (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
    ∀ (sa : ScaleParams) (g : Gal(K/ℚ)) (C : ℕ),
    ∃ B : ℝ, ∀ᶠ s in Scale.large Q.q sa, s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      gain H J V lows y ≤ B
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
theorem critical_line_of_comparison (excess : Primes.PrimeTarget)
    (digits : HasDigitPrimes) (upper : ArithmeticBound)
    (lower : GainLowerBound) : CriticalLine := by
  apply Classical.byContradiction
  intro failure
  obtain ⟨K, _, _, _, cheb, freq⟩ := excess failure
  obtain ⟨Q, large⟩ := digits K 1000000
  obtain ⟨g, params, often⟩ := freq Q.q Q.prime_q
  obtain ⟨H, J, bound⟩ := upper K cheb Q
  obtain ⟨C, build⟩ := lower K Q large.le params H J
  obtain ⟨B, cap⟩ := bound params g C
  obtain ⟨R, hR⟩ := exists_gt B
  apply often
  filter_upwards [build R, cap] with s exampleData bounded hExcess
  obtain ⟨E, _, _, ι, _, n, _, V, lows, y, adm, le_gain⟩ := exampleData
  exact hR.not_ge (le_gain.trans (bounded hExcess adm))
end OAI.NumberTheory.ExtendedRiemannHypothesis
end



namespace ZG

open Complex Filter Finset
open scoped Topology

lemma half_line (t : ℝ) : ‖Gamma (1/2 + t * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
  set s : ℂ := 1/2 + t * I with hs
  have h1 : 1 - s = (starRingEnd ℂ) s := by
    rw [hs]
    apply Complex.ext
    · simp; norm_num
    · simp
  have h2 := Gamma_mul_Gamma_one_sub s
  rw [h1, Gamma_conj, mul_conj'] at h2
  have h3 : sin (Real.pi * s) = (Real.cosh (Real.pi * t) : ℂ) := by
    have : (Real.pi : ℂ) * s = (Real.pi * t : ℝ) * I + Real.pi / 2 := by
      rw [hs]; push_cast; ring
    rw [this, sin_add_pi_div_two, cos_mul_I, ofReal_cosh]
  rw [h3] at h2
  exact_mod_cast h2

lemma term_ineq (a d t : ℝ) (ha : 1/2 ≤ a) (hd : 0 ≤ d) (hd' : d ≤ 1/2) :
    d * (Real.log ‖((a+1 : ℝ) : ℂ) + t * I‖ - Real.log ‖(a : ℂ) + t * I‖) - 1 / a ^ 2
      ≤ Real.log ‖((a+d : ℝ) : ℂ) + t * I‖ - Real.log ‖(a : ℂ) + t * I‖ := by
  have ha0 : 0 < a := by linarith
  have nl : ∀ x : ℝ, 0 < x → Real.log ‖(x : ℂ) + t * I‖ = Real.log (x^2 + t^2) / 2 := by
    intro x _
    rw [norm_add_mul_I, Real.log_sqrt (by positivity)]
  rw [nl a ha0, nl (a+1) (by linarith), nl (a+d) (by linarith)]
  set w := a^2 + t^2 with hw
  have hw0 : 0 < w := by positivity
  have haw : a^2 ≤ w := by rw [hw]; nlinarith [sq_nonneg t]
  set u := (2*a*d + d^2) / w with hu
  set v := (2*a+1) / w with hv
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have e1 : Real.log ((a+d)^2 + t^2) = Real.log w + Real.log (1+u) := by
    rw [← Real.log_mul hw0.ne' (by positivity)]
    congr 1
    rw [hu]; field_simp; rw [hw]; ring
  have e2 : Real.log ((a+1)^2 + t^2) = Real.log w + Real.log (1+v) := by
    rw [← Real.log_mul hw0.ne' (by positivity)]
    congr 1
    rw [hv]; field_simp; rw [hw]; ring
  have l1 : u - u^2/2 ≤ Real.log (1+u) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hu0)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hu0 3]
  have l2 : Real.log (1+v) ≤ v := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1+v by linarith)
    linarith
  have b1 : u - d * v = -((d - d^2) / w) := by
    rw [hu, hv]; field_simp; ring
  have b2 : (d - d^2) / w ≤ (1/4) / a^2 := by
    apply div_le_div₀ (by norm_num) (by nlinarith [sq_nonneg (d - 1/2)]) (by positivity) haw
  have b3 : u ≤ (3/2) / a := by
    have : u ≤ (3/2 * a) / a^2 := by
      rw [hu]
      apply div_le_div₀ (by positivity) (by nlinarith) (by positivity) haw
    refine le_trans this (le_of_eq ?_)
    field_simp
  have b4 : u^2 ≤ (9/4) / a^2 := by
    have := pow_le_pow_left₀ hu0 b3 2
    refine le_trans this (le_of_eq ?_)
    rw [div_pow]; norm_num
  have b5 : (1/4) / a^2 + (9/4) / a^2 / 2 ≤ 2 * (1 / a^2) := by
    have : 0 ≤ 1 / a^2 := by positivity
    have e : (1/4) / a^2 + (9/4) / a^2 / 2 = (11/8) * (1 / a^2) := by ring
    rw [e]; nlinarith
  have m2 : d * Real.log (1+v) ≤ d * v := mul_le_mul_of_nonneg_left l2 hd
  rw [e1, e2]
  nlinarith

lemma sumsq (n : ℕ) : ∑ j ∈ range (n+1), 1 / ((j : ℝ) + 1/2)^2 ≤ 5 - 1 / ((n : ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    have h : 1 / (((n+1 : ℕ) : ℝ) + 1/2)^2 ≤ 1 / ((n:ℝ)+1) - 1 / (((n+1 : ℕ) : ℝ)+1) := by
      push_cast
      have e : 1 / ((n:ℝ)+1) - 1 / ((n:ℝ)+1+1) = 1 / (((n:ℝ)+1) * ((n:ℝ)+1+1)) := by
        field_simp; ring
      rw [e]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

lemma ratio (d t : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1/2) (ht : t ≠ 0) :
    ‖Gamma (((1/2 + d : ℝ) : ℂ) + t * I)‖ ≤
      Real.exp 5 * ‖((1/2 : ℝ) : ℂ) + t * I‖ ^ d * ‖Gamma (((1/2 : ℝ) : ℂ) + t * I)‖ := by
  refine le_of_tendsto_of_tendsto (GammaSeq_tendsto_Gamma _).norm
    ((GammaSeq_tendsto_Gamma _).norm.const_mul _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have ne : ∀ x : ℝ, ‖(x : ℂ) + t * I‖ ≠ 0 := by
    intro x
    rw [norm_ne_zero_iff]
    intro h
    have := congrArg Complex.im h
    simp at this
    exact ht this
  have pos : ∀ x : ℝ, 0 < ‖(x : ℂ) + t * I‖ := fun x => lt_of_le_of_ne (norm_nonneg _) (ne x).symm
  have ng : ∀ x : ℝ, ‖GammaSeq ((x : ℂ) + t * I) n‖
      = (n : ℝ) ^ x * (n.factorial : ℝ) / ∏ j ∈ range (n+1), ‖((x + j : ℝ) : ℂ) + t * I‖ := by
    intro x
    unfold GammaSeq
    rw [norm_div, norm_mul, norm_prod, norm_natCast_cpow_of_pos (by omega), norm_natCast]
    congr 1
    · simp
    · refine prod_congr rfl fun j _ => ?_
      congr 1
      push_cast; ring
  rw [ng, ng]
  set P := ∏ j ∈ range (n+1), ‖((1/2 + j : ℝ) : ℂ) + t * I‖ with hP
  set Q := ∏ j ∈ range (n+1), ‖((1/2 + d + j : ℝ) : ℂ) + t * I‖ with hQ
  have hP0 : 0 < P := prod_pos fun j _ => pos _
  have hQ0 : 0 < Q := prod_pos fun j _ => pos _
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have key : (n:ℝ)^d * P ≤ Real.exp 5 * ‖((1/2 : ℝ) : ℂ) + t * I‖ ^ d * Q := by
    have h0 := pos (1/2)
    rw [← Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hn0 _) hP0)
      (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h0 _)) hQ0)]
    rw [Real.log_mul (Real.rpow_pos_of_pos hn0 _).ne' hP0.ne',
      Real.log_mul (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h0 _)).ne' hQ0.ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos h0 _).ne',
      Real.log_exp, Real.log_rpow hn0, Real.log_rpow h0, hP, hQ,
      Real.log_prod (fun j _ => ne _), Real.log_prod (fun j _ => ne _)]
    set f : ℕ → ℝ := fun j => Real.log ‖((1/2 + j : ℝ) : ℂ) + t * I‖ with hf
    set g : ℕ → ℝ := fun j => Real.log ‖((1/2 + d + j : ℝ) : ℂ) + t * I‖ with hg
    have step : ∀ j ∈ range (n+1), d * (f (j+1) - f j) - 1 / ((j:ℝ)+1/2)^2 ≤ g j - f j := by
      intro j _
      have := term_ineq (1/2 + j) d t (by have := Nat.cast_nonneg (α := ℝ) j; linarith) hd hd'
      have e1 : (1/2 + (j:ℝ) + 1) = 1/2 + ((j+1 : ℕ) : ℝ) := by push_cast; ring
      have e2 : (1/2 + (j:ℝ) + d) = 1/2 + d + (j:ℝ) := by ring
      have e3 : ((j:ℝ)+1/2) = 1/2 + (j:ℝ) := by ring
      rw [e1, e2] at this
      rw [e3]
      exact this
    have S := sum_le_sum step
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_range_sub] at S
    have S2 := sumsq n
    have f0 : f 0 = Real.log ‖((1/2 : ℝ) : ℂ) + t * I‖ := by simp [hf]
    have fn : Real.log n ≤ f (n+1) := by
      apply Real.log_le_log hn0
      refine le_trans ?_ (Complex.re_le_norm _)
      simp
      linarith
    have : 0 ≤ 1 / ((n:ℝ)+1) := by positivity
    have m := mul_le_mul_of_nonneg_left fn hd
    rw [mul_sub, f0] at S
    change d * Real.log n + ∑ j ∈ range (n+1), f j
      ≤ 5 + d * Real.log ‖((1/2 : ℝ) : ℂ) + t * I‖ + ∑ j ∈ range (n+1), g j
    linarith
  rw [Real.rpow_add hn0, ← mul_div_assoc, div_le_div_iff₀ hQ0 hP0]
  have hh : 0 ≤ (n:ℝ)^(1/2 : ℝ) * (n.factorial : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left key hh
  nlinarith

lemma part2 : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → 2 ≤ |s.im| →
    ‖riemannZeta (1 - s)‖ ≤ C * |s.im| ^ (s.re - 1 / 2) * ‖riemannZeta s‖ := by
  refine ⟨4 * Real.exp 5 * Real.sqrt (2 * Real.pi), by positivity, fun s h1 h2 h3 => ?_⟩
  set t := s.im with ht
  set d := s.re - 1/2 with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hd1 : d ≤ 1/2 := by rw [hd]; linarith
  have ht0 : t ≠ 0 := by
    intro h; rw [h, abs_zero] at h3; linarith
  have hs : s = ((1/2 + d : ℝ) : ℂ) + t * I := by
    have : (1/2 + d : ℝ) = s.re := by rw [hd]; ring
    rw [this, ht, re_add_im]
  have hn : ∀ n : ℕ, s ≠ -n := by
    intro n h
    apply ht0
    rw [ht, h]; simp
  have hs1 : s ≠ 1 := by
    intro h
    apply ht0
    rw [ht, h]; simp
  rw [riemannZeta_one_sub hn hs1, norm_mul, norm_mul, norm_mul, norm_mul]
  have a1 : ‖((2:ℂ) * Real.pi) ^ (-s)‖ ≤ 1 := by
    have : ((2:ℂ) * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · nlinarith [Real.two_le_pi]
    · rw [neg_re]; linarith
  have a2 : ‖cos (Real.pi * s / 2)‖ ≤ Real.exp (Real.pi * |t| / 2) := by
    have im : (Real.pi * s / 2 : ℂ).im = Real.pi * t / 2 := by
      rw [ht]; simp [Complex.mul_im]
    have e : ∀ z : ℂ, z.re ≤ Real.pi * |t| / 2 → ‖exp z‖ ≤ Real.exp (Real.pi * |t| / 2) := by
      intro z hz
      rw [norm_exp]; exact Real.exp_le_exp.mpr hz
    have b : |Real.pi * t / 2| = Real.pi * |t| / 2 := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
    have c1 := e (Real.pi * s / 2 * I) (by
      rw [mul_I_re, im, ← b]; exact neg_le_abs _)
    have c2 := e (-(Real.pi * s / 2) * I) (by
      rw [mul_I_re, neg_im, neg_neg, im, ← b]; exact le_abs_self _)
    unfold Complex.cos
    rw [norm_div]
    have : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [this, div_le_iff₀ two_pos]
    refine le_trans (norm_add_le _ _) ?_
    linarith
  have a3 : ‖Gamma (((1/2 : ℝ) : ℂ) + t * I)‖
      ≤ Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t| / 2)) := by
    have h := half_line t
    have e : (((1/2 : ℝ) : ℂ) + t * I) = 1/2 + t * I := by push_cast; ring
    rw [e]
    have c : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
      rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
      have := Real.exp_pos (-(Real.pi * |t|))
      linarith
    have hb : ‖Gamma (1/2 + t * I)‖ ^ 2
        ≤ (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t| / 2))) ^ 2 := by
      rw [h, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      have : ((2:ℕ):ℝ) * -(Real.pi * |t| / 2) = -(Real.pi * |t|) := by push_cast; ring
      rw [this, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.cosh_pos _) (Real.exp_pos _)]
      have := mul_le_mul_of_nonneg_left c (show 0 ≤ 2 * Real.pi by positivity)
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hb
  have a4 : ‖((1/2 : ℝ) : ℂ) + t * I‖ ^ d ≤ 2 * |t| ^ d := by
    have : ‖((1/2 : ℝ) : ℂ) + t * I‖ ≤ 2 * |t| := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      linarith
    refine le_trans (Real.rpow_le_rpow (norm_nonneg _) this hd0) ?_
    rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
    calc (2:ℝ)^d ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have a5 : ‖Gamma s‖ ≤ Real.exp 5 * (2 * |t|^d)
      * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t| / 2))) := by
    have r := ratio d t hd0 hd1 ht0
    rw [← hs] at r
    refine le_trans r ?_
    apply mul_le_mul _ a3 (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left a4 (Real.exp_pos _).le
  have two : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [two]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have p1 : 2 * ‖((2:ℂ) * Real.pi) ^ (-s)‖ ≤ 2 := by linarith
  have p2 : ‖Gamma s‖ * ‖cos (Real.pi * s / 2)‖ ≤ 2 * Real.exp 5 * Real.sqrt (2 * Real.pi) * |t|^d := by
    refine le_trans (mul_le_mul a5 a2 (norm_nonneg _) (by positivity)) (le_of_eq ?_)
    have : Real.exp (-(Real.pi * |t| / 2)) * Real.exp (Real.pi * |t| / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination (2 * Real.exp 5 * Real.sqrt (2 * Real.pi) * |t|^d) * this
  calc 2 * ‖((2:ℂ) * Real.pi) ^ (-s)‖ * ‖Gamma s‖ * ‖cos (Real.pi * s / 2)‖
      = (2 * ‖((2:ℂ) * Real.pi) ^ (-s)‖) * (‖Gamma s‖ * ‖cos (Real.pi * s / 2)‖) := by ring
    _ ≤ 2 * (2 * Real.exp 5 * Real.sqrt (2 * Real.pi) * |t|^d) :=
        mul_le_mul p1 p2 (by positivity) (by norm_num)
    _ = 4 * Real.exp 5 * Real.sqrt (2 * Real.pi) * |t|^d := by ring

set_option maxHeartbeats 4000000 in
lemma part1 : ∃ A C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ C * |s.im| ^ A := by
  let term (n : ℕ) (s : ℂ) : ℂ :=
    (((n:ℝ)+1 : ℝ) : ℂ) ^ (-s) - ∫ x in ((n:ℝ)+1)..((n:ℝ)+2), (x:ℂ) ^ (-s)

  have term_bound (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
      ‖term n s‖ ≤ ‖s‖ * ((n:ℝ)+1) ^ (-s.re - 1) := by
    set a : ℝ := (n:ℝ)+1 with ha
    have ha0 : 0 < a := by positivity
    have hab : (n:ℝ)+2 = a + 1 := by rw [ha]; ring
    have hs0 : -s ≠ 0 := by
      intro h
      rw [neg_eq_zero] at h
      rw [h] at hs; simp at hs
    have hint : IntervalIntegrable (fun x : ℝ => (x:ℂ) ^ (-s)) MeasureTheory.volume a (a+1) := by
      apply intervalIntegral.intervalIntegrable_cpow
      right
      rw [Set.uIcc_of_le (by linarith)]
      intro h
      linarith [h.1]
    have e : term n s = ∫ x in a..(a+1), ((a:ℂ) ^ (-s) - (x:ℂ) ^ (-s)) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
        intervalIntegral.integral_const]
      unfold term
      rw [hab, ← ha]
      simp
    rw [e]
    have bound : ∀ x ∈ Set.uIoc a (a+1), ‖(a:ℂ) ^ (-s) - (x:ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hder : ∀ y ∈ Set.Icc a (a+1), HasDerivWithinAt (fun y : ℝ => (y:ℂ) ^ (-s))
          ((-s) * (y:ℂ) ^ (-s - 1)) (Set.Icc a (a+1)) y := by
        intro y hy
        have hy0 : y ≠ 0 := by
          have := hy.1; intro h; linarith
        exact (hasDerivAt_ofReal_cpow_const hy0 hs0).hasDerivWithinAt
      have hb : ∀ y ∈ Set.Ico a (a+1), ‖(-s) * (y:ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
        intro y hy
        have hy0 : 0 < y := lt_of_lt_of_le ha0 hy.1
        rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hy0]
        have : (-s - 1).re = -s.re - 1 := by simp
        rw [this]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ha0 hy.1 (by linarith)) (norm_nonneg _)
      have := norm_image_sub_le_of_norm_deriv_le_segment' hder hb x ⟨hx.1.le, hx.2⟩
      rw [norm_sub_rev]
      refine le_trans this ?_
      have : x - a ≤ 1 := by linarith [hx.2]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ha0.le _)) this
    have := intervalIntegral.norm_integral_le_of_norm_le_const bound
    simpa using this

  have psum (p : ℝ) (hp : p < -1) : Summable (fun n : ℕ => ((n:ℝ)+1) ^ p) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)
    simpa using h

  have term_diff (n : ℕ) (U : Set ℂ) (hU : ∀ s ∈ U, s ≠ 1) : DifferentiableOn ℂ (term n) U := by
    have e : Set.EqOn (term n) (fun s => (((n:ℝ)+1 : ℝ) : ℂ) ^ (-s)
        - ((((n:ℝ)+2 : ℝ) : ℂ) ^ (-s+1) - (((n:ℝ)+1 : ℝ) : ℂ) ^ (-s+1)) / (-s+1)) U := by
      intro s hs
      unfold term
      rw [integral_cpow]
      right
      refine ⟨?_, ?_⟩
      · intro h
        exact hU s hs (neg_injective h)
      · rw [Set.uIcc_of_le (by linarith)]
        intro h
        have := h.1
        have := Nat.cast_nonneg (α := ℝ) n
        linarith
    refine DifferentiableOn.congr ?_ e
    intro s hs
    apply DifferentiableAt.differentiableWithinAt
    have h1 : (((n:ℝ)+1 : ℝ) : ℂ) ≠ 0 := by
      rw [ofReal_ne_zero]; positivity
    have h2 : (((n:ℝ)+2 : ℝ) : ℂ) ≠ 0 := by
      rw [ofReal_ne_zero]; positivity
    have h3 : -s + 1 ≠ 0 := by
      intro h
      apply hU s hs
      linear_combination -h
    have d0 : DifferentiableAt ℂ (fun s : ℂ => -s + 1) s := differentiableAt_id.neg.add_const 1
    refine (differentiableAt_id.neg.const_cpow (Or.inl h1)).sub ?_
    exact ((d0.const_cpow (Or.inl h2)).sub (d0.const_cpow (Or.inl h1))).div d0 h3

  let G (s : ℂ) : ℂ := ∑' n, term n s

  have G_diff (z : ℂ) (hz : 0 < z.re) (hi : z.im ≠ 0) : AnalyticAt ℂ G z := by
    set W : Set ℂ := {s | z.re/2 < s.re ∧ ‖s‖ < ‖z‖ + 1 ∧ s.im ≠ 0} with hW
    have hWo : IsOpen W := by
      refine (isOpen_lt continuous_const continuous_re).inter ?_
      exact (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_ne_fun continuous_im continuous_const)
    have hzW : z ∈ W := ⟨by linarith, by linarith, hi⟩
    have d : DifferentiableOn ℂ G W := by
      refine differentiableOn_tsum_of_summable_norm
        (u := fun n : ℕ => (‖z‖+1) * ((n:ℝ)+1) ^ (-(z.re/2) - 1)) ?_ ?_ hWo ?_
      · exact (psum _ (by linarith)).mul_left _
      · intro n
        apply term_diff
        intro s hs h
        apply hs.2.2
        rw [h]; simp
      · intro n w hw
        have w0 : 0 < w.re := lt_trans (by linarith) hw.1
        refine le_trans (term_bound n w w0) ?_
        apply mul_le_mul hw.2.1.le _ (Real.rpow_nonneg (by positivity) _) (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le
        · have := Nat.cast_nonneg (α := ℝ) n; linarith
        · linarith [hw.1]
    exact d.analyticAt (hWo.mem_nhds hzW)

  have eq_right (s : ℂ) (hs : 1 < s.re) : riemannZeta s = G s + 1 / (s - 1) := by
    have h0 : 0 < s.re := by linarith
    have sm : Summable (fun n => term n s) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ‖s‖ * ((n:ℝ)+1) ^ (-s.re - 1)) ?_
        (fun n => term_bound n s h0)
      exact (psum _ (by linarith)).mul_left _
    have sa : Summable (fun n : ℕ => (((n:ℝ)+1 : ℝ) : ℂ) ^ (-s)) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ((n:ℝ)+1) ^ (-s.re))
        (psum _ (by linarith)) (fun n => ?_)
      rw [norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
    have z : riemannZeta s = ∑' n : ℕ, (((n:ℝ)+1 : ℝ) : ℂ) ^ (-s) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
      refine tsum_congr fun n => ?_
      rw [cpow_neg, one_div]
      push_cast
      rfl
    have T1 := sm.hasSum.tendsto_sum_nat
    have T2 := sa.hasSum.tendsto_sum_nat
    rw [← z] at T2
    have T3 : Tendsto (fun N : ℕ => ∑ n ∈ range N, ∫ x in ((n:ℝ)+1)..((n:ℝ)+2), (x:ℂ) ^ (-s))
        atTop (𝓝 (1 / (s-1))) := by
      have e : ∀ N : ℕ, ∑ n ∈ range N, ∫ x in ((n:ℝ)+1)..((n:ℝ)+2), (x:ℂ) ^ (-s)
          = ((((N:ℝ)+1 : ℝ) : ℂ) ^ (-s+1) - 1) / (-s+1) := by
        intro N
        have hni : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → (0:ℝ) ∉ Set.uIcc a b := by
          intro a b ha hb h
          have := (Set.mem_uIcc.mp h)
          rcases this with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        have hne : -s ≠ -1 := by
          intro h
          rw [neg_inj] at h
          rw [h] at hs; simp at hs
        have := intervalIntegral.sum_integral_adjacent_intervals
          (f := fun x : ℝ => (x:ℂ) ^ (-s)) (μ := MeasureTheory.volume) (a := fun k : ℕ => (k:ℝ)+1) (n := N)
          (by
            intro k _
            apply intervalIntegral.intervalIntegrable_cpow
            right
            apply hni
            · have := Nat.cast_nonneg (α := ℝ) k; linarith
            · have := Nat.cast_nonneg (α := ℝ) (k+1); linarith)
        have e2 : ∀ n : ℕ, (((n+1 : ℕ) : ℝ)+1) = (n:ℝ)+2 := by
          intro n; push_cast; ring
        simp only [e2] at this
        rw [this, integral_cpow]
        · simp
        · right
          refine ⟨hne, hni _ _ (by simp) ?_⟩
          have := Nat.cast_nonneg (α := ℝ) N; linarith
      simp only [e]
      have v : Tendsto (fun N : ℕ => (((N:ℝ)+1 : ℝ) : ℂ) ^ (-s+1)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have : ∀ N : ℕ, ‖(((N:ℝ)+1 : ℝ) : ℂ) ^ (-s+1)‖ = ((N:ℝ)+1) ^ (-(s.re - 1)) := by
          intro N
          rw [norm_cpow_eq_rpow_re_of_pos (by positivity)]
          congr 1
          simp; ring
        simp only [this]
        exact (tendsto_rpow_neg_atTop (by linarith)).comp
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have := (v.sub_const 1).div_const (-s+1)
      have e3 : (0 - 1) / (-s+1) = 1 / (s-1) := by
        rw [zero_sub, show -s+1 = -(s-1) by ring, neg_div_neg_eq]
      rw [e3] at this
      exact this
    have T4 : Tendsto (fun N : ℕ => ∑ n ∈ range N, term n s) atTop (𝓝 (riemannZeta s - 1/(s-1))) := by
      refine (T2.sub T3).congr fun N => ?_
      rw [← sum_sub_distrib]
    have := tendsto_nhds_unique T1 T4
    unfold G
    rw [this]; ring

  have eq_all (s : ℂ) (hs : 0 < s.re) (hi : s.im ≠ 0) : riemannZeta s = G s + 1 / (s - 1) := by
    have key : ∀ e : ℝ, (e = 1 ∨ e = -1) → 0 < e * s.im → riemannZeta s = G s + 1 / (s - 1) := by
      intro e he hes
      set U : Set ℂ := {z | 0 < z.re} ∩ {z | 0 < e * z.im} with hU
      have hconv : Convex ℝ U := by
        refine (convex_halfSpace_re_gt 0).inter ?_
        have : IsLinearMap ℝ (fun z : ℂ => e * z.im) := by
          constructor
          · intro x y; simp [mul_add]
          · intro c x; simp; ring
        exact convex_halfSpace_gt this 0
      have em : ∀ z ∈ U, z.im ≠ 0 := by
        intro z hz h
        have := hz.2
        simp only [Set.mem_ofPred_eq, h, mul_zero] at this
        exact lt_irrefl _ this
      have ne1 : ∀ z ∈ U, z ≠ 1 := by
        intro z hz h
        apply em z hz
        rw [h]; simp
      have f1 : AnalyticOnNhd ℂ riemannZeta U := by
        intro z hz
        have o : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
        have : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) := fun w hw =>
          (differentiableAt_riemannZeta hw).differentiableWithinAt
        exact this.analyticAt (o.mem_nhds (ne1 z hz))
      have f2 : AnalyticOnNhd ℂ (fun z => G z + 1 / (z - 1)) U := by
        intro z hz
        refine (G_diff z hz.1 (em z hz)).add ?_
        exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr (ne1 z hz))
      set z0 : ℂ := 2 + e * I with hz0
      have z0U : z0 ∈ U := by
        refine ⟨by simp [hz0], ?_⟩
        rcases he with rfl | rfl <;> simp [hz0]
      have ev : riemannZeta =ᶠ[𝓝 z0] (fun z => G z + 1 / (z - 1)) := by
        have : {z : ℂ | 1 < z.re} ∈ 𝓝 z0 :=
          (isOpen_lt continuous_const continuous_re).mem_nhds (by simp [hz0])
        filter_upwards [this] with z hz
        exact eq_right z hz
      exact f1.eqOn_of_preconnected_of_eventuallyEq f2 hconv.isPreconnected z0U ev ⟨hs, hes⟩
    rcases lt_or_gt_of_ne hi with h | h
    · exact key (-1) (Or.inr rfl) (by linarith)
    · exact key 1 (Or.inl rfl) (by linarith)

  set K : ℝ := ∑' n : ℕ, ((n:ℝ)+1) ^ (-(3/2) : ℝ) with hK
  have sK := psum (-(3/2) : ℝ) (by norm_num)
  have K0 : 0 ≤ K := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  refine ⟨1, 2*K+1, by linarith, fun s h1 h2 => ?_⟩
  rw [Real.rpow_one]
  have n1 : ∀ n : ℕ, (1:ℝ) ≤ (n:ℝ)+1 := by
    intro n; have := Nat.cast_nonneg (α := ℝ) n; linarith
  rcases le_total 2 s.re with h | h
  · have : ‖riemannZeta s‖ ≤ K := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith)]
      refine tsum_of_norm_bounded sK.hasSum fun n => ?_
      have e : ((n:ℂ)+1) = (((n:ℝ)+1 : ℝ) : ℂ) := by push_cast; ring
      rw [e, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos (by positivity), one_div,
        ← Real.rpow_neg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (n1 n) (by linarith)
    have m := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*K+1 by linarith)
    linarith
  · have hi : s.im ≠ 0 := by
      intro h0; rw [h0, abs_zero] at h2; linarith
    rw [eq_all s (by linarith) hi]
    have g : ‖G s‖ ≤ ‖s‖ * K := by
      refine tsum_of_norm_bounded (sK.hasSum.mul_left ‖s‖) fun n => ?_
      refine le_trans (term_bound n s (by linarith)) ?_
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le (n1 n) (by linarith)
    have ns : ‖s‖ ≤ 2 * |s.im| := by
      refine le_trans (norm_le_abs_re_add_abs_im s) ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ s.re)]
      linarith
    have q : ‖1 / (s - 1)‖ ≤ 1/2 := by
      rw [norm_div, norm_one]
      apply one_div_le_one_div_of_le two_pos
      refine le_trans h2 ?_
      have := abs_im_le_norm (s - 1)
      simpa using this
    refine le_trans (norm_add_le _ _) ?_
    have m := mul_le_mul_of_nonneg_right ns K0
    nlinarith

end ZG


namespace OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2

open Complex Filter Metric Set Topology
open scoped BigOperators

private lemma riemannZeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ}
    (hre : 1 / 2 < s.re) (hne1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have heq := hRH s hz hnt hne1
  linarith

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

private lemma log_zeta_on_ball (hRH : RiemannHypothesis) {δ y : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8) (hy : 6 ≤ |y|) :
    let c : ℂ := (4 : ℂ) + (y : ℂ) * I
    let R : ℝ := 7 / 2 - δ / 2
    ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L (ball c R) ∧
      (∀ z ∈ ball c R, Complex.exp (L z) = riemannZeta z) ∧
      (∀ z ∈ sphere c 2, ‖L z‖ ≤ 7) ∧
      ‖L c‖ ≤ 7 := by
  intro c R
  have hRpos : 0 < R := by dsimp [R]; linarith
  have hball_prop : ∀ z ∈ ball c R, 1 / 2 + δ / 2 < z.re ∧ 2 ≤ |z.im| ∧ z ≠ 1 := by
    intro z hz
    have hdist : ‖z - c‖ < R := by simpa [dist_eq_norm] using hz
    have hre1 : |z.re - 4| ≤ ‖z - c‖ := by
      have := Complex.abs_re_le_norm (z - c)
      simpa [c] using this
    have him1 : |z.im - y| ≤ ‖z - c‖ := by
      have := Complex.abs_im_le_norm (z - c)
      simpa [c] using this
    have hzre : 1 / 2 + δ / 2 < z.re := by
      dsimp [R] at hdist; linarith [(abs_le.mp hre1).1]
    have hzim : 2 ≤ |z.im| := by
      have h1 : |y| - |z.im| ≤ |y - z.im| := abs_sub_abs_le_abs_sub y z.im
      rw [abs_sub_comm] at h1
      dsimp [R] at hdist
      linarith
    have hzne1 : z ≠ 1 := by
      intro h; subst h; simp at hzim; norm_num at hzim
    exact ⟨hzre, hzim, hzne1⟩
  have hZ_diff : DifferentiableOn ℂ riemannZeta (ball c R) :=
    fun z hz => (differentiableAt_riemannZeta (hball_prop z hz).2.2).differentiableWithinAt
  have hZ_ne : ∀ z ∈ ball c R, riemannZeta z ≠ 0 := by
    intro z hz
    obtain ⟨hzre, _, hzne1⟩ := hball_prop z hz
    exact riemannZeta_ne_zero_of_RH hRH (by linarith) hzne1
  have hlogD_diff : DifferentiableOn ℂ (fun z => deriv riemannZeta z / riemannZeta z) (ball c R) :=
    (hZ_diff.deriv isOpen_ball).div hZ_diff hZ_ne
  obtain ⟨L, hLc, hL_deriv⟩ := hlogD_diff.isExactOn_ball.with_val_at c (Complex.log (riemannZeta c))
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
        field_simp [hZ_ne z hz]
        ring
      change HasDerivAt (fun w => riemannZeta w * Complex.exp (-L w))
        (deriv riemannZeta z * Complex.exp (-L z) +
          riemannZeta z * (Complex.exp (-L z) * -(deriv riemannZeta z / riemannZeta z))) z at H
      rwa [h0] at H
    have hval_c : riemannZeta c * Complex.exp (-L c) = 1 := by
      rw [hLc, Complex.exp_neg, Complex.exp_log (hZ_ne c (mem_ball_self hRpos)),
        mul_inv_cancel₀ (hZ_ne c (mem_ball_self hRpos))]
    intro z hz
    have hEq := (convex_ball c R).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hconst w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hconst w hw).hasFDerivAt.fderiv]
        ext; simp)
      hz (mem_ball_self hRpos)
    rw [hval_c] at hEq
    calc Complex.exp (L z) = (riemannZeta z * Complex.exp (-L z)) * Complex.exp (L z) := by
          rw [hEq, one_mul]
      _ = riemannZeta z := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hball2_sub : ball c 2 ⊆ ball c R := ball_subset_ball (by dsimp [R]; linarith)
  have hball2_re : ∀ z ∈ closedBall c 2, 2 ≤ z.re := by
    intro z hz
    have hdist : ‖z - c‖ ≤ 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hre1 : |z.re - 4| ≤ ‖z - c‖ := by
      have := Complex.abs_re_le_norm (z - c)
      simpa [c] using this
    linarith [(abs_le.mp hre1).1]
  have hL_eq_log_ball2 : ∀ z ∈ ball c 2, L z = Complex.log (riemannZeta z) := by
    have hconst : ∀ z ∈ ball c 2,
        HasDerivAt (fun w => L w - Complex.log (riemannZeta w)) 0 z := by
      intro z hz
      have hzR : z ∈ ball c R := hball2_sub hz
      have h1 := hL_deriv z hzR
      have h2 := ((hZ_diff.differentiableAt (isOpen_ball.mem_nhds hzR)).hasDerivAt).clog
        (riemannZeta_mem_slitPlane_of_two_le_re (hball2_re z (ball_subset_closedBall hz)))
      have H := h1.sub h2
      change HasDerivAt (fun w => L w - Complex.log (riemannZeta w))
        (deriv riemannZeta z / riemannZeta z - deriv riemannZeta z / riemannZeta z) z at H
      rwa [sub_self] at H
    intro z hz
    have hEq := (convex_ball c 2).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hconst w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hconst w hw).hasFDerivAt.fderiv]
        ext; simp)
      hz (mem_ball_self (by norm_num : (0 : ℝ) < 2))
    simp only [hLc, sub_self] at hEq
    exact sub_eq_zero.mp hEq
  have hsph_le : ∀ z ∈ sphere c 2, ‖L z‖ ≤ 7 := by
    intro z hz
    have hz_cl : z ∈ closedBall c 2 := sphere_subset_closedBall hz
    have hzR : z ∈ ball c R := closedBall_subset_ball (by dsimp [R]; linarith) hz_cl
    have hseq_lim : Tendsto (fun n : ℕ => c + ((1 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * (z - c))
        atTop (𝓝 z) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      have h1r : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have h1 : Tendsto (fun n : ℕ => ((1 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
        have h := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1r
        simpa [Function.comp_def] using h
      have h2 := (tendsto_const_nhds (x := c)).add (h1.mul (tendsto_const_nhds (x := z - c)))
      simpa using h2
    have hL_cont : ContinuousAt L z :=
      (hL_diff.differentiableAt (isOpen_ball.mem_nhds hzR)).continuousAt
    have hlog_cont : ContinuousAt (fun w => Complex.log (riemannZeta w)) z :=
      (Complex.differentiableAt_log
        (riemannZeta_mem_slitPlane_of_two_le_re (hball2_re z hz_cl))).continuousAt.comp
        (hZ_diff.differentiableAt (isOpen_ball.mem_nhds hzR)).continuousAt
    have hev_eq : ∀ n : ℕ, L (c + ((1 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * (z - c)) =
        Complex.log (riemannZeta (c + ((1 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * (z - c))) := by
      intro n
      apply hL_eq_log_ball2
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by
          have : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
          linarith)]
      have hzc : ‖z - c‖ = 2 := by simpa [mem_sphere, dist_eq_norm] using hz
      rw [hzc]
      have hpos : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
      linarith
    have hLz_eq : L z = Complex.log (riemannZeta z) :=
      tendsto_nhds_unique (hL_cont.tendsto.comp hseq_lim)
        ((hlog_cont.tendsto.comp hseq_lim).congr fun n => (hev_eq n).symm)
    rw [hLz_eq]
    exact norm_log_riemannZeta_le_of_two_le_re (hball2_re z hz_cl)
  refine ⟨L, hL_diff, hexp_eq, hsph_le, ?_⟩
  rw [hLc]
  exact norm_log_riemannZeta_le_of_two_le_re (by simp [c]; norm_num)

private lemma zeta_bound_right_line (hRH : RiemannHypothesis)
    (hPoly : ∃ A C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ A)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8) (hη : 0 < η) :
    ∃ T₀ : ℝ, 6 ≤ T₀ ∧ ∀ y : ℝ, T₀ ≤ |y| →
      ‖riemannZeta (((1 / 2 + 2 * δ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ |y| ^ η := by
  obtain ⟨A, C, hC, hPoly⟩ := hPoly
  let A' : ℝ := max A 0
  have hA' : 0 ≤ A' := le_max_right _ _
  let R : ℝ := 7 / 2 - δ / 2
  let r₁ : ℝ := 2
  let r₂ : ℝ := 7 / 2 - 2 * δ
  let r₃ : ℝ := 7 / 2 - δ
  have h12 : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have h23 : r₂ < r₃ := by dsimp [r₂, r₃]; linarith
  have h3R : r₃ < R := by dsimp [r₃, R]; linarith
  let θ : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
  have hθ_lt1 : θ < 1 := by
    have hden : 0 < Real.log (r₃ / r₁) :=
      Real.log_pos ((one_lt_div (by norm_num : (0 : ℝ) < 2)).mpr (h12.trans h23))
    rw [div_lt_one hden]
    exact Real.log_lt_log (by positivity) (div_lt_div_of_pos_right h23 (by norm_num))
  let K_M : ℝ := max (Real.log C) 0 + A' * 2 + 1
  have hKM_pos : 0 < K_M := by dsimp [K_M]; positivity
  let K_B : ℝ := 2 * K_M * r₃ / (R - r₃) + 7 * (R + r₃) / (R - r₃)
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hr3_pos : 0 < r₃ := by dsimp [r₃]; linarith
  have hKB_pos : 0 < K_B := by
    have : 0 < R - r₃ := by linarith
    dsimp [K_B]; positivity
  have hlim_zero : Tendsto (fun u : ℝ =>
      7 ^ (1 - θ) * K_B ^ θ * (Real.log u) ^ (θ - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ => v ^ (θ - 1)) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (show 0 < 1 - θ by linarith)
      refine h.congr fun v => ?_
      congr 1; ring
    simpa using (h1.comp Real.tendsto_log_atTop).const_mul (7 ^ (1 - θ) * K_B ^ θ)
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hlim_zero) η hη
  let T₀ : ℝ := max (max T₁ 6) (Real.exp 2)
  have hT₀_6 : 6 ≤ T₀ := (le_max_right T₁ 6).trans (le_max_left _ _)
  refine ⟨T₀, hT₀_6, fun y hy => ?_⟩
  have hy6 : 6 ≤ |y| := hT₀_6.trans hy
  have hy_exp2 : Real.exp 2 ≤ |y| := (le_max_right _ _).trans hy
  have hlog_ge2 : 2 ≤ Real.log |y| := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact hy_exp2
  have hlog_pos : 0 < Real.log |y| := by linarith
  let c : ℂ := (4 : ℂ) + (y : ℂ) * I
  obtain ⟨L, hL_diff, hL_exp, hL_sph, hL_c⟩ := log_zeta_on_ball hRH hδ0 hδ1 hy6
  let M : ℝ := K_M * Real.log |y|
  have hM_pos : 0 < M := mul_pos hKM_pos hlog_pos
  have hre_le : ∀ w ∈ ball (0 : ℂ) R, (L (c + w)).re ≤ M := by
    intro w hw
    have hcw : c + w ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hw
    have hdist : ‖w‖ < R := by simpa [mem_ball_zero_iff] using hw
    have hre1 : 1 / 2 ≤ (c + w).re := by
      have h1 := (abs_le.mp (Complex.abs_re_le_norm w)).1
      simp only [add_re, c, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero, re_ofNat]
      dsimp [R] at hdist
      linarith
    have him_lo : 2 ≤ |(c + w).im| := by
      have h1 := (abs_le.mp (Complex.abs_im_le_norm w)).1
      have h2 := (abs_le.mp (Complex.abs_im_le_norm w)).2
      have him_eq : (c + w).im = y + w.im := by simp [c]
      rw [him_eq]
      have h3 : |y| - |w.im| ≤ |y + w.im| := by
        simpa using abs_sub_abs_le_abs_sub y (-w.im)
      have h4 : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans hdist.le
      dsimp [R] at h4
      linarith
    have him_hi : |(c + w).im| ≤ 2 * |y| := by
      have him_eq : (c + w).im = y + w.im := by simp [c]
      rw [him_eq]
      have h4 : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans hdist.le
      dsimp [R] at h4
      calc |y + w.im| ≤ |y| + |w.im| := abs_add_le _ _
        _ ≤ |y| + 7 / 2 := by linarith
        _ ≤ 2 * |y| := by linarith
    have hZ_le := hPoly (c + w) hre1 him_lo
    have hZ_le' : ‖riemannZeta (c + w)‖ ≤ C * (2 * |y|) ^ A' := by
      calc ‖riemannZeta (c + w)‖ ≤ C * |(c + w).im| ^ A := hZ_le
        _ ≤ C * |(c + w).im| ^ A' :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)) hC.le
        _ ≤ C * (2 * |y|) ^ A' :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) him_hi hA') hC.le
    have hZ_pos : 0 < ‖riemannZeta (c + w)‖ := by
      rw [← hL_exp (c + w) hcw, Complex.norm_exp]
      exact Real.exp_pos _
    have hre_eq : (L (c + w)).re = Real.log ‖riemannZeta (c + w)‖ := by
      rw [← hL_exp (c + w) hcw, Complex.norm_exp, Real.log_exp]
    rw [hre_eq]
    calc Real.log ‖riemannZeta (c + w)‖
        ≤ Real.log (C * (2 * |y|) ^ A') := Real.log_le_log hZ_pos hZ_le'
      _ = Real.log C + A' * Real.log (2 * |y|) := by
          rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
            Real.log_rpow (by linarith)]
      _ = Real.log C + A' * (Real.log 2 + Real.log |y|) := by
          rw [Real.log_mul (by norm_num) (by linarith)]
      _ ≤ max (Real.log C) 0 + A' * (2 * Real.log |y|) := by
          have hlog2 : Real.log 2 ≤ Real.log |y| := Real.log_le_log (by norm_num) (by linarith)
          nlinarith [le_max_left (Real.log C) 0]
      _ ≤ K_M * Real.log |y| := by
          dsimp [K_M]
          nlinarith [le_max_right (Real.log C) 0]
  have hbc : ∀ z ∈ sphere c r₃, ‖L z‖ ≤ K_B * Real.log |y| := by
    intro z hz
    have hshift_diff : DifferentiableOn ℂ (fun w => L (c + w)) (ball (0 : ℂ) R) := by
      intro w hw
      have hcw : c + w ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hw
      exact ((hL_diff.differentiableAt (isOpen_ball.mem_nhds hcw)).comp w
        ((differentiableAt_const c).add differentiableAt_id)).differentiableWithinAt
    have hzc_norm : ‖z - c‖ = r₃ := by simpa [mem_sphere, dist_eq_norm] using hz
    have hzc_mem : z - c ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, hzc_norm]; exact h3R
    have hB := Complex.borelCaratheodory hM_pos hshift_diff hre_le hR_pos hzc_mem
    have hcz : c + (z - c) = z := by ring
    rw [hcz, add_zero, hzc_norm] at hB
    have hden_pos : 0 < R - r₃ := by linarith
    have h2 : ‖L c‖ * (R + r₃) / (R - r₃) ≤ 7 * (R + r₃) / (R - r₃) * Real.log |y| := by
      have hstep : ‖L c‖ * (R + r₃) / (R - r₃) ≤ 7 * (R + r₃) / (R - r₃) := by
        gcongr
      have hpos7 : 0 < 7 * (R + r₃) / (R - r₃) := div_pos (by positivity) hden_pos
      nlinarith
    dsimp [K_B, M] at hB ⊢
    have halg : 2 * (K_M * Real.log |y|) * r₃ / (R - r₃) =
        2 * K_M * r₃ / (R - r₃) * Real.log |y| := by ring
    linarith
  let z0 : ℂ := ((1 / 2 + 2 * δ : ℝ) : ℂ) + (y : ℂ) * I
  have hz0_sph : z0 ∈ sphere c r₂ := by
    rw [mem_sphere, dist_eq_norm]
    have hsub : z0 - c = ((-r₂ : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [z0, c, r₂]; ring
      · simp [z0, c]
    rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by dsimp [r₂]; linarith), neg_neg]
  have hz0_ball : z0 ∈ ball c R := sphere_subset_closedBall hz0_sph |>
    (closedBall_subset_ball (h23.trans h3R))
  have h3c := hadamard_three_circles (by norm_num : (0 : ℝ) < r₁) h12 h23 h3R
    (by norm_num : (0 : ℝ) < 7) (mul_pos hKB_pos hlog_pos) hL_diff hL_sph hbc hz0_sph
  have hLz0_re : Real.log ‖riemannZeta z0‖ ≤
      7 ^ (1 - θ) * (K_B * Real.log |y|) ^ θ := by
    have heq : Real.log ‖riemannZeta z0‖ = (L z0).re := by
      rw [← hL_exp z0 hz0_ball, Complex.norm_exp, Real.log_exp]
    rw [heq]
    exact (Complex.re_le_norm (L z0)).trans h3c
  have hyT₁ : T₁ ≤ |y| := ((le_max_left T₁ 6).trans (le_max_left _ _)).trans hy
  have hsmall : 7 ^ (1 - θ) * K_B ^ θ * (Real.log |y|) ^ (θ - 1) < η := by
    have h := hT₁ |y| hyT₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hlog_final : Real.log ‖riemannZeta z0‖ ≤ η * Real.log |y| := by
    have hprod : 7 ^ (1 - θ) * (K_B * Real.log |y|) ^ θ =
        (7 ^ (1 - θ) * K_B ^ θ * (Real.log |y|) ^ (θ - 1)) * Real.log |y| := by
      rw [Real.mul_rpow hKB_pos.le hlog_pos.le]
      have hrp : (Real.log |y|) ^ (θ - 1) * Real.log |y| = (Real.log |y|) ^ θ := by
        conv_rhs => rw [show θ = (θ - 1) + 1 by ring]
        rw [Real.rpow_add hlog_pos, Real.rpow_one]
      linear_combination (7 ^ (1 - θ) * K_B ^ θ) * hrp.symm
    rw [hprod] at hLz0_re
    nlinarith
  have hZ0_pos : 0 < ‖riemannZeta z0‖ := by
    rw [← hL_exp z0 hz0_ball, Complex.norm_exp]; exact Real.exp_pos _
  rw [← Real.exp_log hZ0_pos, Real.rpow_def_of_pos (by linarith : 0 < |y|)]
  exact Real.exp_le_exp.mpr (by linarith)


private theorem onCriticalLine : RiemannHypothesis → ((∃ A C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ C * |s.im| ^ A) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → 2 ≤ |s.im| →
    ‖riemannZeta (1 - s)‖ ≤ C * |s.im| ^ (s.re - 1 / 2) * ‖riemannZeta s‖)) →
    type_of% @OMA.S_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon.main := by
  rintro hRH ⟨hPoly, ⟨Cfe, hCfe, hFE⟩⟩ ε hε
  let δ : ℝ := min (ε / 4) (1 / 16)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 / 8 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  let η : ℝ := ε / 4
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨T₀, hT₀, hRight⟩ := zeta_bound_right_line hRH hPoly hδ0 hδ1 hη
  obtain ⟨A, Cp, hCp, hPoly_bound⟩ := hPoly
  let A' : ℝ := max A 0
  have hA' : 0 ≤ A' := le_max_right _ _
  let C_poly : ℝ := max Cp (Cfe * Cp)
  have hC_poly : 0 < C_poly := lt_of_lt_of_le hCp (le_max_left _ _)
  -- Exponential damping kills polynomial growth on top and bottom edges of the rectangle
  have hdamp_lim : Tendsto
      (fun t : ℝ => C_poly * (2 * t) ^ (A' + 1) * Real.exp (1 - t ^ 2 / 4)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ ((A' + 1) / 2) * Real.exp (-u)) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((A' + 1) / 2) 1 one_pos
      simpa using h
    have h2 : Tendsto (fun t : ℝ => t ^ 2 / 4) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 4))
    have h3 : Tendsto (fun t : ℝ => (t ^ 2 / 4) ^ ((A' + 1) / 2) * Real.exp (-(t ^ 2 / 4)))
        atTop (𝓝 0) := h1.comp h2
    have h4 := h3.const_mul (C_poly * 4 ^ (A' + 1) * Real.exp 1)
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsq : (t ^ 2 / 4) ^ ((A' + 1) / 2) = (t / 2) ^ (A' + 1) := by
      rw [show t ^ 2 / 4 = (t / 2) ^ (2 : ℝ) by norm_cast; ring,
        ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hsq, show (2 * t : ℝ) = 4 * (t / 2) by ring, Real.mul_rpow (by norm_num) (by positivity),
      show 1 - t ^ 2 / 4 = 1 + -(t ^ 2 / 4) by ring, Real.exp_add]
    ring
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hdamp_lim) 1 one_pos
  let M_const : ℝ := max (max (2 ^ η * Real.exp (4 * δ ^ 2))
      (Cfe * 2 ^ (2 * δ + η) * Real.exp (4 * δ ^ 2))) 1
  have hM_pos : 0 < M_const := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hmain_bound : ∀ t : ℝ, max (max (2 * T₀) T₂) 10 ≤ t →
      ‖riemannZeta ((1 : ℂ) / 2 + (t : ℂ) * I)‖ ≤ M_const * t ^ (δ + η) := by
    intro t ht
    have ht10 : 10 ≤ t := (le_max_right _ _).trans ht
    have htT₀ : 2 * T₀ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
    have htT₂ : T₂ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
    have ht0 : 0 < t := by linarith
    let a : ℝ := 1 / 2 - 2 * δ
    let b : ℝ := 1 / 2 + 2 * δ
    let c₀ : ℝ := t / 2
    let d₀ : ℝ := 2 * t
    have hab : a < b := by dsimp [a, b]; linarith
    have hcd : c₀ < d₀ := by dsimp [c₀, d₀]; linarith
    let U : Set ℂ := Ioo a b ×ℂ Ioo c₀ d₀
    have hU_bdd : Bornology.IsBounded U := (isBounded_Ioo a b).reProdIm (isBounded_Ioo c₀ d₀)
    have hU_cl : closure U = Icc a b ×ℂ Icc c₀ d₀ := by
      simp [U, closure_reProdIm, closure_Ioo hab.ne, closure_Ioo hcd.ne]
    let Φ : ℂ → ℂ := fun s =>
      riemannZeta s * ((t : ℂ) ^ (-(δ + η : ℂ) + (s - 1 / 2) / 2)) *
        Complex.exp ((s - ((1 : ℂ) / 2 + (t : ℂ) * I)) ^ 2)
    have hΦ_diff : DiffContOnCl ℂ Φ U := by
      have hdiff_cl : DifferentiableOn ℂ Φ (closure U) := by
        intro s hs
        rw [hU_cl] at hs
        have hsne1 : s ≠ 1 := by
          intro h; subst h
          have him1 : c₀ ≤ (1 : ℂ).im := hs.2.1
          simp [c₀] at him1; linarith
        have hZ := differentiableAt_riemannZeta hsne1
        have hpow : DifferentiableAt ℂ
            (fun w : ℂ => (t : ℂ) ^ (-(δ + η : ℂ) + (w - 1 / 2) / 2)) s :=
          (differentiableAt_const _).cpow
            ((differentiableAt_const _).add ((differentiableAt_id.sub (differentiableAt_const _)).div_const 2))
            (Or.inl (by simpa using ht0))
        have hexp : DifferentiableAt ℂ
            (fun w : ℂ => Complex.exp ((w - ((1 : ℂ) / 2 + (t : ℂ) * I)) ^ 2)) s := by
          fun_prop
        exact ((hZ.mul hpow).mul hexp).differentiableWithinAt
      exact ⟨hdiff_cl.mono subset_closure, hdiff_cl.continuousOn⟩
    have hΦ_front : ∀ s ∈ frontier U, ‖Φ s‖ ≤ M_const := by
      intro s hs
      have hfr : frontier U = ({a, b} ×ℂ Icc c₀ d₀) ∪ (Icc a b ×ℂ {c₀, d₀}) := by
        dsimp only [U]
        rw [frontier_reProdIm, closure_Ioo hab.ne, closure_Ioo hcd.ne,
          frontier_Ioo hab, frontier_Ioo hcd, Set.union_comm]
      rw [hfr] at hs
      have hnorm_pow : ‖(t : ℂ) ^ (-(δ + η : ℂ) + (s - 1 / 2) / 2)‖ =
          t ^ (-(δ + η) + (s.re - 1 / 2) / 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        congr 1; simp
      have hnorm_exp : ‖Complex.exp ((s - ((1 : ℂ) / 2 + (t : ℂ) * I)) ^ 2)‖ =
          Real.exp ((s.re - 1 / 2) ^ 2 - (s.im - t) ^ 2) := by
        rw [Complex.norm_exp]
        congr 1
        simp only [sq, mul_re, sub_re, add_re, ofReal_re, mul_im, sub_im, add_im, ofReal_im,
          I_re, I_im, div_ofNat_re, one_re, div_ofNat_im, one_im]
        ring
      rw [show Φ s = _ from rfl, norm_mul, norm_mul, hnorm_pow, hnorm_exp]
      rcases hs with ⟨hsre, hsim⟩ | ⟨hsre, hsim⟩
      · -- Vertical sides: s.re = a or s.re = b, s.im ∈ [t/2, 2t]
        have him_ge : T₀ ≤ |s.im| := by
          rw [abs_of_pos (by dsimp [c₀] at hsim; linarith [hsim.1])]
          dsimp [c₀] at hsim; linarith [hsim.1]
        have him_le : |s.im| ≤ 2 * t := by
          rw [abs_of_pos (by dsimp [c₀] at hsim; linarith [hsim.1])]
          exact hsim.2
        have him_pos : 0 < s.im := by dsimp [c₀] at hsim; linarith [hsim.1]
        rcases hsre with hleft | hright
        · -- Left side: s.re = a = 1/2 - 2δ
          have hexp_pow : -(δ + η) + (s.re - 1 / 2) / 2 = -(2 * δ + η) := by
            rw [hleft]; dsimp [a]; ring
          have hexp_gauss : Real.exp ((s.re - 1 / 2) ^ 2 - (s.im - t) ^ 2) ≤
              Real.exp (4 * δ ^ 2) := by
            apply Real.exp_le_exp.mpr
            rw [hleft]; dsimp [a]
            nlinarith [sq_nonneg (s.im - t)]
          let s' : ℂ := 1 - s
          have hs'_re : s'.re = 1 / 2 + 2 * δ := by simp [s', hleft, a]; ring
          have hs'_im : s'.im = -s.im := by simp [s']
          have hs'_eq : s' = ((1 / 2 + 2 * δ : ℝ) : ℂ) + ((-s.im : ℝ) : ℂ) * I := by
            apply Complex.ext <;> simp [hs'_re, hs'_im]
          have hZ_s' : ‖riemannZeta s'‖ ≤ (2 * t) ^ η := by
            rw [hs'_eq]
            have h1 := hRight (-s.im) (by rw [abs_neg]; exact him_ge)
            rw [abs_neg] at h1
            exact h1.trans (Real.rpow_le_rpow (by positivity) him_le hη.le)
          have hZ_s : ‖riemannZeta s‖ ≤ Cfe * (2 * t) ^ (2 * δ + η) := by
            have hfe := hFE s' (by linarith [hs'_re]) (by linarith [hs'_re])
              (by rw [hs'_im, abs_neg]; linarith [him_ge, hT₀])
            have h1s : 1 - s' = s := by simp [s']
            rw [h1s, hs'_re, hs'_im, abs_neg,
              show (1 / 2 + 2 * δ) - 1 / 2 = 2 * δ by ring] at hfe
            calc ‖riemannZeta s‖ ≤ Cfe * |s.im| ^ (2 * δ) * ‖riemannZeta s'‖ := hfe
              _ ≤ Cfe * (2 * t) ^ (2 * δ) * (2 * t) ^ η := by
                  gcongr
              _ = Cfe * (2 * t) ^ (2 * δ + η) := by
                  rw [mul_assoc, ← Real.rpow_add (by positivity)]
          rw [hexp_pow]
          have hcancel : (2 * t) ^ (2 * δ + η) * t ^ (-(2 * δ + η)) = 2 ^ (2 * δ + η) := by
            rw [Real.mul_rpow (by norm_num) ht0.le, mul_assoc,
              ← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, mul_one]
          calc ‖riemannZeta s‖ * t ^ (-(2 * δ + η)) *
                Real.exp ((s.re - 1 / 2) ^ 2 - (s.im - t) ^ 2)
              ≤ (Cfe * (2 * t) ^ (2 * δ + η)) * t ^ (-(2 * δ + η)) * Real.exp (4 * δ ^ 2) := by
                gcongr
            _ = Cfe * 2 ^ (2 * δ + η) * Real.exp (4 * δ ^ 2) := by
                rw [mul_assoc Cfe, hcancel]
            _ ≤ M_const := (le_max_right _ _).trans (le_max_left _ _)
        · -- Right side: s.re = b = 1/2 + 2δ
          have hexp_pow : -(δ + η) + (s.re - 1 / 2) / 2 = -η := by
            rw [hright]; dsimp [b]; ring
          have hexp_gauss : Real.exp ((s.re - 1 / 2) ^ 2 - (s.im - t) ^ 2) ≤
              Real.exp (4 * δ ^ 2) := by
            apply Real.exp_le_exp.mpr
            rw [hright]; dsimp [b]
            nlinarith [sq_nonneg (s.im - t)]
          have hs_eq : s = ((1 / 2 + 2 * δ : ℝ) : ℂ) + (s.im : ℂ) * I := by
            apply Complex.ext
            · simpa [b] using hright
            · simp
          have hZ_s : ‖riemannZeta s‖ ≤ (2 * t) ^ η := by
            rw [hs_eq]
            exact (hRight s.im him_ge).trans (Real.rpow_le_rpow (by positivity) him_le hη.le)
          rw [hexp_pow]
          have hcancel : (2 * t) ^ η * t ^ (-η) = 2 ^ η := by
            rw [Real.mul_rpow (by norm_num) ht0.le, mul_assoc,
              ← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, mul_one]
          calc ‖riemannZeta s‖ * t ^ (-η) * Real.exp ((s.re - 1 / 2) ^ 2 - (s.im - t) ^ 2)
              ≤ (2 * t) ^ η * t ^ (-η) * Real.exp (4 * δ ^ 2) := by gcongr
            _ = 2 ^ η * Real.exp (4 * δ ^ 2) := by rw [hcancel]
            _ ≤ M_const := (le_max_left _ _).trans (le_max_left _ _)
      · -- Horizontal sides: s.im = t/2 or s.im = 2t, s.re ∈ [1/2 - 2δ, 1/2 + 2δ]
        have hpow_le1 : t ^ (-(δ + η) + (s.re - 1 / 2) / 2) ≤ 1 := by
          apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
          dsimp [b] at hsre; linarith [hsre.2]
        have hsq_im : t ^ 2 / 4 ≤ (s.im - t) ^ 2 := by
          rcases hsim with hbot | htop
          · rw [hbot]; dsimp [c₀]; nlinarith
          · rw [htop]; dsimp [d₀]; nlinarith
        have hexp_le : Real.exp ((s.re - 1 / 2) ^ 2 - (s.im - t) ^ 2) ≤
            Real.exp (1 - t ^ 2 / 4) := by
          apply Real.exp_le_exp.mpr
          have hre_sq : (s.re - 1 / 2) ^ 2 ≤ 1 := by
            dsimp [a, b] at hsre
            nlinarith [hsre.1, hsre.2]
          linarith
        have him_bounds : 2 ≤ |s.im| ∧ |s.im| ≤ 2 * t := by
          rcases hsim with hbot | htop
          · rw [hbot]; dsimp [c₀]; rw [abs_of_pos (by linarith)]; constructor <;> linarith
          · rw [htop]; dsimp [d₀]; rw [abs_of_pos (by linarith)]; constructor <;> linarith
        have hZ_poly : ‖riemannZeta s‖ ≤ C_poly * (2 * t) ^ (A' + 1) := by
          by_cases hhalf : 1 / 2 ≤ s.re
          · calc ‖riemannZeta s‖ ≤ Cp * |s.im| ^ A := hPoly_bound s hhalf him_bounds.1
              _ ≤ Cp * |s.im| ^ (A' + 1) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le (by linarith [him_bounds.1])
                      (by linarith [le_max_left A 0])) hCp.le
              _ ≤ C_poly * (2 * t) ^ (A' + 1) := by
                  gcongr
                  · exact le_max_left _ _
                  · exact him_bounds.2
          · push Not at hhalf
            let s' : ℂ := 1 - s
            have hs'_re1 : 1 / 2 ≤ s'.re := by simp [s']; linarith
            have hs'_re2 : s'.re ≤ 1 := by simp [s']; dsimp [a] at hsre; linarith [hsre.1]
            have hs'_im : |s'.im| = |s.im| := by simp [s']
            have h1 := hFE s' hs'_re1 hs'_re2 (by rw [hs'_im]; exact him_bounds.1)
            have h2 := hPoly_bound s' hs'_re1 (by rw [hs'_im]; exact him_bounds.1)
            rw [show 1 - s' = s by simp [s'], hs'_im] at h1
            rw [hs'_im] at h2
            have hexp_le1 : s'.re - 1 / 2 ≤ 1 := by linarith
            calc ‖riemannZeta s‖
                ≤ Cfe * |s.im| ^ (s'.re - 1 / 2) * (Cp * |s.im| ^ A) :=
                  h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
              _ = (Cfe * Cp) * (|s.im| ^ (s'.re - 1 / 2) * |s.im| ^ A) := by ring
              _ ≤ (Cfe * Cp) * (|s.im| ^ (1 : ℝ) * |s.im| ^ A') :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul
                      (Real.rpow_le_rpow_of_exponent_le (by linarith [him_bounds.1]) hexp_le1)
                      (Real.rpow_le_rpow_of_exponent_le (by linarith [him_bounds.1]) (le_max_left _ _))
                      (by positivity) (by positivity)) (by positivity)
              _ = (Cfe * Cp) * |s.im| ^ (A' + 1) := by
                  rw [← Real.rpow_add (by linarith [him_bounds.1]), add_comm]
              _ ≤ C_poly * (2 * t) ^ (A' + 1) := by
                  gcongr
                  · exact le_max_right _ _
                  · exact him_bounds.2
        have hdamp_le1 : C_poly * (2 * t) ^ (A' + 1) * Real.exp (1 - t ^ 2 / 4) ≤ 1 := by
          have h := hT₂ t htT₂
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
          exact h.le
        calc ‖riemannZeta s‖ * t ^ (-(δ + η) + (s.re - 1 / 2) / 2) *
              Real.exp ((s.re - 1 / 2) ^ 2 - (s.im - t) ^ 2)
            ≤ (C_poly * (2 * t) ^ (A' + 1)) * 1 * Real.exp (1 - t ^ 2 / 4) := by gcongr
          _ = C_poly * (2 * t) ^ (A' + 1) * Real.exp (1 - t ^ 2 / 4) := by ring
          _ ≤ 1 := hdamp_le1
          _ ≤ M_const := le_max_right _ _
    have hpt_cl : (1 : ℂ) / 2 + (t : ℂ) * I ∈ closure U := by
      rw [hU_cl]
      refine ⟨?_, ?_⟩
      · simp [a, b]; linarith
      · simp [c₀, d₀]; constructor <;> linarith
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hΦ_diff hΦ_front hpt_cl
    have hΦ_at : ‖Φ ((1 : ℂ) / 2 + (t : ℂ) * I)‖ =
        ‖riemannZeta ((1 : ℂ) / 2 + (t : ℂ) * I)‖ * t ^ (-(δ + η)) := by
      simp only [Φ, sub_self, sq, zero_mul, Complex.exp_zero, mul_one,
        show ((1 : ℂ) / 2 + (t : ℂ) * I) - 1 / 2 = (t : ℂ) * I by ring,
        norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      congr 2
      simp
    rw [hΦ_at] at hmax
    have hmul := mul_le_mul_of_nonneg_right hmax (Real.rpow_pos_of_pos ht0 (δ + η)).le
    rw [mul_assoc, ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
    exact hmul
  -- Conclude ‖ζ(1/2 + it)‖ / t^ε → 0 via squeeze_zero'
  refine squeeze_zero' (g := fun t : ℝ => M_const * t ^ (-(ε / 2))) ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg ht.le _)
  · filter_upwards [eventually_ge_atTop (max (max (2 * T₀) T₂) 10)] with t ht
    have ht1 : 1 ≤ t := (by norm_num : (1 : ℝ) ≤ 10).trans ((le_max_right _ _).trans ht)
    have ht0 : 0 < t := by linarith
    have h1 := hmain_bound t ht
    calc ‖riemannZeta ((1 : ℂ) / 2 + (t : ℂ) * I)‖ / t ^ ε
        ≤ (M_const * t ^ (δ + η)) / t ^ ε := div_le_div_of_nonneg_right h1 (by positivity)
      _ = M_const * (t ^ (δ + η) / t ^ ε) := mul_div_assoc _ _ _
      _ = M_const * t ^ (δ + η - ε) := by rw [← Real.rpow_sub ht0]
      _ ≤ M_const * t ^ (-(ε / 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le ht1 (by dsimp [η]; linarith)) hM_pos.le
  · have h := (tendsto_rpow_neg_atTop (show 0 < ε / 2 by linarith)).const_mul M_const
    simpa using h


def H1 : Prop := OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.PrimeTarget
def H2 : Prop := OAI.NumberTheory.ExtendedRiemannHypothesis.HasDigitPrimes
def H3 : Prop := OAI.NumberTheory.ExtendedRiemannHypothesis.ArithmeticBound
def H4 : Prop := OAI.NumberTheory.ExtendedRiemannHypothesis.GainLowerBound

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon.main := by
  intro excess digits upper lower
  have rh : RiemannHypothesis :=
    OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine.riemannHypothesis
      (OAI.NumberTheory.ExtendedRiemannHypothesis.critical_line_of_comparison
        excess digits upper lower)
  exact onCriticalLine rh ⟨ZG.part1, ZG.part2⟩

end OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2
