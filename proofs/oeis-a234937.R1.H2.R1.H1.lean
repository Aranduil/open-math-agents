import OMAReductions.R_oeis_a234937_R1_H2_R1

-- Step oeis-a234937.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a234937.R1.H2.R1
-- Credit: @Cameron-Lyons
-- Credit: @ordinarybob (earlier proof, https://lefttosolve.com/r/171751)
-- The earlier proof uses the cube of E₄. This version uses the square of E₆.
-- H1 := ∀ p : ℕ, p.Prime → (691 : ℤ) ∣ tau p - (1 + (p : ℤ) ^ 11)

/-!
Ramanujan's congruence at primes: `tau p ≡ 1 + p ^ 11 (mod 691)`.

`E₁₂ - E₆ ^ 2` is a level-one cusp form of weight 12, hence a multiple `c • Δ` of the discriminant.
Its q-expansion is `(65520 / 691) ∑ σ₁₁(n) qⁿ - (E₆ ^ 2 - 1)` and `E₆` has integral coefficients,
so comparing the coefficients of `q` and of `qⁿ` gives the integral identity
`762048 τ(n) = 65520 σ₁₁(n) - 691 [qⁿ] (E₆ ^ 2)`. As `762048 = 65520 + 691 * 1008` and
`gcd(691, 65520) = 1`, this yields `691 ∣ τ(n) - σ₁₁(n)`, and `σ₁₁(p) = 1 + p ^ 11`.

Part 1 (the q-expansion coefficients of `Δ` are the values of `tau`) is taken from the accepted
proof of oeis-a234937.R1.H1 by @chenyangsu.
-/

namespace OMA.P_oeis_a234937_R1_H2_R1_H1

open Complex ModularForm SlashInvariantForm MatrixGroups Filter Polynomial Function
open UpperHalfPlane hiding I
open OMA.S_oeis_a234937
open scoped Real Topology ModularForm Manifold
open UpperHalfPlane renaming qExpansion → qEx
open PowerSeries renaming coeff_map → cMap
open Metric renaming mem_ball_self → mBall

open ModularForm renaming discriminant → Δm
open Polynomial renaming X → Xp
open PowerSeries renaming coeff_mul → cMul, X → Xs
open Finset renaming range → fr
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ_mk → sumAD


/-! Part 1: Identifying the q-expansion of Δ with Ramanujan's tau function -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/247dc3fffbc6f5d5f05db0c86882783fb00a8766/proofs/oeis-a234937.R1.H1.lean#L15-L262 (via LTS Wiki)

noncomputable def taylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk λ k ↦ ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0)

lemma taylorSeries_coeff (f : ℂ → ℂ) (k : ℕ) :
    (taylorSeries f).coeff k = (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 := by
  simp [taylorSeries]

lemma taylorSeries_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorSeries f = taylorSeries g := by
  ext k
  rw [taylorSeries_coeff, taylorSeries_coeff, (h.iteratedDeriv k).eq_of_nhds]

lemma taylorSeries_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (f * g) = taylorSeries f * taylorSeries g := by
  ext m
  simp only [taylorSeries_coeff, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.mul_sum,
    cMul, sumAD, Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl λ i hi ↦ ?_
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]

lemma taylorSeries_one : taylorSeries (1 : ℂ → ℂ) = 1 := by
  ext m
  cases m with
  | zero => simp [taylorSeries_coeff]
  | succ m =>
    have h1 : iteratedDeriv (m + 1) (1 : ℂ → ℂ) 0 = 0 := by
      rw [iteratedDeriv_succ']
      have h0 : deriv (1 : ℂ → ℂ) = 0 := by
        ext z
        exact deriv_const z (1 : ℂ)
      rw [h0, iteratedDeriv_const_zero]
    simp [taylorSeries_coeff, h1]

lemma taylorSeries_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorSeries (λ q ↦ f q ^ n) = taylorSeries f ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact taylorSeries_one
  | succ n ih =>
    have hpow : AnalyticAt ℂ (λ q ↦ f q ^ n) 0 := hf.pow n
    have hmul : (λ q ↦ f q ^ (n + 1)) = (λ q ↦ f q ^ n) * f := by
      ext q; simp [pow_succ]
    rw [hmul, taylorSeries_mul hpow hf, ih, pow_succ]

lemma taylorSeries_id : taylorSeries (λ q : ℂ ↦ q) = Xs := by
  ext m
  match m with
  | 0 => simp [taylorSeries_coeff]
  | 1 =>
    simp [taylorSeries_coeff, iteratedDeriv_succ, deriv_id'']
  | n + 2 =>
    have h1 : deriv (λ q : ℂ ↦ q) = λ _ ↦ (1 : ℂ) := by
      ext z; exact deriv_id z
    have h2 : deriv (λ _ : ℂ ↦ (1 : ℂ)) = 0 := by
      ext z; exact deriv_const z (1 : ℂ)
    have h3 : iteratedDeriv (n + 2) (λ q : ℂ ↦ q) 0 = 0 := by
      rw [iteratedDeriv_succ', h1, iteratedDeriv_succ', h2, iteratedDeriv_const_zero]
    simp [taylorSeries_coeff, h3, PowerSeries.coeff_X]

lemma iteratedDeriv_pow_zero (k n : ℕ) :
    iteratedDeriv k (λ q : ℂ ↦ q ^ n) 0 = if k = n then (n.factorial : ℂ) else 0 := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    cases n with
    | zero =>
      have h0 : deriv (λ _ : ℂ ↦ (1 : ℂ)) = 0 := by
        ext z; exact deriv_const z (1 : ℂ)
      simp [h0, iteratedDeriv_const_zero]
    | succ n =>
      have hd : deriv (λ q : ℂ ↦ q ^ (n + 1)) = λ q ↦ ((n + 1 : ℕ) : ℂ) * q ^ n := by
        ext z
        simp [(hasDerivAt_pow (n + 1) z).deriv]
      rw [hd, iteratedDeriv_const_mul_field, ih n]
      split_ifs with h1 h2 h2
      · rw [Nat.factorial_succ, Nat.cast_mul]
      · omega
      · omega
      · simp

lemma taylorSeries_poly_eval (P : ℂ[X]) (k : ℕ) :
    (taylorSeries (λ q : ℂ ↦ P.eval q)).coeff k = P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (λ z : ℂ ↦ (p + q).eval z) = (λ z ↦ p.eval z) + (λ z ↦ q.eval z) := by
      ext z; simp
    rw [taylorSeries_coeff, hfun,
      iteratedDeriv_add (p.differentiable.contDiff.contDiffAt) (q.differentiable.contDiff.contDiffAt),
      mul_add, Polynomial.coeff_add]
    rw [← taylorSeries_coeff, ← taylorSeries_coeff, hp, hq]
  | monomial n a =>
    have hfun : (λ z : ℂ ↦ (Polynomial.monomial n a).eval z) = λ z ↦ a * z ^ n := by
      ext z; simp [Polynomial.eval_monomial]
    rw [taylorSeries_coeff, hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow_zero,
      Polynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1
      have hne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hne]
    · omega
    · omega
    · simp

lemma tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {φ : Filter ι}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f φ U)
    (hF_diff : ∀ᶠ i in φ, DifferentiableOn ℂ (F i) U) :
    ∀ k : ℕ, TendstoLocallyUniformlyOn (λ i ↦ iteratedDeriv k (F i)) (iteratedDeriv k f) φ U := by
  intro k
  induction k with
  | zero =>
    simpa [iteratedDeriv_zero] using hF
  | succ k ih =>
    have hdiff_k : ∀ᶠ i in φ, DifferentiableOn ℂ (iteratedDeriv k (F i)) U := by
      filter_upwards [hF_diff] with i hi
      clear ih hF hF_diff
      induction k with
      | zero => simpa [iteratedDeriv_zero] using hi
      | succ j ihj =>
        rw [iteratedDeriv_succ]
        exact ihj.deriv hU
    simpa only [Function.comp_def, iteratedDeriv_succ] using ih.deriv hdiff_k hU

lemma coeff_mul_one_sub_X_pow_of_lt (P : ℂ[X]) {d k : ℕ} (hk : k < d) :
    (P * (1 - Xp ^ d)).coeff k = P.coeff k := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
  simp [Nat.not_le.mpr hk]

lemma coeff_mul_prod_one_sub_X_pow (P : ℂ[X]) (t : Finset ℕ) (k : ℕ)
    (ht : ∀ i ∈ t, k < i + 1) :
    (P * ∏ i ∈ t, (1 - Xp ^ (i + 1))).coeff k = P.coeff k := by
  induction t using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc, ih _ (λ i hi ↦ ht i (Finset.mem_insert_of_mem hi))]
    exact coeff_mul_one_sub_X_pow_of_lt P (ht a (Finset.mem_insert_self a s))

lemma powerSeries_mul_coeff_congr {A B C D : PowerSeries ℂ} {n : ℕ}
    (hAB : ∀ k ≤ n, A.coeff k = B.coeff k) (hCD : ∀ k ≤ n, C.coeff k = D.coeff k) :
    ∀ k ≤ n, (A * C).coeff k = (B * D).coeff k := by
  intro k hk
  simp only [cMul, sumAD]
  refine Finset.sum_congr rfl λ i hi ↦ ?_
  have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [hAB i (by omega), hCD (k - i) (by omega)]

lemma powerSeries_pow_coeff_congr {A B : PowerSeries ℂ} {n : ℕ}
    (hAB : ∀ k ≤ n, A.coeff k = B.coeff k) (r : ℕ) :
    ∀ k ≤ n, (A ^ r).coeff k = (B ^ r).coeff k := by
  induction r with
  | zero =>
    intro k _; simp
  | succ r ih =>
    simpa only [pow_succ] using powerSeries_mul_coeff_congr ih hAB

lemma taylorSeries_euler_coeff (m k : ℕ) (hk : k ≤ m) :
    (taylorSeries (λ q : ℂ ↦ ∏' i, (1 - q ^ (i + 1)))).coeff k =
      (∏ i ∈ fr m, (1 - Xp ^ (i + 1) : ℂ[X])).coeff k := by
  have hprod := ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hprod
  have hdiff : ∀ᶠ s : Finset ℕ in atTop,
      DifferentiableOn ℂ (λ q : ℂ ↦ ∏ i ∈ s, (1 - q ^ (i + 1))) (Metric.ball 0 1) :=
    Eventually.of_forall λ s ↦ by
      simpa [Finset.prod_fn] using
        DifferentiableOn.finsetProd (λ i _ ↦ by fun_prop)
  have hlim_k := (tendstoLocallyUniformlyOn_iteratedDeriv Metric.isOpen_ball hprod hdiff k).tendsto_at
    (mBall zero_lt_one)
  have hlim_coeff : Tendsto
      (λ s : Finset ℕ ↦ (k.factorial : ℂ)⁻¹ *
        iteratedDeriv k (λ q : ℂ ↦ ∏ i ∈ s, (1 - q ^ (i + 1))) 0)
      atTop
      (𝓝 ((taylorSeries (λ q : ℂ ↦ ∏' i, (1 - q ^ (i + 1)))).coeff k)) := by
    rw [taylorSeries_coeff]
    exact hlim_k.const_mul _
  have hev : ∀ᶠ s : Finset ℕ in atTop,
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (λ q : ℂ ↦ ∏ i ∈ s, (1 - q ^ (i + 1))) 0 =
        (∏ i ∈ fr m, (1 - Xp ^ (i + 1) : ℂ[X])).coeff k := by
    filter_upwards [Filter.eventually_ge_atTop (fr m)] with s hs
    have heval : (λ q : ℂ ↦ ∏ i ∈ s, (1 - q ^ (i + 1))) =
        λ q : ℂ ↦ (∏ i ∈ s, (1 - Xp ^ (i + 1) : ℂ[X])).eval q := by
      ext q
      simp [Polynomial.eval_prod]
    rw [heval, ← taylorSeries_coeff, taylorSeries_poly_eval]
    have hsplit : ∏ i ∈ s, (1 - Xp ^ (i + 1) : ℂ[X]) =
        (∏ i ∈ fr m, (1 - Xp ^ (i + 1) : ℂ[X])) *
          ∏ i ∈ s \ fr m, (1 - Xp ^ (i + 1) : ℂ[X]) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hs]
    rw [hsplit]
    refine coeff_mul_prod_one_sub_X_pow _ _ k λ i hi ↦ ?_
    have hnot : i ∉ fr m := (Finset.mem_sdiff.mp hi).2
    rw [Finset.mem_range] at hnot
    omega
  exact tendsto_nhds_unique hlim_coeff (tendsto_const_nhds.congr' (hev.mono λ s hs ↦ hs.symm))

lemma discriminant_qExpansion_coeff_eq_tau (m : ℕ) (hm : 1 ≤ m) :
    (qEx 1 Δm).coeff m = (tau m : ℂ) := by
  let g : ℂ → ℂ := λ q ↦ ∏' i, (1 - q ^ (i + 1))
  have hg_an : AnalyticAt ℂ g 0 :=
    ModularForm.differentiableOn_tprod_one_sub_pow.analyticAt
      (Metric.isOpen_ball.mem_nhds (mBall zero_lt_one))
  have heq : cuspFunction 1 Δm =ᶠ[𝓝 0] (λ q ↦ q * g q ^ 24) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mBall zero_lt_one)] with q hq
    rw [ModularForm.discriminant_cuspFunction_eqOn hq]
    dsimp only [g]
    congr 1
    exact (ModularForm.multipliable_one_sub_pow (by simpa using hq)).tprod_pow 24
  have hqexp : qEx 1 Δm = Xs * (taylorSeries g) ^ 24 := by
    have h1 : qEx 1 Δm =
        taylorSeries (cuspFunction 1 Δm) := by
      ext k; simp [qExpansion_coeff, taylorSeries_coeff]
    rw [h1, taylorSeries_congr heq]
    have hmul : (λ q ↦ q * g q ^ 24) = (λ q : ℂ ↦ q) * (λ q ↦ g q ^ 24) := rfl
    have hid : AnalyticAt ℂ (λ q : ℂ ↦ q) 0 := analyticAt_id
    have hg24 : AnalyticAt ℂ (λ q ↦ g q ^ 24) 0 := hg_an.pow 24
    rw [hmul, taylorSeries_mul hid hg24, taylorSeries_id, taylorSeries_pow hg_an]
  rw [hqexp]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [PowerSeries.coeff_succ_X_mul]
  let Pm : ℂ[X] := ∏ i ∈ fr (n + 1), (1 - Xp ^ (i + 1) : ℂ[X])
  have hmatch : ∀ k ≤ n, (taylorSeries g).coeff k = ((Pm : PowerSeries ℂ)).coeff k := by
    intro k hk
    rw [Polynomial.coeff_coe]
    exact taylorSeries_euler_coeff (n + 1) k (by omega)
  have hpow := powerSeries_pow_coeff_congr hmatch 24 n le_rfl
  rw [hpow, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  have hPm_pow : Pm ^ 24 =
      Polynomial.map (Int.castRingHom ℂ) (∏ k ∈ Finset.Icc 1 (n + 1), (1 - Xp ^ k : ℤ[X]) ^ 24) := by
    simp only [Pm, Finset.prod_pow, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_X]
    congr 1
    refine Finset.prod_bij (λ i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; rfl
  rw [hPm_pow, Polynomial.coeff_map, Int.coe_castRingHom]
  simp [tau]

/-! Part 2: Ramanujan's congruence modulo 691 -/

open EisensteinSeries
open scoped ArithmeticFunction.sigma

lemma bernoulli_twelve : _root_.bernoulli 12 = -691 / 2730 := by decide +kernel

lemma bernoulli_six : _root_.bernoulli 6 = 1 / 42 := by decide +kernel

/-- The normalised Eisenstein series of weight 12. -/
noncomputable def E12 : ModularForm 𝒮ℒ 12 := E (by norm_num : 3 ≤ 12)

/-- The form `E₁₂ - E₆ ^ 2` of weight 12; its constant term vanishes. -/
noncomputable def ramForm : ModularForm 𝒮ℒ 12 :=
  E12 - ModularForm.mcast (by decide) (E₆.pow 2)

lemma ramForm_qExpansion :
    qEx 1 ramForm = qEx 1 E12 - qEx 1 E₆ ^ 2 := by
  simp only [ramForm, FunLike.coe_sub, coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

lemma E12_coeff (m : ℕ) (hm : m ≠ 0) :
    (qEx 1 E12).coeff m = (65520 / 691 : ℂ) * (σ 11 m : ℂ) := by
  have h := E_qExpansion_coeff (k := 12) (by norm_num) ⟨6, rfl⟩ m
  rw [if_neg hm, bernoulli_twelve] at h
  refine h.trans ?_
  first | (norm_num; done) | (norm_num; ring) | (push_cast; ring)

lemma E12_coeff_zero : (qEx 1 E12).coeff 0 = 1 :=
  E_qExpansion_coeff_zero (k := 12) (by norm_num) ⟨6, rfl⟩

/-- The integral power series `1 - 504 ∑ σ₅(n) qⁿ`. -/
noncomputable def P6 : PowerSeries ℤ :=
  PowerSeries.mk λ m ↦ if m = 0 then 1 else -504 * (σ 5 m : ℤ)

lemma E6_qExpansion : qEx 1 E₆ = PowerSeries.map (Int.castRingHom ℂ) P6 := by
  ext m
  have h := E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ m
  rw [bernoulli_six] at h
  rw [cMap, P6, PowerSeries.coeff_mk]
  refine h.trans ?_
  by_cases hm : m = 0
  · simp [hm]
  · simp only [if_neg hm]
    first | (norm_num; done) | (norm_num; ring) | (push_cast; ring)

lemma P6_sq_coeff_zero : (P6 ^ 2).coeff 0 = 1 := by
  simp [P6, pow_two, cMul]

lemma P6_sq_coeff_one : (P6 ^ 2).coeff 1 = -1008 := by
  simp [P6, pow_two, cMul, Finset.Nat.antidiagonal_succ]

lemma ramForm_coeff (m : ℕ) (hm : m ≠ 0) :
    (qEx 1 ramForm).coeff m =
      (65520 / 691 : ℂ) * (σ 11 m : ℂ) - (((P6 ^ 2).coeff m : ℤ) : ℂ) := by
  rw [ramForm_qExpansion, map_sub, E12_coeff m hm, E6_qExpansion, ← map_pow, cMap]
  rfl

lemma ramForm_coeff_zero : (qEx 1 ramForm).coeff 0 = 0 := by
  rw [ramForm_qExpansion, map_sub, E12_coeff_zero, E6_qExpansion, ← map_pow,
    cMap, P6_sq_coeff_zero]
  simp

/-- The integral identity behind Ramanujan's congruence:
`762048 τ(n) = 65520 σ₁₁(n) - 691 [qⁿ] (E₆ ^ 2)`. -/
lemma tau_sigma_identity (n : ℕ) (hn : 1 ≤ n) :
    (762048 : ℤ) * tau n = 65520 * (σ 11 n : ℤ) - 691 * (P6 ^ 2).coeff n := by
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve
    (toCuspForm ramForm ramForm_coeff_zero)
  have hq : ∀ m : ℕ, c * (qEx 1 Δm).coeff m =
      (qEx 1 ramForm).coeff m := by
    intro m
    have hsmul := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c
      CuspForm.discriminant
    have hcoe : (c • CuspForm.discriminant : ℍ → ℂ) = (ramForm : ℍ → ℂ) :=
      congrArg DFunLike.coe hc
    rw [hcoe] at hsmul
    have := congrArg (PowerSeries.coeff m) hsmul.symm
    simpa [PowerSeries.coeff_smul, smul_eq_mul] using this
  have hc_val : c = 65520 / 691 + 1008 := by
    have h1 := hq 1
    rw [ModularForm.discriminant_qExpansion_coeff_one, mul_one, ramForm_coeff 1 one_ne_zero,
      P6_sq_coeff_one] at h1
    rw [h1]
    simp
  have hn' := hq n
  rw [discriminant_qExpansion_coeff_eq_tau n hn, ramForm_coeff n (by omega), hc_val] at hn'
  have hC : ((762048 * tau n : ℤ) : ℂ) =
      ((65520 * (σ 11 n : ℤ) - 691 * (P6 ^ 2).coeff n : ℤ) : ℂ) := by
    push_cast
    linear_combination 691 * hn'
  exact_mod_cast hC

lemma ramanujan_congruence (p : ℕ) (hp : p.Prime) :
    (691 : ℤ) ∣ tau p - (1 + (p : ℤ) ^ 11) := by
  have h := tau_sigma_identity p hp.one_lt.le
  have hs : (σ 11 p : ℤ) = 1 + (p : ℤ) ^ 11 := by
    have := ArithmeticFunction.sigma_apply_prime_pow (k := 11) (i := 1) hp
    rw [pow_one] at this
    rw [this]
    simp [Finset.sum_range_succ]
  rw [hs] at h
  have hd : (691 : ℤ) ∣ 65520 * (tau p - (1 + (p : ℤ) ^ 11)) :=
    ⟨-(P6 ^ 2).coeff p - 1008 * tau p, by linear_combination h⟩
  exact Int.dvd_of_dvd_mul_right_of_gcd_one hd (by decide)

end OMA.P_oeis_a234937_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a234937_R1_H2_R1.H1 :=
  OMA.P_oeis_a234937_R1_H2_R1_H1.ramanujan_congruence
