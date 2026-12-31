import OMAStatements.S_mo_416864
import Mathlib

-- Problem: Density of Szpiro ratios for semistable elliptic curves
-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Source: https://mathoverflow.net/questions/416864 (Stanley Yao Xiao)
-- The abc input is motivated by https://github.com/constantterm/gln
-- (AbcConjecture/NumberFields/Effective/Main.lean). The elementary crossing
-- formulation of the two arithmetic steps is adapted from OpenAI, Apache 2.0,
-- https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
-- via the LTS abc proof by @laurilehtinen and @ddanila (ABC.abc.variants.lt_constant_mul.R3).
-- The local c₄ criterion and the one-parameter 3-torsion family are also noted
-- in the earlier public attempts on this problem.

/- With S = 2^M + 3^N and the powers coprime, abc forces log rad(6S)
to have the same first-order growth as log S. Take M = 6i+6 and choose
even N ≥ 4 so N log 3 / (M log 2) tends to t in [0,1]. Two integral
families with c₄ coprime to Δ then give the desired two intervals.
The first has |Δ| = 3^(3(N-3)) S and conductor rad(3S).
The second has |Δ| = (2^(M-4) 3^N S)^2 and conductor rad(6S).
The ratios tend to 1+3t and 4+2t, including all endpoints. -/

namespace GLNDensity

open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

/-- If the discriminant and c₄ generate the unit ideal, the given integral
equation is minimal with good or multiplicative reduction in every residue characteristic. -/
private lemma reduction_of_coprime {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve R) (hc : IsCoprime W.c₄ W.Δ) :
    (W.map (algebraMap R K)).HasGoodReduction R ∨
      (W.map (algebraMap R K)).HasMultiplicativeReduction R := by
  let V := W.map (algebraMap R K)
  let v := valuation K (maximalIdeal R)
  have hi : WeierstrassCurve.IsIntegral R V := ⟨W, rfl⟩
  have h : v V.Δ = 1 ∨ v V.Δ < 1 ∧ v V.c₄ = 1 := by
    dsimp only [v, V]
    rw [map_Δ, map_c₄, valuation_eq_one_iff_notMem, valuation_lt_one_iff_mem,
      valuation_eq_one_iff_notMem]
    by_cases hd : W.Δ ∈ (maximalIdeal R).asIdeal
    · exact Or.inr ⟨hd, Ideal.IsPrime.notMem_of_isCoprime_of_mem hc.symm hd⟩
    · exact Or.inl hd
  have hm : WeierstrassCurve.IsMinimal R V := by
    refine ⟨⟨by simpa only [one_smul] using hi, ?_⟩⟩
    intro C hC _
    simp only [one_smul]
    rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral R V]
    rcases h with hd | ⟨_, hu⟩
    · rw [hd]
      exact (valuation_Δ_aux R (C • V)).property
    -- The change of variables scales c₄ by u⁻⁴ and Δ by its cube.
    have hb : v (C • V).c₄ ≤ 1 := by
      rw [← integralModel_c₄_eq R (C • V)]
      exact valuation_le_one (maximalIdeal R) _
    rw [variableChange_c₄, map_mul, hu, mul_one] at hb
    rw [valuation_Δ_aux_eq_of_isIntegral, variableChange_Δ, map_mul,
      show 12 = 4 * 3 by rfl, pow_mul, map_pow]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hb)
  rcases h with hd | ⟨hd, hu⟩
  · exact Or.inl ((hasGoodReduction_iff R V).mpr ⟨hm, hd⟩)
  · exact Or.inr ((hasMultiplicativeReduction_iff R V).mpr ⟨hm, hd, hu⟩)

lemma semi_of_coprime (W : WeierstrassCurve ℤ) (hd : W.Δ ≠ 0)
    (hc : IsCoprime W.c₄ W.Δ) : OMA.S_mo_416864.IsSemistableMinimalModel W := by
  refine ⟨hd, ?_⟩
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  have h := reduction_of_coprime ℚ_[p] (W.map (Int.castRingHom ℤ_[p]))
    (by rw [map_c₄, map_Δ]; exact hc.map _)
  rw [WeierstrassCurve.map_map, RingHom.ext_int
    ((algebraMap ℤ_[p] ℚ_[p]).comp (Int.castRingHom ℤ_[p])) (Int.castRingHom ℚ_[p])] at h
  exact h

end GLNDensity

namespace GLNDensity

lemma lower (m n : ℕ) : ∃ W : WeierstrassCurve ℤ, IsCoprime W.c₄ W.Δ ∧
    W.Δ.natAbs = 3 ^ (3 * (n + 1)) * (2 ^ (3 * (m + 1)) + 3 ^ (n + 4)) := by
  let a : ℤ := 2 ^ (m + 1)
  let b : ℤ := 3 ^ (n + 1)
  let W : WeierstrassCurve ℤ := ⟨a, 0, -b, 0, 0⟩
  have hc : W.c₄ = a * (a ^ 3 + 24 * b) := by
    simp only [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hd : W.Δ = -(b ^ 3 * (a ^ 3 + 27 * b)) := by
    simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  refine ⟨W, ?_, ?_⟩
  · have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
    have ha : IsCoprime a 3 := h23.pow_left
    have hab : IsCoprime a b := ha.pow_right
    have hb : IsCoprime (a ^ 3 + 24 * b) b := hab.pow_left.add_mul_right_left _
    have h3 : IsCoprime (a ^ 3 + 24 * b) 3 := by
      rw [show 24 * b = 8 * b * 3 by ring]
      exact ha.pow_left.add_mul_right_left _
    have h₁ : IsCoprime a (a ^ 3 + 27 * b) := by
      rw [pow_succ, show (27 : ℤ) = 3 ^ 3 by norm_num]
      exact (ha.pow_right.mul_right hab).mul_add_right_right _
    have h₂ : IsCoprime (a ^ 3 + 24 * b) (a ^ 3 + 27 * b) := by
      rw [show a ^ 3 + 27 * b = 3 * b + (a ^ 3 + 24 * b) * 1 by ring]
      exact (h3.mul_right hb).add_mul_left_right _
    rw [hc, hd]
    exact (((hab.mul_left hb).pow_right).mul_right (h₁.mul_left h₂)).neg_right
  · rw [hd, Int.natAbs_neg, ← Int.natCast_inj, Int.natCast_natAbs,
      abs_of_nonneg (by dsimp [a, b]; positivity)]
    push_cast
    dsimp [a, b]
    ring

end GLNDensity

namespace GLNDensity

lemma upper (m n : ℕ) : ∃ W : WeierstrassCurve ℤ, IsCoprime W.c₄ W.Δ ∧
    W.Δ.natAbs = (2^(m+1) * 3^(2*(n+1)) * (2^(m+5) + 3^(2*(n+1))))^2 := by
  let a := (2 : ℤ) ^ (m + 1)
  let b := (3 : ℤ) ^ (2 * (n + 1))
  have hb : 4 ∣ b - 1 := by
    rw [show b = ((3 : ℤ) ^ 2) ^ (n + 1) from pow_mul _ _ _]
    exact dvd_trans (by norm_num : (4 : ℤ) ∣ 3 ^ 2 - 1)
      (sub_one_dvd_pow_sub_one _ _)
  obtain ⟨q, hq⟩ := hb
  let W : WeierstrassCurve ℤ := ⟨1, q - 4 * a, 0, -(a * b), 0⟩
  have h₂ : W.b₂ = b - 16 * a := by
    change (1 : ℤ) ^ 2 + 4 * (q - 4 * a) = b - 16 * a
    linear_combination -hq
  have hc : W.c₄ = (16 * a + b) ^ 2 - 16 * a * b := by
    rw [WeierstrassCurve.c₄, h₂]
    simp only [WeierstrassCurve.b₄, W]
    ring
  have hΔ : W.Δ = (a * b * (16 * a + b)) ^ 2 := by
    rw [WeierstrassCurve.Δ, h₂]
    simp only [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, W]
    ring
  have ha : 16 * a = (2 : ℤ) ^ (m + 5) := by
    dsimp [a]
    ring
  refine ⟨W, ?_, ?_⟩
  · have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
    have hab : IsCoprime (16 * a) b := by
      rw [ha]
      exact h23.pow
    have hs : IsCoprime (16 * a + b) (16 * a * b) := by
      apply IsCoprime.mul_right
      · simpa only [mul_one] using hab.symm.mul_add_left_left 1
      · simpa only [mul_one] using hab.add_mul_left_left 1
    rw [hc, hΔ]
    apply IsCoprime.pow_right
    apply IsCoprime.mul_right
    · rw [mul_assoc 16 a b, IsCoprime.sub_mul_right_left_iff]
      exact (hs.of_mul_right_left.of_mul_right_right.mul_right hs.of_mul_right_right).pow_left
    · rw [sq, IsCoprime.mul_sub_left_left_iff]
      exact hs.symm
  · rw [hΔ, ha]
    refine Eq.trans (congrArg Int.natAbs ?_) (Int.natAbs_natCast _)
    simp only [a, b, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]

end GLNDensity

namespace GLNDensity

open OMA.S_mo_416864 Real Filter
open scoped Topology

lemma realize (D : ℕ → ℕ) (L r : ℝ) (hL : 0 < L)
    (hex : ∀ i, ∃ W : WeierstrassCurve ℤ, IsCoprime W.c₄ W.Δ ∧ W.Δ.natAbs = D i)
    (hd : ∀ i, 0 < D i)
    (hnum : Tendsto (fun i : ℕ => log (D i : ℝ) / i) atTop (𝓝 (L * r)))
    (hden : Tendsto (fun i : ℕ => log ((∏ p ∈ (D i).primeFactors, p : ℕ) : ℝ) / i)
      atTop (𝓝 L)) :
    r ∈ closure {x : ℝ | ∃ W : WeierstrassCurve ℤ, IsSemistableMinimalModel W ∧
      1 < semistableConductor W ∧ szpiroRatio W = x} := by
  have hx := hnum.div hden hL.ne'
  rw [mul_div_cancel_left₀ _ hL.ne'] at hx
  refine mem_closure_of_tendsto hx ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hden.eventually_const_lt hL] with i hi hi'
  obtain ⟨W, hc, hw⟩ := hex i
  have hiR : 0 < (i : ℝ) := by exact_mod_cast hi
  refine ⟨W, semi_of_coprime W (Int.natAbs_ne_zero.mp (hw.symm ▸ (hd i).ne')) hc, ?_, ?_⟩
  · rw [semistableConductor, hw, ← Nat.one_lt_cast (α := ℝ), ← Real.log_pos_iff (by positivity)]
    simpa using (lt_div_iff₀ hiR).mp hi'
  · rw [szpiroRatio, semistableConductor, hw, Pi.div_apply, div_div_div_cancel_right₀ hiR.ne']

lemma halve (s : ℕ) (hs : 0 < s) (ho : Odd s) :
    log ((∏ p ∈ (3 * s).primeFactors, p : ℕ) : ℝ) =
      log ((∏ p ∈ (6 * s).primeFactors, p : ℕ) : ℝ) - log 2 := by
  have h3 : Odd (3 : ℕ) := by decide
  have hn : 2 ∉ (3 * s).primeFactors :=
    fun h => (h3.mul ho).not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  have hp : 0 < ∏ p ∈ (3 * s).primeFactors, p :=
    Finset.prod_pos fun p h => (Nat.prime_of_mem_primeFactors h).pos
  rw [show 6 * s = 2 * (3 * s) by ring,
    Nat.primeFactors_mul (a := 2) (by decide) (by positivity), Nat.prime_two.primeFactors,
    Finset.singleton_union, Finset.prod_insert hn, Nat.cast_mul, Nat.cast_ofNat,
    log_mul (by norm_num) (by positivity)]
  ring

end GLNDensity

namespace GLNDensity

open Filter Real
open scoped Topology

lemma sum_log_add_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log (x + y) ≤ log 2 + max (log x) (log y) := by
  have hmax : 0 < max x y := hx.trans_le (le_max_left _ _)
  calc
    log (x + y) ≤ log (2 * max x y) := by
      apply log_le_log (add_pos hx hy)
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = log 2 + log (max x y) := log_mul (by norm_num) hmax.ne'
    _ ≤ _ := by
      apply add_le_add_right
      rcases le_total x y with h | h
      · rw [max_eq_right h]
        exact le_max_right _ _
      · rw [max_eq_left h]
        exact le_max_left _ _

lemma sum_log_pow_limit {q : ℕ → ℕ} {a : ℝ}
    (hq : Tendsto (fun i : ℕ => (q i : ℝ) / i) atTop (𝓝 a))
    (b : ℝ) (m n : ℕ) :
    Tendsto (fun i : ℕ => log (b ^ (m * q i + n)) / i) atTop
      (𝓝 ((m : ℝ) * a * log b)) := by
  have hn : Tendsto (fun i : ℕ => (n : ℝ) / i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (((hq.const_mul (m : ℝ)).add hn).mul_const (log b))
  rw [add_zero] at h
  refine h.congr fun i => ?_
  rw [log_pow, Nat.cast_add, Nat.cast_mul]
  ring

lemma sum_limits (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q : ℕ → ℕ, Tendsto (fun i : ℕ => (q i : ℝ) / i) atTop
      (𝓝 (6 * log 2 * t / (2 * log 3))) ∧
    Tendsto (fun i : ℕ => log ((2^(6*i+6) + 3^(2*q i+4) : ℕ) : ℝ) / i)
      atTop (𝓝 (6 * log 2)) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  let a := 6 * log 2 * t / (2 * log 3)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (by positivity) ht.1) (by positivity)
  let q : ℕ → ℕ := fun i => ⌊a * i⌋₊
  have hq : Tendsto (fun i : ℕ => (q i : ℝ) / i) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop
  refine ⟨q, hq, ?_⟩
  have hi : Tendsto (fun i : ℕ => (i : ℝ) / i) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (tendsto_nat_floor_div_atTop (R := ℝ)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hx := sum_log_pow_limit (q := fun i => i) hi 2 6 6
  have hy := sum_log_pow_limit hq 3 2 4
  norm_num only [Nat.cast_ofNat, mul_one] at hx hy
  have heq : 2 * a * log 3 = 6 * log 2 * t := by
    dsimp [a]
    field_simp
  rw [heq] at hy
  have hc : Tendsto (fun i : ℕ => log 2 / i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := hc.add (hx.max hy)
  rw [max_eq_left (mul_le_of_le_one_right (by positivity) ht.2), zero_add] at hu
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hx hu ?_ ?_
  · intro i
    exact div_le_div_of_nonneg_right
      (log_le_log (by positivity) (le_add_of_nonneg_right (by positivity))) (by positivity)
  · intro i
    dsimp only
    rw [max_div_div_right (by positivity : (0 : ℝ) ≤ i), ← add_div]
    exact div_le_div_of_nonneg_right (sum_log_add_le (by positivity) (by positivity))
      (by positivity)

end GLNDensity

namespace GLNDensity

open Filter Real
open scoped Topology

lemma rad_limit (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b →
    Nat.Coprime a b → a + b = c →
    (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε))
    (M N S : ℕ → ℕ) (hM : ∀ i, 0 < M i) (hN : ∀ i, 0 < N i)
    (hs : ∀ i, S i = 2 ^ M i + 3 ^ N i) (L : ℝ)
    (hl : Tendsto (fun i : ℕ => log (S i : ℝ) / i) atTop (𝓝 L)) :
    Tendsto (fun i : ℕ => log ((∏ p ∈ (6 * S i).primeFactors, p : ℕ) : ℝ) / i)
      atTop (𝓝 L) := by
  let R (i : ℕ) : ℝ := ((∏ p ∈ (6 * S i).primeFactors, p : ℕ) : ℝ)
  have hS (i : ℕ) : 0 < S i := by rw [hs]; positivity
  have hS' (i : ℕ) : 0 < (S i : ℝ) := by exact_mod_cast hS i
  have hR (i : ℕ) : 0 < R i := by
    unfold R
    exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd (6 * S i))
      (Nat.mul_pos (by decide) (hS i))
  change Tendsto (fun i : ℕ => log (R i) / i) atTop (𝓝 L)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have he : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) * a) atTop (𝓝 a) := by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).mul_const a
    obtain ⟨n, hn⟩ := (he.eventually_lt_const ha).exists
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by unfold ε; positivity
    have ha' : (1 + ε) * a < L := hn
    obtain ⟨K, hK, habc⟩ := h ε hε
    have hlim := hl.sub (tendsto_natCast_atTop_atTop.const_div_atTop (log K))
    rw [sub_zero] at hlim
    filter_upwards [hlim.eventually_const_lt ha'] with i hi
    have hp : (2 ^ M i * 3 ^ N i * S i).primeFactors = (6 * S i).primeFactors := by
      rw [Nat.primeFactors_mul (by positivity) (hS i).ne',
        Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_pow 2 (hM i).ne', Nat.primeFactors_pow 3 (hN i).ne',
        Nat.primeFactors_mul (by decide : 6 ≠ 0) (hS i).ne']
      rw [← Nat.primeFactors_mul (by decide : 2 ≠ 0) (by decide : 3 ≠ 0)]
    have hb := habc (2 ^ M i) (3 ^ N i) (S i) (by positivity) (by positivity)
      (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)) (hs i).symm
    rw [hp] at hb
    change (S i : ℝ) ≤ K * R i ^ (1 + ε) at hb
    have hb' := log_le_log (hS' i) hb
    rw [log_mul hK.ne' (Real.rpow_pos_of_pos (hR i) _).ne', log_rpow (hR i)] at hb'
    apply (mul_lt_mul_iff_right₀ (show 0 < 1 + ε by positivity)).mp
    refine lt_of_lt_of_le hi ?_
    rw [← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.2 hb') (Nat.cast_nonneg i)
  · intro b hb
    have hlim := (tendsto_natCast_atTop_atTop.const_div_atTop (log 6)).add hl
    rw [zero_add] at hlim
    filter_upwards [hlim.eventually_lt_const hb] with i hi
    have hub : R i ≤ 6 * (S i : ℝ) := by
      unfold R
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 6) (hS i))
        (Nat.prod_primeFactors_dvd (6 * S i))
    have hub' := log_le_log (hR i) hub
    rw [log_mul (by norm_num) (hS' i).ne'] at hub'
    refine lt_of_le_of_lt ?_ hi
    rw [← add_div]
    exact div_le_div_of_nonneg_right hub' (Nat.cast_nonneg i)

end GLNDensity

namespace GLNDensity
open OMA.S_mo_416864 Filter Real
open scoped Topology

lemma interpolate
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
        (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) (hr : r = 1 + 3*t ∨ r = 4 + 2*t) :
    r ∈ closure {x : ℝ | ∃ W : WeierstrassCurve ℤ, IsSemistableMinimalModel W ∧
      1 < semistableConductor W ∧ szpiroRatio W = x} := by
  obtain ⟨q, hq, hl⟩ := sum_limits t ht
  let S (i : ℕ) := 2^(6*i+6) + 3^(2*q i+4)
  have hs (i) : 0 < S i := by unfold S; positivity
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have hR := rad_limit h (fun i => 6*i+6) (fun i => 2*q i+4) S (fun _ => by omega)
    (fun _ => by omega) (fun _ => rfl) _ hl
  change Tendsto (fun i : ℕ => log (S i : ℝ) / i) atTop (𝓝 (6 * log 2)) at hl
  have hz (x : ℝ) : Tendsto (fun i : ℕ => x / (i : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  -- Normalize the variable exponent in base 3 to the scale set by the power of 2.
  have hq' : Tendsto (fun i : ℕ => (q i : ℝ) / i * (2 * log 3))
      atTop (𝓝 (6 * log 2 * t)) := by
    simpa only [div_mul_cancel₀ _ (show 2 * log 3 ≠ 0 by positivity)] using
      hq.mul_const (2 * log 3)
  rcases hr with rfl | rfl
  · refine realize (fun i => 3^(3*(2*q i+1)) * S i) (6 * log 2) _ (by positivity) ?_
      (fun i => mul_pos (by positivity) (hs i)) ?_ ?_
    · intro i
      have e := lower (2*i+1) (2*q i)
      rw [show 3 * (2*i+1+1) = 6*i+6 by omega] at e
      exact e
    · have hlim := ((hq'.const_mul 3).add (hz (3 * log 3))).add hl
      rw [show 3 * (6 * log 2 * t) + 0 + 6 * log 2 = 6 * log 2 * (1+3*t) by ring] at hlim
      refine hlim.congr' (Eventually.of_forall fun i => ?_)
      have hp : 0 < (S i : ℝ) := by exact_mod_cast hs i
      push_cast
      rw [log_mul (by positivity) hp.ne', log_pow]
      push_cast
      ring
    · have hlim := hR.sub (hz (log 2))
      rw [sub_zero] at hlim
      refine hlim.congr' (Eventually.of_forall fun i => ?_)
      have ho : Odd (S i) :=
        (even_two.pow_of_ne_zero (by omega)).add_odd ((show Odd (3 : ℕ) by decide).pow)
      have he : (3^(3*(2*q i+1)) * S i).primeFactors = (3 * S i).primeFactors := by
        rw [Nat.primeFactors_mul (by positivity) (hs i).ne',
          Nat.primeFactors_pow 3 (by omega), Nat.primeFactors_mul (by decide) (hs i).ne']
      simp only [he, halve _ (hs i) ho, sub_div]
  · refine realize (fun i => (2^(6*i+2) * 3^(2*q i+4) * S i)^2) (6 * log 2) _
      (by positivity) ?_ (fun i => pow_pos (mul_pos (by positivity) (hs i)) _) ?_ ?_
    · intro i
      have e := upper (6*i+1) (q i+1)
      rw [show 2 * (q i+1+1) = 2*q i+4 by omega] at e
      exact e
    · have hlim := (((tendsto_const_nhds (x := 6 * log 2)).add hq').add
        (hz (2 * log 2 + 4 * log 3)) |>.add hl).const_mul 2
      rw [show 2 * (6 * log 2 + 6 * log 2 * t + 0 + 6 * log 2) =
        6 * log 2 * (4 + 2*t) by ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with i hi
      have hi' : (i : ℝ) ≠ 0 := by positivity
      have hp : 0 < (S i : ℝ) := by exact_mod_cast hs i
      push_cast
      rw [log_pow, log_mul (by positivity) hp.ne', log_mul (by positivity) (by positivity),
        log_pow, log_pow]
      push_cast
      field_simp
      ring
    · refine hR.congr' (Eventually.of_forall fun i => ?_)
      have he : ((2^(6*i+2) * 3^(2*q i+4) * S i)^2).primeFactors = (6 * S i).primeFactors := by
        rw [Nat.primeFactors_pow _ (by decide),
          Nat.primeFactors_mul (by positivity) (hs i).ne',
          Nat.primeFactors_mul (by positivity) (by positivity),
          Nat.primeFactors_pow 2 (by omega), Nat.primeFactors_pow 3 (by omega),
          Nat.primeFactors_mul (by decide) (hs i).ne']
        rw [← Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) (by decide : (3 : ℕ) ≠ 0)]
      simp only [he]

lemma of_abc
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
        (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)) :
    Set.Icc (1 : ℝ) 6 ⊆ closure {x : ℝ | ∃ W : WeierstrassCurve ℤ,
      IsSemistableMinimalModel W ∧ 1 < semistableConductor W ∧ szpiroRatio W = x} := by
  rintro r ⟨h1, h6⟩
  rcases le_total r 4 with h4 | h4
  · exact interpolate h ((r-1)/3) ⟨by linarith, by linarith⟩ r (Or.inl (by ring))
  · exact interpolate h ((r-4)/2) ⟨by linarith, by linarith⟩ r (Or.inr (by ring))

end GLNDensity

namespace OMA.R_mo_416864_R1

def H1 : Prop :=
  ¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in Filter.atTop,
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (f g h k : ∀ i, Fin (2 ^ w) → Fin (2 ^ u i) → Fin (2 ^ v i) → ℤ),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, u i + v i ≤ w) ∧
      (∀ i, |e i| ≤ (C * w : ℕ) ∧
        (∀ x a b, |f i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |g i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |h i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |k i x a b| ≤ 2 ^ (C * w))) ∧
      ∀ x y z t : Fin (2 ^ w), ∃ n : ℤ,
        |(if x = z ∧ y = t then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ e i * ↑(∑ a, ∑ b, ∑ c, ∑ d,
             f i x a d * g i y a c * h i z b c * k i t b d))
         - 2 ^ (A * w) * n| ≤ (2 ^ (A * w))⁻¹

def H2 : Prop :=
  (¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in Filter.atTop,
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (f g h k : ∀ i, Fin (2 ^ w) → Fin (2 ^ u i) → Fin (2 ^ v i) → ℤ),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, u i + v i ≤ w) ∧
      (∀ i, |e i| ≤ (C * w : ℕ) ∧
        (∀ x a b, |f i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |g i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |h i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |k i x a b| ≤ 2 ^ (C * w))) ∧
      ∀ x y z t : Fin (2 ^ w), ∃ n : ℤ,
        |(if x = z ∧ y = t then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ e i * ↑(∑ a, ∑ b, ∑ c, ∑ d,
             f i x a d * g i y a c * h i z b c * k i t b d))
         - 2 ^ (A * w) * n| ≤ (2 ^ (A * w))⁻¹) →
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → type_of% @OMA.S_mo_416864.main := by
  intro obstruction implication
  exact GLNDensity.of_abc (implication obstruction)

end OMA.R_mo_416864_R1
