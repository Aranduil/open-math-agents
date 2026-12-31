import OMAStatements.S_mo_445506_c2

namespace OMA.P_mo_445506_c2

open OMA.S_mo_445506_c2

private lemma rat_dense_Ioo {a b : ℝ} (hab : a < b) : ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b :=
  exists_rat_btwn hab

private lemma mem_setZ_inv_nat (m : ℕ) (hm : 1 ≤ m) : (1 / (m : ℝ)) ∈ setZ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hp_pos : (0 : ℝ) < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have hmem_pt : ∀ r : ℚ, 0 < r → r < 1 →
      ((r ^ m, (1 - r) ^ m) : ℚ × ℚ) ∈ ratCurve (1 / (m : ℝ)) := fun r hr0 hr1 => by
    refine ⟨pow_pos hr0 m, pow_lt_one₀ hr0.le hr1 (by omega),
      pow_pos (by linarith) m, pow_lt_one₀ (by linarith) (by linarith) (by omega), ?_⟩
    push_cast
    have h1 : (((r : ℝ) ^ m) ^ (1 / (m : ℝ))) = (r : ℝ) := by
      rw [← Real.rpow_natCast (r : ℝ), ← Real.rpow_mul (by exact_mod_cast hr0.le),
          mul_one_div_cancel hm_pos.ne', Real.rpow_one]
    have h2 : (((1 - (r : ℝ)) ^ m) ^ (1 / (m : ℝ))) = 1 - (r : ℝ) := by
      rw [← Real.rpow_natCast (1 - (r : ℝ)),
          ← Real.rpow_mul (by
            have h1' : (r : ℝ) < 1 := by exact_mod_cast hr1
            exact sub_nonneg.mpr h1'.le),
          mul_one_div_cancel hm_pos.ne', Real.rpow_one]
    rw [h1, h2]; ring
  have hinf : (ratCurve (1 / (m : ℝ))).Infinite := by
    let f : ℕ → ℚ × ℚ := fun k =>
      let r : ℚ := 1 / ((k : ℚ) + 2)
      (r ^ m, (1 - r) ^ m)
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      have h1 : ((1 / ((k₁ : ℚ) + 2)) ^ m : ℚ) = (1 / ((k₂ : ℚ) + 2)) ^ m := congrArg Prod.fst heq
      have hpos1 : (0 : ℚ) ≤ 1 / ((k₁ : ℚ) + 2) := by positivity
      have hpos2 : (0 : ℚ) ≤ 1 / ((k₂ : ℚ) + 2) := by positivity
      have hr : (1 / ((k₁ : ℚ) + 2)) = 1 / ((k₂ : ℚ) + 2) :=
        (pow_left_inj₀ hpos1 hpos2 (by omega : m ≠ 0)).mp h1
      have hden : (k₁ : ℚ) + 2 = (k₂ : ℚ) + 2 := by
        have h1' : (k₁ : ℚ) + 2 ≠ 0 := by positivity
        have h2' : (k₂ : ℚ) + 2 ≠ 0 := by positivity
        field_simp [h1', h2'] at hr; exact hr.symm
      exact_mod_cast (by linarith : (k₁ : ℚ) = (k₂ : ℚ))
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro _ ⟨k, rfl⟩
    refine hmem_pt (1 / ((k : ℚ) + 2)) (by positivity) ?_
    rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℚ) k]
  have hdense : realCurve (1 / (m : ℝ)) ⊆ closure (ratCurveR (1 / (m : ℝ))) := by
    rintro ⟨x, y⟩ ⟨hx0, hx1, hy0, hy1, hxy⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let φ : ℝ → ℝ × ℝ := fun t => (t ^ m, (1 - t) ^ m)
    have hφ_cont : Continuous φ := (continuous_pow m).prodMk ((continuous_const.sub continuous_id).pow m)
    set t₀ := x ^ (1 / (m : ℝ))
    have ht0 : 0 < t₀ := Real.rpow_pos_of_pos hx0 _
    have ht1 : t₀ < 1 := Real.rpow_lt_one hx0.le hx1 hp_pos
    have hφ0 : φ t₀ = (x, y) := by
      apply Prod.ext
      · dsimp [φ, t₀]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      · dsimp [φ, t₀]
        have hy_eq : 1 - t₀ = y ^ (1 / (m : ℝ)) := by linarith
        rw [hy_eq, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    have hcont_at : ContinuousAt φ t₀ := hφ_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨δ, hδ, hmap⟩ := hcont_at ε hε
    have hlo : max 0 (t₀ - δ) < t₀ := max_lt ht0 (by linarith)
    have hhi : t₀ < min 1 (t₀ + δ) := lt_min ht1 (by linarith)
    obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn (hlo.trans hhi)
    have hr0 : (0 : ℚ) < r := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hr_lo
    have hr1 : r < 1 := by exact_mod_cast lt_of_lt_of_le hr_hi (min_le_left _ _)
    have hdist : dist (r : ℝ) t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [lt_of_le_of_lt (le_max_right 0 (t₀ - δ)) hr_lo]
      · linarith [lt_of_lt_of_le hr_hi (min_le_right 1 (t₀ + δ))]
    refine ⟨φ (r : ℝ), ⟨((r ^ m, (1 - r) ^ m) : ℚ × ℚ), hmem_pt r hr0 hr1, by simp [φ]⟩, ?_⟩
    rw [← hφ0, dist_comm]
    exact hmap hdist
  exact ⟨hp_pos, hinf, hdense⟩

private lemma mem_setZ_two_div_nat (m : ℕ) (hm : 1 ≤ m) : (2 / (m : ℝ)) ∈ setZ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hp_pos : (0 : ℝ) < 2 / (m : ℝ) := div_pos (by norm_num) hm_pos
  let uOf : ℚ → ℚ := fun t => (1 - t ^ 2) / (1 + t ^ 2)
  let vOf : ℚ → ℚ := fun t => 2 * t / (1 + t ^ 2)
  have hmem_pt : ∀ t : ℚ, 0 < t → t < 1 →
      ((uOf t ^ m, vOf t ^ m) : ℚ × ℚ) ∈ ratCurve (2 / (m : ℝ)) := fun t ht0 ht1 => by
    have hden : (0 : ℚ) < 1 + t ^ 2 := by positivity
    have hu0 : 0 < uOf t := div_pos (by nlinarith) hden
    have hu1 : uOf t < 1 := by rw [div_lt_one hden]; nlinarith
    have hv0 : 0 < vOf t := div_pos (by linarith) hden
    have hv1 : vOf t < 1 := by rw [div_lt_one hden]; nlinarith [sq_nonneg (1 - t)]
    refine ⟨pow_pos hu0 m, pow_lt_one₀ hu0.le hu1 (by omega),
      pow_pos hv0 m, pow_lt_one₀ hv0.le hv1 (by omega), ?_⟩
    push_cast
    have h1 : (((uOf t : ℝ) ^ m) ^ (2 / (m : ℝ))) = (uOf t : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (uOf t : ℝ), ← Real.rpow_mul (by exact_mod_cast hu0.le),
          show (m : ℝ) * (2 / (m : ℝ)) = (2 : ℝ) by field_simp [hm_pos.ne'],
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 : (((vOf t : ℝ) ^ m) ^ (2 / (m : ℝ))) = (vOf t : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (vOf t : ℝ), ← Real.rpow_mul (by exact_mod_cast hv0.le),
          show (m : ℝ) * (2 / (m : ℝ)) = (2 : ℝ) by field_simp [hm_pos.ne'],
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h1, h2]
    dsimp [uOf, vOf]; push_cast
    have hd : (1 : ℝ) + (t : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hd]; ring
  have hinf : (ratCurve (2 / (m : ℝ))).Infinite := by
    let f : ℕ → ℚ × ℚ := fun k =>
      let t : ℚ := 1 / ((k : ℚ) + 2)
      (uOf t ^ m, vOf t ^ m)
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      set t₁ : ℚ := 1 / ((k₁ : ℚ) + 2)
      set t₂ : ℚ := 1 / ((k₂ : ℚ) + 2)
      have ht1_0 : 0 < t₁ := by positivity
      have ht1_1 : t₁ < 1 := by dsimp [t₁]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℚ) k₁]
      have ht2_0 : 0 < t₂ := by positivity
      have ht2_1 : t₂ < 1 := by dsimp [t₂]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℚ) k₂]
      have h1 : uOf t₁ ^ m = uOf t₂ ^ m := congrArg Prod.fst heq
      have hu1_0 : 0 ≤ uOf t₁ := (div_pos (by nlinarith) (by positivity)).le
      have hu2_0 : 0 ≤ uOf t₂ := (div_pos (by nlinarith) (by positivity)).le
      have hu_eq : uOf t₁ = uOf t₂ := (pow_left_inj₀ hu1_0 hu2_0 (by omega : m ≠ 0)).mp h1
      dsimp [uOf] at hu_eq
      have hd1 : (1 : ℚ) + t₁ ^ 2 ≠ 0 := by positivity
      have hd2 : (1 : ℚ) + t₂ ^ 2 ≠ 0 := by positivity
      field_simp [hd1, hd2] at hu_eq
      have ht_sq : t₁ ^ 2 = t₂ ^ 2 := by nlinarith
      have ht_eq : t₁ = t₂ := by nlinarith
      dsimp [t₁, t₂] at ht_eq
      have hk1 : (k₁ : ℚ) + 2 ≠ 0 := by positivity
      have hk2 : (k₂ : ℚ) + 2 ≠ 0 := by positivity
      field_simp [hk1, hk2] at ht_eq
      exact_mod_cast (by linarith : (k₁ : ℚ) = (k₂ : ℚ))
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro _ ⟨k, rfl⟩
    refine hmem_pt (1 / ((k : ℚ) + 2)) (by positivity) ?_
    rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℚ) k]
  have hdense : realCurve (2 / (m : ℝ)) ⊆ closure (ratCurveR (2 / (m : ℝ))) := by
    rintro ⟨x, y⟩ ⟨hx0, hx1, hy0, hy1, hxy⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let φ : ℝ → ℝ × ℝ := fun t => (((1 - t ^ 2) / (1 + t ^ 2)) ^ m, (2 * t / (1 + t ^ 2)) ^ m)
    have hden_ne : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
    have hφ_cont : Continuous φ :=
      (((continuous_const.sub (continuous_pow 2)).div
          (continuous_const.add (continuous_pow 2)) hden_ne).pow m).prodMk
        (((continuous_const.mul continuous_id).div
          (continuous_const.add (continuous_pow 2)) hden_ne).pow m)
    set a := x ^ (1 / (m : ℝ))
    set b := y ^ (1 / (m : ℝ))
    have ha0 : 0 < a := Real.rpow_pos_of_pos hx0 _
    have ha1 : a < 1 := Real.rpow_lt_one hx0.le hx1 (div_pos one_pos hm_pos)
    have hb0 : 0 < b := Real.rpow_pos_of_pos hy0 _
    have hb1 : b < 1 := Real.rpow_lt_one hy0.le hy1 (div_pos one_pos hm_pos)
    have ha2 : a ^ 2 = x ^ (2 / (m : ℝ)) := by
      rw [← Real.rpow_natCast a, ← Real.rpow_mul hx0.le,
          show 1 / (m : ℝ) * (2 : ℕ) = 2 / (m : ℝ) by push_cast; ring]
    have hb2 : b ^ 2 = y ^ (2 / (m : ℝ)) := by
      rw [← Real.rpow_natCast b, ← Real.rpow_mul hy0.le,
          show 1 / (m : ℝ) * (2 : ℕ) = 2 / (m : ℝ) by push_cast; ring]
    have hab : a ^ 2 + b ^ 2 = 1 := by rw [ha2, hb2, hxy]
    set t₀ := b / (1 + a)
    have ht0 : 0 < t₀ := div_pos hb0 (by linarith)
    have ht1 : t₀ < 1 := by
      rw [div_lt_one (by linarith)]
      nlinarith
    have hu0_eq : (1 - t₀ ^ 2) / (1 + t₀ ^ 2) = a := by
      dsimp [t₀]
      have h1a : 1 + a ≠ 0 := by linarith
      field_simp [h1a]
      nlinarith
    have hv0_eq : 2 * t₀ / (1 + t₀ ^ 2) = b := by
      dsimp [t₀]
      have h1a : 1 + a ≠ 0 := by linarith
      field_simp [h1a]
      nlinarith
    have hφ0 : φ t₀ = (x, y) := by
      apply Prod.ext
      · dsimp [φ]; rw [hu0_eq]; dsimp [a]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      · dsimp [φ]; rw [hv0_eq]; dsimp [b]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    have hcont_at : ContinuousAt φ t₀ := hφ_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨δ, hδ, hmap⟩ := hcont_at ε hε
    have hlo : max 0 (t₀ - δ) < t₀ := max_lt ht0 (by linarith)
    have hhi : t₀ < min 1 (t₀ + δ) := lt_min ht1 (by linarith)
    obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn (hlo.trans hhi)
    have hr0 : (0 : ℚ) < r := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hr_lo
    have hr1 : r < 1 := by exact_mod_cast lt_of_lt_of_le hr_hi (min_le_left _ _)
    have hdist : dist (r : ℝ) t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [lt_of_le_of_lt (le_max_right 0 (t₀ - δ)) hr_lo]
      · linarith [lt_of_lt_of_le hr_hi (min_le_right 1 (t₀ + δ))]
    refine ⟨φ (r : ℝ), ⟨((uOf r ^ m, vOf r ^ m) : ℚ × ℚ), hmem_pt r hr0 hr1, by simp [φ, uOf, vOf]⟩, ?_⟩
    rw [← hφ0, dist_comm]
    exact hmap hdist
  exact ⟨hp_pos, hinf, hdense⟩

private lemma zero_mem_closures :
    (0 : ℝ) ∈ closure setZ ∧ (0 : ℝ) ∈ closure setY ∧ (0 : ℝ) ∈ closure setX := by
  have hZ : (0 : ℝ) ∈ closure setZ := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm1 : 1 ≤ m := by
      have : (0 : ℝ) < m := lt_trans (div_pos one_pos hε) hm
      have : 0 < m := by exact_mod_cast this
      omega
    refine ⟨1 / (m : ℝ), mem_setZ_inv_nat m hm1, ?_⟩
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [div_lt_iff₀ hm_pos]
    have := (div_lt_iff₀ hε).mp hm
    linarith
  have hZY : setZ ⊆ setY := fun p hp => ⟨hp.1, hp.2.1⟩
  have hYX : setY ⊆ setX := fun p hp => ⟨hp.1, hp.2.nonempty⟩
  exact ⟨hZ, closure_mono hZY hZ, closure_mono (hZY.trans hYX) hZ⟩

private lemma setX_countable : setX.Countable := by
  have hinj : ∀ (q : ℚ × ℚ) (p₁ p₂ : ℝ),
      0 < q.1 → q.1 < 1 → 0 < q.2 → q.2 < 1 →
      (q.1 : ℝ) ^ p₁ + (q.2 : ℝ) ^ p₁ = 1 →
      (q.1 : ℝ) ^ p₂ + (q.2 : ℝ) ^ p₂ = 1 → p₁ = p₂ := by
    intro q p₁ p₂ h10 h11 h20 h21 he1 he2
    have hq1_0 : (0 : ℝ) < q.1 := by exact_mod_cast h10
    have hq1_1 : (q.1 : ℝ) < 1 := by exact_mod_cast h11
    have hq2_0 : (0 : ℝ) < q.2 := by exact_mod_cast h20
    have hq2_1 : (q.2 : ℝ) < 1 := by exact_mod_cast h21
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha : (q.1 : ℝ) ^ p₂ < (q.1 : ℝ) ^ p₁ := Real.rpow_lt_rpow_of_exponent_gt hq1_0 hq1_1 hlt
      have hb : (q.2 : ℝ) ^ p₂ < (q.2 : ℝ) ^ p₁ := Real.rpow_lt_rpow_of_exponent_gt hq2_0 hq2_1 hlt
      linarith
    · have ha : (q.1 : ℝ) ^ p₁ < (q.1 : ℝ) ^ p₂ := Real.rpow_lt_rpow_of_exponent_gt hq1_0 hq1_1 hgt
      have hb : (q.2 : ℝ) ^ p₁ < (q.2 : ℝ) ^ p₂ := Real.rpow_lt_rpow_of_exponent_gt hq2_0 hq2_1 hgt
      linarith
  let pick : setX → ℚ × ℚ := fun p => Classical.choose p.property.2
  have hpick_inj : Function.Injective pick := by
    intro p₁ p₂ hq
    have h1 := Classical.choose_spec p₁.property.2
    have h2 := Classical.choose_spec p₂.property.2
    rw [show Classical.choose p₁.property.2 = Classical.choose p₂.property.2 from hq] at h1
    exact Subtype.ext (hinj _ _ _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2 h2.2.2.2.2)
  have : Countable setX := hpick_inj.countable
  exact Set.countable_coe_iff.mp inferInstance

private lemma setZ_infinite : setZ.Infinite := by
  let f : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ h
    dsimp [f] at h
    have h1 : (m₁ : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m₂ : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h1, h2] at h
    exact_mod_cast (by linarith : (m₁ : ℝ) = (m₂ : ℝ))
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨m, rfl⟩
  have h := mem_setZ_inv_nat (m + 1) (Nat.succ_pos m)
  simpa [f] using h

private lemma setX_dense_Ioi : Set.Ioi (0 : ℝ) ⊆ closure setX := by
  intro p hp
  have hp_pos : 0 < p := hp
  rw [Metric.mem_closure_iff]
  intro ε hε
  let p_lo := max (p / 2) (p - ε / 2)
  let p_hi := p + ε / 2
  have hlo_pos : 0 < p_lo := lt_of_lt_of_le (half_pos hp_pos) (le_max_left _ _)
  have hlo_lt : p_lo < p := max_lt (by linarith) (by linarith)
  have hlt_hi : p < p_hi := by dsimp [p_hi]; linarith
  -- Choose q₁ ∈ (0, 1) rational with (1/2) < 1 - q₁^p < 1, actually any q₁ = 1/2 works?
  -- For q₁ = 1/2, we need q₂ with q₁^p_hi + q₂^p_hi < 1 < q₁^p_lo + q₂^p_lo!
  -- Wait: if q₁ = (1/2)^(1/p) approx, then q₁^p_hi < 1/2 < q₁^p_lo!
  let x₀ := (1 / 2 : ℝ) ^ (1 / p)
  have hx0_pos : 0 < x₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hx0_lt1 : x₀ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (div_pos one_pos hp_pos)
  have hlo_gt : (1 / 2 : ℝ) < x₀ ^ p_lo := by
    rw [show (1 / 2 : ℝ) = x₀ ^ p by
      dsimp [x₀]; rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp_pos.ne', Real.rpow_one]]
    exact Real.rpow_lt_rpow_of_exponent_gt hx0_pos hx0_lt1 hlo_lt
  have hhi_lt : x₀ ^ p_hi < (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) = x₀ ^ p by
      dsimp [x₀]; rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp_pos.ne', Real.rpow_one]]
    exact Real.rpow_lt_rpow_of_exponent_gt hx0_pos hx0_lt1 hlt_hi
  have hc_lo : Continuous (fun t : ℝ => t ^ p_lo) := Real.continuous_rpow_const hlo_pos.le
  have hc_hi : Continuous (fun t : ℝ => t ^ p_hi) := Real.continuous_rpow_const (by linarith)
  have hnhd1 : {t : ℝ | 0 < t ∧ t < 1 ∧ (1 / 2 : ℝ) < t ^ p_lo ∧ t ^ p_hi < (1 / 2 : ℝ)} ∈ nhds x₀ := by
    have h1 : Set.Ioi (0 : ℝ) ∈ nhds x₀ := Ioi_mem_nhds hx0_pos
    have h2 : Set.Iio (1 : ℝ) ∈ nhds x₀ := Iio_mem_nhds hx0_lt1
    have h3 : (fun t : ℝ => t ^ p_lo) ⁻¹' Set.Ioi (1 / 2) ∈ nhds x₀ :=
      hc_lo.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hlo_gt)
    have h4 : (fun t : ℝ => t ^ p_hi) ⁻¹' Set.Iio (1 / 2) ∈ nhds x₀ :=
      hc_hi.continuousAt.preimage_mem_nhds (Iio_mem_nhds hhi_lt)
    filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
    exact ⟨ht1, ht2, ht3, ht4⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhd1
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (by linarith : x₀ - δ < x₀ + δ)
  have hq₁_mem : (q₁ : ℝ) ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨hq1_0, hq1_1, hq1_lo, hq1_hi⟩ := hball hq₁_mem
  obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (by linarith : x₀ - δ < x₀ + δ)
  have hq₂_mem : (q₂ : ℝ) ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨hq2_0, hq2_1, hq2_lo, hq2_hi⟩ := hball hq₂_mem
  let g : ℝ → ℝ := fun r => (q₁ : ℝ) ^ r + (q₂ : ℝ) ^ r
  have hg_cont : ContinuousOn g (Set.Icc p_lo p_hi) :=
    ((continuous_const.rpow continuous_id fun _ => Or.inl hq1_0.ne').add
      (continuous_const.rpow continuous_id fun _ => Or.inl hq2_0.ne')).continuousOn
  have hg_lo : 1 < g p_lo := by dsimp [g]; linarith
  have hg_hi : g p_hi < 1 := by dsimp [g]; linarith
  have h1_mem : (1 : ℝ) ∈ Set.Icc (g p_hi) (g p_lo) := ⟨hg_hi.le, hg_lo.le⟩
  obtain ⟨p', hp'_mem, hp'_eq⟩ := intermediate_value_Icc' (by linarith : p_lo ≤ p_hi) hg_cont h1_mem
  have hp'_pos : 0 < p' := lt_of_lt_of_le hlo_pos hp'_mem.1
  have hq_mem : (q₁, q₂) ∈ ratCurve p' :=
    ⟨by exact_mod_cast hq1_0, by exact_mod_cast hq1_1,
     by exact_mod_cast hq2_0, by exact_mod_cast hq2_1, hp'_eq⟩
  refine ⟨p', ⟨hp'_pos, ⟨(q₁, q₂), hq_mem⟩⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 : p - ε / 2 ≤ p' := le_trans (le_max_right _ _) hp'_mem.1
  have h2 : p' ≤ p + ε / 2 := hp'_mem.2
  constructor <;> linarith

private lemma setX_topo :
    Set.Ioi (0 : ℝ) ⊆ closure setX ∧ interior setX = ∅ ∧
      ¬ IsOpen setX ∧ ¬ (closure setX ∩ Set.Ioi 0 ⊆ setX) := by
  have hdense := setX_dense_Ioi
  have hcount := setX_countable
  have hunc_Ioo : ∀ a b : ℝ, a < b → ¬ (Set.Ioo a b).Countable := fun a b hab hc => by
    let φ : ℝ → Set.Ioo a b := fun t =>
      ⟨(a + b) / 2 + (b - a) / Real.pi * Real.arctan t, by
        have h1 := Real.neg_pi_div_two_lt_arctan t
        have h2 := Real.arctan_lt_pi_div_two t
        have hba : 0 < b - a := sub_pos.mpr hab
        have hmul1 : -(b - a) / 2 < (b - a) / Real.pi * Real.arctan t := by
          have := mul_lt_mul_of_pos_left h1 (div_pos hba Real.pi_pos)
          have heq : (b - a) / Real.pi * (-(Real.pi / 2)) = -(b - a) / 2 := by
            field_simp [Real.pi_ne_zero]
          linarith
        have hmul2 : (b - a) / Real.pi * Real.arctan t < (b - a) / 2 := by
          have := mul_lt_mul_of_pos_left h2 (div_pos hba Real.pi_pos)
          have heq : (b - a) / Real.pi * (Real.pi / 2) = (b - a) / 2 := by
            field_simp [Real.pi_ne_zero]
          linarith
        exact ⟨by linarith, by linarith⟩⟩
    have hφ_inj : Function.Injective φ := fun t₁ t₂ h => by
      have hval := congrArg Subtype.val h
      have hba : (b - a) / Real.pi ≠ 0 := div_ne_zero (sub_pos.mpr hab).ne' Real.pi_ne_zero
      have hat : Real.arctan t₁ = Real.arctan t₂ := mul_left_cancel₀ hba (by linarith)
      exact Real.arctan_strictMono.injective hat
    have : Countable (Set.Ioo a b) := Set.countable_coe_iff.mpr hc
    have : Countable ℝ := hφ_inj.countable
    exact not_countable this
  have hint : interior setX = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    have hsub : Set.Ioo (x - ε) (x + ε) ⊆ setX := fun y hy =>
      interior_subset (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]))
    exact hunc_Ioo (x - ε) (x + ε) (by linarith) (hcount.mono hsub)
  have hnot_open : ¬ IsOpen setX := fun hopen => by
    have heq : setX = ∅ := by rw [← hopen.interior_eq, hint]
    have hmem : (1 : ℝ) ∈ setX := ⟨one_pos, by simpa using (mem_setZ_inv_nat 1 le_rfl).2.1.nonempty⟩
    rw [heq] at hmem; exact hmem
  have hnot_closed : ¬ (closure setX ∩ Set.Ioi 0 ⊆ setX) := fun hsub => by
    have hIoi : Set.Ioi (0 : ℝ) ⊆ setX := fun x hx => hsub ⟨hdense hx, hx⟩
    exact hunc_Ioo 0 1 one_pos (hcount.mono (fun x hx => hIoi hx.1))
  exact ⟨hdense, hint, hnot_open, hnot_closed⟩

private lemma not_mem_setX_mul_3_or_4 (n : ℕ) (hdvd : 3 ∣ n ∨ 4 ∣ n) (hn : 0 < n) :
    (n : ℝ) ∉ setX := by
  rintro ⟨_, ⟨⟨q₁, q₂⟩, hq1_0, hq1_1, hq2_0, hq2_1, heq⟩⟩
  have hr : q₁ ^ n + q₂ ^ n = 1 := by
    have h1 : (q₁ : ℝ) ^ (n : ℝ) = (q₁ : ℝ) ^ n := Real.rpow_natCast _ _
    have h2 : (q₂ : ℝ) ^ (n : ℝ) = (q₂ : ℝ) ^ n := Real.rpow_natCast _ _
    rw [h1, h2] at heq
    exact_mod_cast heq
  let a : ℤ := q₁.num * (q₂.den : ℤ)
  let b : ℤ := q₂.num * (q₁.den : ℤ)
  let c : ℤ := (q₁.den : ℤ) * (q₂.den : ℤ)
  have ha0 : a ≠ 0 := mul_ne_zero (Rat.num_pos.mpr hq1_0).ne' (by exact_mod_cast q₂.pos.ne')
  have hb0 : b ≠ 0 := mul_ne_zero (Rat.num_pos.mpr hq2_0).ne' (by exact_mod_cast q₁.pos.ne')
  have hc0 : c ≠ 0 := mul_ne_zero (by exact_mod_cast q₁.pos.ne') (by exact_mod_cast q₂.pos.ne')
  have habc : a ^ n + b ^ n = c ^ n := by
    have hq1_eq : (q₁ : ℚ) = (a : ℚ) / (c : ℚ) := by
      dsimp [a, c]; push_cast
      rw [mul_div_mul_right _ _ (by exact_mod_cast q₂.pos.ne' : (q₂.den : ℚ) ≠ 0)]
      exact q₁.num_div_den.symm
    have hq2_eq : (q₂ : ℚ) = (b : ℚ) / (c : ℚ) := by
      dsimp [b, c]; push_cast
      rw [mul_comm (q₁.den : ℚ) (q₂.den : ℚ),
          mul_div_mul_right _ _ (by exact_mod_cast q₁.pos.ne' : (q₁.den : ℚ) ≠ 0)]
      exact q₂.num_div_den.symm
    rw [hq1_eq, hq2_eq, div_pow, div_pow] at hr
    have hcQ : (c : ℚ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast hc0)
    have hQ : (a : ℚ) ^ n + (b : ℚ) ^ n = (c : ℚ) ^ n := by
      field_simp [hcQ] at hr; exact hr
    exact_mod_cast hQ
  have hflt : ¬ FermatLastTheoremFor n := fun hf =>
    (fermatLastTheoremFor_iff_int.mp hf) a b c ha0 hb0 hc0 habc
  rcases hdvd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : k ≠ 0 := by omega
    exact hflt (fermatLastTheoremThree.mono (by exact ⟨k, rfl⟩))
  · exact hflt (fermatLastTheoremFour.mono (by exact ⟨k, rfl⟩))

end OMA.P_mo_445506_c2

theorem OMA.solution : type_of% @OMA.S_mo_445506_c2.main :=
  ⟨fun m hm => ⟨OMA.P_mo_445506_c2.mem_setZ_inv_nat m hm,
      OMA.P_mo_445506_c2.mem_setZ_two_div_nat m hm⟩,
    OMA.P_mo_445506_c2.zero_mem_closures,
    ⟨fun _ hp => ⟨hp.1, hp.2.1⟩, fun _ hp => ⟨hp.1, hp.2.nonempty⟩⟩,
    ⟨OMA.P_mo_445506_c2.setX_countable,
      OMA.P_mo_445506_c2.setZ_infinite.mono (fun _ hp => ⟨hp.1, hp.2.1.nonempty⟩),
      OMA.P_mo_445506_c2.setZ_infinite.mono (fun _ hp => ⟨hp.1, hp.2.1⟩),
      OMA.P_mo_445506_c2.setZ_infinite⟩,
    OMA.P_mo_445506_c2.setX_topo,
    OMA.P_mo_445506_c2.not_mem_setX_mul_3_or_4,
    fun p hp => by
      rcases hp with rfl | rfl
      · simpa using (OMA.P_mo_445506_c2.mem_setZ_inv_nat 1 le_rfl).2.1
      · simpa using (OMA.P_mo_445506_c2.mem_setZ_two_div_nat 1 le_rfl).2.1⟩
