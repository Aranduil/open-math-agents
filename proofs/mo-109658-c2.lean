import OMAStatements.S_mo_109658_c2

namespace OMA.Proof_mo_109658_c2

open OMA.S_mo_109658_c2

/-! ### Elementary Calculus Helpers -/

private lemma hasDerivAt_of_eq {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (hab : a = b) :
    HasDerivAt f b x := hab ▸ h

private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have h0 : 0 ≤ (f b - f a) / (b - a) := hslope ▸ hnonneg c hc
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hsub : 0 ≤ f b - f a := by
      have := mul_nonneg h0 hba.le
      rwa [div_mul_cancel₀ _ hba.ne'] at this
    linarith

private lemma ge_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnonpos : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) : f b ≤ f a := by
  have h := le_of_hasDerivAt_nonneg (f := fun x => -f x) (f' := fun x => -f' x) hab
    hcont.neg (fun x hx => (hderiv x hx).neg) (fun x hx => neg_nonneg.mpr (hnonpos x hx))
  linarith

private lemma nonneg_of_second_deriv_nonneg {f f' f'' : ℝ → ℝ} {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc a b, 0 ≤ f'' x) :
    ∀ x ∈ Set.Icc a b, 0 ≤ f x := by
  have hcont_f : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hcont_f' : ContinuousOn f' (Set.Icc a b) :=
    fun x hx => (hf' x hx).continuousAt.continuousWithinAt
  have hf'_nonneg : ∀ y ∈ Set.Icc 0 b, 0 ≤ f' y := by
    intro y hy
    have := le_of_hasDerivAt_nonneg hy.1
      (hcont_f'.mono (Set.Icc_subset_Icc ha hy.2))
      (fun z hz => hf' z ⟨le_trans ha hz.1.le, le_trans hz.2.le hy.2⟩)
      (fun z hz => hf'' z ⟨le_trans ha hz.1.le, le_trans hz.2.le hy.2⟩)
    linarith
  have hf'_nonpos : ∀ y ∈ Set.Icc a 0, f' y ≤ 0 := by
    intro y hy
    have := le_of_hasDerivAt_nonneg hy.2
      (hcont_f'.mono (Set.Icc_subset_Icc hy.1 hb))
      (fun z hz => hf' z ⟨le_trans hy.1 hz.1.le, le_trans hz.2.le hb⟩)
      (fun z hz => hf'' z ⟨le_trans hy.1 hz.1.le, le_trans hz.2.le hb⟩)
    linarith
  intro x hx
  rcases le_total 0 x with hx0 | hx0
  · have := le_of_hasDerivAt_nonneg hx0
      (hcont_f.mono (Set.Icc_subset_Icc ha hx.2))
      (fun z hz => hf z ⟨le_trans ha hz.1.le, le_trans hz.2.le hx.2⟩)
      (fun z hz => hf'_nonneg z ⟨hz.1.le, le_trans hz.2.le hx.2⟩)
    linarith
  · have := ge_of_hasDerivAt_nonpos hx0
      (hcont_f.mono (Set.Icc_subset_Icc hx.1 hb))
      (fun z hz => hf z ⟨le_trans hx.1 hz.1.le, le_trans hz.2.le hb⟩)
      (fun z hz => hf'_nonpos z ⟨le_trans hx.1 hz.1.le, hz.2.le⟩)
    linarith

private lemma nonneg_of_concave_endpoints {f f' f'' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Ioo a b, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Ioo a b, f'' x ≤ 0) :
    ∀ x ∈ Set.Icc a b, 0 ≤ f x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact hfa
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · exact hfb
  by_contra hneg
  push Not at hneg
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' hax
    (hcont.mono (Set.Icc_subset_Icc le_rfl hxb.le))
    (fun z hz => hf z ⟨hz.1, lt_trans hz.2 hxb⟩)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f f' hxb
    (hcont.mono (Set.Icc_subset_Icc hax.le le_rfl))
    (fun z hz => hf z ⟨lt_trans hax hz.1, hz.2⟩)
  have hc₁_lt : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hf'c₁ : f' c₁ < 0 := by
    rw [hs₁]
    exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hax)
  have hf'c₂ : 0 < f' c₂ := by
    rw [hs₂]
    exact div_pos (by linarith) (sub_pos.mpr hxb)
  have hge : f' c₂ ≤ f' c₁ := ge_of_hasDerivAt_nonpos hc₁_lt.le
    (fun z hz => (hf' z ⟨lt_of_lt_of_le hc₁.1 hz.1, lt_of_le_of_lt hz.2 hc₂.2⟩).continuousAt.continuousWithinAt)
    (fun z hz => hf' z ⟨lt_trans hc₁.1 hz.1, lt_trans hz.2 hc₂.2⟩)
    (fun z hz => hf'' z ⟨lt_trans hc₁.1 hz.1, lt_trans hz.2 hc₂.2⟩)
  linarith

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  linarith

private lemma exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have h2 := two_lt_exp_one
  rw [Real.exp_neg]
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [inv_eq_one_div, div_lt_div_iff₀ he (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) two_lt_exp_one
  rwa [Real.log_exp] at h

private lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| - 1 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
  · rw [abs_of_nonpos hx, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx))]
    have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    have h2 : 0 ≤ Real.exp (-x) - 1 := sub_nonneg.mpr (Real.one_le_exp (neg_nonneg.mpr hx))
    have h3 : Real.exp x * (Real.exp (-x) - 1) ≤ 1 * (Real.exp (-x) - 1) :=
      mul_le_mul_of_nonneg_right h1 h2
    have h4 : Real.exp x * (Real.exp (-x) - 1) = 1 - Real.exp x := by
      rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith

/-! ### Part 1: Sharp Maximum, Reverse-KL Identity, Quadratic Plateau Bounds -/

private lemma quadratic_log_bounds {ε t : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (ht : |t| ≤ ε) :
    t ^ 2 / (2 * (1 + ε) ^ 2) ≤ t - Real.log (1 + t) ∧
    t - Real.log (1 + t) ≤ t ^ 2 / (2 * (1 - ε) ^ 2) := by
  have ht_mem : t ∈ Set.Icc (-ε) ε := abs_le.mp ht
  have h1s_pos : ∀ x ∈ Set.Icc (-ε) ε, 0 < 1 + x := fun x hx => by linarith [hx.1]
  have hlog_d : ∀ x ∈ Set.Icc (-ε) ε, HasDerivAt (fun s => s - Real.log (1 + s)) (1 - (1 + x)⁻¹) x := by
    intro x hx
    have h1 : HasDerivAt (fun s => 1 + s) 1 x := (hasDerivAt_id' x).const_add 1
    have h2 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + x)) x := h1.log (h1s_pos x hx).ne'
    exact hasDerivAt_of_eq ((hasDerivAt_id' x).fun_sub h2) (by rw [one_div])
  have hlog_dd : ∀ x ∈ Set.Icc (-ε) ε, HasDerivAt (fun s => 1 - (1 + s)⁻¹) ((1 + x) ^ 2)⁻¹ x := by
    intro x hx
    have h1 : HasDerivAt (fun s => 1 + s) 1 x := (hasDerivAt_id' x).const_add 1
    have h2 : HasDerivAt (fun s => (1 + s)⁻¹) (-1 / (1 + x) ^ 2) x := h1.fun_inv (h1s_pos x hx).ne'
    exact hasDerivAt_of_eq ((hasDerivAt_const x (1 : ℝ)).fun_sub h2) (by rw [← one_div]; ring)
  have hsq_d : ∀ (c : ℝ) (x : ℝ), HasDerivAt (fun s => s ^ 2 / (2 * c)) (x / c) x := by
    intro c x
    have h1 : HasDerivAt (fun s => s ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun s => s ^ 2 / (2 * c)) (2 * x / (2 * c)) x := h1.div_const (2 * c)
    convert h2 using 1
    by_cases hc : c = 0
    · simp [hc]
    · field_simp [hc]
  have hsq_dd : ∀ (c : ℝ) (x : ℝ), HasDerivAt (fun s => s / c) (1 / c) x := by
    intro c x
    simpa using (hasDerivAt_id x).div_const c
  constructor
  · have hpos : 0 < (1 + ε) ^ 2 := by positivity
    have h := nonneg_of_second_deriv_nonneg
      (f := fun s => s - Real.log (1 + s) - s ^ 2 / (2 * (1 + ε) ^ 2))
      (f' := fun s => 1 - (1 + s)⁻¹ - s / (1 + ε) ^ 2)
      (f'' := fun s => ((1 + s) ^ 2)⁻¹ - 1 / (1 + ε) ^ 2)
      (a := -ε) (b := ε) (by linarith) hε0
      (by simp) (by simp)
      (fun x hx => (hlog_d x hx).sub (hsq_d ((1 + ε) ^ 2) x))
      (fun x hx => (hlog_dd x hx).sub (hsq_dd ((1 + ε) ^ 2) x))
      (fun x hx => by
        have hxpos := h1s_pos x hx
        have hle : (1 + x) ^ 2 ≤ (1 + ε) ^ 2 := by nlinarith [hx.1, hx.2]
        rw [sub_nonneg, one_div]
        exact inv_anti₀ (sq_pos_of_pos hxpos) hle)
      t ht_mem
    linarith
  · have h1e : 0 < 1 - ε := by linarith
    have h := nonneg_of_second_deriv_nonneg
      (f := fun s => s ^ 2 / (2 * (1 - ε) ^ 2) - (s - Real.log (1 + s)))
      (f' := fun s => s / (1 - ε) ^ 2 - (1 - (1 + s)⁻¹))
      (f'' := fun s => 1 / (1 - ε) ^ 2 - ((1 + s) ^ 2)⁻¹)
      (a := -ε) (b := ε) (by linarith) hε0
      (by simp) (by simp)
      (fun x hx => (hsq_d ((1 - ε) ^ 2) x).sub (hlog_d x hx))
      (fun x hx => (hsq_dd ((1 - ε) ^ 2) x).sub (hlog_dd x hx))
      (fun x hx => by
        have hxpos := h1s_pos x hx
        have hle : (1 - ε) ^ 2 ≤ (1 + x) ^ 2 := by nlinarith [hx.1, hx.2]
        rw [sub_nonneg, one_div]
        exact inv_anti₀ (sq_pos_of_pos h1e) hle)
      t ht_mem
    linarith

private lemma part1 (n : ℕ) (hn : 1 ≤ n) (p : Fin n → ℝ) (hp : IsPosProb p) :
    negLogZ p ≤ -Real.log (n : ℝ) ∧
    (negLogZ p = -Real.log (n : ℝ) ↔ ∀ j, p j = 1 / (n : ℝ)) ∧
    (-Real.log (n : ℝ)) - negLogZ p =
      (1 / (n : ℝ)) * ∑ j, Real.log (1 / ((n : ℝ) * p j)) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 → (∀ j, |(n : ℝ) * p j - 1| ≤ ε) →
      (1 / (2 * (1 + ε) ^ 2)) * ((1 / (n : ℝ)) * ∑ j, ((n : ℝ) * p j - 1) ^ 2) ≤
        (-Real.log (n : ℝ)) - negLogZ p ∧
      (-Real.log (n : ℝ)) - negLogZ p ≤
        (1 / (2 * (1 - ε) ^ 2)) * ((1 / (n : ℝ)) * ∑ j, ((n : ℝ) * p j - 1) ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hrev : (-Real.log (n : ℝ)) - negLogZ p =
      (1 / (n : ℝ)) * ∑ j, Real.log (1 / ((n : ℝ) * p j)) := by
    have hterm : ∀ j : Fin n, Real.log (1 / ((n : ℝ) * p j)) = -Real.log (n : ℝ) - Real.log (p j) := by
      intro j
      rw [one_div, Real.log_inv, Real.log_mul hn_ne (hp.1 j).ne']
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, negLogZ]
    field_simp [hn_ne]
  have hsum_t : ∑ j : Fin n, ((n : ℝ) * p j - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hdiff_sum : (-Real.log (n : ℝ)) - negLogZ p =
      (1 / (n : ℝ)) * ∑ j : Fin n, (((n : ℝ) * p j - 1) - Real.log ((n : ℝ) * p j)) := by
    rw [hrev]
    congr 1
    rw [Finset.sum_sub_distrib, hsum_t, zero_sub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_div, Real.log_inv]
  have hterm_nonneg : ∀ j : Fin n, 0 ≤ ((n : ℝ) * p j - 1) - Real.log ((n : ℝ) * p j) := by
    intro j
    have hx : 0 < (n : ℝ) * p j := mul_pos hn_pos (hp.1 j)
    linarith [Real.log_le_sub_one_of_pos hx]
  have hle : negLogZ p ≤ -Real.log (n : ℝ) := by
    have h0 : 0 ≤ (-Real.log (n : ℝ)) - negLogZ p := by
      rw [hdiff_sum]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hterm_nonneg j)
    linarith
  have heq : negLogZ p = -Real.log (n : ℝ) ↔ ∀ j, p j = 1 / (n : ℝ) := by
    constructor
    · intro h
      have h0 : (1 / (n : ℝ)) * ∑ j : Fin n, (((n : ℝ) * p j - 1) - Real.log ((n : ℝ) * p j)) = 0 := by
        rw [← hdiff_sum, h, sub_self]
      have hsum0 : ∑ j : Fin n, (((n : ℝ) * p j - 1) - Real.log ((n : ℝ) * p j)) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (by positivity)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nonneg j)).mp hsum0
      intro j
      have hj := hall j (Finset.mem_univ j)
      have hnp : (n : ℝ) * p j = 1 := by
        by_contra hne
        have hlt := Real.log_lt_sub_one_of_pos (mul_pos hn_pos (hp.1 j)) hne
        linarith
      field_simp [hn_ne]
      linarith
    · intro hp_eq
      have hsum0 : ∑ j : Fin n, (((n : ℝ) * p j - 1) - Real.log ((n : ℝ) * p j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnp : (n : ℝ) * p j = 1 := by rw [hp_eq j]; field_simp [hn_ne]
        rw [hnp, Real.log_one, sub_self, sub_zero]
      have h0 : (-Real.log (n : ℝ)) - negLogZ p = 0 := by rw [hdiff_sum, hsum0, mul_zero]
      linarith
  refine ⟨hle, heq, hrev, ?_⟩
  intro ε hε0 hε1 hbd
  have hdiff_t : (-Real.log (n : ℝ)) - negLogZ p =
      (1 / (n : ℝ)) * ∑ j : Fin n, (((n : ℝ) * p j - 1) - Real.log (1 + ((n : ℝ) * p j - 1))) := by
    rw [hdiff_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    ring_nf
  rw [hdiff_t]
  constructor
  · have hsum_le : ∑ j : Fin n, (((n : ℝ) * p j - 1) ^ 2 / (2 * (1 + ε) ^ 2)) ≤
        ∑ j : Fin n, (((n : ℝ) * p j - 1) - Real.log (1 + ((n : ℝ) * p j - 1))) :=
      Finset.sum_le_sum fun j _ => (quadratic_log_bounds hε0 hε1 (hbd j)).1
    have hfac : (1 / (2 * (1 + ε) ^ 2)) * ((1 / (n : ℝ)) * ∑ j : Fin n, ((n : ℝ) * p j - 1) ^ 2) =
        (1 / (n : ℝ)) * ∑ j : Fin n, (((n : ℝ) * p j - 1) ^ 2 / (2 * (1 + ε) ^ 2)) := by
      rw [← Finset.sum_div, div_eq_mul_inv]
      ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  · have hsum_le : ∑ j : Fin n, (((n : ℝ) * p j - 1) - Real.log (1 + ((n : ℝ) * p j - 1))) ≤
        ∑ j : Fin n, (((n : ℝ) * p j - 1) ^ 2 / (2 * (1 - ε) ^ 2)) :=
      Finset.sum_le_sum fun j _ => (quadratic_log_bounds hε0 hε1 (hbd j)).2
    have hfac : (1 / (2 * (1 - ε) ^ 2)) * ((1 / (n : ℝ)) * ∑ j : Fin n, ((n : ℝ) * p j - 1) ^ 2) =
        (1 / (n : ℝ)) * ∑ j : Fin n, (((n : ℝ) * p j - 1) ^ 2 / (2 * (1 - ε) ^ 2)) := by
      rw [← Finset.sum_div, div_eq_mul_inv]
      ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-! ### Part 2: Muroga-Ash Theorem 3.3.3 and Equal-Entropy Doubly Stochastic Locus -/

private lemma matrix_row_sum_inv {n : ℕ} {W M : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsStochastic W) (hMW : M * W = 1) :
    ∀ i, ∑ j, M i j = 1 := by
  intro i
  calc
    ∑ j, M i j = ∑ j, M i j * (∑ k, W j k) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hW j).2, mul_one]
    _ = ∑ j, ∑ k, M i j * W j k := by simp_rw [Finset.mul_sum]
    _ = ∑ k, ∑ j, M i j * W j k := Finset.sum_comm
    _ = ∑ k, (M * W) i k := by simp_rw [Matrix.mul_apply]
    _ = ∑ k, (1 : Matrix (Fin n) (Fin n) ℝ) i k := by rw [hMW]
    _ = 1 := by simp [Matrix.one_apply]

private lemma matrix_col_sum_inv {n : ℕ} {W M : Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ k, ∑ j, W j k = 1) (hWM : W * M = 1) :
    ∀ l, ∑ k, M k l = 1 := by
  intro l
  calc
    ∑ k, M k l = ∑ k, (∑ j, W j k) * M k l := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcol k, one_mul]
    _ = ∑ k, ∑ j, W j k * M k l := by simp_rw [Finset.sum_mul]
    _ = ∑ j, ∑ k, W j k * M k l := Finset.sum_comm
    _ = ∑ j, (W * M) j l := by simp_rw [Matrix.mul_apply]
    _ = ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) j l := by rw [hWM]
    _ = 1 := by simp [Matrix.one_apply]

private lemma sum_ashD_eq_ashExpCap {n : ℕ} {W M : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsStochastic W) (hMW : M * W = 1) :
    ∑ j, ashD W M j = ashExpCap W M := by
  have hrow := matrix_row_sum_inv hW hMW
  calc
    ∑ j, ashD W M j = ∑ j, ∑ i, M i j * ashQ W M i := rfl
    _ = ∑ i, ∑ j, M i j * ashQ W M i := Finset.sum_comm
    _ = ∑ i, (∑ j, M i j) * ashQ W M i := by simp_rw [Finset.sum_mul]
    _ = ∑ i, ashQ W M i := by simp_rw [hrow, one_mul]
    _ = ashExpCap W M := rfl

private lemma ashExpCap_pos {n : ℕ} (hn : 1 ≤ n) (W M : Matrix (Fin n) (Fin n) ℝ) :
    0 < ashExpCap W M := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

private lemma outputDist_ashInput {n : ℕ} {W M : Matrix (Fin n) (Fin n) ℝ}
    (hMW : M * W = 1) (k : Fin n) :
    outputDist W (ashInput W M) k = ashQ W M k / ashExpCap W M := by
  unfold outputDist ashInput ashD
  have hsum : ∑ j, (∑ i, M i j * ashQ W M i) * W j k = ashQ W M k := by
    calc
      ∑ j, (∑ i, M i j * ashQ W M i) * W j k
          = ∑ j, ∑ i, ashQ W M i * (M i j * W j k) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, ∑ j, ashQ W M i * (M i j * W j k) := Finset.sum_comm
      _ = ∑ i, ashQ W M i * (∑ j, M i j * W j k) := by simp_rw [Finset.mul_sum]
      _ = ∑ i, ashQ W M i * (M * W) i k := by simp_rw [Matrix.mul_apply]
      _ = ∑ i, ashQ W M i * (1 : Matrix (Fin n) (Fin n) ℝ) i k := by rw [hMW]
      _ = ashQ W M k := by simp [Matrix.one_apply]
  calc
    ∑ j, (∑ i, M i j * ashQ W M i) / ashExpCap W M * W j k
        = ∑ j, ((∑ i, M i j * ashQ W M i) * W j k) / ashExpCap W M := by
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ j, (∑ i, M i j * ashQ W M i) * W j k) / ashExpCap W M := by rw [Finset.sum_div]
    _ = ashQ W M k / ashExpCap W M := by rw [hsum]

private lemma gibbs_term_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x * Real.log (x / y) - x + y := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [hy.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hxpos)
    have hlog : Real.log (y / x) = -Real.log (x / y) := by
      rw [Real.log_div hy.ne' hxpos.ne', Real.log_div hxpos.ne' hy.ne']
      ring
    have hm := mul_le_mul_of_nonneg_left h hxpos.le
    rw [hlog, mul_sub, mul_div_cancel₀ _ hxpos.ne', mul_one] at hm
    linarith

private lemma gibbs_term_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log (x / y) - x + y = 0 ↔ x = y := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp at heq; linarith
    · by_contra hne
      have hne' : y / x ≠ 1 := by
        intro h1
        apply hne
        have := (div_eq_one_iff_eq hxpos.ne').mp h1
        exact this.symm
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hy hxpos) hne'
      have hlog : Real.log (y / x) = -Real.log (x / y) := by
        rw [Real.log_div hy.ne' hxpos.ne', Real.log_div hxpos.ne' hy.ne']
        ring
      have hm := mul_lt_mul_of_pos_left hlt hxpos
      rw [hlog, mul_sub, mul_div_cancel₀ _ hxpos.ne', mul_one] at hm
      linarith
  · rintro rfl
    rw [div_self hy.ne', Real.log_one]
    ring

private lemma part2 (n : ℕ) (hn : 1 ≤ n) (W M : Matrix (Fin n) (Fin n) ℝ)
    (hW : IsStochastic W) (hWM : W * M = 1) (hMW : M * W = 1) :
    ((∀ j, 0 < ashD W M j) →
      let pStar := ashInput W M
      0 < ashExpCap W M ∧
      IsPosProb pStar ∧
      mutualInfo W pStar = Real.log (ashExpCap W M) ∧
      ∀ p : Fin n → ℝ, IsProb p →
        mutualInfo W p ≤ mutualInfo W pStar ∧
        (mutualInfo W p = mutualInfo W pStar ↔ p = pStar)) ∧
    ((∀ k, (∑ j, W j k) = 1) → (∃ h : ℝ, ∀ j, rowEntropy W j = h) →
      (∀ j, 0 < ashD W M j) ∧
      (∀ j, ashInput W M j = 1 / (n : ℝ)) ∧
      negLogZ (ashInput W M) = -Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hCapPos : 0 < ashExpCap W M := ashExpCap_pos hn W M
  constructor
  · intro hd
    let pStar := ashInput W M
    have hpStar : IsPosProb pStar := by
      refine ⟨fun j => div_pos (hd j) hCapPos, ?_⟩
      change ∑ j, ashD W M j / ashExpCap W M = 1
      rw [← Finset.sum_div, sum_ashD_eq_ashExpCap hW hMW, div_self hCapPos.ne']
    let r : Fin n → ℝ := fun k => ashQ W M k / ashExpCap W M
    have hr_pos : ∀ k, 0 < r k := fun k => div_pos (Real.exp_pos _) hCapPos
    have hr_sum : ∑ k, r k = 1 := by
      change ∑ k, ashQ W M k / ashExpCap W M = 1
      rw [← Finset.sum_div]
      exact div_self hCapPos.ne'
    have hKL : ∀ p : Fin n → ℝ, (∑ j, p j = 1) →
        Real.log (ashExpCap W M) - mutualInfo W p =
          ∑ k, (outputDist W p k * Real.log (outputDist W p k / r k) - outputDist W p k + r k) := by
      intro p hp_sum
      have hs_sum : ∑ k, outputDist W p k = 1 := by
        calc
          ∑ k, outputDist W p k = ∑ k, ∑ j, p j * W j k := rfl
          _ = ∑ j, ∑ k, p j * W j k := Finset.sum_comm
          _ = ∑ j, p j * (∑ k, W j k) := by simp_rw [Finset.mul_sum]
          _ = ∑ j, p j := by simp_rw [(hW _).2, mul_one]
          _ = 1 := hp_sum
      have hterm : ∀ k, outputDist W p k * Real.log (outputDist W p k / r k) =
          -Real.negMulLog (outputDist W p k) - outputDist W p k * Real.log (r k) := by
        intro k
        by_cases hsk : outputDist W p k = 0
        · simp [hsk]
        · rw [Real.log_div hsk (hr_pos k).ne', Real.negMulLog]
          ring
      have hlogr : ∀ k, Real.log (r k) = -(∑ i, M k i * rowEntropy W i) - Real.log (ashExpCap W M) := by
        intro k
        change Real.log (ashQ W M k / ashExpCap W M) = _
        unfold ashQ
        rw [Real.log_div (Real.exp_pos _).ne' hCapPos.ne', Real.log_exp]
      have hcross : ∑ k, outputDist W p k * (∑ i, M k i * rowEntropy W i) =
          ∑ j, p j * rowEntropy W j := by
        calc
          ∑ k, outputDist W p k * (∑ i, M k i * rowEntropy W i)
              = ∑ k, ∑ j, ∑ i, p j * rowEntropy W i * (W j k * M k i) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                unfold outputDist
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ j, ∑ k, ∑ i, p j * rowEntropy W i * (W j k * M k i) := Finset.sum_comm
          _ = ∑ j, ∑ i, ∑ k, p j * rowEntropy W i * (W j k * M k i) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ j, ∑ i, p j * rowEntropy W i * (∑ k, W j k * M k i) := by
            simp_rw [Finset.mul_sum]
          _ = ∑ j, ∑ i, p j * rowEntropy W i * (W * M) j i := by
            simp_rw [Matrix.mul_apply]
          _ = ∑ j, ∑ i, p j * rowEntropy W i * (1 : Matrix (Fin n) (Fin n) ℝ) j i := by
            rw [hWM]
          _ = ∑ j, p j * rowEntropy W j := by simp [Matrix.one_apply]
      symm
      calc
        ∑ k, (outputDist W p k * Real.log (outputDist W p k / r k) - outputDist W p k + r k)
            = (∑ k, outputDist W p k * Real.log (outputDist W p k / r k)) -
                (∑ k, outputDist W p k) + ∑ k, r k := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = ∑ k, (-Real.negMulLog (outputDist W p k) - outputDist W p k * Real.log (r k)) := by
              rw [hs_sum, hr_sum, sub_add_cancel]
              exact Finset.sum_congr rfl fun k _ => hterm k
        _ = -(∑ k, Real.negMulLog (outputDist W p k)) +
              ∑ k, (outputDist W p k * (∑ i, M k i * rowEntropy W i) +
                outputDist W p k * Real.log (ashExpCap W M)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]
              congr 1
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hlogr k]; ring
        _ = -(∑ k, Real.negMulLog (outputDist W p k)) +
              (∑ j, p j * rowEntropy W j) + Real.log (ashExpCap W M) := by
              rw [Finset.sum_add_distrib, hcross, ← Finset.sum_mul, hs_sum, one_mul, add_assoc]
        _ = Real.log (ashExpCap W M) - mutualInfo W p := by
              unfold mutualInfo; ring
    have hMI_star : mutualInfo W pStar = Real.log (ashExpCap W M) := by
      have h := hKL pStar hpStar.2
      have hzero : ∑ k, (outputDist W pStar k * Real.log (outputDist W pStar k / r k) -
          outputDist W pStar k + r k) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk : outputDist W pStar k = r k := outputDist_ashInput hMW k
        rw [hk, div_self (hr_pos k).ne', Real.log_one]
        ring
      linarith
    refine ⟨hCapPos, hpStar, hMI_star, ?_⟩
    intro p hp
    have hs_nonneg : ∀ k, 0 ≤ outputDist W p k := fun k =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hp.1 j) ((hW j).1 k)
    have hKLp := hKL p hp.2
    have hdiff_nonneg : 0 ≤ Real.log (ashExpCap W M) - mutualInfo W p := by
      rw [hKLp]
      exact Finset.sum_nonneg fun k _ => gibbs_term_nonneg (hs_nonneg k) (hr_pos k)
    constructor
    · linarith
    · constructor
      · intro heq
        have hsum0 : ∑ k, (outputDist W p k * Real.log (outputDist W p k / r k) -
            outputDist W p k + r k) = 0 := by linarith
        have hall := (Finset.sum_eq_zero_iff_of_nonneg
          (fun k _ => gibbs_term_nonneg (hs_nonneg k) (hr_pos k))).mp hsum0
        have hout : ∀ k, outputDist W p k = outputDist W pStar k := by
          intro k
          have hk := (gibbs_term_eq_zero_iff (hs_nonneg k) (hr_pos k)).mp (hall k (Finset.mem_univ k))
          rw [hk, outputDist_ashInput hMW k]
        funext i
        have hrec : ∀ q : Fin n → ℝ, ∑ k, outputDist W q k * M k i = q i := by
          intro q
          calc
            ∑ k, outputDist W q k * M k i = ∑ k, (∑ j, q j * W j k) * M k i := rfl
            _ = ∑ k, ∑ j, q j * (W j k * M k i) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ j, ∑ k, q j * (W j k * M k i) := Finset.sum_comm
            _ = ∑ j, q j * (∑ k, W j k * M k i) := by simp_rw [Finset.mul_sum]
            _ = ∑ j, q j * (W * M) j i := by simp_rw [Matrix.mul_apply]
            _ = ∑ j, q j * (1 : Matrix (Fin n) (Fin n) ℝ) j i := by rw [hWM]
            _ = q i := by simp [Matrix.one_apply]
        change p i = pStar i
        rw [← hrec p, ← hrec pStar]
        exact Finset.sum_congr rfl fun k _ => by rw [hout k]
      · rintro rfl; rfl
  · intro hcol ⟨h, hh⟩
    have hrowM := matrix_row_sum_inv hW hMW
    have hcolM := matrix_col_sum_inv hcol hWM
    have hQ : ∀ i, ashQ W M i = Real.exp (-h) := by
      intro i
      unfold ashQ
      simp_rw [hh, ← Finset.sum_mul, hrowM i, one_mul]
    have hD : ∀ j, ashD W M j = Real.exp (-h) := by
      intro j
      unfold ashD
      simp_rw [hQ, ← Finset.sum_mul, hcolM j, one_mul]
    have hCap : ashExpCap W M = (n : ℝ) * Real.exp (-h) := by
      unfold ashExpCap
      simp_rw [hQ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hInp : ∀ j, ashInput W M j = 1 / (n : ℝ) := by
      intro j
      unfold ashInput
      rw [hD j, hCap]
      have hexp : Real.exp (-h) ≠ 0 := (Real.exp_pos (-h)).ne'
      field_simp [hn_ne, hexp]
    refine ⟨fun j => by rw [hD j]; exact Real.exp_pos (-h), hInp, ?_⟩
    unfold negLogZ
    simp_rw [hInp, one_div, Real.log_inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hn_ne]

/-! ### Part 3: Explicit Quantitative n-Dimensional Plateau Region -/

private lemma part3 (n : ℕ) (hn : 1 ≤ n) (W M : Matrix (Fin n) (Fin n) ℝ)
    (hW : IsStochastic W) (hWM : W * M = 1) (hMW : M * W = 1)
    (H₀ δ γ L K θ : ℝ)
    (hδ : 0 ≤ δ) (_hγ0 : 0 ≤ γ) (_hL0 : 0 ≤ L) (_hK0 : 0 ≤ K) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 3)
    (hH : ∀ j, |rowEntropy W j - H₀| ≤ δ)
    (hγ : ∀ j, |(∑ i, M i j) - 1| ≤ γ)
    (hL : ∀ i, (∑ k, |M i k|) ≤ L)
    (hK : ∀ j, (∑ i, |M i j|) ≤ K)
    (hθ : γ + K * (Real.exp (L * δ) - 1) ≤ θ) :
    (∀ j, 0 < ashD W M j) ∧
    (∀ j, |(n : ℝ) * ashInput W M j - 1| ≤ 2 * θ / (1 - θ)) ∧
    0 ≤ (-Real.log (n : ℝ)) - negLogZ (ashInput W M) ∧
    (-Real.log (n : ℝ)) - negLogZ (ashInput W M) ≤ 2 * θ ^ 2 / (1 - 3 * θ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hrowM := matrix_row_sum_inv hW hMW
  let α : Fin n → ℝ := fun i => ∑ k, M i k * (rowEntropy W k - H₀)
  have hα_bd : ∀ i, |α i| ≤ L * δ := by
    intro i
    calc
      |α i| ≤ ∑ k, |M i k * (rowEntropy W k - H₀)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |M i k| * |rowEntropy W k - H₀| := by simp_rw [abs_mul]
      _ ≤ ∑ k, |M i k| * δ :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hH k) (abs_nonneg _)
      _ = (∑ k, |M i k|) * δ := by rw [← Finset.sum_mul]
      _ ≤ L * δ := mul_le_mul_of_nonneg_right (hL i) hδ
  have hQ_eq : ∀ i, ashQ W M i = Real.exp (-H₀) * Real.exp (-α i) := by
    intro i
    unfold ashQ
    rw [← Real.exp_add]
    congr 1
    have hsum : ∑ k, M i k * rowEntropy W k = H₀ + α i := by
      have : α i = (∑ k, M i k * rowEntropy W k) - (∑ k, M i k) * H₀ := by
        unfold α
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hrowM i, one_mul] at this
      linarith
    linarith
  let s : Fin n → ℝ := fun j => ((∑ i, M i j) - 1) + ∑ i, M i j * (Real.exp (-α i) - 1)
  have hs_bd : ∀ j, |s j| ≤ θ := by
    intro j
    have hexp_bd : ∀ i, |Real.exp (-α i) - 1| ≤ Real.exp (L * δ) - 1 := by
      intro i
      have h1 := abs_exp_sub_one_le (-α i)
      rw [abs_neg] at h1
      have h2 : Real.exp |α i| ≤ Real.exp (L * δ) := Real.exp_le_exp.mpr (hα_bd i)
      linarith
    have hnonneg : 0 ≤ Real.exp (L * δ) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg _hL0 hδ))
    have hsum_bd : |∑ i, M i j * (Real.exp (-α i) - 1)| ≤ K * (Real.exp (L * δ) - 1) := by
      calc
        |∑ i, M i j * (Real.exp (-α i) - 1)| ≤ ∑ i, |M i j * (Real.exp (-α i) - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |M i j| * |Real.exp (-α i) - 1| := by simp_rw [abs_mul]
        _ ≤ ∑ i, |M i j| * (Real.exp (L * δ) - 1) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hexp_bd i) (abs_nonneg _)
        _ = (∑ i, |M i j|) * (Real.exp (L * δ) - 1) := by rw [← Finset.sum_mul]
        _ ≤ K * (Real.exp (L * δ) - 1) := mul_le_mul_of_nonneg_right (hK j) hnonneg
    calc
      |s j| ≤ |(∑ i, M i j) - 1| + |∑ i, M i j * (Real.exp (-α i) - 1)| := abs_add_le _ _
      _ ≤ γ + K * (Real.exp (L * δ) - 1) := add_le_add (hγ j) hsum_bd
      _ ≤ θ := hθ
  have hD_eq : ∀ j, ashD W M j = Real.exp (-H₀) * (1 + s j) := by
    intro j
    unfold ashD
    calc
      ∑ i, M i j * ashQ W M i = ∑ i, Real.exp (-H₀) * (M i j + M i j * (Real.exp (-α i) - 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hQ_eq i]; ring
      _ = Real.exp (-H₀) * ((∑ i, M i j) + ∑ i, M i j * (Real.exp (-α i) - 1)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = Real.exp (-H₀) * (1 + s j) := by dsimp only [s]; ring
  have h1θ : 0 < 1 - θ := by linarith
  have hD_pos : ∀ j, 0 < ashD W M j := by
    intro j
    rw [hD_eq j]
    have hsj : -θ ≤ s j := (abs_le.mp (hs_bd j)).1
    exact mul_pos (Real.exp_pos _) (by linarith)
  let avgS : ℝ := (1 / (n : ℝ)) * ∑ j, s j
  have havg_bd : |avgS| ≤ θ := by
    unfold avgS
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
    calc
      (1 / (n : ℝ)) * |∑ j, s j| ≤ (1 / (n : ℝ)) * ∑ j, |s j| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, θ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hs_bd j) (by positivity)
      _ = θ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_ne]
  have h1avg_pos : 0 < 1 + avgS := by
    have := (abs_le.mp havg_bd).1
    linarith
  have hCap_eq : ashExpCap W M = (n : ℝ) * Real.exp (-H₀) * (1 + avgS) := by
    rw [← sum_ashD_eq_ashExpCap hW hMW]
    simp_rw [hD_eq, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    unfold avgS
    field_simp [hn_ne]
  have hdev : ∀ j, |(n : ℝ) * ashInput W M j - 1| ≤ 2 * θ / (1 - θ) := by
    intro j
    have heq : (n : ℝ) * ashInput W M j - 1 = (s j - avgS) / (1 + avgS) := by
      unfold ashInput
      rw [hD_eq j, hCap_eq]
      have hexp : Real.exp (-H₀) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hn_ne, hexp, h1avg_pos.ne']
      ring
    rw [heq, abs_div, abs_of_pos h1avg_pos]
    have hnum : |s j - avgS| ≤ 2 * θ := by
      calc
        |s j - avgS| ≤ |s j| + |avgS| := abs_sub _ _
        _ ≤ θ + θ := add_le_add (hs_bd j) havg_bd
        _ = 2 * θ := by ring
    have hden : 1 - θ ≤ 1 + avgS := by linarith [(abs_le.mp havg_bd).1]
    exact div_le_div₀ (by linarith) hnum h1θ hden
  have hpStar : IsPosProb (ashInput W M) := (part2 n hn W M hW hWM hMW).1 hD_pos |>.2.1
  have hp1 := part1 n hn (ashInput W M) hpStar
  have h0le : 0 ≤ (-Real.log (n : ℝ)) - negLogZ (ashInput W M) := by linarith [hp1.1]
  let ε : ℝ := 2 * θ / (1 - θ)
  have hε0 : 0 ≤ ε := div_nonneg (by linarith) h1θ.le
  have h13θ : 0 < 1 - 3 * θ := by linarith
  have h1mε : 1 - ε = (1 - 3 * θ) / (1 - θ) := by
    unfold ε
    field_simp [h1θ.ne']
    ring
  have hε1 : ε < 1 := by
    have : 0 < 1 - ε := by rw [h1mε]; exact div_pos h13θ h1θ
    linarith
  have hq_all := hp1.2.2
  have hquad := (hq_all.2 ε hε0 hε1 hdev).2
  have hsum_sq : (1 / (n : ℝ)) * ∑ j : Fin n, ((n : ℝ) * ashInput W M j - 1) ^ 2 ≤ ε ^ 2 := by
    have hsq : ∀ j : Fin n, ((n : ℝ) * ashInput W M j - 1) ^ 2 ≤ ε ^ 2 := by
      intro j
      have := hdev j
      nlinarith [sq_abs ((n : ℝ) * ashInput W M j - 1), abs_nonneg ((n : ℝ) * ashInput W M j - 1)]
    calc
      (1 / (n : ℝ)) * ∑ j : Fin n, ((n : ℝ) * ashInput W M j - 1) ^ 2
          ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, ε ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hsq j) (by positivity)
      _ = ε ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_ne]
  have hfinal : (-Real.log (n : ℝ)) - negLogZ (ashInput W M) ≤ 2 * θ ^ 2 / (1 - 3 * θ) ^ 2 := by
    calc
      (-Real.log (n : ℝ)) - negLogZ (ashInput W M)
          ≤ (1 / (2 * (1 - ε) ^ 2)) * ((1 / (n : ℝ)) * ∑ j, ((n : ℝ) * ashInput W M j - 1) ^ 2) :=
            hquad
      _ ≤ (1 / (2 * (1 - ε) ^ 2)) * ε ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      _ = 2 * θ ^ 2 / (1 - 3 * θ) ^ 2 := by
            rw [h1mε]
            unfold ε
            field_simp [h1θ.ne', h13θ.ne']
  exact ⟨hD_pos, hdev, h0le, hfinal⟩

/-! ### Part 4: Global Binary Majani-Rumsey 1/e Theorem and Sharpness -/

private noncomputable def binH (t : ℝ) : ℝ :=
  Real.negMulLog t + Real.negMulLog (1 - t)

private lemma binH_symm (t : ℝ) : binH (1 - t) = binH t := by
  unfold binH
  rw [sub_sub_cancel, add_comm]

private lemma majani_partA_scalar {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ -s * Real.log s - (1 - s) - (1 - s) * Real.log (Real.exp (-1) + (1 - Real.exp (-1)) * s) := by
  set c : ℝ := Real.exp (-1)
  have hc0 : 0 < c := Real.exp_pos (-1)
  have hc_half : c < 1 / 2 := exp_neg_one_lt_half
  have h1mc : 0 < 1 - c := by linarith
  have hw_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < c + (1 - c) * t := fun t ht => by
    nlinarith [ht.1]
  let f : ℝ → ℝ := fun t => -t * Real.log t - (1 - t) - (1 - t) * Real.log (c + (1 - c) * t)
  let f' : ℝ → ℝ := fun t =>
    -Real.log t + Real.log (c + (1 - c) * t) - (1 - t) * (1 - c) / (c + (1 - c) * t)
  let f'' : ℝ → ℝ := fun t =>
    ((1 - c) ^ 2 * t - c ^ 2) / (t * (c + (1 - c) * t) ^ 2)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun t => Real.negMulLog t) (Set.Icc 0 1) :=
      Real.continuous_negMulLog.continuousOn
    have h2 : ContinuousOn (fun t : ℝ => 1 - t) (Set.Icc 0 1) :=
      (continuous_const.sub continuous_id).continuousOn
    have h3 : ContinuousOn (fun t => Real.log (c + (1 - c) * t)) (Set.Icc 0 1) := by
      refine ContinuousOn.log ?_ (fun t ht => (hw_pos t ht).ne')
      exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    have hEq : Set.EqOn f (fun t => Real.negMulLog t - (1 - t) - (1 - t) * Real.log (c + (1 - c) * t))
        (Set.Icc 0 1) := fun t _ => by simp [f, Real.negMulLog]
    exact ((h1.sub h2).sub (h2.mul h3)).congr hEq
  have hf_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hwt : 0 < c + (1 - c) * t := hw_pos t ⟨ht0.le, ht.2⟩
    have hd1 : HasDerivAt (fun x => -x * Real.log x) (-1 * Real.log t + (-t) * t⁻¹) t :=
      ((hasDerivAt_id' t).neg).mul (Real.hasDerivAt_log ht0.ne')
    have hd2 : HasDerivAt (fun x => 1 - x) (-1) t :=
      hasDerivAt_of_eq ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)) (by ring)
    have hdw : HasDerivAt (fun x => c + (1 - c) * x) (1 - c) t :=
      hasDerivAt_of_eq ((hasDerivAt_const t c).fun_add ((hasDerivAt_id' t).const_mul (1 - c))) (by ring)
    have hdlogw : HasDerivAt (fun x => Real.log (c + (1 - c) * x)) ((1 - c) / (c + (1 - c) * t)) t :=
      hdw.log hwt.ne'
    have hd3 : HasDerivAt (fun x => (1 - x) * Real.log (c + (1 - c) * x))
        ((-1) * Real.log (c + (1 - c) * t) + (1 - t) * ((1 - c) / (c + (1 - c) * t))) t :=
      hd2.mul hdlogw
    refine hasDerivAt_of_eq ((hd1.fun_sub hd2).fun_sub hd3) ?_
    dsimp only [f']
    field_simp [ht0.ne', hwt.ne']
    ring
  have hf'_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt f' (f'' t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hwt : 0 < c + (1 - c) * t := hw_pos t ⟨ht0.le, ht.2⟩
    have hd1 : HasDerivAt (fun x => -Real.log x) (-(t⁻¹)) t :=
      (Real.hasDerivAt_log ht0.ne').neg
    have hdw : HasDerivAt (fun x => c + (1 - c) * x) (1 - c) t :=
      hasDerivAt_of_eq ((hasDerivAt_const t c).fun_add ((hasDerivAt_id' t).const_mul (1 - c))) (by ring)
    have hd2 : HasDerivAt (fun x => Real.log (c + (1 - c) * x)) ((1 - c) / (c + (1 - c) * t)) t :=
      hdw.log hwt.ne'
    have hdnum : HasDerivAt (fun x => (1 - x) * (1 - c)) (-(1 - c)) t := by
      have h : HasDerivAt (fun x => 1 - x) (-1) t :=
        hasDerivAt_of_eq ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)) (by ring)
      exact hasDerivAt_of_eq (h.mul_const (1 - c)) (by ring)
    have hd3 : HasDerivAt (fun x => (1 - x) * (1 - c) / (c + (1 - c) * x))
        ((-(1 - c) * (c + (1 - c) * t) - (1 - t) * (1 - c) * (1 - c)) / (c + (1 - c) * t) ^ 2) t :=
      hdnum.div hdw hwt.ne'
    refine hasDerivAt_of_eq ((hd1.fun_add hd2).fun_sub hd3) ?_
    dsimp only [f'']
    field_simp [ht0.ne', hwt.ne']
    ring
  let s₀ : ℝ := c ^ 2 / (1 - c) ^ 2
  have hs₀_pos : 0 < s₀ := div_pos (sq_pos_of_pos hc0) (sq_pos_of_pos h1mc)
  have hs₀_lt1 : s₀ < 1 := by
    rw [div_lt_one (sq_pos_of_pos h1mc)]
    nlinarith
  have hf1 : f 1 = 0 := by simp [f]
  have hf0 : f 0 = 0 := by
    simp only [f, neg_zero, zero_mul, sub_zero, mul_zero, add_zero, one_mul, c, Real.log_exp]
    ring
  have hf'1 : f' 1 = 0 := by simp [f']
  have hright : ∀ t ∈ Set.Icc s₀ 1, 0 ≤ f t := by
    have hf'_nonpos : ∀ t ∈ Set.Icc s₀ 1, f' t ≤ 0 := by
      intro t ht
      have hle := le_of_hasDerivAt_nonneg ht.2
        (fun z hz => (hf'_deriv z ⟨lt_of_lt_of_le hs₀_pos (le_trans ht.1 hz.1), hz.2⟩).continuousAt.continuousWithinAt)
        (fun z hz => hf'_deriv z ⟨lt_of_lt_of_le hs₀_pos (le_trans ht.1 hz.1.le), hz.2.le⟩)
        (fun z hz => by
          have hzpos : 0 < z := lt_of_lt_of_le hs₀_pos (le_trans ht.1 hz.1.le)
          have hwt : 0 < c + (1 - c) * z := hw_pos z ⟨hzpos.le, hz.2.le⟩
          have hnum : 0 ≤ (1 - c) ^ 2 * z - c ^ 2 := by
            have hzge : s₀ ≤ z := le_trans ht.1 hz.1.le
            have hmul := mul_le_mul_of_nonneg_left hzge (sq_nonneg (1 - c))
            have hs₀m : (1 - c) ^ 2 * s₀ = c ^ 2 := by
              unfold s₀
              field_simp [h1mc.ne']
            linarith
          exact div_nonneg hnum (mul_nonneg hzpos.le (sq_nonneg _)))
      linarith
    intro t ht
    have hge := ge_of_hasDerivAt_nonpos ht.2
      (hf_cont.mono (Set.Icc_subset_Icc (le_trans hs₀_pos.le ht.1) le_rfl))
      (fun z hz => hf_deriv z ⟨lt_of_lt_of_le hs₀_pos (le_trans ht.1 hz.1.le), hz.2.le⟩)
      (fun z hz => hf'_nonpos z ⟨le_trans ht.1 hz.1.le, hz.2.le⟩)
    linarith
  have hfs₀ : 0 ≤ f s₀ := hright s₀ ⟨le_rfl, hs₀_lt1.le⟩
  have hleft : ∀ t ∈ Set.Icc 0 s₀, 0 ≤ f t := by
    refine nonneg_of_concave_endpoints hs₀_pos (by linarith) hfs₀
      (hf_cont.mono (Set.Icc_subset_Icc le_rfl hs₀_lt1.le))
      (fun z hz => hf_deriv z ⟨hz.1, le_trans hz.2.le hs₀_lt1.le⟩)
      (fun z hz => hf'_deriv z ⟨hz.1, le_trans hz.2.le hs₀_lt1.le⟩)
      (fun z hz => ?_)
    have hwt : 0 < c + (1 - c) * z := hw_pos z ⟨hz.1.le, le_trans hz.2.le hs₀_lt1.le⟩
    have hnum : (1 - c) ^ 2 * z - c ^ 2 ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_left hz.2.le (sq_nonneg (1 - c))
      have hs₀m : (1 - c) ^ 2 * s₀ = c ^ 2 := by
        unfold s₀
        field_simp [h1mc.ne']
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (mul_nonneg hz.1.le (sq_nonneg _))
  rcases le_total s s₀ with hle | hge
  · exact hleft s ⟨hs0, hle⟩
  · exact hright s ⟨hge, hs1⟩

private lemma majani_partA {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y < x) :
    0 ≤ x * Real.log x - y * Real.log y - (x - y) -
      (x - y) * Real.log (y + Real.exp (-1) * (x - y)) := by
  have hx0 : 0 < x := lt_of_le_of_lt hy0 hyx
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · simp only [zero_mul, sub_zero, zero_add]
    rw [Real.log_mul (Real.exp_pos (-1)).ne' hx0.ne', Real.log_exp]
    linarith
  · set s : ℝ := y / x
    have hs0 : 0 < s := div_pos hypos hx0
    have hs1 : s < 1 := (div_lt_one hx0).mpr hyx
    have hsc := majani_partA_scalar hs0.le hs1.le
    have hw_pos : 0 < Real.exp (-1) + (1 - Real.exp (-1)) * s := by
      have h1 : 0 < Real.exp (-1) := Real.exp_pos (-1)
      have h2 : 0 < 1 - Real.exp (-1) := by linarith [exp_neg_one_lt_half]
      nlinarith
    have hy_eq : y = x * s := by simp [s, mul_div_cancel₀ _ hx0.ne']
    have hr_eq : y + Real.exp (-1) * (x - y) = x * (Real.exp (-1) + (1 - Real.exp (-1)) * s) := by
      rw [hy_eq]; ring
    have hEq : x * Real.log x - y * Real.log y - (x - y) -
        (x - y) * Real.log (y + Real.exp (-1) * (x - y)) =
        x * (-s * Real.log s - (1 - s) -
          (1 - s) * Real.log (Real.exp (-1) + (1 - Real.exp (-1)) * s)) := by
      rw [hr_eq, hy_eq, Real.log_mul hx0.ne' hs0.ne', Real.log_mul hx0.ne' hw_pos.ne']
      ring
    rw [hEq]
    exact mul_nonneg hx0.le hsc

private lemma identric_le_arith_scalar {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ (1 - t) * Real.log ((1 + t) / 2) + t * Real.log t + (1 - t) := by
  let k : ℝ → ℝ := fun z => (1 - z) * Real.log ((1 + z) / 2) + z * Real.log z + (1 - z)
  let k' : ℝ → ℝ := fun z => Real.log z - Real.log ((1 + z) / 2) + (1 - z) / (1 + z)
  let k'' : ℝ → ℝ := fun z => (1 - z) / (z * (1 + z) ^ 2)
  have hk_deriv : ∀ z ∈ Set.Icc t 1, HasDerivAt k (k' z) z := by
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le ht0 hz.1
    have h1z : 0 < 1 + z := by linarith
    have hd1 : HasDerivAt (fun x => 1 - x) (-1) z :=
      hasDerivAt_of_eq ((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id' z)) (by ring)
    have hda : HasDerivAt (fun x => (1 + x) / 2) (1 / 2) z := by
      have h : HasDerivAt (fun x => 1 + x) 1 z := (hasDerivAt_id' z).const_add 1
      exact h.div_const 2
    have hd2 : HasDerivAt (fun x => Real.log ((1 + x) / 2)) ((1 / 2) / ((1 + z) / 2)) z :=
      hda.log (by positivity)
    have hd3 : HasDerivAt (fun x => (1 - x) * Real.log ((1 + x) / 2))
        ((-1) * Real.log ((1 + z) / 2) + (1 - z) * ((1 / 2) / ((1 + z) / 2))) z :=
      hd1.mul hd2
    have hd4 : HasDerivAt (fun x => x * Real.log x) (1 * Real.log z + z * z⁻¹) z :=
      (hasDerivAt_id' z).mul (Real.hasDerivAt_log hz0.ne')
    refine hasDerivAt_of_eq ((hd3.fun_add hd4).fun_add hd1) ?_
    dsimp only [k']
    field_simp [hz0.ne', h1z.ne']
    ring
  have hk'_deriv : ∀ z ∈ Set.Icc t 1, HasDerivAt k' (k'' z) z := by
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le ht0 hz.1
    have h1z : 0 < 1 + z := by linarith
    have hd1 : HasDerivAt (fun x => Real.log x) z⁻¹ z := Real.hasDerivAt_log hz0.ne'
    have hda : HasDerivAt (fun x => (1 + x) / 2) (1 / 2) z := by
      have h : HasDerivAt (fun x => 1 + x) 1 z := (hasDerivAt_id' z).const_add 1
      exact h.div_const 2
    have hd2 : HasDerivAt (fun x => Real.log ((1 + x) / 2)) ((1 / 2) / ((1 + z) / 2)) z :=
      hda.log (by positivity)
    have hd3 : HasDerivAt (fun x => (1 - x) / (1 + x))
        (((-1) * (1 + z) - (1 - z) * 1) / (1 + z) ^ 2) z := by
      have hn : HasDerivAt (fun x => 1 - x) (-1) z :=
        hasDerivAt_of_eq ((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id' z)) (by ring)
      have hd : HasDerivAt (fun x => 1 + x) 1 z := (hasDerivAt_id' z).const_add 1
      exact hn.div hd h1z.ne'
    refine hasDerivAt_of_eq ((hd1.fun_sub hd2).fun_add hd3) ?_
    dsimp only [k'']
    field_simp [hz0.ne', h1z.ne']
    ring
  have hk1 : k 1 = 0 := by norm_num [k]
  have hk'1 : k' 1 = 0 := by norm_num [k']
  have hk'_nonpos : ∀ z ∈ Set.Icc t 1, k' z ≤ 0 := by
    intro z hz
    have hle := le_of_hasDerivAt_nonneg hz.2
      (fun w hw => (hk'_deriv w ⟨le_trans hz.1 hw.1, hw.2⟩).continuousAt.continuousWithinAt)
      (fun w hw => hk'_deriv w ⟨le_trans hz.1 hw.1.le, hw.2.le⟩)
      (fun w hw => by
        have hw0 : 0 < w := lt_of_lt_of_le ht0 (le_trans hz.1 hw.1.le)
        exact div_nonneg (by linarith [hw.2]) (mul_nonneg hw0.le (sq_nonneg _)))
    linarith
  have hge := ge_of_hasDerivAt_nonpos ht1
    (fun z hz => (hk_deriv z hz).continuousAt.continuousWithinAt)
    (fun z hz => hk_deriv z ⟨hz.1.le, hz.2.le⟩)
    (fun z hz => hk'_nonpos z ⟨hz.1.le, hz.2.le⟩)
  linarith

private lemma majani_partB {x y : ℝ} (hyx : y < x) (hx1 : x ≤ 1) :
    0 < (x - y) * Real.log (1 - (y + Real.exp (-1) * (x - y))) +
      ((1 - x) * Real.log (1 - x) - (1 - y) * Real.log (1 - y) + (x - y)) := by
  set u : ℝ := 1 - x
  set v : ℝ := 1 - y
  have hu0 : 0 ≤ u := by linarith
  have huv : u < v := by linarith
  have hv0 : 0 < v := lt_of_le_of_lt hu0 huv
  have hvu_pos : 0 < v - u := by linarith
  have h1mr_gt : (u + v) / 2 < 1 - (y + Real.exp (-1) * (x - y)) := by
    have hxy : x - y = v - u := by ring
    have hc := exp_neg_one_lt_half
    nlinarith
  have huv_pos : 0 < (u + v) / 2 := by linarith
  have hlog_strict : (v - u) * Real.log ((u + v) / 2) <
      (v - u) * Real.log (1 - (y + Real.exp (-1) * (x - y))) :=
    mul_lt_mul_of_pos_left (Real.log_lt_log huv_pos h1mr_gt) hvu_pos
  have hidentric : 0 ≤ (v - u) * Real.log ((u + v) / 2) + u * Real.log u - v * Real.log v + (v - u) := by
    rcases eq_or_lt_of_le hu0 with hu_eq | hupos
    · rw [← hu_eq]
      simp only [sub_zero, zero_add, zero_mul, add_zero]
      rw [Real.log_div hv0.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      have hlt := log_two_lt_one
      nlinarith
    · set t : ℝ := u / v
      have ht0 : 0 < t := div_pos hupos hv0
      have ht1 : t < 1 := (div_lt_one hv0).mpr huv
      have hsc := identric_le_arith_scalar ht0 ht1.le
      have hu_eq : u = v * t := by simp [t, mul_div_cancel₀ _ hv0.ne']
      have hEq : (v - u) * Real.log ((u + v) / 2) + u * Real.log u - v * Real.log v + (v - u) =
          v * ((1 - t) * Real.log ((1 + t) / 2) + t * Real.log t + (1 - t)) := by
        have havg : (u + v) / 2 = v * ((1 + t) / 2) := by rw [hu_eq]; ring
        have hpos : (0 : ℝ) < (1 + t) / 2 := by linarith
        rw [havg, hu_eq, Real.log_mul hv0.ne' hpos.ne', Real.log_mul hv0.ne' ht0.ne']
        ring
      rw [hEq]
      exact mul_nonneg hv0.le hsc
  have hvu_xy : v - u = x - y := by ring
  have hlog_strict' : (x - y) * Real.log ((u + v) / 2) <
      (x - y) * Real.log (1 - (y + Real.exp (-1) * (x - y))) := by
    rwa [hvu_xy] at hlog_strict
  have hidentric' : 0 ≤ (x - y) * Real.log ((u + v) / 2) + u * Real.log u - v * Real.log v + (x - y) := by
    rwa [hvu_xy] at hidentric
  linarith

private lemma majani_key_ineq {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y < x) (hx1 : x ≤ 1) :
    binH x - binH y <
      (x - y) * Real.log ((1 - (y + Real.exp (-1) * (x - y))) / (y + Real.exp (-1) * (x - y))) := by
  set r : ℝ := y + Real.exp (-1) * (x - y)
  have hc0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hc1 : Real.exp (-1) < 1 := by linarith [exp_neg_one_lt_half]
  have hr_pos : 0 < r := by nlinarith
  have h1mr_pos : 0 < 1 - r := by nlinarith
  have hA := majani_partA hy0 hyx
  have hB := majani_partB hyx hx1
  rw [Real.log_div h1mr_pos.ne' hr_pos.ne']
  unfold binH Real.negMulLog
  linarith

private lemma majani_lower_bound {x y r₀ : ℝ} (hy0 : 0 ≤ y) (hyx : y < x) (hx1 : x ≤ 1)
    (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1)
    (hlog : Real.log ((1 - r₀) / r₀) = (binH x - binH y) / (x - y)) :
    Real.exp (-1) < (r₀ - y) / (x - y) := by
  set r : ℝ := y + Real.exp (-1) * (x - y)
  have hxy : 0 < x - y := sub_pos.mpr hyx
  have hc0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hc1 : Real.exp (-1) < 1 := by linarith [exp_neg_one_lt_half]
  have hr_pos : 0 < r := by nlinarith
  have h1mr_pos : 0 < 1 - r := by nlinarith
  have hkey := majani_key_ineq hy0 hyx hx1
  have hlog_lt : Real.log ((1 - r₀) / r₀) < Real.log ((1 - r) / r) := by
    rw [hlog, div_lt_iff₀ hxy]
    linarith
  have hdiv_lt : (1 - r₀) / r₀ < (1 - r) / r :=
    (Real.log_lt_log_iff (div_pos (sub_pos.mpr hr₀1) hr₀0) (div_pos h1mr_pos hr_pos)).mp hlog_lt
  rw [div_lt_div_iff₀ hr₀0 hr_pos] at hdiv_lt
  have hrr₀ : r < r₀ := by nlinarith
  rw [lt_div_iff₀ hxy]
  linarith

private lemma part4a (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : a + b ≠ 1) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1 - a, a], ![b, 1 - b]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / (1 - a - b)) • ![![1 - b, -a], ![-b, 1 - a]]
    IsStochastic W ∧ W * M = 1 ∧ M * W = 1 ∧
    (∀ j : Fin 2, 0 < ashD W M j) ∧
    (∀ j : Fin 2, Real.exp (-1) < ashInput W M j ∧ ashInput W M j < 1 - Real.exp (-1)) ∧
    0 ≤ (-Real.log 2) - negLogZ (ashInput W M) ∧
    (-Real.log 2) - negLogZ (ashInput W M) <
      (1 / 2) * Real.log (Real.exp 2 / (4 * (Real.exp 1 - 1))) := by
  intro W M
  have hΔ : 1 - a - b ≠ 0 := by intro h; apply hab; linarith
  have hW : IsStochastic W := by
    intro j
    fin_cases j
    · refine ⟨fun k => ?_, ?_⟩
      · fin_cases k <;> simp [W] <;> linarith
      · simp [W, Fin.sum_univ_two]
    · refine ⟨fun k => ?_, ?_⟩
      · fin_cases k <;> simp [W] <;> linarith
      · simp [W, Fin.sum_univ_two]
  have hW00 : W 0 0 = 1 - a := rfl
  have hW01 : W 0 1 = a := rfl
  have hW10 : W 1 0 = b := rfl
  have hW11 : W 1 1 = 1 - b := rfl
  have hM00 : M 0 0 = (1 - b) / (1 - a - b) := by simp [M]; ring
  have hM01 : M 0 1 = -a / (1 - a - b) := by simp [M]; ring
  have hM10 : M 1 0 = -b / (1 - a - b) := by simp [M]; ring
  have hM11 : M 1 1 = (1 - a) / (1 - a - b) := by simp [M]; ring
  have hWM : W * M = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [hW00, hW01, hW10, hW11, hM00, hM01, hM10, hM11, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq] <;>
      (field_simp [hΔ]; ring)
  have hMW : M * W = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [hW00, hW01, hW10, hW11, hM00, hM01, hM10, hM11, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq] <;>
      (field_simp [hΔ]; ring)
  set x : ℝ := 1 - a
  set y : ℝ := b
  have hxy_ne : x - y ≠ 0 := by simpa [x, y, sub_sub] using hΔ
  have hΔxy : 1 - a - b = x - y := by simp [x, y]
  have hH0 : rowEntropy W 0 = binH x := by
    simp [rowEntropy, binH, W, Fin.sum_univ_two, x]
  have hH1 : rowEntropy W 1 = binH y := by
    simp [rowEntropy, binH, W, Fin.sum_univ_two, y]
  set q₀ : ℝ := ashQ W M 0
  set q₁ : ℝ := ashQ W M 1
  have hq₀_pos : 0 < q₀ := Real.exp_pos _
  have hq₁_pos : 0 < q₁ := Real.exp_pos _
  have hCap_eq : ashExpCap W M = q₀ + q₁ := by
    simp [ashExpCap, Fin.sum_univ_two, q₀, q₁]
  have hCap_pos : 0 < ashExpCap W M := by linarith
  set r₀ : ℝ := q₀ / (q₀ + q₁)
  have hr₀0 : 0 < r₀ := div_pos hq₀_pos (by linarith)
  have hr₀1 : r₀ < 1 := by
    rw [div_lt_one (by linarith : 0 < q₀ + q₁)]
    linarith
  have h1mr₀ : 1 - r₀ = q₁ / (q₀ + q₁) := by
    unfold r₀
    field_simp [(by linarith : q₀ + q₁ ≠ 0)]
    ring
  have hlog_ratio : Real.log ((1 - r₀) / r₀) = (binH x - binH y) / (x - y) := by
    have hrat : (1 - r₀) / r₀ = q₁ / q₀ := by
      rw [h1mr₀]
      unfold r₀
      field_simp [hq₀_pos.ne', (by linarith : q₀ + q₁ ≠ 0)]
    rw [hrat, Real.log_div hq₁_pos.ne' hq₀_pos.ne']
    change Real.log (ashQ W M 1) - Real.log (ashQ W M 0) = _
    unfold ashQ
    rw [Real.log_exp, Real.log_exp, Fin.sum_univ_two, Fin.sum_univ_two,
      hM00, hM01, hM10, hM11, hH0, hH1, hΔxy]
    field_simp [hxy_ne]
    simp only [x, y]
    ring
  have hInp0 : ashInput W M 0 = (r₀ - y) / (x - y) := by
    unfold ashInput ashD
    rw [hCap_eq, Fin.sum_univ_two, hM00, hM10, hΔxy]
    change ((1 - b) / (x - y) * q₀ + -b / (x - y) * q₁) / (q₀ + q₁) = _
    unfold r₀
    field_simp [hxy_ne, (by linarith : q₀ + q₁ ≠ 0)]
    simp only [y]
    ring
  have hInp1 : ashInput W M 1 = (x - r₀) / (x - y) := by
    unfold ashInput ashD
    rw [hCap_eq, Fin.sum_univ_two, hM01, hM11, hΔxy]
    change (-a / (x - y) * q₀ + (1 - a) / (x - y) * q₁) / (q₀ + q₁) = _
    unfold r₀
    field_simp [hxy_ne, (by linarith : q₀ + q₁ ≠ 0)]
    simp only [x]
    ring
  have hsum_Inp : ashInput W M 0 + ashInput W M 1 = 1 := by
    rw [hInp0, hInp1]
    field_simp [hxy_ne]
    ring
  have hbounds0 : Real.exp (-1) < ashInput W M 0 ∧ ashInput W M 0 < 1 - Real.exp (-1) := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mp hxy_ne) with hxy | hyx
    · -- x < y: apply majani_lower_bound to (y, x) and (1 - x, 1 - y)
      have hyx_ne : y - x ≠ 0 := by linarith
      have hlog_swap : Real.log ((1 - r₀) / r₀) = (binH y - binH x) / (y - x) := by
        rw [hlog_ratio]
        have : y - x = -(x - y) := by ring
        rw [this]; field_simp [hxy_ne]; ring
      have hlow1 : Real.exp (-1) < (r₀ - x) / (y - x) :=
        majani_lower_bound (by linarith) hxy hb1 hr₀0 hr₀1 hlog_swap
      have hp1_gt : Real.exp (-1) < ashInput W M 1 := by
        rw [hInp1]
        have : (x - r₀) / (x - y) = (r₀ - x) / (y - x) := by
          field_simp [hxy_ne, hyx_ne]; ring
        linarith
      have hden : (1 - x) - (1 - y) = y - x := by ring
      have hlog_flip : Real.log ((1 - (1 - r₀)) / (1 - r₀)) =
          (binH (1 - x) - binH (1 - y)) / ((1 - x) - (1 - y)) := by
        rw [binH_symm x, binH_symm y, sub_sub_cancel, hden]
        have h1 : Real.log (r₀ / (1 - r₀)) = -Real.log ((1 - r₀) / r₀) := by
          rw [Real.log_div hr₀0.ne' (sub_pos.mpr hr₀1).ne',
            Real.log_div (sub_pos.mpr hr₀1).ne' hr₀0.ne']
          ring
        rw [h1, hlog_ratio]
        field_simp [hxy_ne, hyx_ne]
        ring
      have hlow0 : Real.exp (-1) < ((1 - r₀) - (1 - y)) / ((1 - x) - (1 - y)) :=
        majani_lower_bound (by linarith) (by linarith) (by linarith)
          (sub_pos.mpr hr₀1) (by linarith) hlog_flip
      have hp0_gt : Real.exp (-1) < ashInput W M 0 := by
        rw [hInp0]
        have : (r₀ - y) / (x - y) = ((1 - r₀) - (1 - y)) / ((1 - x) - (1 - y)) := by
          rw [hden]
          field_simp [hxy_ne, hyx_ne]
          ring
        linarith
      exact ⟨hp0_gt, by linarith⟩
    · -- y < x: apply majani_lower_bound to (x, y) and (1 - y, 1 - x)
      have hp0_gt : Real.exp (-1) < ashInput W M 0 := by
        rw [hInp0]
        exact majani_lower_bound hb0 hyx (by linarith) hr₀0 hr₀1 hlog_ratio
      have hden : (1 - y) - (1 - x) = x - y := by ring
      have hlog_flip : Real.log ((1 - (1 - r₀)) / (1 - r₀)) =
          (binH (1 - y) - binH (1 - x)) / ((1 - y) - (1 - x)) := by
        rw [binH_symm y, binH_symm x, sub_sub_cancel, hden]
        have h1 : Real.log (r₀ / (1 - r₀)) = -Real.log ((1 - r₀) / r₀) := by
          rw [Real.log_div hr₀0.ne' (sub_pos.mpr hr₀1).ne',
            Real.log_div (sub_pos.mpr hr₀1).ne' hr₀0.ne']
          ring
        rw [h1, hlog_ratio]
        field_simp [hxy_ne]
        ring
      have hlow1 : Real.exp (-1) < ((1 - r₀) - (1 - x)) / ((1 - y) - (1 - x)) :=
        majani_lower_bound (by linarith) (by linarith) (by linarith)
          (sub_pos.mpr hr₀1) (by linarith) hlog_flip
      have hp1_gt : Real.exp (-1) < ashInput W M 1 := by
        rw [hInp1]
        have : (x - r₀) / (x - y) = ((1 - r₀) - (1 - x)) / ((1 - y) - (1 - x)) := by
          rw [hden]
          field_simp [hxy_ne]
          ring
        linarith
      exact ⟨hp0_gt, by linarith⟩
  have hbounds : ∀ j : Fin 2, Real.exp (-1) < ashInput W M j ∧ ashInput W M j < 1 - Real.exp (-1) := by
    intro j
    fin_cases j
    · exact hbounds0
    · change Real.exp (-1) < ashInput W M 1 ∧ ashInput W M 1 < 1 - Real.exp (-1)
      exact ⟨by linarith [hbounds0.2], by linarith [hbounds0.1]⟩
  have hD_pos : ∀ j : Fin 2, 0 < ashD W M j := by
    intro j
    have h1 : 0 < ashInput W M j := lt_trans (Real.exp_pos (-1)) (hbounds j).1
    have h2 : ashD W M j = ashInput W M j * ashExpCap W M := by
      unfold ashInput
      rw [div_mul_cancel₀ _ hCap_pos.ne']
    rw [h2]
    exact mul_pos h1 hCap_pos
  have hpStar : IsPosProb (ashInput W M) := (part2 2 (by omega) W M hW hWM hMW).1 hD_pos |>.2.1
  have h0le : 0 ≤ (-Real.log 2) - negLogZ (ashInput W M) := by
    have hle := (part1 2 (by omega) (ashInput W M) hpStar).1
    norm_num at hle
    linarith
  have hplateau : (-Real.log 2) - negLogZ (ashInput W M) <
      (1 / 2) * Real.log (Real.exp 2 / (4 * (Real.exp 1 - 1))) := by
    set p₀ : ℝ := ashInput W M 0
    have hp₀_pos : 0 < p₀ := lt_trans (Real.exp_pos (-1)) hbounds0.1
    have hp₁_eq : ashInput W M 1 = 1 - p₀ := by linarith
    have hp₁_pos : 0 < 1 - p₀ := by
      have := (hbounds 1).1
      linarith [Real.exp_pos (-1)]
    have hprod_gt : Real.exp (-1) * (1 - Real.exp (-1)) < p₀ * (1 - p₀) := by
      have hfac : p₀ * (1 - p₀) - Real.exp (-1) * (1 - Real.exp (-1)) =
          (p₀ - Real.exp (-1)) * (1 - Real.exp (-1) - p₀) := by ring
      have hpos : 0 < (p₀ - Real.exp (-1)) * (1 - Real.exp (-1) - p₀) :=
        mul_pos (sub_pos.mpr hbounds0.1) (sub_pos.mpr hbounds0.2)
      linarith
    have he1_sub : 0 < Real.exp 1 - 1 := by linarith [two_lt_exp_one]
    have hprod_e : Real.exp (-1) * (1 - Real.exp (-1)) = (Real.exp 1 - 1) / Real.exp 2 := by
      have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h2 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      rw [h1, h2]
      field_simp [(Real.exp_pos 1).ne']
    have hlhs_eq : (-Real.log 2) - negLogZ (ashInput W M) =
        (1 / 2) * Real.log (1 / (4 * (p₀ * (1 - p₀)))) := by
      unfold negLogZ
      simp only [Nat.cast_ofNat, Fin.sum_univ_two, hp₁_eq]
      change (-Real.log 2) - (1 / 2) * (Real.log p₀ + Real.log (1 - p₀)) = _
      have h4 : Real.log (4 * (p₀ * (1 - p₀))) = 2 * Real.log 2 + Real.log p₀ + Real.log (1 - p₀) := by
        have h42 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (mul_pos hp₀_pos hp₁_pos).ne',
          Real.log_mul hp₀_pos.ne' hp₁_pos.ne', h42, Real.log_pow]
        push_cast; ring
      rw [one_div (4 * (p₀ * (1 - p₀))), Real.log_inv, h4]
      ring
    rw [hlhs_eq]
    have hdiv_lt : 1 / (4 * (p₀ * (1 - p₀))) < Real.exp 2 / (4 * (Real.exp 1 - 1)) := by
      have h1 : 4 * ((Real.exp 1 - 1) / Real.exp 2) < 4 * (p₀ * (1 - p₀)) := by
        rw [← hprod_e]; linarith
      have h2 : 0 < 4 * ((Real.exp 1 - 1) / Real.exp 2) := by positivity
      have h3 : 1 / (4 * (p₀ * (1 - p₀))) < 1 / (4 * ((Real.exp 1 - 1) / Real.exp 2)) :=
        one_div_lt_one_div_of_lt h2 h1
      have h4 : 1 / (4 * ((Real.exp 1 - 1) / Real.exp 2)) = Real.exp 2 / (4 * (Real.exp 1 - 1)) := by
        field_simp [he1_sub.ne', (Real.exp_pos 2).ne']
      linarith
    have hlog_lt := Real.log_lt_log (by positivity) hdiv_lt
    linarith
  exact ⟨hW, hWM, hMW, hD_pos, hbounds, h0le, hplateau⟩

private lemma part4b (η : ℝ) (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1 - a, a], ![0, 1]]
      let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / (1 - a)) • ![![1, -a], ![0, 1 - a]]
      ashInput W M 0 < Real.exp (-1) + η := by
  have harg : 1 < 1 + η * Real.exp 1 := by
    have : 0 < η * Real.exp 1 := mul_pos hη (Real.exp_pos 1)
    linarith
  have hlog_pos : 0 < Real.log (1 + η * Real.exp 1) := Real.log_pos harg
  let t : ℝ := min (1 / 2) (Real.log (1 + η * Real.exp 1))
  have ht0 : 0 < t := lt_min (by norm_num) hlog_pos
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht1 : t < 1 := by linarith
  have ht_log : t ≤ Real.log (1 + η * Real.exp 1) := min_le_right _ _
  refine ⟨1 - t, by linarith, by linarith, ?_⟩
  intro W M
  have h1mt : 1 - (1 - t) = t := by ring
  have hM00 : M 0 0 = 1 / t := by simp [M, h1mt]
  have hM01 : M 0 1 = -(1 - t) / t := by simp [M, h1mt]; ring
  have hM10 : M 1 0 = 0 := by simp [M]
  have hM11 : M 1 1 = 1 := by simp [M, h1mt]; field_simp [ht0.ne']
  have hH0 : rowEntropy W 0 = -t * Real.log t - (1 - t) * Real.log (1 - t) := by
    simp only [rowEntropy, W, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, h1mt, Real.negMulLog]
    ring
  have hH1 : rowEntropy W 1 = 0 := by
    simp [rowEntropy, W, Fin.sum_univ_two]
  have hQ0 : ashQ W M 0 = t * Real.exp (((1 - t) / t) * Real.log (1 - t)) := by
    unfold ashQ
    rw [Fin.sum_univ_two, hM00, hM01, hH0, hH1, mul_zero, add_zero]
    have hexp : -(1 / t * (-t * Real.log t - (1 - t) * Real.log (1 - t))) =
        Real.log t + ((1 - t) / t) * Real.log (1 - t) := by
      field_simp [ht0.ne']
      ring
    rw [hexp, Real.exp_add, Real.exp_log ht0]
  have hQ1 : ashQ W M 1 = 1 := by
    unfold ashQ
    rw [Fin.sum_univ_two, hM10, hM11, hH1, zero_mul, mul_zero, add_zero, neg_zero, Real.exp_zero]
  have hD0 : ashD W M 0 = Real.exp (((1 - t) / t) * Real.log (1 - t)) := by
    unfold ashD
    rw [Fin.sum_univ_two, hM00, hM10, hQ0, hQ1, zero_mul, add_zero]
    field_simp [ht0.ne']
  have hCap_gt1 : 1 < ashExpCap W M := by
    unfold ashExpCap
    simp only [Fin.sum_univ_two, hQ0, hQ1]
    have hpos : 0 < t * Real.exp (((1 - t) / t) * Real.log (1 - t)) :=
      mul_pos ht0 (Real.exp_pos _)
    linarith
  have hInp_lt : ashInput W M 0 < Real.exp (((1 - t) / t) * Real.log (1 - t)) := by
    unfold ashInput
    rw [hD0]
    exact div_lt_self (Real.exp_pos _) hCap_gt1
  have hlog_le : Real.log (1 - t) ≤ -t := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - t)
    linarith
  have hexp_le : Real.exp (((1 - t) / t) * Real.log (1 - t)) ≤ Real.exp (-1 + t) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hlog_le (div_nonneg (by linarith : 0 ≤ 1 - t) ht0.le)
    have hsimp : (1 - t) / t * -t = -1 + t := by field_simp [ht0.ne']; ring
    linarith
  have hbound : Real.exp (-1 + t) ≤ Real.exp (-1) + η := by
    rw [Real.exp_add]
    have het : Real.exp t ≤ 1 + η * Real.exp 1 := by
      calc
        Real.exp t ≤ Real.exp (Real.log (1 + η * Real.exp 1)) := Real.exp_le_exp.mpr ht_log
        _ = 1 + η * Real.exp 1 := Real.exp_log (by linarith)
    have hmul := mul_le_mul_of_nonneg_left het (Real.exp_pos (-1)).le
    have hsimp : Real.exp (-1) * (1 + η * Real.exp 1) = Real.exp (-1) + η := by
      rw [mul_add, mul_one, mul_comm η (Real.exp 1), ← mul_assoc, ← Real.exp_add]
      simp
    linarith
  linarith

end OMA.Proof_mo_109658_c2

theorem OMA.solution : type_of% @OMA.S_mo_109658_c2.main := by
  exact ⟨OMA.Proof_mo_109658_c2.part1,
         OMA.Proof_mo_109658_c2.part2,
         OMA.Proof_mo_109658_c2.part3,
         ⟨OMA.Proof_mo_109658_c2.part4a, OMA.Proof_mo_109658_c2.part4b⟩⟩
