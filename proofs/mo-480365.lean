import OMAStatements.S_mo_480365

namespace OMA.P480365

open Real Finset Filter MeasureTheory

/-- The completely multiplicative function `n ↦ n ^ (-σ)`. -/
noncomputable def fs (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' m n := by
    push_cast
    exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)

lemma fs_apply (σ : ℝ) (n : ℕ) : fs σ n = (n : ℝ) ^ (-σ) := rfl

/-- Rankin's trick. -/
lemma rankin {σ : ℝ} (hσ : 0 < σ) (X N : ℕ) :
    ((Nat.smoothNumbersUpTo X N).card : ℝ) ≤
      (X : ℝ) ^ σ * ∏ p ∈ N.primesBelow, (1 - fs σ p)⁻¹ := by
  classical
  have hlt : ∀ {p : ℕ}, p.Prime → ‖fs σ p‖ < 1 := by
    intro p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have h2 : (0 : ℝ) ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    rw [fs_apply, Real.norm_eq_abs, abs_of_nonneg h2]
    exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
  have hS := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hlt N).2
  set T : Finset N.smoothNumbers := (Nat.smoothNumbersUpTo X N).subtype (· ∈ N.smoothNumbers)
    with hT
  have hcard : (Nat.smoothNumbersUpTo X N).card = T.card := by
    rw [hT, Finset.card_subtype]
    congr 1
    symm
    rw [Finset.filter_eq_self]
    intro n hn
    exact (Nat.mem_smoothNumbersUpTo.mp hn).2
  have hsum : ∑ m ∈ T, fs σ (m : ℕ) ≤ ∏ p ∈ N.primesBelow, (1 - fs σ p)⁻¹ :=
    sum_le_hasSum T (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hS
  have hX0 : (0 : ℝ) ≤ (X : ℝ) ^ σ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hle : (T.card : ℝ) ≤ ∑ m ∈ T, (X : ℝ) ^ σ * fs σ (m : ℕ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m hm
    have hmX : (m : ℕ) ≤ X := (Nat.mem_smoothNumbersUpTo.mp (Finset.mem_subtype.mp hm)).1
    have hm0 : 0 < (m : ℕ) := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers m.2)
    have hm0' : (0 : ℝ) < ((m : ℕ) : ℝ) := by exact_mod_cast hm0
    rw [fs_apply, Real.rpow_neg hm0'.le, Nat.cast_one, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hm0' σ), one_mul]
    exact Real.rpow_le_rpow hm0'.le (by exact_mod_cast hmX) hσ.le
  rw [hcard]
  calc (T.card : ℝ) ≤ ∑ m ∈ T, (X : ℝ) ^ σ * fs σ (m : ℕ) := hle
    _ = (X : ℝ) ^ σ * ∑ m ∈ T, fs σ (m : ℕ) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hX0

lemma sum_rpow_neg_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (1 - σ) / (1 - σ) := by
  have hpos : 0 < 1 - σ := by linarith
  induction N with
  | zero =>
    simp [Real.zero_rpow (by linarith : (-σ) ≠ 0), Real.zero_rpow (by linarith : (1 - σ) ≠ 0)]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    set u : ℝ := ((N + 1 : ℕ) : ℝ) with hu
    have hu1 : (1 : ℝ) ≤ u := by rw [hu]; push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hu0 : 0 < u := by linarith
    have hs : -1 ≤ -1 / u := by
      rw [neg_div, neg_le_neg_iff, div_le_one hu0]; exact hu1
    have hN0 : u * (1 + -1 / u) = u - 1 := by
      rw [mul_add, mul_one, mul_div_assoc', mul_neg, mul_one, neg_div, div_self hu0.ne']; ring
    have hN : (N : ℝ) = u * (1 + -1 / u) := by
      rw [hN0, hu]; push_cast; ring
    have hnn : 0 ≤ 1 + -1 / u := by linarith
    have hb := rpow_one_add_le_one_add_mul_self hs hpos.le (by linarith : 1 - σ ≤ 1)
    have e1 : u ^ (-σ) = u ^ (1 - σ) / u := by
      rw [← Real.rpow_sub_one hu0.ne']; congr 1; ring
    have hupos : 0 ≤ u ^ (1 - σ) := Real.rpow_nonneg hu0.le _
    have key : (1 - σ) * u ^ (-σ) + (N : ℝ) ^ (1 - σ) ≤ u ^ (1 - σ) := by
      rw [hN, Real.mul_rpow hu0.le hnn]
      have h3 : u ^ (1 - σ) * (1 + -1 / u) ^ (1 - σ) ≤ u ^ (1 - σ) * (1 + (1 - σ) * (-1 / u)) :=
        mul_le_mul_of_nonneg_left hb hupos
      have h4 : u ^ (1 - σ) * (1 + (1 - σ) * (-1 / u)) = u ^ (1 - σ) - (1 - σ) * (u ^ (1 - σ) / u) := by
        ring
      rw [e1]
      linarith
    have h1 : (∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ (-σ)) * (1 - σ) ≤ (N : ℝ) ^ (1 - σ) := by
      have := ih; rwa [le_div_iff₀ hpos] at this
    rw [le_div_iff₀ hpos, add_mul]
    linarith [key, h1]

lemma prod_le_exp {σ : ℝ} (hσ0 : 0 < σ) (N : ℕ) :
    ∏ p ∈ N.primesBelow, (1 - fs σ p)⁻¹ ≤
      Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * ∑ p ∈ N.primesBelow, (p : ℝ) ^ (-σ)) := by
  set C := (1 - (2 : ℝ) ^ (-σ))⁻¹ with hC
  have h2 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hC0 : 0 < 1 - (2 : ℝ) ^ (-σ) := by linarith
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    have hp' := Nat.prime_of_mem_primesBelow hp
    have : (p : ℝ) ^ (-σ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp'.one_lt) (by linarith)
    rw [fs_apply]
    exact inv_nonneg.mpr (by linarith)
  · intro p hp
    have hp' := Nat.prime_of_mem_primesBelow hp
    rw [fs_apply]
    set t := (p : ℝ) ^ (-σ) with ht
    have ht0 : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have ht2 : t ≤ (2 : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp'.two_le) (by linarith)
    have h1t : 0 < 1 - t := by linarith
    have e : (1 - t)⁻¹ = 1 + t / (1 - t) := by field_simp; ring
    have hdiv : t / (1 - t) ≤ C * t := by
      have := div_le_div_of_nonneg_left ht0 hC0 (by linarith : 1 - (2 : ℝ) ^ (-σ) ≤ 1 - t)
      rw [hC, ← div_eq_inv_mul]
      exact this
    rw [e]
    linarith [Real.add_one_le_exp (C * t)]

/-- Combined Rankin bound. -/
lemma card_smooth_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (X N : ℕ) :
    ((Nat.smoothNumbersUpTo X N).card : ℝ) ≤
      (X : ℝ) ^ σ * Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * ((N : ℝ) ^ (1 - σ) / (1 - σ))) := by
  have h2 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hC0 : 0 ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ := inv_nonneg.mpr (by linarith)
  have hsub : ∑ p ∈ N.primesBelow, (p : ℝ) ^ (-σ) ≤ ∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ (-σ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_lt (Nat.lt_of_mem_primesBelow hp)
    · intro i _ _
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hX0 : (0 : ℝ) ≤ (X : ℝ) ^ σ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine (rankin hσ0 X N).trans (mul_le_mul_of_nonneg_left ((prod_le_exp hσ0 N).trans ?_) hX0)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hC0
  exact hsub.trans (sum_rpow_neg_le hσ0 hσ1 N)

open OMA.S_mo_480365 in
lemma vol_le (x : ℕ) (y : ℝ) :
    volume (Covered x y) ≤
      ENNReal.ofReal (((Nat.smoothNumbersUpTo x (⌊y⌋₊ + 1)).card : ℝ) *
        ((Nat.smoothNumbersUpTo x (⌊y⌋₊ + 1)).card : ℝ) * (2 * approximationRadius x)) := by
  classical
  set S := Nat.smoothNumbersUpTo x (⌊y⌋₊ + 1) with hSdef
  have mem : ∀ {n : ℕ}, n ≤ x → IsSmooth y n → n ∈ S := by
    intro n hn hs
    rw [hSdef, Nat.mem_smoothNumbersUpTo]
    refine ⟨hn, ?_⟩
    rw [Nat.mem_smoothNumbers']
    intro p hp hpn
    exact Nat.lt_succ_of_le (Nat.le_floor (hs.2 p hp hpn))
  have hsub : Covered x y ⊆
      ⋃ ab ∈ S ×ˢ S, Set.Icc ((ab.1 : ℝ) / ab.2 - approximationRadius x) ((ab.1 : ℝ) / ab.2 + approximationRadius x) := by
    rintro t ⟨-, q, ⟨⟨a, b, ha, hb, hsa, hsb, rfl⟩, -⟩, hq⟩
    simp only [Set.mem_iUnion]
    refine ⟨(a, b), Finset.mem_product.mpr ⟨mem ha hsa, mem hb hsb⟩, ?_⟩
    rw [abs_le] at hq
    simp only [Set.mem_Icc]
    constructor <;> linarith [hq.1, hq.2]
  calc volume (Covered x y)
      ≤ volume (⋃ ab ∈ S ×ˢ S, Set.Icc ((ab.1 : ℝ) / ab.2 - approximationRadius x) ((ab.1 : ℝ) / ab.2 + approximationRadius x)) :=
        measure_mono hsub
    _ ≤ ∑ ab ∈ S ×ˢ S, volume (Set.Icc ((ab.1 : ℝ) / ab.2 - approximationRadius x) ((ab.1 : ℝ) / ab.2 + approximationRadius x)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ ab ∈ S ×ˢ S, ENNReal.ofReal (2 * approximationRadius x) := by
        apply Finset.sum_congr rfl
        intro ab _
        rw [Real.volume_Icc]
        congr 1
        ring
    _ = ENNReal.ofReal ((S.card : ℝ) * (S.card : ℝ) * (2 * approximationRadius x)) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (S.card : ℝ) * (S.card : ℝ)),
          ENNReal.ofReal_mul (Nat.cast_nonneg S.card), ENNReal.ofReal_natCast, Nat.cast_mul]

/-- Part 1. -/
theorem part1 : ∀ a : ℝ, 1 < a → a < 200 / 199 →
    Tendsto (fun x : ℕ => volume (OMA.S_mo_480365.Covered x (Real.log x ^ a))) atTop (nhds 0) := by
  intro a ha1 ha2
  have ha0 : 0 < a := by linarith
  have hinv1 : 1 / a < 1 := by rw [div_lt_one ha0]; exact ha1
  have hinv2 : 199 / 200 < 1 / a := by
    rw [lt_div_iff₀ ha0]; linarith
  set σ : ℝ := (1 - 1 / a + 1 / 200) / 2 with hσ
  have hσ0 : 0 < σ := by rw [hσ]; linarith
  have hσ1 : σ < 1 := by rw [hσ]; linarith
  have hσc : 2 * σ < 1 / 100 := by rw [hσ]; linarith
  have hσb : 1 - 1 / a < σ := by rw [hσ]; linarith
  set β : ℝ := a * (1 - σ) with hβ
  have hβ1 : β < 1 := by
    have : 1 - σ < 1 / a := by linarith
    have := mul_lt_mul_of_pos_left this ha0
    rw [hβ]; rwa [mul_one_div_cancel ha0.ne'] at this
  set c : ℝ := 1 / 100 - 2 * σ with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have h2 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set C : ℝ := (1 - (2 : ℝ) ^ (-σ))⁻¹ with hC
  have hC0 : 0 < C := inv_pos.mpr (by linarith)
  set D : ℝ := 4 * C / (1 - σ) with hD
  have hD0 : 0 < D := by rw [hD]; apply div_pos (by linarith) (by linarith)
  -- eventually in L
  have hev : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ D * L ^ β ≤ c / 2 * L := by
    have h1 := tendsto_rpow_neg_atTop (show 0 < 1 - β by linarith)
    have h2 : ∀ᶠ L : ℝ in atTop, L ^ (-(1 - β)) ≤ c / (2 * D) :=
      (h1.eventually (ge_mem_nhds (div_pos hc0 (by linarith))))
    filter_upwards [h2, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    refine ⟨hL1, ?_⟩
    have hL0 : 0 < L := by linarith
    have e : L ^ β = L ^ (-(1 - β)) * L := by
      rw [← Real.rpow_add_one hL0.ne']; congr 1; ring
    rw [e]
    have : D * (L ^ (-(1 - β)) * L) ≤ D * (c / (2 * D) * L) := by
      apply mul_le_mul_of_nonneg_left _ hD0.le
      exact mul_le_mul_of_nonneg_right hL hL0.le
    calc D * (L ^ (-(1 - β)) * L) ≤ D * (c / (2 * D) * L) := this
      _ = c / 2 * L := by
          have := hD0.ne'
          first | (field_simp; done) | (field_simp; ring)
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevx := hlog.eventually hev
  -- the bounding function
  set g : ℕ → ℝ := fun x => 2 * Real.exp (-(c / 2) * Real.log x) with hg
  have hgt : Tendsto g atTop (nhds 0) := by
    have := (Real.tendsto_exp_atBot.comp (hlog.const_mul_atTop_of_neg (by linarith : -(c / 2) < 0)))
    have := this.const_mul 2
    simpa [hg, Function.comp] using this
  have hgt' : Tendsto (fun x => ENNReal.ofReal (g x)) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal hgt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgt'
    (Eventually.of_forall fun _ => by simp) ?_
  filter_upwards [hevx, eventually_ge_atTop 1] with x hx hx1
  obtain ⟨hL1, hLD⟩ := hx
  set L := Real.log x with hL
  refine (vol_le x (L ^ a)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx1
  set N : ℕ := ⌊L ^ a⌋₊ + 1 with hN
  set card : ℝ := ((Nat.smoothNumbersUpTo x N).card : ℝ) with hcard
  have hy1 : 1 ≤ L ^ a := Real.one_le_rpow hL1 ha0.le
  have hNle : (N : ℝ) ≤ 2 * L ^ a := by
    rw [hN]; push_cast
    linarith [Nat.floor_le (show 0 ≤ L ^ a by linarith)]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hNpow : (N : ℝ) ^ (1 - σ) ≤ 2 * L ^ β := by
    calc (N : ℝ) ^ (1 - σ) ≤ (2 * L ^ a) ^ (1 - σ) := Real.rpow_le_rpow hN0 hNle (by linarith)
      _ = (2 : ℝ) ^ (1 - σ) * (L ^ a) ^ (1 - σ) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * (L ^ a) ^ (1 - σ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
          calc (2 : ℝ) ^ (1 - σ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
      _ = 2 * L ^ β := by rw [hβ, ← Real.rpow_mul (by linarith)]
  have hcb := card_smooth_le hσ0 hσ1 x N
  set E : ℝ := C * ((N : ℝ) ^ (1 - σ) / (1 - σ)) with hEdef
  have hE : E ≤ D / 2 * L ^ β := by
    have h1σ : 0 < 1 - σ := by linarith
    have h1σ' := h1σ.ne'
    have : (N : ℝ) ^ (1 - σ) / (1 - σ) ≤ 2 * L ^ β / (1 - σ) :=
      div_le_div_of_nonneg_right hNpow h1σ.le
    calc E = C * ((N : ℝ) ^ (1 - σ) / (1 - σ)) := rfl
      _ ≤ C * (2 * L ^ β / (1 - σ)) := mul_le_mul_of_nonneg_left this hC0.le
      _ = D / 2 * L ^ β := by
          rw [hD]
          first | (field_simp; done) | (field_simp; ring)
  have hxσ : (x : ℝ) ^ σ = Real.exp (L * σ) := Real.rpow_def_of_pos hxpos σ
  have hcard0 : 0 ≤ card := Nat.cast_nonneg _
  have hcb' : card ≤ Real.exp (σ * L + E) := by
    rw [Real.exp_add, show σ * L = L * σ by ring, ← hxσ]
    exact hcb
  have hrad : OMA.S_mo_480365.approximationRadius x = Real.exp (L * (-1 / 100)) := by
    rw [OMA.S_mo_480365.approximationRadius]; exact Real.rpow_def_of_pos hxpos _
  rw [hrad]
  have hsq : card * card ≤ Real.exp (σ * L + E) * Real.exp (σ * L + E) :=
    mul_le_mul hcb' hcb' hcard0 (Real.exp_pos _).le
  calc card * card * (2 * Real.exp (L * (-1 / 100)))
      ≤ Real.exp (σ * L + E) * Real.exp (σ * L + E) * (2 * Real.exp (L * (-1 / 100))) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = 2 * Real.exp (2 * E - c * L) := by
        rw [show 2 * E - c * L = (σ * L + E) + (σ * L + E) + L * (-1 / 100) by rw [hc]; ring,
          Real.exp_add (σ * L + E + (σ * L + E)) (L * (-1 / 100)),
          Real.exp_add (σ * L + E) (σ * L + E)]
        ring
    _ ≤ g x := by
        show 2 * Real.exp (2 * E - c * L) ≤ 2 * Real.exp (-(c / 2) * L)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have : 2 * E ≤ D * L ^ β := by linarith
        linarith

/-- Bucket pigeonhole. -/
lemma bucket {r : ℝ} (hr : 0 < r) (x : ℕ) (A : Finset ℕ) (hA0 : ∀ n ∈ A, 0 < n)
    (hAx : ∀ n ∈ A, n ≤ x) (hcard : Real.log x / Real.log (1 + r) + 1 < A.card) :
    ∃ m ∈ A, ∃ n ∈ A, m < n ∧ (n : ℝ) / m < 1 + r := by
  have hl : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  set j : ℕ → ℕ := fun n => ⌊Real.log n / Real.log (1 + r)⌋₊ with hj
  set t : Finset ℕ := Finset.range (⌊Real.log x / Real.log (1 + r)⌋₊ + 1) with ht
  have hx0 : 0 ≤ Real.log x / Real.log (1 + r) := by
    apply div_nonneg _ hl.le
    exact Real.log_natCast_nonneg x
  have htc : t.card < A.card := by
    rw [ht, Finset.card_range]
    have h1 : ((⌊Real.log x / Real.log (1 + r)⌋₊ + 1 : ℕ) : ℝ) < A.card := by
      push_cast
      linarith [Nat.floor_le hx0]
    exact_mod_cast h1
  have hmaps : Set.MapsTo j A t := by
    intro n hn
    simp only [Finset.mem_coe, ht, Finset.mem_range, hj]
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_floor
    apply div_le_div_of_nonneg_right _ hl.le
    apply Real.log_le_log (by exact_mod_cast hA0 n hn) (by exact_mod_cast hAx n hn)
  obtain ⟨m, hm, n, hn, hne, hjeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to htc hmaps
  have key : ∀ m ∈ A, ∀ n ∈ A, m < n → j m = j n → ∃ m ∈ A, ∃ n ∈ A, m < n ∧ (n : ℝ) / m < 1 + r := by
    intro m hm n hn hmn hjmn
    refine ⟨m, hm, n, hn, hmn, ?_⟩
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hA0 m hm
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hA0 n hn
    have hu0 : 0 ≤ Real.log m / Real.log (1 + r) :=
      div_nonneg (Real.log_natCast_nonneg m) hl.le
    have h1 : Real.log n / Real.log (1 + r) < Real.log m / Real.log (1 + r) + 1 := by
      have a1 := Nat.lt_floor_add_one (Real.log n / Real.log (1 + r))
      have a2 := Nat.floor_le hu0
      have : (⌊Real.log n / Real.log (1 + r)⌋₊ : ℝ) = ⌊Real.log m / Real.log (1 + r)⌋₊ := by
        simp only [hj] at hjmn
        rw [hjmn]
      linarith
    have h2 : Real.log n - Real.log m < Real.log (1 + r) := by
      have := (div_lt_iff₀ hl).mp (by
        rw [sub_div]; linarith : (Real.log n - Real.log m) / Real.log (1 + r) < 1)
      linarith
    rw [← Real.log_div hn0.ne' hm0.ne'] at h2
    exact (Real.log_lt_log_iff (div_pos hn0 hm0) (by linarith)).mp h2
  rcases lt_or_gt_of_ne hne with h | h
  · exact key m hm n hn h hjeq
  · exact key n hn m hm h hjeq.symm

/-- Eventual real estimate for part 2. -/
lemma asymp {a : ℝ} (ha : 100 / 99 < a) :
    ∀ᶠ L : ℝ in atTop, 50 ≤ L ^ a ∧ 1 ≤ L / Real.log (L ^ a) - 1 ∧
      2 ≤ Real.log L ∧ 0 ≤ (a - 1) * Real.log L - Real.log 16 ∧
      (L / Real.log (L ^ a)) * ((a - 1) * Real.log L - Real.log 16) - a * Real.log L >
        Real.log 4 + Real.log L + L / 100 := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  set δ : ℝ := 1 - 1 / a - 1 / 100 with hδ
  have hinv : 1 / a < 99 / 100 := by rw [div_lt_iff₀ ha0]; linarith
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hlogt : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hya : Tendsto (fun L : ℝ => L ^ a) atTop atTop := tendsto_rpow_atTop ha0
  have ho := Real.isLittleO_log_id_atTop
  have e1 : ∀ᶠ L : ℝ in atTop, ‖Real.log L‖ ≤ (min (δ / (4 * (a + 1))) (1 / (2 * a))) * ‖L‖ :=
    ho.bound (lt_min (div_pos hδ0 (by linarith)) (div_pos one_pos (by linarith)))
  filter_upwards [hya.eventually (eventually_ge_atTop 50), e1, eventually_ge_atTop (1 : ℝ),
    hlogt.eventually (eventually_ge_atTop (2 : ℝ)),
    hlogt.eventually (eventually_ge_atTop (Real.log 16 / (a - 1))),
    hlogt.eventually (eventually_ge_atTop (2 * Real.log 16 / (a * δ))),
    eventually_ge_atTop (8 * Real.log 4 / δ)] with L hy hb hL1 hl2 hl3 hl4 hL4
  have hL0 : 0 < L := by linarith
  set ℓ := Real.log L with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hlogy : Real.log (L ^ a) = a * ℓ := by rw [hℓ, Real.log_rpow hL0]
  rw [hlogy]
  have hb' : ℓ ≤ min (δ / (4 * (a + 1))) (1 / (2 * a)) * L := by
    simp only [id, Real.norm_eq_abs] at hb
    rw [abs_of_pos hℓ0, abs_of_pos hL0] at hb
    exact hb
  have hb1 : ℓ ≤ δ / (4 * (a + 1)) * L :=
    hb'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hL0.le)
  have hb2 : ℓ ≤ 1 / (2 * a) * L :=
    hb'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hL0.le)
  have haℓ : 0 < a * ℓ := mul_pos ha0 hℓ0
  have hane := ha0.ne'
  have hℓne := hℓ0.ne'
  have ha1ne : a + 1 ≠ 0 := by linarith
  refine ⟨hy, ?_, hl2, ?_, ?_⟩
  · -- L / (a ℓ) ≥ 2
    rw [le_sub_iff_add_le, le_div_iff₀ haℓ]
    have : a * ℓ ≤ L / 2 := by
      have := mul_le_mul_of_nonneg_left hb2 ha0.le
      calc a * ℓ ≤ a * (1 / (2 * a) * L) := this
        _ = L / 2 := by first | (field_simp; done) | (field_simp; ring)
    linarith
  · have := (div_le_iff₀ ha1).mp hl3
    linarith
  · -- main inequality
    have hk : L / (a * ℓ) * ((a - 1) * ℓ - Real.log 16) =
        (1 - 1 / a) * L - Real.log 16 / (a * ℓ) * L := by
      first | (field_simp; done) | (field_simp; ring)
    rw [hk]
    have hq : Real.log 16 / (a * ℓ) ≤ δ / 2 := by
      rw [div_le_iff₀ haℓ]
      have := (div_le_iff₀ (mul_pos ha0 hδ0)).mp hl4
      nlinarith
    have hq' : Real.log 16 / (a * ℓ) * L ≤ δ / 2 * L := mul_le_mul_of_nonneg_right hq hL0.le
    have h40 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have h4 : Real.log 4 ≤ δ / 8 * L := by
      have := (div_le_iff₀ hδ0).mp hL4
      linarith
    have h5 : (a + 1) * ℓ ≤ δ / 4 * L := by
      have := mul_le_mul_of_nonneg_left hb1 (by linarith : (0 : ℝ) ≤ a + 1)
      calc (a + 1) * ℓ ≤ (a + 1) * (δ / (4 * (a + 1)) * L) := this
        _ = δ / 4 * L := by first | (field_simp; done) | (field_simp; ring)
    have hδe : (1 - 1 / a) * L = δ * L + L / 100 := by rw [hδ]; ring
    linarith

open OMA.S_mo_480365 in
/-- Products of `k` distinct primes `≤ n0`. -/
lemma prodset (n0 k x : ℕ) (y : ℝ) (hn0y : (n0 : ℝ) ≤ y) (hx : (n0 : ℝ) ^ k ≤ x) :
    ∃ A : Finset ℕ, A.card = (Nat.primesLE n0).card.choose k ∧ (∀ n ∈ A, 0 < n) ∧
      (∀ n ∈ A, n ≤ x) ∧ (∀ n ∈ A, IsSmooth y n) := by
  classical
  have hprimes : ∀ s ∈ (Nat.primesLE n0).powersetCard k, ∀ p ∈ s, p.Prime := by
    intro s hs p hp
    exact Nat.prime_of_mem_primesLE ((Finset.mem_powersetCard.mp hs).1 hp)
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) ((Nat.primesLE n0).powersetCard k) := by
    intro s hs t ht hst
    have h1 := Nat.primeFactors_prod (hprimes s hs)
    have h2 := Nat.primeFactors_prod (hprimes t ht)
    have hst' : ∏ p ∈ s, p = ∏ p ∈ t, p := hst
    calc s = (∏ p ∈ s, p).primeFactors := h1.symm
      _ = (∏ p ∈ t, p).primeFactors := by rw [hst']
      _ = t := h2
  have hx' : n0 ^ k ≤ x := by exact_mod_cast hx
  refine ⟨((Nat.primesLE n0).powersetCard k).image (fun s => ∏ p ∈ s, p), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard]
  · intro n hn
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.prod_pos fun p hp => (hprimes s hs p hp).pos
  · intro n hn
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
    have hsc : s.card = k := (Finset.mem_powersetCard.mp hs).2
    have h1 : ∏ p ∈ s, p ≤ n0 ^ k := by
      rw [← hsc]
      apply Finset.prod_le_pow_card
      intro p hp
      exact Nat.le_of_mem_primesLE ((Finset.mem_powersetCard.mp hs).1 hp)
    exact h1.trans hx'
  · intro n hn
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
    have hne : ∏ q ∈ s, q ≠ 0 := (Finset.prod_pos fun q hq => (hprimes s hs q hq).pos).ne'
    refine ⟨Nat.pos_of_ne_zero hne, ?_⟩
    intro p hp hpd
    have hmem : p ∈ (∏ q ∈ s, q).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hne⟩
    rw [Nat.primeFactors_prod (hprimes s hs)] at hmem
    have := Nat.le_of_mem_primesLE ((Finset.mem_powersetCard.mp hs).1 hmem)
    calc (p : ℝ) ≤ n0 := by exact_mod_cast this
      _ ≤ y := hn0y

/-- Chebyshev-type lower bound: `π(n) ≥ n / (4 log n)` for `n ≥ 49`. -/
lemma pi_lower (n : ℕ) (hn : (49 : ℝ) ≤ n) :
    (n : ℝ) / 4 ≤ (Nat.primeCounting n : ℝ) * Real.log n := by
  have hn0pos : (0 : ℝ) < n := by linarith
  have hpsi := Chebyshev.psi_ge n
  have hpsi2 := Chebyshev.psi_le_primeCounting_mul_log n
  have hlogn1 : Real.log (n + 1) ≤ (n : ℝ) / 3 := by
    have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ n + 1) (by norm_num : (0 : ℝ) < 1 / 2)
    have hs : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) = Real.sqrt (n + 1) := (Real.sqrt_eq_rpow _).symm
    rw [hs] at h
    have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1)
    have hs7 : 7 ≤ Real.sqrt (n + 1) := by
      have := Real.sqrt_le_sqrt (show (7 : ℝ) ^ 2 ≤ n + 1 by nlinarith)
      rwa [Real.sqrt_sq (by norm_num)] at this
    nlinarith [mul_le_mul_of_nonneg_left hs7 (by linarith : (0 : ℝ) ≤ Real.sqrt (n + 1))]
  have hlog2 := Real.log_two_gt_d9
  have hmul : (n : ℝ) * 0.6931471803 ≤ n * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2.le hn0pos.le
  linarith [hpsi, hpsi2, hlogn1, hmul]

/-- `(P / (2k))^k ≤ C(P, k)` when `2k ≤ P`. -/
lemma choose_lower (P k : ℕ) (hk : 0 < k) (h2kP : 2 * (k : ℝ) ≤ P) :
    ((P : ℝ) / (2 * k)) ^ k ≤ (P.choose k : ℝ) := by
  have h1 := Nat.pow_le_choose (α := ℝ) k P
  have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hkP : k ≤ P := by
    have : (k : ℝ) ≤ P := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    exact_mod_cast this
  have hsub : (P : ℝ) / 2 ≤ ((P + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  calc ((P : ℝ) / (2 * k)) ^ k = ((P : ℝ) / 2) ^ k / (k : ℝ) ^ k := by
        rw [← div_pow, div_div]
    _ ≤ ((P + 1 - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := by
        apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hsub k)
          (by exact_mod_cast Nat.factorial_pos k) hfac
    _ ≤ _ := h1

/-- The main counting inequality for part 2. -/
lemma choose_big {a L : ℝ} (ha : 100 / 99 < a) (hL0 : 0 < L)
    (hy50 : 50 ≤ L ^ a) (hk1 : 1 ≤ L / Real.log (L ^ a) - 1) (hl2 : 2 ≤ Real.log L)
    (hQ0 : 0 ≤ (a - 1) * Real.log L - Real.log 16)
    (hmain : (L / Real.log (L ^ a)) * ((a - 1) * Real.log L - Real.log 16) - a * Real.log L >
        Real.log 4 + Real.log L + L / 100) :
    Real.exp (Real.log 4 + Real.log L + L / 100) <
      ((Nat.primesLE ⌊L ^ a⌋₊).card.choose ⌊L / Real.log (L ^ a)⌋₊ : ℝ) := by
  have ha0 : 0 < a := by linarith
  have hℓ0 : 0 < Real.log L := by linarith
  set y : ℝ := L ^ a with hy
  have hy0 : 0 < y := by linarith
  have hlogy : Real.log y = a * Real.log L := by rw [hy, Real.log_rpow hL0]
  have hlogy0 : 0 < Real.log y := by rw [hlogy]; exact mul_pos ha0 hℓ0
  set n0 : ℕ := ⌊y⌋₊ with hn0
  set k : ℕ := ⌊L / Real.log y⌋₊ with hk
  set P : ℕ := (Nat.primesLE n0).card with hP
  have hn0y : (n0 : ℝ) ≤ y := Nat.floor_le hy0.le
  have hky : (k : ℝ) * Real.log y ≤ L := by
    have : (k : ℝ) ≤ L / Real.log y := Nat.floor_le (div_nonneg hL0.le hlogy0.le)
    calc (k : ℝ) * Real.log y ≤ L / Real.log y * Real.log y :=
          mul_le_mul_of_nonneg_right this hlogy0.le
      _ = L := div_mul_cancel₀ L hlogy0.ne'
  have hfl : y < (n0 : ℝ) + 1 := Nat.lt_floor_add_one y
  have hn0big : (49 : ℝ) ≤ n0 := by linarith
  have hn0pos : (0 : ℝ) < n0 := by linarith
  have hlogn0y : Real.log n0 ≤ Real.log y := Real.log_le_log hn0pos hn0y
  have hPpi : (P : ℝ) = Nat.primeCounting n0 := by
    rw [hP, Nat.primesLE_card_eq_primeCounting]
  have hPlow : (n0 : ℝ) / 4 ≤ P * Real.log n0 := by
    rw [hPpi]; exact pi_lower n0 hn0big
  have hy2 : y / 2 ≤ n0 := by linarith
  have hPmul : (P : ℝ) * Real.log n0 ≤ P * Real.log y :=
    mul_le_mul_of_nonneg_left hlogn0y (Nat.cast_nonneg _)
  have h3 : y ≤ P * (8 * Real.log y) := by linarith
  have hkfl : L / Real.log y < (k : ℝ) + 1 := Nat.lt_floor_add_one (L / Real.log y)
  have hkpos : (1 : ℝ) ≤ k := by linarith
  have hkpos' : (0 : ℝ) < k := by linarith
  have hkge : L / Real.log y - 1 ≤ k := by linarith
  set Q : ℝ := L ^ (a - 1) / 16 with hQ
  have hQpos : 0 < Q := div_pos (Real.rpow_pos_of_pos hL0 _) (by norm_num)
  have hQlog : Real.log Q = (a - 1) * Real.log L - Real.log 16 := by
    rw [hQ, Real.log_div (Real.rpow_pos_of_pos hL0 _).ne' (by norm_num), Real.log_rpow hL0]
  have hQ1 : 1 ≤ Q := by
    rw [← Real.exp_log hQpos]
    exact Real.one_le_exp (by rw [hQlog]; exact hQ0)
  have hyL : y = L ^ (a - 1) * L := by
    rw [hy, ← Real.rpow_add_one hL0.ne']; congr 1; ring
  have hPk : Q ≤ P / (2 * k) := by
    rw [le_div_iff₀ (by linarith)]
    have h2 : Q * (2 * k) * (8 * Real.log y) ≤ y := by
      calc Q * (2 * k) * (8 * Real.log y) = L ^ (a - 1) * (k * Real.log y) := by rw [hQ]; ring
        _ ≤ L ^ (a - 1) * L := mul_le_mul_of_nonneg_left hky (Real.rpow_nonneg hL0.le _)
        _ = y := hyL.symm
    have h4 : Q * (2 * k) * (8 * Real.log y) ≤ P * (8 * Real.log y) := h2.trans h3
    exact le_of_mul_le_mul_right h4 (by linarith)
  have h2kP : 2 * (k : ℝ) ≤ P := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * k)).mp hPk
    nlinarith
  have hchoose := choose_lower P k (by exact_mod_cast hkpos') h2kP
  have hQk : Real.exp (Real.log 4 + Real.log L + L / 100) < Q ^ k := by
    rw [← Real.exp_log (pow_pos hQpos k), Real.log_pow, hQlog]
    apply Real.exp_lt_exp.mpr
    have h1 : (L / Real.log y - 1) * ((a - 1) * Real.log L - Real.log 16) ≤
        k * ((a - 1) * Real.log L - Real.log 16) := mul_le_mul_of_nonneg_right hkge hQ0
    have h3' : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have h5 : (L / Real.log y - 1) * ((a - 1) * Real.log L - Real.log 16) =
        L / Real.log y * ((a - 1) * Real.log L - Real.log 16) -
          ((a - 1) * Real.log L - Real.log 16) := by ring
    have h6 : (a - 1) * Real.log L - Real.log 16 ≤ a * Real.log L := by nlinarith
    linarith
  have hQP : Q ^ k ≤ ((P : ℝ) / (2 * k)) ^ k := pow_le_pow_left₀ hQpos.le hPk k
  linarith

open OMA.S_mo_480365 in
/-- Part 2. -/
theorem part2 : ∀ a : ℝ, 100 / 99 < a →
    ∀ᶠ x : ℕ in atTop, ∃ q ∈ Quotients x (Real.log x ^ a) ∩ Set.Icc (1 / 2 : ℝ) 2,
      1 < q ∧ q - 1 < approximationRadius x := by
  intro a ha
  have ha0 : 0 < a := by linarith
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (asymp ha), eventually_ge_atTop 1] with x hx hx1
  obtain ⟨hy50, hk1, hl2, hQ0, hmain⟩ := hx
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx1
  have hL0' : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hL0 : 0 < Real.log (x : ℝ) := lt_of_le_of_ne hL0' (by
    intro h; rw [← h, Real.log_zero] at hl2; norm_num at hl2)
  have hbig := choose_big ha hL0 hy50 hk1 hl2 hQ0 hmain
  set L := Real.log (x : ℝ) with hL
  have hL1 : 1 < L := by
    have := Real.add_one_le_exp (Real.log L)
    rw [Real.exp_log hL0] at this
    linarith
  have hℓ0 : 0 < Real.log L := by linarith
  set y : ℝ := L ^ a with hy
  have hy0 : 0 < y := by linarith
  have hlogy0 : 0 < Real.log y := by
    rw [hy, Real.log_rpow hL0]; exact mul_pos ha0 hℓ0
  set n0 : ℕ := ⌊y⌋₊ with hn0
  set k : ℕ := ⌊L / Real.log y⌋₊ with hk
  have hn0y : (n0 : ℝ) ≤ y := Nat.floor_le hy0.le
  have hky : (k : ℝ) * Real.log y ≤ L := by
    have : (k : ℝ) ≤ L / Real.log y := Nat.floor_le (div_nonneg hL0.le hlogy0.le)
    calc (k : ℝ) * Real.log y ≤ L / Real.log y * Real.log y :=
          mul_le_mul_of_nonneg_right this hlogy0.le
      _ = L := div_mul_cancel₀ L hlogy0.ne'
  have hpow : (n0 : ℝ) ^ k ≤ x := by
    have hn0pos : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
    calc (n0 : ℝ) ^ k ≤ y ^ k := pow_le_pow_left₀ hn0pos hn0y k
      _ = Real.exp (k * Real.log y) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hy0, mul_comm]
      _ ≤ Real.exp L := Real.exp_le_exp.mpr hky
      _ = x := Real.exp_log hxpos
  obtain ⟨A, hAcard, hA0, hAx, hsmooth⟩ := prodset n0 k x y hn0y hpow
  set r : ℝ := approximationRadius x with hr
  have hrdef : r = Real.exp (L * (-1 / 100)) := by
    rw [hr, approximationRadius]; exact Real.rpow_def_of_pos hxpos _
  have hr0 : 0 < r := by rw [hrdef]; exact Real.exp_pos _
  have hr1 : r ≤ 1 := by
    rw [hrdef, Real.exp_le_one_iff]; linarith
  have hcount : L / Real.log (1 + r) + 1 < A.card := by
    have hl1 : r / 2 ≤ Real.log (1 + r) := by
      have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + r)
      have hne : (1 + r) ≠ 0 := by linarith
      have e : 1 - (1 + r)⁻¹ = r / (1 + r) := by
        rw [eq_div_iff hne, sub_mul, inv_mul_cancel₀ hne]; ring
      rw [e] at this
      have : r / 2 ≤ r / (1 + r) := div_le_div_of_nonneg_left hr0.le (by linarith) (by linarith)
      linarith
    have hl0 : 0 < Real.log (1 + r) := by linarith
    have he : r * Real.exp (L / 100) = 1 := by
      rw [hrdef, ← Real.exp_add, show L * (-1 / 100) + L / 100 = 0 by ring, Real.exp_zero]
    have hB1 : L / Real.log (1 + r) ≤ 2 * L * Real.exp (L / 100) := by
      rw [div_le_iff₀ hl0]
      have : 2 * L * Real.exp (L / 100) * (r / 2) = L := by
        calc 2 * L * Real.exp (L / 100) * (r / 2) = L * (r * Real.exp (L / 100)) := by ring
          _ = L := by rw [he, mul_one]
      calc L = 2 * L * Real.exp (L / 100) * (r / 2) := this.symm
        _ ≤ 2 * L * Real.exp (L / 100) * Real.log (1 + r) :=
            mul_le_mul_of_nonneg_left hl1 (mul_nonneg (by linarith) (Real.exp_pos _).le)
    have hB2 : 2 * L * Real.exp (L / 100) + 1 < Real.exp (Real.log 4 + Real.log L + L / 100) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (show (0 : ℝ) < 4 by norm_num),
        Real.exp_log hL0]
      have : 1 ≤ Real.exp (L / 100) := Real.one_le_exp (by linarith)
      nlinarith [mul_le_mul hL1.le this (by norm_num) (by linarith)]
    rw [hAcard]
    exact lt_of_le_of_lt (by linarith) (hB2.trans hbig)
  obtain ⟨m, hm, n, hn, hmn, hq⟩ := bucket hr0 x A hA0 hAx hcount
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hA0 m hm
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have hq1 : 1 < (n : ℝ) / m := by rw [one_lt_div hm0]; exact hmn'
  refine ⟨(n : ℝ) / m, ⟨⟨n, m, hAx n hn, hAx m hm, hsmooth n hn, hsmooth m hm, rfl⟩, ?_⟩, hq1, ?_⟩
  · rw [Set.mem_Icc]; constructor <;> linarith
  · linarith

end OMA.P480365

theorem OMA.solution : type_of% @OMA.S_mo_480365.main :=
  ⟨OMA.P480365.part1, OMA.P480365.part2⟩
