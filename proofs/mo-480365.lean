import OMAStatements.S_mo_480365

open OMA.S_mo_480365

namespace OMA.P_mo_480365

open Filter MeasureTheory Topology

private def smoothSet (x B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ B)

private lemma mem_smoothSet {x n : ℕ} {y : ℝ} :
    n ∈ smoothSet x ⌊y⌋₊ ↔ n ≤ x ∧ IsSmooth y n := by
  simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc, IsSmooth]
  constructor
  · rintro ⟨⟨h1, hx⟩, hfac⟩
    refine ⟨hx, h1, fun p hp hpd => ?_⟩
    have hle : p ≤ ⌊y⌋₊ := hfac p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
    by_cases hy : 0 ≤ y
    · exact (Nat.le_floor_iff hy).mp hle
    · have h0 : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      have := hp.two_le
      omega
  · rintro ⟨hx, hpos, hdiv⟩
    refine ⟨⟨hpos, hx⟩, fun p hp => ?_⟩
    have ⟨hp_prime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.le_floor (hdiv p hp_prime hpd)

private lemma mem_primesLE_iff {y : ℝ} (hy : 0 ≤ y) {p : ℕ} :
    p ∈ Nat.primesLE ⌊y⌋₊ ↔ p.Prime ∧ (p : ℝ) ≤ y := by
  rw [Nat.mem_primesLE]
  constructor
  · rintro ⟨hle, hp⟩
    exact ⟨hp, le_trans (by exact_mod_cast hle) (Nat.floor_le hy)⟩
  · rintro ⟨hp, hle⟩
    exact ⟨Nat.le_floor hle, hp⟩

/-! ### Part 1: Covering measure tends to 0 -/

private lemma geom_sum_range_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne]
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
    have hne : r - 1 ≠ 0 := by linarith
    have hne' : 1 - r ≠ 0 := by linarith
    field_simp
    ring]
  rw [inv_eq_one_div]
  gcongr
  linarith [pow_nonneg hr0 N]

private lemma sum_smooth_rpow_le (x : ℕ) (σ : ℝ) (hσ : 0 < σ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n.primeFactors ⊆ P),
      (n : ℝ) ^ (-σ) ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 x).filter (fun n => n.primeFactors ⊆ ∅) ⊆ {1} := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Finset.subset_empty] at hn ⊢
      by_contra h1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
      have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
      rw [hn.2] at hmem
      exact Finset.notMem_empty p hmem
    calc
      ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n.primeFactors ⊆ ∅), (n : ℝ) ^ (-σ)
          ≤ ∑ n ∈ ({1} : Finset ℕ), (n : ℝ) ^ (-σ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ = 1 := by simp
  | @insert p₀ P hp₀ ih =>
    have hp₀_prime : p₀.Prime := hP p₀ (Finset.mem_insert_self p₀ P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hp₀]
    set S_ins : Finset ℕ := (Finset.Icc 1 x).filter (fun n => n.primeFactors ⊆ insert p₀ P)
    set S_P : Finset ℕ := (Finset.Icc 1 x).filter (fun n => n.primeFactors ⊆ P)
    set g : ℕ → ℕ × ℕ := fun n => (n.factorization p₀, n / p₀ ^ (n.factorization p₀))
    have hmaps : ∀ n ∈ S_ins, g n ∈ Finset.range (x + 1) ×ˢ S_P := by
      intro n hn
      simp only [S_ins, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn_pos : 0 < n := hn.1.1
      have hn_ne : n ≠ 0 := hn_pos.ne'
      set k := n.factorization p₀
      have hdvd : p₀ ^ k ∣ n := Nat.ordProj_dvd n p₀
      have hmul : p₀ ^ k * (n / p₀ ^ k) = n := Nat.mul_div_cancel' hdvd
      have hk_le : k < x + 1 := by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : 2 ^ k ≤ p₀ ^ k := Nat.pow_le_pow_left hp₀_prime.two_le k
        have h3 : p₀ ^ k ≤ n := Nat.le_of_dvd hn_pos hdvd
        exact Nat.lt_succ_of_le (h1.le.trans (h2.trans (h3.trans hn.1.2)))
      have hm_mem : n / p₀ ^ k ∈ S_P := by
        simp only [S_P, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, le_trans (Nat.div_le_self _ _) hn.1.2⟩, ?_⟩
        · have : 0 < n / p₀ ^ k := by
            by_contra h0
            push_neg at h0
            have : n / p₀ ^ k = 0 := Nat.le_zero.mp h0
            rw [this, mul_zero] at hmul
            exact hn_ne hmul.symm
          exact this
        · intro q hq
          have ⟨hq_prime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
          have hqn : q ∣ n := dvd_trans hqd (Nat.div_dvd_of_dvd hdvd)
          have hqmem : q ∈ insert p₀ P := hn.2 (Nat.mem_primeFactors.mpr ⟨hq_prime, hqn, hn_ne⟩)
          rcases Finset.mem_insert.mp hqmem with hqp₀ | hqP
          · exfalso
            rw [hqp₀] at hqd
            have hpow : p₀ ^ (k + 1) ∣ n := by
              rw [← hmul, pow_succ]
              exact mul_dvd_mul_left _ hqd
            have hle := (hp₀_prime.pow_dvd_iff_le_factorization hn_ne).mp hpow
            omega
          · exact hqP
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_le, hm_mem⟩
    have hinj : Set.InjOn g S_ins := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 : p₀ ^ (n₁.factorization p₀) * (n₁ / p₀ ^ (n₁.factorization p₀)) = n₁ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ p₀)
      have h2 : p₀ ^ (n₂.factorization p₀) * (n₂ / p₀ ^ (n₂.factorization p₀)) = n₂ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ p₀)
      have he1 : (g n₁).1 = (g n₂).1 := congrArg Prod.fst heq
      have he2 : (g n₁).2 = (g n₂).2 := congrArg Prod.snd heq
      dsimp only [g] at he1 he2
      rw [← h1, ← h2, he2, he1]
    have hsum_le :
        Finset.sum S_ins (fun n => (n : ℝ) ^ (-σ)) ≤
          ∑ km ∈ Finset.range (x + 1) ×ˢ S_P, ((p₀ ^ km.1 * km.2 : ℕ) : ℝ) ^ (-σ) := by
      have hrewrite :
          Finset.sum S_ins (fun n => (n : ℝ) ^ (-σ)) =
            Finset.sum S_ins (fun n => ((p₀ ^ (g n).1 * (g n).2 : ℕ) : ℝ) ^ (-σ)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        congr 2
        exact (Nat.mul_div_cancel' (Nat.ordProj_dvd n p₀)).symm
      rw [hrewrite, ← Finset.sum_image (f := fun km : ℕ × ℕ => ((p₀ ^ km.1 * km.2 : ℕ) : ℝ) ^ (-σ)) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      intro km hkm
      rcases Finset.mem_image.mp hkm with ⟨n, hn, rfl⟩
      exact hmaps n hn
    have hfactor :
        ∑ km ∈ Finset.range (x + 1) ×ˢ S_P, ((p₀ ^ km.1 * km.2 : ℕ) : ℝ) ^ (-σ) =
          (∑ k ∈ Finset.range (x + 1), ((p₀ : ℝ) ^ (-σ)) ^ k) *
            (∑ m ∈ S_P, (m : ℝ) ^ (-σ)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg m),
        ← Real.rpow_natCast (p₀ : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p₀),
        ← Real.rpow_natCast ((p₀ : ℝ) ^ (-σ)) k, ← Real.rpow_mul (Nat.cast_nonneg p₀)]
      congr 2
      ring
    have hr0 : 0 ≤ (p₀ : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg p₀) _
    have hr1 : (p₀ : ℝ) ^ (-σ) < 1 := by
      have hp1 : (1 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_prime.one_lt
      exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hσ)
    have hprod_nonneg : 0 ≤ (1 - (p₀ : ℝ) ^ (-σ))⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr1.le)
    calc
      Finset.sum S_ins (fun n => (n : ℝ) ^ (-σ))
          ≤ (∑ k ∈ Finset.range (x + 1), ((p₀ : ℝ) ^ (-σ)) ^ k) * (∑ m ∈ S_P, (m : ℝ) ^ (-σ)) :=
            hsum_le.trans_eq hfactor
      _ ≤ (1 - (p₀ : ℝ) ^ (-σ))⁻¹ * ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
            gcongr
            · exact geom_sum_range_le_inv hr0 hr1 (x + 1)
            · exact ih hP'

private lemma sum_Icc_rpow_neg_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (1 - σ) / (1 - σ) := by
  induction N with
  | zero => simp; positivity
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
    by_cases hN : N = 0
    · subst hN
      simp only [Finset.Icc_eq_empty_of_lt (show 0 < 1 by omega), Finset.sum_empty, add_zero,
        Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow]
      rw [le_div_iff₀ h1σ]
      linarith
    · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
      have hlt : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      set f : ℝ → ℝ := fun t => t ^ (1 - σ) / (1 - σ)
      have hcont : ContinuousOn f (Set.Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)) := by
        refine (ContinuousOn.rpow_const continuousOn_id ?_).div_const _
        intro t ht
        left
        dsimp only [id_eq]
        linarith [ht.1]
      have hderiv : ∀ t ∈ Set.Ioo (N : ℝ) ((N + 1 : ℕ) : ℝ), HasDerivAt f (t ^ (-σ)) t := by
        intro t ht
        have ht_pos : 0 < t := by linarith [ht.1]
        have hd := Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl ht_pos.ne')
        have hd' := hd.div_const (1 - σ)
        have hval : (1 - σ) * t ^ (1 - σ - 1) / (1 - σ) = t ^ (-σ) := by
          rw [show 1 - σ - 1 = -σ by ring]
          field_simp [h1σ.ne']
        rwa [hval] at hd'
      obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ (-σ)) hlt hcont hderiv
      have hstep : ((N + 1 : ℕ) : ℝ) ^ (-σ) ≤ f ((N + 1 : ℕ) : ℝ) - f (N : ℝ) := by
        have hdenom : ((N + 1 : ℕ) : ℝ) - (N : ℝ) = 1 := by push_cast; ring
        rw [hdenom, div_one] at heq
        rw [← heq]
        have hc_pos : 0 < c := by linarith [hc.1]
        exact Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (neg_nonpos.mpr hσ0.le)
      dsimp only [f] at hstep
      linarith

private lemma rankin_smooth_card_le {x : ℕ} (hx : 1 ≤ x) {y σ : ℝ}
    (hy : 0 ≤ y) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ((smoothSet x ⌊y⌋₊).card : ℝ) ≤
      (x : ℝ) ^ σ * Real.exp (((1 - (2 : ℝ) ^ (-σ))⁻¹ / (1 - σ)) * y ^ (1 - σ)) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have h1 : ((smoothSet x ⌊y⌋₊).card : ℝ) ≤ (x : ℝ) ^ σ * ∑ n ∈ smoothSet x ⌊y⌋₊, (n : ℝ) ^ (-σ) := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
    push_cast
    refine Finset.sum_le_sum fun n hn => ?_
    rw [mem_smoothSet] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.2.1
    have hn_le : (n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hn.1
    have hpow : (x : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hn_pos hn_le (neg_nonpos.mpr hσ0.le)
    calc
      (1 : ℝ) = (x : ℝ) ^ σ * (x : ℝ) ^ (-σ) := by
        rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero]
      _ ≤ (x : ℝ) ^ σ * (n : ℝ) ^ (-σ) := by gcongr
  have h2 : ∑ n ∈ smoothSet x ⌊y⌋₊, (n : ℝ) ^ (-σ) ≤
      ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    have hset : smoothSet x ⌊y⌋₊ = (Finset.Icc 1 x).filter (fun n => n.primeFactors ⊆ Nat.primesLE ⌊y⌋₊) := by
      ext n
      simp only [smoothSet, Finset.mem_filter, Finset.subset_iff, Nat.mem_primesLE]
      constructor
      · rintro ⟨hn, hfac⟩
        exact ⟨hn, fun p hp => ⟨hfac p hp, (Nat.mem_primeFactors.mp hp).1⟩⟩
      · rintro ⟨hn, hfac⟩
        exact ⟨hn, fun p hp => (hfac hp).1⟩
    rw [hset]
    exact sum_smooth_rpow_le x σ hσ0 (Nat.primesLE ⌊y⌋₊) (fun _ hp => Nat.prime_of_mem_primesLE hp)
  have hc0 : 0 < 1 - (2 : ℝ) ^ (-σ) := by
    have : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hσ0)
    linarith
  have h3 :
      ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
        Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ) ^ (-σ)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hp_prime := Nat.prime_of_mem_primesLE hp
      have : (p : ℝ) ^ (-σ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp_prime.one_lt) (neg_neg_of_pos hσ0)
      exact inv_nonneg.mpr (by linarith)
    · have hp_prime := Nat.prime_of_mem_primesLE hp
      set r := (p : ℝ) ^ (-σ)
      have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg p) _
      have hr_le : r ≤ (2 : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp_prime.two_le) (neg_nonpos.mpr hσ0.le)
      have h1mr : 1 - (2 : ℝ) ^ (-σ) ≤ 1 - r := by linarith
      have h1mr_pos : 0 < 1 - r := lt_of_lt_of_le hc0 h1mr
      have heq : (1 - r)⁻¹ = r / (1 - r) + 1 := by field_simp [h1mr_pos.ne']; ring
      have hbound : r / (1 - r) ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ * r := by
        rw [div_eq_inv_mul]
        gcongr
      calc
        (1 - r)⁻¹ = r / (1 - r) + 1 := heq
        _ ≤ Real.exp (r / (1 - r)) := Real.add_one_le_exp _
        _ ≤ Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * r) := Real.exp_le_exp.mpr hbound
  have h4 : ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ) ^ (-σ) ≤ y ^ (1 - σ) / (1 - σ) := by
    have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Finset.Icc 1 ⌊y⌋₊ := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      exact Finset.mem_Icc.mpr ⟨hp.2.one_le, hp.1⟩
    calc
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ) ^ (-σ)
          ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (n : ℝ) ^ (-σ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ ≤ (⌊y⌋₊ : ℝ) ^ (1 - σ) / (1 - σ) := sum_Icc_rpow_neg_le hσ0 hσ1 ⌊y⌋₊
      _ ≤ y ^ (1 - σ) / (1 - σ) := by
            have h1σ : 0 ≤ 1 - σ := sub_nonneg.mpr hσ1.le
            gcongr
            exact Nat.floor_le hy
  calc
    ((smoothSet x ⌊y⌋₊).card : ℝ)
        ≤ (x : ℝ) ^ σ * ∑ n ∈ smoothSet x ⌊y⌋₊, (n : ℝ) ^ (-σ) := h1
    _ ≤ (x : ℝ) ^ σ * ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ := by gcongr
    _ ≤ (x : ℝ) ^ σ * Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ) ^ (-σ)) := by gcongr
    _ ≤ (x : ℝ) ^ σ * Real.exp (((1 - (2 : ℝ) ^ (-σ))⁻¹ / (1 - σ)) * y ^ (1 - σ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hx_pos.le σ)
          calc
            (1 - (2 : ℝ) ^ (-σ))⁻¹ * ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ) ^ (-σ)
                ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ * (y ^ (1 - σ) / (1 - σ)) := by gcongr
            _ = ((1 - (2 : ℝ) ^ (-σ))⁻¹ / (1 - σ)) * y ^ (1 - σ) := by ring

private lemma volume_covered_le (x : ℕ) (y : ℝ) :
    volume (Covered x y) ≤
      ENNReal.ofReal (((smoothSet x ⌊y⌋₊).card : ℝ) ^ 2 * (2 * approximationRadius x)) := by
  set S := smoothSet x ⌊y⌋₊
  set r := approximationRadius x
  have hr : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg x) _
  have hsub :
      Covered x y ⊆
        ⋃ ab ∈ S ×ˢ S, Set.Icc ((ab.1 : ℝ) / ab.2 - r) ((ab.1 : ℝ) / ab.2 + r) := by
    intro t ht
    rcases ht with ⟨_, q, ⟨⟨u, v, hu, hv, hsu, hsv, rfl⟩, _⟩, habs⟩
    refine Set.mem_biUnion (x := (u, v)) ?_ ?_
    · exact Finset.mem_product.mpr ⟨mem_smoothSet.mpr ⟨hu, hsu⟩, mem_smoothSet.mpr ⟨hv, hsv⟩⟩
    · rw [abs_le] at habs
      exact ⟨by linarith, by linarith⟩
  calc
    volume (Covered x y)
        ≤ volume (⋃ ab ∈ S ×ˢ S, Set.Icc ((ab.1 : ℝ) / ab.2 - r) ((ab.1 : ℝ) / ab.2 + r)) :=
          measure_mono hsub
    _ ≤ ∑ ab ∈ S ×ˢ S, volume (Set.Icc ((ab.1 : ℝ) / ab.2 - r) ((ab.1 : ℝ) / ab.2 + r)) :=
          measure_biUnion_finset_le _ _
    _ = ∑ _ab ∈ S ×ˢ S, ENNReal.ofReal (2 * r) := by
          refine Finset.sum_congr rfl fun ab _ => ?_
          rw [Real.volume_Icc]
          congr 1
          ring
    _ = (S.card * S.card : ℕ) • ENNReal.ofReal (2 * r) := by
          rw [Finset.sum_const, Finset.card_product]
    _ = ENNReal.ofReal ((S.card : ℝ) ^ 2 * (2 * r)) := by
          rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          push_cast
          ring

private lemma part1 (a : ℝ) (ha1 : 1 < a) (ha2 : a < 200 / 199) :
    Tendsto (fun x : ℕ => volume (Covered x (Real.log x ^ a))) atTop (nhds 0) := by
  set σ : ℝ := (1 - 1 / a + 1 / 200) / 2
  have h1ma_pos : 0 < 1 - 1 / a := by
    have : 1 / a < 1 := by rw [div_lt_one (by linarith)]; exact ha1
    linarith
  have h1ma_lt : 1 - 1 / a < 1 / 200 := by
    have : 199 / 200 < 1 / a := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    linarith
  have hσ0 : 0 < σ := by dsimp only [σ]; linarith
  have hσ1 : σ < 1 := by dsimp only [σ]; linarith
  have hσ_gt : 1 - 1 / a < σ := by dsimp only [σ]; linarith
  have hσ_lt : σ < 1 / 200 := by dsimp only [σ]; linarith
  have ha1σ_lt : a * (1 - σ) < 1 := by
    have h1 : 1 - σ < 1 / a := by linarith
    have h2 : a * (1 - σ) < a * (1 / a) := mul_lt_mul_of_pos_left h1 (by linarith)
    field_simp at h2
    linarith
  set C : ℝ := (1 - (2 : ℝ) ^ (-σ))⁻¹ / (1 - σ)
  set f : ℕ → ℝ := fun x =>
    2 * Real.exp ((2 * σ - 1 / 100) * Real.log x + 2 * C * (Real.log x) ^ (a * (1 - σ)))
  have hbound : ∀ᶠ x : ℕ in atTop,
      ((smoothSet x ⌊Real.log x ^ a⌋₊).card : ℝ) ^ 2 * (2 * approximationRadius x) ≤ f x := by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with x hx
    have hx1 : 1 ≤ x := by omega
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
    have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx1)
    have hy_nonneg : 0 ≤ (Real.log x) ^ a := Real.rpow_nonneg hlog_nonneg a
    have hcard := rankin_smooth_card_le hx1 hy_nonneg hσ0 hσ1
    have hcard_sq :
        ((smoothSet x ⌊Real.log x ^ a⌋₊).card : ℝ) ^ 2 ≤
          ((x : ℝ) ^ σ * Real.exp (C * ((Real.log x) ^ a) ^ (1 - σ))) ^ 2 := by
      gcongr
    have hpow_y : ((Real.log x) ^ a) ^ (1 - σ) = (Real.log x) ^ (a * (1 - σ)) := by
      rw [← Real.rpow_mul hlog_nonneg]
    calc
      ((smoothSet x ⌊Real.log x ^ a⌋₊).card : ℝ) ^ 2 * (2 * approximationRadius x)
          ≤ ((x : ℝ) ^ σ * Real.exp (C * ((Real.log x) ^ a) ^ (1 - σ))) ^ 2 *
              (2 * (x : ℝ) ^ (-1 / 100 : ℝ)) := by
            dsimp only [approximationRadius]
            gcongr
      _ = 2 * ((x : ℝ) ^ (2 * σ - 1 / 100 : ℝ) *
            Real.exp (2 * C * (Real.log x) ^ (a * (1 - σ)))) := by
            rw [hpow_y, mul_pow, ← Real.rpow_natCast ((x : ℝ) ^ σ) 2,
              ← Real.rpow_mul hx_pos.le, ← Real.exp_nat_mul]
            have hxr : (x : ℝ) ^ (σ * 2) * (x : ℝ) ^ (-1 / 100 : ℝ) =
                (x : ℝ) ^ (2 * σ - 1 / 100 : ℝ) := by
              rw [← Real.rpow_add hx_pos]
              congr 1; ring
            calc
              (x : ℝ) ^ (σ * ↑2) * Real.exp (↑2 * (C * (Real.log x) ^ (a * (1 - σ)))) *
                  (2 * (x : ℝ) ^ (-1 / 100 : ℝ))
                  = 2 * ((x : ℝ) ^ (σ * 2) * (x : ℝ) ^ (-1 / 100 : ℝ) *
                      Real.exp (2 * C * (Real.log x) ^ (a * (1 - σ)))) := by
                        push_cast; ring
              _ = 2 * ((x : ℝ) ^ (2 * σ - 1 / 100 : ℝ) *
                    Real.exp (2 * C * (Real.log x) ^ (a * (1 - σ)))) := by rw [hxr]
      _ = f x := by
            dsimp only [f]
            rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_add]
            congr 2; ring
  have hlog_atTop : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_neg :
      Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ (a * (1 - σ) - 1)) atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (show 0 < 1 - a * (1 - σ) by linarith)).comp hlog_atTop).congr
      (fun x => by dsimp only [Function.comp_apply]; congr 1; ring)
  have hbrack :
      Tendsto (fun x : ℕ =>
        (2 * σ - 1 / 100) + 2 * C * (Real.log (x : ℝ)) ^ (a * (1 - σ) - 1))
        atTop (nhds (2 * σ - 1 / 100)) := by
    simpa using tendsto_const_nhds.add (hpow_neg.const_mul (2 * C))
  have hexp_arg :
      Tendsto (fun x : ℕ =>
        (2 * σ - 1 / 100) * Real.log (x : ℝ) +
          2 * C * (Real.log (x : ℝ)) ^ (a * (1 - σ))) atTop atBot := by
    have hmul :
        Tendsto (fun x : ℕ =>
          Real.log (x : ℝ) *
            ((2 * σ - 1 / 100) + 2 * C * (Real.log (x : ℝ)) ^ (a * (1 - σ) - 1)))
          atTop atBot :=
      Filter.Tendsto.atTop_mul_neg (show 2 * σ - 1 / 100 < 0 by linarith) hlog_atTop hbrack
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with x hx
    have hlp : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx)
    rw [mul_add]
    congr 1
    · ring
    · rw [mul_left_comm, ← Real.rpow_one_add' hlp.le (by nlinarith)]
      congr 2; ring
  have hf_tendsto : Tendsto f atTop (nhds 0) := by
    simpa [f] using (Real.tendsto_exp_atBot.comp hexp_arg).const_mul 2
  have hof_tendsto : Tendsto (fun x : ℕ => ENNReal.ofReal (f x)) atTop (nhds 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hf_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hof_tendsto ?_ ?_
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [hbound] with x hx
    exact (volume_covered_le x (Real.log x ^ a)).trans (ENNReal.ofReal_le_ofReal hx)

/-! ### Part 2: Near-one quotient exists eventually -/

private lemma pow_le_pow_mul_choose (m k : ℕ) (hk : k ≤ m) :
    m ^ k ≤ k ^ k * m.choose k := by
  have hdesc : m.choose k * k.factorial = m.descFactorial k := Nat.choose_mul_factorial_mul_factorial hk
    |> fun h => by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hprod_le :
      ∏ i ∈ Finset.range k, m * (k - i) ≤ ∏ i ∈ Finset.range k, k * (m - i) := by
    refine Finset.prod_le_prod' fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    have h1 : m * (k - i) + m * i = m * k := by
      rw [← mul_add, Nat.sub_add_cancel hik.le]
    have h2 : k * (m - i) + k * i = k * m := by
      rw [← mul_add, Nat.sub_add_cancel (hik.le.trans hk)]
    have h3 : k * i ≤ m * i := Nat.mul_le_mul_right i hk
    nlinarith
  have hlhs : ∏ i ∈ Finset.range k, m * (k - i) = m ^ k * k.factorial := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    rw [← Nat.descFactorial_self k, Nat.descFactorial_eq_prod_range]
  have hrhs : ∏ i ∈ Finset.range k, k * (m - i) = k ^ k * m.descFactorial k := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Nat.descFactorial_eq_prod_range]
  rw [hlhs, hrhs, ← hdesc] at hprod_le
  have hfac_pos : 0 < k.factorial := Nat.factorial_pos k
  exact Nat.le_of_mul_le_mul_right (by linarith) hfac_pos

private lemma prod_primes_inj {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (P.powerset : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ heq
  have h1 : T₁ ⊆ P := Finset.mem_powerset.mp hT₁
  have h2 : T₂ ⊆ P := Finset.mem_powerset.mp hT₂
  dsimp only at heq
  ext p
  constructor
  · intro hp
    have hp_prime : p.Prime := hP p (h1 hp)
    have hdvd : p ∣ ∏ q ∈ T₂, q := by
      rw [← heq]
      exact Finset.dvd_prod_of_mem _ hp
    obtain ⟨q, hqT₂, hpq⟩ := hp_prime.prime.dvd_finset_prod_iff id |>.mp hdvd
    have hq_prime : q.Prime := hP q (h2 hqT₂)
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
    rwa [this]
  · intro hp
    have hp_prime : p.Prime := hP p (h2 hp)
    have hdvd : p ∣ ∏ q ∈ T₁, q := by
      rw [heq]
      exact Finset.dvd_prod_of_mem _ hp
    obtain ⟨q, hqT₁, hpq⟩ := hp_prime.prime.dvd_finset_prod_iff id |>.mp hdvd
    have hq_prime : q.Prime := hP q (h1 hqT₁)
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
    rwa [this]

private lemma choose_primes_le_smooth_card {x : ℕ} (hx : 1 ≤ x) {y : ℝ} (hy : 1 < y) :
    (Nat.primeCounting ⌊y⌋₊).choose ⌊Real.log x / Real.log y⌋₊ ≤ (smoothSet x ⌊y⌋₊).card := by
  set P := Nat.primesLE ⌊y⌋₊
  set k := ⌊Real.log x / Real.log y⌋₊
  have hP : ∀ p ∈ P, p.Prime := fun _ hp => Nat.prime_of_mem_primesLE hp
  have hcardP : P.card = Nat.primeCounting ⌊y⌋₊ := Nat.primesLE_card_eq_primeCounting ⌊y⌋₊
  rw [← hcardP, ← Finset.card_powersetCard k P]
  refine Finset.card_le_card_of_injOn (fun T => ∏ p ∈ T, p) ?_ ?_
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
    rw [Finset.mem_coe, mem_smoothSet]
    refine ⟨?_, ?_, ?_⟩
    · have hreal : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (x : ℝ) := by
        calc
          ((∏ p ∈ T, p : ℕ) : ℝ) = ∏ p ∈ T, (p : ℝ) := by push_cast; rfl
          _ ≤ ∏ _p ∈ T, y := by
                refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
                exact (mem_primesLE_iff (by linarith) |>.mp (hT.1 hp)).2
          _ = y ^ k := by rw [Finset.prod_const, hT.2]
          _ ≤ y ^ (Real.log x / Real.log y) := by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_le hy.le
                  (Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast hx)) (Real.log_pos hy).le))
          _ = (x : ℝ) := by
                rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ (Real.log_pos hy).ne',
                  Real.exp_log (by exact_mod_cast hx)]
      exact_mod_cast hreal
    · exact Finset.prod_pos fun p hp => (hP p (hT.1 hp)).pos
    · intro q hq hqd
      obtain ⟨p, hpT, hqp⟩ := hq.prime.dvd_finset_prod_iff id |>.mp hqd
      have hp_prime := hP p (hT.1 hpT)
      have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp
      rw [this]
      exact (mem_primesLE_iff (by linarith) |>.mp (hT.1 hpT)).2
  · intro T₁ hT₁ T₂ hT₂ heq
    exact prod_primes_inj hP (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT₁).1)
      (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT₂).1) heq

private lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : (1 - t) * Real.exp t ≤ 1 := by
    calc
      (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t := by gcongr
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpos : 0 < 1 - t := by linarith
  have h3 : Real.exp t ≤ 1 / (1 - t) := by
    rw [le_div_iff₀ hpos]; linarith
  have h4 : 1 / (1 - t) - 1 ≤ 2 * t := by
    have : 1 / (1 - t) - 1 = t / (1 - t) := by field_simp [hpos.ne']; ring
    rw [this, div_le_iff₀ hpos]
    nlinarith
  linarith

private lemma part2 (a : ℝ) (ha : 100 / 99 < a) :
    ∀ᶠ x : ℕ in atTop, ∃ q ∈ Quotients x (Real.log x ^ a) ∩ Set.Icc (1 / 2 : ℝ) 2,
      1 < q ∧ q - 1 < approximationRadius x := by
  have ha1 : 1 < a := by linarith
  have h_gap : 1 / 100 < 1 - 1 / a := by
    have : 1 / a < 99 / 100 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  set c : ℝ := (1 - 1 / a + 1 / 100) / 2
  have hc_gt : 1 / 100 < c := by dsimp only [c]; linarith
  have hc_lt : c < 1 - 1 / a := by dsimp only [c]; linarith
  set η : ℝ := c - 1 / 100
  have hη : 0 < η := by dsimp only [η]; linarith
  have hlog_atTop : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_atTop : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_atTop
  have hy_atTop : Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ a) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < a)).comp hlog_atTop
  -- Chebyshev lower bound: eventually pi(y) >= y / (2 * log y)
  have hcheb : ∀ᶠ x : ℕ in atTop,
      ((Real.log (x : ℝ)) ^ a) / (2 * Real.log ((Real.log (x : ℝ)) ^ a)) ≤
        (Nat.primeCounting ⌊(Real.log (x : ℝ)) ^ a⌋₊ : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hdiff_pos : 0 < Real.log 2 - 1 / 2 := by linarith
    have hsmall : ∀ᶠ t : ℝ in atTop,
        Real.log (t + 2) + Real.log 2 ≤ (Real.log 2 - 1 / 2) * t := by
      have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound
        (show 0 < (Real.log 2 - 1 / 2) / 4 by linarith)
      have hadd_atTop : Tendsto (fun t : ℝ => t + 2) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      filter_upwards [hadd_atTop.eventually h1,
        Filter.eventually_ge_atTop (max 2 (4 * Real.log 2 / (Real.log 2 - 1 / 2)))] with t ht htge
      simp only [Real.rpow_one, Real.norm_eq_abs] at ht
      have ht2 : 2 ≤ t := le_trans (le_max_left _ _) htge
      have ht4 : 4 * Real.log 2 / (Real.log 2 - 1 / 2) ≤ t := le_trans (le_max_right _ _) htge
      have hlog_le : Real.log (t + 2) ≤ (Real.log 2 - 1 / 2) / 4 * (t + 2) := by
        calc
          Real.log (t + 2) ≤ |Real.log (t + 2)| := le_abs_self _
          _ ≤ (Real.log 2 - 1 / 2) / 4 * |t + 2| := ht
          _ = (Real.log 2 - 1 / 2) / 4 * (t + 2) := by rw [abs_of_nonneg (by linarith)]
      have hlog2_le : Real.log 2 ≤ (Real.log 2 - 1 / 2) / 4 * t := by
        rw [div_le_iff₀ hdiff_pos] at ht4
        linarith
      nlinarith
    filter_upwards [hy_atTop.eventually hsmall, hy_atTop.eventually (Filter.eventually_gt_atTop (1 : ℝ))]
      with x hxs hy1
    set y := (Real.log (x : ℝ)) ^ a
    have hlog_y : 0 < Real.log y := Real.log_pos hy1
    have hnum : y / 2 ≤ (y - 1) * Real.log 2 - Real.log (y + 2) := by linarith
    calc
      y / (2 * Real.log y) = (y / 2) / Real.log y := by ring
      _ ≤ ((y - 1) * Real.log 2 - Real.log (y + 2)) / Real.log y := by gcongr
      _ ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := Chebyshev.pi_ge' hy1
  -- Lower bound on smoothSet card
  have hcard_ge : ∀ᶠ x : ℕ in atTop,
      (x : ℝ) ^ c ≤ ((smoothSet x ⌊Real.log x ^ a⌋₊).card : ℝ) := by
    have hratio_atTop :
        Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ (a - 1) / 2) atTop atTop :=
      ((tendsto_rpow_atTop (by linarith : 0 < a - 1)).comp hlog_atTop).atTop_div_const (by norm_num)
    have hll_div_l :
        Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) atTop (nhds 0) := by
      have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
      simpa [Real.rpow_one, Function.comp_def] using h.comp hlog_atTop
    have hcoeff_tendsto :
        Tendsto (fun x : ℕ =>
          (1 - 1 / a) - Real.log 2 / (a * Real.log (Real.log (x : ℝ))) -
            ((a - 1) * Real.log (Real.log (x : ℝ)) - Real.log 2) / Real.log (x : ℝ))
          atTop (nhds (1 - 1 / a)) := by
      have ht1 : Tendsto (fun x : ℕ => Real.log 2 / (a * Real.log (Real.log (x : ℝ)))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (hloglog_atTop.const_mul_atTop (by linarith))
      have ht2 : Tendsto (fun x : ℕ =>
          ((a - 1) * Real.log (Real.log (x : ℝ)) - Real.log 2) / Real.log (x : ℝ)) atTop (nhds 0) := by
        have h : Tendsto (fun x : ℕ =>
            (a - 1) * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) -
              Real.log 2 / Real.log (x : ℝ)) atTop (nhds 0) := by
          simpa using (hll_div_l.const_mul (a - 1)).sub
            ((tendsto_const_nhds (x := Real.log 2)).div_atTop hlog_atTop)
        exact h.congr fun x => by ring
      simpa using (tendsto_const_nhds.sub ht1).sub ht2
    have hcoeff_ev : ∀ᶠ x : ℕ in atTop,
        c ≤ (1 - 1 / a) - Real.log 2 / (a * Real.log (Real.log (x : ℝ))) -
          ((a - 1) * Real.log (Real.log (x : ℝ)) - Real.log 2) / Real.log (x : ℝ) :=
      hcoeff_tendsto.eventually (Ici_mem_nhds hc_lt)
    have hklb_ev : ∀ᶠ x : ℕ in atTop,
        1 ≤ Real.log (x : ℝ) / (a * Real.log (Real.log (x : ℝ))) := by
      have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
      have h' : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) atTop (nhds 0) := by
        simpa [Real.rpow_one, Function.comp_def] using h.comp hlog_atTop
      filter_upwards [h'.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / a by positivity)),
        hlog_atTop.eventually (Filter.eventually_gt_atTop (0 : ℝ)),
        hloglog_atTop.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with x hx hL hLL
      rw [div_lt_div_iff₀ hL (by linarith)] at hx
      rw [one_le_div (by positivity)]
      linarith
    filter_upwards [hcheb, hcoeff_ev, hklb_ev,
      hratio_atTop.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
      hy_atTop.eventually (Filter.eventually_gt_atTop (1 : ℝ)),
      hlog_atTop.eventually (Filter.eventually_gt_atTop (0 : ℝ)),
      hloglog_atTop.eventually (Filter.eventually_gt_atTop (0 : ℝ)),
      Filter.eventually_ge_atTop (3 : ℕ)]
      with x hxcheb hxcoeff hxklb hxrat hy1 hL hLL hx3
    set y := (Real.log (x : ℝ)) ^ a
    set m := Nat.primeCounting ⌊y⌋₊
    set k := ⌊Real.log (x : ℝ) / Real.log y⌋₊
    have hlogy_eq : Real.log y = a * Real.log (Real.log (x : ℝ)) := by
      rw [Real.log_rpow hL]
    have hlogy_pos : 0 < Real.log y := Real.log_pos hy1
    have hk_pos : 1 ≤ k := by
      dsimp only [k]
      rw [hlogy_eq]
      exact Nat.le_floor (by exact_mod_cast hxklb)
    have hk_pos_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hk_le : (k : ℝ) ≤ Real.log (x : ℝ) / Real.log y :=
      Nat.floor_le (div_nonneg hL.le hlogy_pos.le)
    have hmk_ge : (Real.log (x : ℝ)) ^ (a - 1) / 2 ≤ (m : ℝ) / (k : ℝ) := by
      calc
        (Real.log (x : ℝ)) ^ (a - 1) / 2
            = (y / (2 * Real.log y)) / (Real.log (x : ℝ) / Real.log y) := by
              have hdiv : y / Real.log (x : ℝ) = (Real.log (x : ℝ)) ^ (a - 1) := by
                rw [Real.rpow_sub hL, Real.rpow_one]
              field_simp [hlogy_pos.ne', hL.ne']
              rw [← hdiv]
              field_simp [hL.ne']
        _ ≤ (m : ℝ) / (k : ℝ) := by gcongr
    have hkm : k ≤ m := by
      have : (1 : ℝ) ≤ (m : ℝ) / (k : ℝ) := by linarith
      rw [one_le_div hk_pos_real] at this
      exact_mod_cast this
    have hsmooth_ge : ((m : ℝ) / (k : ℝ)) ^ k ≤ ((smoothSet x ⌊y⌋₊).card : ℝ) := by
      have h1 := pow_le_pow_mul_choose m k hkm
      have h2 := choose_primes_le_smooth_card (show 1 ≤ x by omega) hy1
      have h1' : (m : ℝ) ^ k ≤ (k : ℝ) ^ k * (m.choose k : ℝ) := by exact_mod_cast h1
      have h3 : ((m : ℝ) / (k : ℝ)) ^ k ≤ (m.choose k : ℝ) := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        linarith
      exact h3.trans (by exact_mod_cast h2)
    have hlog_mk : (a - 1) * Real.log (Real.log (x : ℝ)) - Real.log 2 ≤ Real.log ((m : ℝ) / (k : ℝ)) := by
      have hrat_pos : 0 < (Real.log (x : ℝ)) ^ (a - 1) / 2 := by positivity
      calc
        (a - 1) * Real.log (Real.log (x : ℝ)) - Real.log 2
            = Real.log ((Real.log (x : ℝ)) ^ (a - 1) / 2) := by
              rw [Real.log_div (Real.rpow_pos_of_pos hL _).ne' (by norm_num), Real.log_rpow hL]
        _ ≤ Real.log ((m : ℝ) / (k : ℝ)) := Real.log_le_log hrat_pos hmk_ge
    have hlog_mk_nonneg : 0 ≤ (a - 1) * Real.log (Real.log (x : ℝ)) - Real.log 2 := by
      have hrat_ge1 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ (a - 1) / 2 := by linarith
      calc
        0 ≤ Real.log ((Real.log (x : ℝ)) ^ (a - 1) / 2) := Real.log_nonneg hrat_ge1
        _ = (a - 1) * Real.log (Real.log (x : ℝ)) - Real.log 2 := by
              rw [Real.log_div (Real.rpow_pos_of_pos hL _).ne' (by norm_num), Real.log_rpow hL]
    have hk_ge_sub : Real.log (x : ℝ) / (a * Real.log (Real.log (x : ℝ))) - 1 ≤ (k : ℝ) := by
      rw [← hlogy_eq]
      exact (Nat.sub_one_lt_floor _).le
    have hlog_card_ge : c * Real.log (x : ℝ) ≤ Real.log (((m : ℝ) / (k : ℝ)) ^ k) := by
      rw [Real.log_pow]
      have hmul_ge :
          (Real.log (x : ℝ) / (a * Real.log (Real.log (x : ℝ))) - 1) *
            ((a - 1) * Real.log (Real.log (x : ℝ)) - Real.log 2) ≤
          (k : ℝ) * Real.log ((m : ℝ) / (k : ℝ)) := by
        gcongr
      have heq_rhs :
          (Real.log (x : ℝ) / (a * Real.log (Real.log (x : ℝ))) - 1) *
            ((a - 1) * Real.log (Real.log (x : ℝ)) - Real.log 2) =
          Real.log (x : ℝ) *
            ((1 - 1 / a) - Real.log 2 / (a * Real.log (Real.log (x : ℝ))) -
              ((a - 1) * Real.log (Real.log (x : ℝ)) - Real.log 2) / Real.log (x : ℝ)) := by
        have ha_ne : a ≠ 0 := by linarith
        field_simp [hL.ne', hLL.ne', ha_ne]
      rw [heq_rhs] at hmul_ge
      linarith [mul_le_mul_of_nonneg_left hxcoeff hL.le]
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hm_pos_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le hk_pos hkm)
    calc
      (x : ℝ) ^ c = Real.exp (c * Real.log (x : ℝ)) := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      _ ≤ Real.exp (Real.log (((m : ℝ) / (k : ℝ)) ^ k)) := Real.exp_le_exp.mpr hlog_card_ge
      _ = ((m : ℝ) / (k : ℝ)) ^ k := Real.exp_log (by positivity)
      _ ≤ ((smoothSet x ⌊y⌋₊).card : ℝ) := hsmooth_ge
  -- Pigeonhole bound: eventually 2 * log x + 1 < x ^ η
  have hsmall_pigeon : ∀ᶠ x : ℕ in atTop,
      2 * Real.log (x : ℝ) + 1 < (x : ℝ) ^ η := by
    have h1 := (isLittleO_log_rpow_atTop hη).bound (show (0 : ℝ) < 1 / 4 by norm_num)
    have h2 : Tendsto (fun x : ℕ => (x : ℝ) ^ η) atTop atTop :=
      (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1,
      h2.eventually (Filter.eventually_gt_atTop (2 : ℝ)),
      Filter.eventually_ge_atTop (2 : ℕ)] with x hx hx2 hxe
    simp only [Real.norm_eq_abs] at hx
    have hlog_le : Real.log (x : ℝ) ≤ (1 / 4) * (x : ℝ) ^ η := by
      calc
        Real.log (x : ℝ) ≤ |Real.log (x : ℝ)| := le_abs_self _
        _ ≤ (1 / 4) * |(x : ℝ) ^ η| := hx
        _ = (1 / 4) * (x : ℝ) ^ η := by rw [abs_of_nonneg (by positivity)]
    linarith
  filter_upwards [hcard_ge, hsmall_pigeon, Filter.eventually_ge_atTop (2 : ℕ)]
    with x hxcard hxpig hx2
  set y := (Real.log (x : ℝ)) ^ a
  set r := approximationRadius x
  set δ := r / 2
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hx_pos _
  have hr_le1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx_ge1 (by norm_num)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set M : ℕ := ⌊Real.log (x : ℝ) / δ⌋₊ + 1
  have hM_lt : M < (smoothSet x ⌊y⌋₊).card := by
    have hM_real : (M : ℝ) < ((smoothSet x ⌊y⌋₊).card : ℝ) := by
      have h1 : (M : ℝ) ≤ Real.log (x : ℝ) / δ + 1 := by
        dsimp only [M]; push_cast; linarith [Nat.floor_le (div_nonneg (Real.log_nonneg hx_ge1) hδ_pos.le)]
      have h2 : Real.log (x : ℝ) / δ = 2 * Real.log (x : ℝ) * (x : ℝ) ^ (1 / 100 : ℝ) := by
        dsimp only [δ, r, approximationRadius]
        rw [show (-1 / 100 : ℝ) = -(1 / 100 : ℝ) by ring, Real.rpow_neg hx_pos.le]
        field_simp
      have h3 : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 100 : ℝ) :=
        Real.one_le_rpow hx_ge1 (by norm_num)
      calc
        (M : ℝ) ≤ 2 * Real.log (x : ℝ) * (x : ℝ) ^ (1 / 100 : ℝ) + 1 := by linarith
        _ ≤ (2 * Real.log (x : ℝ) + 1) * (x : ℝ) ^ (1 / 100 : ℝ) := by linarith
        _ < (x : ℝ) ^ η * (x : ℝ) ^ (1 / 100 : ℝ) := by gcongr
        _ = (x : ℝ) ^ c := by rw [← Real.rpow_add hx_pos]; congr 1; dsimp only [η]; ring
        _ ≤ ((smoothSet x ⌊y⌋₊).card : ℝ) := hxcard
    exact_mod_cast hM_real
  set f : ℕ → ℕ := fun n => ⌊Real.log (n : ℝ) / δ⌋₊
  have hmaps : ∀ n ∈ smoothSet x ⌊y⌋₊, f n ∈ Finset.range M := by
    intro n hn
    rw [mem_smoothSet] at hn
    rw [Finset.mem_range]
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.1)
    have hdiv_le : Real.log (n : ℝ) / δ ≤ Real.log (x : ℝ) / δ := by gcongr
    have hfl_le : ⌊Real.log (n : ℝ) / δ⌋₊ ≤ ⌊Real.log (x : ℝ) / δ⌋₊ := Nat.floor_mono hdiv_le
    dsimp only [f, M]
    omega
  have hcard_lt : (Finset.range M).card < (smoothSet x ⌊y⌋₊).card := by
    rw [Finset.card_range]; exact hM_lt
  obtain ⟨u, hu, v, hv, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  have hex : ∃ num den : ℕ, num ∈ smoothSet x ⌊y⌋₊ ∧ den ∈ smoothSet x ⌊y⌋₊ ∧
      den < num ∧ f den = f num := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨v, u, hv, hu, hlt, hfeq⟩
    · exact ⟨u, v, hu, hv, hgt, hfeq.symm⟩
  obtain ⟨num, den, hnum, hden, hlt, hfeq'⟩ := hex
  rw [mem_smoothSet] at hnum hden
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden.2.1
  have hnum_pos : (0 : ℝ) < (num : ℝ) := by exact_mod_cast hnum.2.1
  have hdiff_pos : 0 < Real.log (num : ℝ) - Real.log (den : ℝ) :=
    sub_pos.mpr (Real.log_lt_log hden_pos (by exact_mod_cast hlt))
  have hdiff_lt : Real.log (num : ℝ) - Real.log (den : ℝ) < δ := by
    have hfl1 : (f den : ℝ) ≤ Real.log (den : ℝ) / δ :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast hden.2.1)) hδ_pos.le)
    have hfl2 : Real.log (num : ℝ) / δ < (f num : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [hfeq'] at hfl1
    have : Real.log (num : ℝ) / δ - Real.log (den : ℝ) / δ < 1 := by linarith
    rw [← sub_div, div_lt_one hδ_pos] at this
    exact this
  set q : ℝ := (num : ℝ) / (den : ℝ)
  have hq_gt : 1 < q := by
    dsimp only [q]
    rw [one_lt_div hden_pos]
    exact_mod_cast hlt
  have hq_sub : q - 1 < r := by
    set t := Real.log (num : ℝ) - Real.log (den : ℝ)
    have hq_eq : q = Real.exp t := by
      dsimp only [q, t]
      rw [Real.exp_sub, Real.exp_log hnum_pos, Real.exp_log hden_pos]
    have ht_le : t ≤ 1 / 2 := by dsimp only [δ] at hdiff_lt; linarith
    calc
      q - 1 = Real.exp t - 1 := by rw [hq_eq]
      _ ≤ 2 * t := exp_sub_one_le_two_mul hdiff_pos.le ht_le
      _ < 2 * δ := by linarith
      _ = r := by dsimp only [δ]; ring
  refine ⟨q, ⟨⟨num, den, hnum.1, hden.1, hnum.2, hden.2, rfl⟩, ⟨by linarith, by linarith⟩⟩,
    hq_gt, hq_sub⟩

end OMA.P_mo_480365

theorem OMA.solution : type_of% @OMA.S_mo_480365.main :=
  ⟨OMA.P_mo_480365.part1, OMA.P_mo_480365.part2⟩
