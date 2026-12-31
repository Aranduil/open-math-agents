import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1

-- Reduction Erdos542.erdos_542.variants.only_two.R1.H3.R1.H2.R1 of step Erdos542.erdos_542.variants.only_two.R1.H3.R1.H2
-- Credit: @trnrhx

/-!
# The `a ≤ n / 4` all-large core, with `n < 6 * a` (`q ∈ {4, 5}`) proved unconditionally

We prove unconditionally the case `∀ a ∈ A, n < 6 * a` for all `n ≥ 12` (note `4 * a ≤ n < a²`
already forces `20 ≤ n`):
1. A 4-band divisor-cover inequality bounds `∑ a ∈ A, 1/a` by
   `H(n/2, n] + (1/2) H(n/3, n/2] + (1/6) H(n/4, n/3] + (1/6) H(n/5, n/4]`.
2. For `n ≥ 100`, `harmonic_Ioc_le` gives `6 * RHS ≤ log(n^6 / ((n/2)^3 (n/3)^2 (n/5))) ≤ log 403 < 6`.
3. For `20 ≤ n < 100` (`n ≠ 23, 29`), `decide +kernel` verifies `RHS ≤ 1` directly.
4. For `n = 23` (`5 ∈ A`) and `n = 29` (`6 ∈ A` or `7 ∈ A, 6 ∉ A`), `decide +kernel` divisor-cover
   certificates close the remaining two exceptional thresholds.

What remains is split into `q = 6` (`H1`: `∀ a ∈ A, n < 7 * a` and `∃ a ∈ A, 6 * a ≤ n`) and
`q ≥ 7` (`H2`: `∃ a ∈ A, 7 * a ≤ n`).
-/

open scoped BigOperators

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1_H2_R1

open Finset

private lemma divisor_cover_pack (n : ℕ) (A : Finset ℕ) (w : ℕ → ℚ)
    (separated : (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b)
    (nonneg : ∀ m ∈ Icc 1 n, 0 ≤ w m)
    (cover : ∀ a ∈ A, (1 : ℚ) / a ≤ ∑ m ∈ (Icc 1 n).filter (a ∣ ·), w m) :
    ∑ a ∈ A, (1 : ℚ) / a ≤ ∑ m ∈ Icc 1 n, w m := by
  calc
    _ ≤ ∑ a ∈ A, ∑ m ∈ Icc 1 n, if a ∣ m then w m else 0 :=
      sum_le_sum (fun a ha ↦ by simpa only [sum_filter] using cover a ha)
    _ = ∑ m ∈ Icc 1 n, ∑ a ∈ A, if a ∣ m then w m else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro m hm
      have atMostOne : (A.filter (· ∣ m)).card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        obtain ⟨haA, ham⟩ := mem_filter.mp ha
        obtain ⟨hbA, hbm⟩ := mem_filter.mp hb
        by_contra hne
        have hle := Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.lcm_dvd ham hbm)
        exact (not_lt_of_ge (hle.trans (mem_Icc.mp hm).2)) (separated haA hbA hne)
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (nonneg m hm) (by exact_mod_cast atMostOne)

private lemma local_cov_5 :
    ∀ q ∈ Icc (1 : ℕ) 5, (6 : ℚ) ≤ ∑ j ∈ Icc (1 : ℕ) q,
      (if q / j = 1 then (6 : ℚ) else if q / j = 2 then 3
        else if q / j = 3 ∨ q / j = 4 then 1 else 0) / j := by
  decide +kernel

private lemma four_band_bound_clean (n : ℕ) (A : Finset ℕ) (hA : Erdos542.IsLcmFree n A)
    (h6 : ∀ a ∈ A, n < 6 * a) :
    ∑ a ∈ A, (1 : ℚ) / a ≤
      (∑ m ∈ Ioc (n / 2) n, (1 : ℚ) / m) +
      (1 / 2) * (∑ m ∈ Ioc (n / 3) (n / 2), (1 : ℚ) / m) +
      (1 / 6) * (∑ m ∈ Ioc (n / 4) (n / 3), (1 : ℚ) / m) +
      (1 / 6) * (∑ m ∈ Ioc (n / 5) (n / 4), (1 : ℚ) / m) := by
  let c : ℕ → ℚ := fun q =>
    if q = 1 then 1 else if q = 2 then 1 / 2 else if q = 3 ∨ q = 4 then 1 / 6 else 0
  let w : ℕ → ℚ := fun m => c (n / m) / m
  have hc_nonneg : ∀ q, 0 ≤ c q := by
    intro q
    dsimp [c]
    split_ifs <;> norm_num
  have hw_nonneg : ∀ m, 0 ≤ w m := fun m => div_nonneg (hc_nonneg _) (Nat.cast_nonneg m)
  have hcov : ∀ a ∈ A, (1 : ℚ) / a ≤ ∑ m ∈ (Icc 1 n).filter (a ∣ ·), w m := by
    intro a ha
    have haI := mem_Icc.mp (hA.1 ha)
    have ha0 : 0 < a := haI.1
    let q := n / a
    have hq : q ∈ Icc 1 5 := by
      have h1 : 1 ≤ q := (Nat.le_div_iff_mul_le ha0).mpr (by simpa using haI.2)
      have h2 : q < 6 := (Nat.div_lt_iff_lt_mul ha0).mpr (by simpa [Nat.mul_comm] using h6 a ha)
      exact mem_Icc.mpr ⟨h1, by omega⟩
    have hfit : ∀ j ∈ Icc 1 q, a * j ∈ (Icc 1 n).filter (a ∣ ·) := by
      intro j hj
      have hj' := mem_Icc.mp hj
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha0 hj'.1, ?_⟩, dvd_mul_right a j⟩
      exact (Nat.mul_le_mul_left a hj'.2).trans (Nat.mul_div_le n a)
    have hinj : Set.InjOn (fun j : ℕ => a * j) (Icc 1 q : Finset ℕ) :=
      fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left ha0 eq
    have hval : ∀ j ∈ Icc 1 q, w (a * j) = (c (q / j) / j) / a := by
      intro j _
      dsimp [w]
      rw [← Nat.div_div_eq_div_mul n a j]
      push_cast
      rw [div_div]
      ring
    have hloc : (1 : ℚ) ≤ ∑ j ∈ Icc 1 q, c (q / j) / j := by
      have h6loc := local_cov_5 q hq
      have h6eq : ∑ j ∈ Icc 1 q,
          (if q / j = 1 then (6 : ℚ) else if q / j = 2 then 3
            else if q / j = 3 ∨ q / j = 4 then 1 else 0) / j =
          6 * ∑ j ∈ Icc 1 q, c (q / j) / j := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        dsimp [c]
        split_ifs <;> ring
      linarith
    have haQ : (0 : ℚ) < a := by exact_mod_cast ha0
    calc
      (1 : ℚ) / a ≤ (∑ j ∈ Icc 1 q, c (q / j) / j) / a :=
        div_le_div_of_nonneg_right hloc haQ.le
      _ = ∑ m ∈ (Icc 1 q).image (fun j => a * j), w m := by
        rw [sum_image hinj, Finset.sum_div]
        exact sum_congr rfl fun j hj => (hval j hj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hfit) (fun m _ _ => hw_nonneg m)
  have hpack := divisor_cover_pack n A w (fun _ ha _ hb hne => hA.2 ha hb hne)
    (fun m _ => hw_nonneg m) hcov
  have hdiv_iff : ∀ k m, 1 ≤ k → 0 < m → (n / m = k ↔ n / (k + 1) < m ∧ m ≤ n / k) := by
    intro k m hk hm
    constructor
    · intro h
      have hdm := Nat.div_add_mod n m
      have hmod := Nat.mod_lt n hm
      rw [h, Nat.mul_comm m k] at hdm
      have hlo : n < (k + 1) * m := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have hhi : k * m ≤ n := by omega
      exact ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.mul_comm] using hlo),
        (Nat.le_div_iff_mul_le hk).mpr (by simpa [Nat.mul_comm] using hhi)⟩
    · rintro ⟨hlo, hhi⟩
      have h1 : k * m ≤ n := by
        have := Nat.mul_div_le n k
        nlinarith
      have h2 : n < (k + 1) * m := by
        have hdm := Nat.div_add_mod n (k + 1)
        have hmod := Nat.mod_lt n (by omega : 0 < k + 1)
        nlinarith
      have hdm := Nat.div_add_mod n m
      have hmod := Nat.mod_lt n hm
      have hge : k ≤ n / m := by
        by_contra! hlt
        have hmul := Nat.mul_le_mul_left m (by omega : n / m + 1 ≤ k)
        rw [Nat.mul_add, Nat.mul_one] at hmul
        rw [Nat.mul_comm k m] at h1
        omega
      have hle : n / m ≤ k := by
        by_contra! hlt
        have hmul := Nat.mul_le_mul_left m (by omega : k + 1 ≤ n / m)
        rw [Nat.mul_comm (k + 1) m] at h2
        omega
      omega
  have hsum_w : ∑ m ∈ Icc 1 n, w m =
      (∑ m ∈ Ioc (n / 2) n, (1 : ℚ) / m) +
      (1 / 2) * (∑ m ∈ Ioc (n / 3) (n / 2), (1 : ℚ) / m) +
      (1 / 6) * (∑ m ∈ Ioc (n / 4) (n / 3), (1 : ℚ) / m) +
      (1 / 6) * (∑ m ∈ Ioc (n / 5) (n / 4), (1 : ℚ) / m) := by
    have hpt : ∀ m ∈ Icc 1 n, w m =
        (if m ∈ Ioc (n / 2) n then (1 : ℚ) / m else 0) +
        (if m ∈ Ioc (n / 3) (n / 2) then (1 / 2 : ℚ) * ((1 : ℚ) / m) else 0) +
        (if m ∈ Ioc (n / 4) (n / 3) then (1 / 6 : ℚ) * ((1 : ℚ) / m) else 0) +
        (if m ∈ Ioc (n / 5) (n / 4) then (1 / 6 : ℚ) * ((1 : ℚ) / m) else 0) := by
      intro m hm
      have hm0 : 0 < m := (mem_Icc.mp hm).1
      have h1 := hdiv_iff 1 m (by omega) hm0
      have h2 := hdiv_iff 2 m (by omega) hm0
      have h3 := hdiv_iff 3 m (by omega) hm0
      have h4 := hdiv_iff 4 m (by omega) hm0
      simp only [mem_Ioc, Nat.div_one] at h1 h2 h3 h4 ⊢
      dsimp [w, c]
      by_cases c1 : n / m = 1
      · have p1 := h1.mp c1
        rw [if_pos c1, if_pos p1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring
      · by_cases c2 : n / m = 2
        · have p2 := h2.mp c2
          rw [if_neg c1, if_pos c2, if_neg (by omega), if_pos p2, if_neg (by omega), if_neg (by omega)]
          ring
        · by_cases c3 : n / m = 3
          · have p3 := h3.mp c3
            rw [if_neg c1, if_neg c2, if_pos (Or.inl c3), if_neg (by omega), if_neg (by omega),
              if_pos p3, if_neg (by omega)]
            ring
          · by_cases c4 : n / m = 4
            · have p4 := h4.mp c4
              rw [if_neg c1, if_neg c2, if_pos (Or.inr c4), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_pos p4]
              ring
            · have n1 : ¬ (n / 2 < m ∧ m ≤ n) := fun h => c1 (h1.mpr h)
              have n2 : ¬ (n / 3 < m ∧ m ≤ n / 2) := fun h => c2 (h2.mpr h)
              have n3 : ¬ (n / 4 < m ∧ m ≤ n / 3) := fun h => c3 (h3.mpr h)
              have n4 : ¬ (n / 5 < m ∧ m ≤ n / 4) := fun h => c4 (h4.mpr h)
              rw [if_neg c1, if_neg c2, if_neg (by rintro (h | h) <;> contradiction),
                if_neg n1, if_neg n2, if_neg n3, if_neg n4]
              ring
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    have hs : ∀ (lo hi : ℕ) (f : ℕ → ℚ), lo ≤ hi → hi ≤ n →
        ∑ m ∈ Icc 1 n, (if m ∈ Ioc lo hi then f m else 0) = ∑ m ∈ Ioc lo hi, f m := by
      intro lo hi f _ hhi
      rw [← sum_filter]
      congr 1
      ext m
      simp only [mem_filter, mem_Icc, mem_Ioc]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨⟨by omega, h.2.trans hhi⟩, h⟩
    rw [hs (n / 2) n _ (by omega) le_rfl,
        hs (n / 3) (n / 2) _ (Nat.div_le_div_left (by omega) (by omega)) (Nat.div_le_self _ _),
        hs (n / 4) (n / 3) _ (Nat.div_le_div_left (by omega) (by omega)) (Nat.div_le_self _ _),
        hs (n / 5) (n / 4) _ (Nat.div_le_div_left (by omega) (by omega)) (Nat.div_le_self _ _),
        ← mul_sum, ← mul_sum, ← mul_sum]
  exact hpack.trans_eq hsum_w

private lemma four_band_real_large (n : ℕ) (hn : 100 ≤ n) :
    (∑ m ∈ Ioc (n / 2) n, (1 : ℝ) / m) +
      (1 / 2) * (∑ m ∈ Ioc (n / 3) (n / 2), (1 : ℝ) / m) +
      (1 / 6) * (∑ m ∈ Ioc (n / 4) (n / 3), (1 : ℝ) / m) +
      (1 / 6) * (∑ m ∈ Ioc (n / 5) (n / 4), (1 : ℝ) / m) ≤ 1 := by
  have h1 := OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1.harmonic_Ioc_le (n / 2) (by omega) n (by omega)
  have h2 := OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1.harmonic_Ioc_le (n / 3) (by omega) (n / 2) (by omega)
  have h3 := OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1.harmonic_Ioc_le (n / 4) (by omega) (n / 3) (by omega)
  have h4 := OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1.harmonic_Ioc_le (n / 5) (by omega) (n / 4) (by omega)
  have e2 : 50 * n ≤ 101 * (n / 2) := by omega
  have e3 : 33 * n ≤ 101 * (n / 3) := by omega
  have e5 : 20 * n ≤ 104 * (n / 5) := by omega
  have hmul : (50 ^ 3 * 33 ^ 2 * 20) * n ^ 6 ≤
      (101 ^ 3 * 101 ^ 2 * 104) * ((n / 2) ^ 3 * (n / 3) ^ 2 * (n / 5)) := by
    have h2p : 50 ^ 3 * n ^ 3 ≤ 101 ^ 3 * (n / 2) ^ 3 := by
      have := Nat.pow_le_pow_left e2 3
      linarith
    have h3p : 33 ^ 2 * n ^ 2 ≤ 101 ^ 2 * (n / 3) ^ 2 := by
      have := Nat.pow_le_pow_left e3 2
      linarith
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul h2p h3p) e5
    linarith
  have hkey : n ^ 6 ≤ 403 * ((n / 2) ^ 3 * (n / 3) ^ 2 * (n / 5)) := by
    have hcoeff : 101 ^ 3 * 101 ^ 2 * 104 ≤ 403 * (50 ^ 3 * 33 ^ 2 * 20) := by norm_num
    have h1 : (50 ^ 3 * 33 ^ 2 * 20) * n ^ 6 ≤
        (50 ^ 3 * 33 ^ 2 * 20) * (403 * ((n / 2) ^ 3 * (n / 3) ^ 2 * (n / 5))) := by
      have h2 := Nat.mul_le_mul_right ((n / 2) ^ 3 * (n / 3) ^ 2 * (n / 5)) hcoeff
      linarith
    exact Nat.le_of_mul_le_mul_left h1 (by norm_num)
  have hpos2 : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n / 2 by omega)
  have hpos3 : (0 : ℝ) < ((n / 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n / 3 by omega)
  have hpos5 : (0 : ℝ) < ((n / 5 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n / 5 by omega)
  have hposn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcomb : 6 * (Real.log n - Real.log ((n / 2 : ℕ) : ℝ)) +
      3 * (Real.log ((n / 2 : ℕ) : ℝ) - Real.log ((n / 3 : ℕ) : ℝ)) +
      (Real.log ((n / 3 : ℕ) : ℝ) - Real.log ((n / 4 : ℕ) : ℝ)) +
      (Real.log ((n / 4 : ℕ) : ℝ) - Real.log ((n / 5 : ℕ) : ℝ)) =
      Real.log ((n : ℝ) ^ 6 / (((n / 2 : ℕ) : ℝ) ^ 3 * ((n / 3 : ℕ) : ℝ) ^ 2 * ((n / 5 : ℕ) : ℝ))) := by
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) hpos5.ne',
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hle : (n : ℝ) ^ 6 / (((n / 2 : ℕ) : ℝ) ^ 3 * ((n / 3 : ℕ) : ℝ) ^ 2 * ((n / 5 : ℕ) : ℝ)) ≤ 403 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hkey
  have hexp : (403 : ℝ) < Real.exp 6 := by
    have h9 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h6]
    calc (403 : ℝ) < (2718 / 1000 : ℝ) ^ 6 := by norm_num
      _ < (Real.exp 1) ^ 6 := by gcongr
  have hlog : Real.log ((n : ℝ) ^ 6 / (((n / 2 : ℕ) : ℝ) ^ 3 * ((n / 3 : ℕ) : ℝ) ^ 2 * ((n / 5 : ℕ) : ℝ))) < 6 := by
    calc _ ≤ Real.log 403 := Real.log_le_log (by positivity) hle
      _ < 6 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  linarith

private lemma four_band_rat_small :
    ∀ i : Fin 80, i.val + 20 = 23 ∨ i.val + 20 = 29 ∨
      (∑ m ∈ Ioc ((i.val + 20) / 2) (i.val + 20), (1 : ℚ) / m) +
      (1 / 2) * (∑ m ∈ Ioc ((i.val + 20) / 3) ((i.val + 20) / 2), (1 : ℚ) / m) +
      (1 / 6) * (∑ m ∈ Ioc ((i.val + 20) / 4) ((i.val + 20) / 3), (1 : ℚ) / m) +
      (1 / 6) * (∑ m ∈ Ioc ((i.val + 20) / 5) ((i.val + 20) / 4), (1 : ℚ) / m) ≤ 1 := by
  decide +kernel

private lemma cert_23_5_6 :
    let w : ℕ → ℚ := fun m =>
      if 23 < Nat.lcm 5 m ∧ 23 < Nat.lcm 6 m then
        (if 23 / m = 1 then 1 else if 23 / m = 2 then 1 / 2
          else if 23 / m = 3 ∨ 23 / m = 4 then 1 / 6 else 0) / m
      else 0
    (∀ m ∈ Icc 1 23, 0 ≤ w m) ∧
    (∀ x ∈ Icc 1 23, 23 < Nat.lcm 5 x → 23 < Nat.lcm 6 x →
      (1 : ℚ) / x ≤ ∑ m ∈ (Icc 1 23).filter (x ∣ ·), w m) ∧
    (1 : ℚ) / 5 + (1 : ℚ) / 6 + ∑ m ∈ Icc 1 23, w m ≤ 1 := by
  decide +kernel

private lemma cert_23_5_no6 :
    let w : ℕ → ℚ := fun m =>
      if 23 < Nat.lcm 5 m ∧ m ≠ 6 then
        (if 23 / m = 1 then 1 else if 23 / m = 2 then 1 / 2
          else if 23 / m = 3 ∨ 23 / m = 4 then 1 / 6 else 0) / m
      else 0
    (∀ m ∈ Icc 1 23, 0 ≤ w m) ∧
    (∀ x ∈ Icc 1 23, 23 < Nat.lcm 5 x → x ≠ 6 →
      (1 : ℚ) / x ≤ ∑ m ∈ (Icc 1 23).filter (x ∣ ·), w m) ∧
    (1 : ℚ) / 5 + ∑ m ∈ Icc 1 23, w m ≤ 1 := by
  decide +kernel

private lemma cert_29_6 :
    let w : ℕ → ℚ := fun m =>
      if 29 < Nat.lcm 6 m then
        (if 29 / m = 1 then 1 else if 29 / m = 2 then 1 / 2
          else if 29 / m = 3 ∨ 29 / m = 4 then 1 / 6 else 0) / m
      else 0
    (∀ m ∈ Icc 1 29, 0 ≤ w m) ∧
    (∀ x ∈ Icc 1 29, 29 < Nat.lcm 6 x →
      (1 : ℚ) / x ≤ ∑ m ∈ (Icc 1 29).filter (x ∣ ·), w m) ∧
    (1 : ℚ) / 6 + ∑ m ∈ Icc 1 29, w m ≤ 1 := by
  decide +kernel

private lemma cert_29_7_no6 :
    let w : ℕ → ℚ := fun m =>
      if 29 < Nat.lcm 7 m ∧ m ≠ 6 then
        (if 29 / m = 1 then 1 else if 29 / m = 2 then 1 / 2
          else if 29 / m = 3 ∨ 29 / m = 4 then 1 / 6 else 0) / m
      else 0
    (∀ m ∈ Icc 1 29, 0 ≤ w m) ∧
    (∀ x ∈ Icc 1 29, 29 < Nat.lcm 7 x → x ≠ 6 →
      (1 : ℚ) / x ≤ ∑ m ∈ (Icc 1 29).filter (x ∣ ·), w m) ∧
    (1 : ℚ) / 7 + ∑ m ∈ Icc 1 29, w m ≤ 1 := by
  decide +kernel

private lemma case_23 (A : Finset ℕ) (hA : Erdos542.IsLcmFree 23 A)
    (hsq : ∀ a ∈ A, 23 < a * a) (h4 : ∃ a ∈ A, 4 * a ≤ 23) :
    ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
  obtain ⟨a, ha, ha4⟩ := h4
  have ha_sq := hsq a ha
  have ha5 : a = 5 := by nlinarith
  subst ha5
  by_cases h6 : 6 ∈ A
  · let A' := (A.erase 5).erase 6
    have h56 : (5 : ℕ) ≠ 6 := by decide
    have h6e : 6 ∈ A.erase 5 := mem_erase.mpr ⟨h56.symm, h6⟩
    have hsum : ∑ x ∈ A, (1 : ℚ) / x = (1 : ℚ) / 5 + (1 : ℚ) / 6 + ∑ x ∈ A', (1 : ℚ) / x := by
      rw [← sum_erase_add A (fun x => (1 : ℚ) / x) ha,
          ← sum_erase_add (A.erase 5) (fun x => (1 : ℚ) / x) h6e]
      ring
    obtain ⟨hnn, hcov, htot⟩ := cert_23_5_6
    have hpack := divisor_cover_pack 23 A' _
      (fun _ hx _ hy hne => hA.2 (mem_erase.mp (mem_erase.mp hx).2).2
        (mem_erase.mp (mem_erase.mp hy).2).2 hne)
      hnn
      (fun x hx => by
        have hx6 := mem_erase.mp hx
        have hx5 := mem_erase.mp hx6.2
        exact hcov x (hA.1 hx5.2) (hA.2 ha hx5.2 hx5.1.symm) (hA.2 h6 hx5.2 hx6.1.symm))
    linarith
  · let A' := A.erase 5
    have hsum : ∑ x ∈ A, (1 : ℚ) / x = (1 : ℚ) / 5 + ∑ x ∈ A', (1 : ℚ) / x := by
      rw [← sum_erase_add A (fun x => (1 : ℚ) / x) ha]
      ring
    obtain ⟨hnn, hcov, htot⟩ := cert_23_5_no6
    have hpack := divisor_cover_pack 23 A' _
      (fun _ hx _ hy hne => hA.2 (mem_erase.mp hx).2 (mem_erase.mp hy).2 hne)
      hnn
      (fun x hx => by
        have hx5 := mem_erase.mp hx
        exact hcov x (hA.1 hx5.2) (hA.2 ha hx5.2 hx5.1.symm) (fun h => h6 (h ▸ hx5.2)))
    linarith

private lemma case_29 (A : Finset ℕ) (hA : Erdos542.IsLcmFree 29 A)
    (hsq : ∀ a ∈ A, 29 < a * a) (h4 : ∃ a ∈ A, 4 * a ≤ 29) :
    ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
  obtain ⟨a, ha, ha4⟩ := h4
  have ha_sq := hsq a ha
  have ha_ge6 : 6 ≤ a := by nlinarith
  have ha_cases : a = 6 ∨ a = 7 := by omega
  by_cases h6 : 6 ∈ A
  · let A' := A.erase 6
    have hsum : ∑ x ∈ A, (1 : ℚ) / x = (1 : ℚ) / 6 + ∑ x ∈ A', (1 : ℚ) / x := by
      rw [← sum_erase_add A (fun x => (1 : ℚ) / x) h6]
      ring
    obtain ⟨hnn, hcov, htot⟩ := cert_29_6
    have hpack := divisor_cover_pack 29 A' _
      (fun _ hx _ hy hne => hA.2 (mem_erase.mp hx).2 (mem_erase.mp hy).2 hne)
      hnn
      (fun x hx => by
        have hx6 := mem_erase.mp hx
        exact hcov x (hA.1 hx6.2) (hA.2 h6 hx6.2 hx6.1.symm))
    linarith
  · have ha7 : a = 7 := by
      rcases ha_cases with rfl | rfl
      · exact absurd ha h6
      · rfl
    subst ha7
    let A' := A.erase 7
    have hsum : ∑ x ∈ A, (1 : ℚ) / x = (1 : ℚ) / 7 + ∑ x ∈ A', (1 : ℚ) / x := by
      rw [← sum_erase_add A (fun x => (1 : ℚ) / x) ha]
      ring
    obtain ⟨hnn, hcov, htot⟩ := cert_29_7_no6
    have hpack := divisor_cover_pack 29 A' _
      (fun _ hx _ hy hne => hA.2 (mem_erase.mp hx).2 (mem_erase.mp hy).2 hne)
      hnn
      (fun x hx => by
        have hx7 := mem_erase.mp hx
        exact hcov x (hA.1 hx7.2) (hA.2 ha hx7.2 hx7.1.symm) (fun h => h6 (h ▸ hx7.2)))
    linarith

private lemma lt_six_level (n : ℕ) (A : Finset ℕ) (hA : Erdos542.IsLcmFree n A)
    (hsq : ∀ a ∈ A, n < a * a) (h4 : ∃ a ∈ A, 4 * a ≤ n) (h6 : ∀ a ∈ A, n < 6 * a) :
    ∑ a ∈ A, ((n % a : ℕ) : ℚ) / a ≤ ((Erdos542.uncovered n A).card : ℚ) := by
  obtain ⟨a0, ha0, ha0_4⟩ := h4
  have ha0_sq := hsq a0 ha0
  have ha0_ge5 : 5 ≤ a0 := by nlinarith
  have hn20 : 20 ≤ n := by omega
  have hsum_rat : ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
    by_cases h100 : 100 ≤ n
    · have hfb := four_band_bound_clean n A hA h6
      have hcast_fb : (∑ a ∈ A, (1 : ℝ) / a) ≤
          (∑ m ∈ Ioc (n / 2) n, (1 : ℝ) / m) +
          (1 / 2) * (∑ m ∈ Ioc (n / 3) (n / 2), (1 : ℝ) / m) +
          (1 / 6) * (∑ m ∈ Ioc (n / 4) (n / 3), (1 : ℝ) / m) +
          (1 / 6) * (∑ m ∈ Ioc (n / 5) (n / 4), (1 : ℝ) / m) := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hfb
        push_cast at hc
        exact hc
      have hreal : ∑ a ∈ A, (1 : ℝ) / a ≤ 1 := hcast_fb.trans (four_band_real_large n h100)
      have hcast : ((∑ a ∈ A, (1 : ℚ) / a : ℚ) : ℝ) ≤ (1 : ℝ) := by
        push_cast
        exact hreal
      exact_mod_cast hcast
    · by_cases h23 : n = 23
      · subst h23
        exact case_23 A hA hsq ⟨a0, ha0, ha0_4⟩
      · by_cases h29 : n = 29
        · subst h29
          exact case_29 A hA hsq ⟨a0, ha0, ha0_4⟩
        · have hfb := four_band_bound_clean n A hA h6
          have hsmall := four_band_rat_small ⟨n - 20, by omega⟩
          simp only [show n - 20 + 20 = n by omega] at hsmall
          rcases hsmall with h | h | h
          · exact absurd h h23
          · exact absurd h h29
          · exact hfb.trans h
  have hcount := OMA.R_Erdos542_erdos_542_variants_only_two_R1.count_identity hA
  have hpos : ∀ a ∈ A, 0 < a := fun a ha => (mem_Icc.mp (hA.1 ha)).1
  have hterm : ∀ a ∈ A, ((n % a : ℕ) : ℚ) / a = n * ((1 : ℚ) / a) - ((n / a : ℕ) : ℚ) := by
    intro a ha
    have ha0' : (a : ℚ) ≠ 0 := by exact_mod_cast (hpos a ha).ne'
    have hdm : (n : ℚ) = (a : ℚ) * ((n / a : ℕ) : ℚ) + ((n % a : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod n a).symm
    field_simp
    linarith
  rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum]
  have hc : (∑ a ∈ A, ((n / a : ℕ) : ℚ)) + ((Erdos542.uncovered n A).card : ℚ) = n := by
    exact_mod_cast hcount
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- Quotient-6 band: all members exceed `n / 7` and at least one member is at most `n / 6`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 12 ≤ n → Erdos542.IsLcmFree n A → (∀ a ∈ A, n < a * a) →
    (∀ a ∈ A, n < 7 * a) → (∃ a ∈ A, 6 * a ≤ n) →
    ∑ a ∈ A, ((n % a : ℕ) : ℚ) / a ≤ ((Erdos542.uncovered n A).card : ℚ)

/-- Remaining unbounded-quotient core: at least one member is at most `n / 7`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 12 ≤ n → Erdos542.IsLcmFree n A → (∀ a ∈ A, n < a * a) →
    (∃ a ∈ A, 7 * a ≤ n) →
    ∑ a ∈ A, ((n % a : ℕ) : ℚ) / a ≤ ((Erdos542.uncovered n A).card : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1.H2 := by
  intro h1 h2 n A _ hA hsq h4
  by_cases h6 : ∀ a ∈ A, n < 6 * a
  · exact lt_six_level n A hA hsq h4 h6
  push Not at h6
  by_cases h7 : ∀ a ∈ A, n < 7 * a
  · exact h1 n A (by omega) hA hsq h7 h6
  push Not at h7
  exact h2 n A (by omega) hA hsq h7

end OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1_H2_R1
