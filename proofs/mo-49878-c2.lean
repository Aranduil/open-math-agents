import OMAStatements.S_mo_49878_c2

namespace OMA.P_mo_49878_c2

open Finset PowerSeries

private def hSeq (m : ℕ) : ℚ :=
  ((m + 1 : ℕ) : ℚ) * (-1 : ℚ) ^ m * bernoulli m

private def alphaSeq (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ n * OMA.S_mo_49878_c2.cSeq n

private def basisSeq (n m : ℕ) : ℚ :=
  if 2 * n ≤ m then (Nat.choose (m - n) n : ℚ) else 0

private def invOp (f : ℕ → ℚ) (M : ℕ) : ℚ :=
  ∑ m ∈ range (M + 1), (-1 : ℚ) ^ m * (Nat.choose (M + 1) (m + 1) : ℚ) * f m

private noncomputable def negBinom (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (Nat.choose (k + n) n : ℚ)

private lemma coeff_negBinom (n k : ℕ) :
    coeff k (negBinom n) = (Nat.choose (k + n) n : ℚ) := by
  simp [negBinom]

private lemma one_sub_X_mul_negBinom_succ (n : ℕ) :
    (1 - X : PowerSeries ℚ) * negBinom (n + 1) = negBinom n := by
  ext k
  rw [sub_mul, one_mul, map_sub, coeff_negBinom, coeff_negBinom]
  cases k with
  | zero =>
    simp [coeff_zero_X_mul]
  | succ k =>
    rw [coeff_succ_X_mul, coeff_negBinom]
    have hch : Nat.choose (k + 1 + (n + 1)) (n + 1) =
        Nat.choose (k + (n + 1)) n + Nat.choose (k + (n + 1)) (n + 1) := by
      have : k + 1 + (n + 1) = (k + (n + 1)) + 1 := by omega
      rw [this, Nat.choose_succ_succ]
    have hchq : (Nat.choose (k + 1 + (n + 1)) (n + 1) : ℚ) =
        (Nat.choose (k + 1 + n) n : ℚ) + (Nat.choose (k + (n + 1)) (n + 1) : ℚ) := by
      have heq : k + (n + 1) = k + 1 + n := by omega
      rw [hch, heq]
      push_cast
      ring
    linarith

private lemma one_sub_X_pow_mul_negBinom (n : ℕ) :
    (1 - X : PowerSeries ℚ) ^ (n + 1) * negBinom n = 1 := by
  induction n with
  | zero =>
    ext k
    rw [pow_one, sub_mul, one_mul, map_sub, coeff_negBinom]
    cases k with
    | zero => simp [coeff_zero_X_mul]
    | succ k => simp [coeff_succ_X_mul, coeff_negBinom, coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_assoc, one_sub_X_mul_negBinom_succ, ih]

private lemma coeff_one_sub_X_pow (a j : ℕ) :
    coeff j ((1 - X : PowerSeries ℚ) ^ a) = (-1 : ℚ) ^ j * (Nat.choose a j : ℚ) := by
  have hp : (1 - X : PowerSeries ℚ) ^ a = ((1 - Polynomial.X : Polynomial ℚ) ^ a : Polynomial ℚ) := by
    simp [Polynomial.coe_pow]
  rw [hp, Polynomial.coeff_coe]
  rw [show (1 - Polynomial.X : Polynomial ℚ) = Polynomial.C 1 + Polynomial.C (-1) * Polynomial.X by
    simp [sub_eq_add_neg]]
  rw [add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ range (a + 1),
      ((Polynomial.C 1 : Polynomial ℚ) ^ i *
        (Polynomial.C (-1) * Polynomial.X) ^ (a - i) * (a.choose i : Polynomial ℚ)).coeff j =
      if a - i = j then (-1 : ℚ) ^ j * (Nat.choose a j : ℚ) else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hle : i ≤ a := by omega
    rw [map_one, one_pow, one_mul, mul_pow, ← Polynomial.C_pow]
    have hnat : ((a.choose i : ℕ) : Polynomial ℚ) = Polynomial.C (a.choose i : ℚ) := by simp
    rw [hnat, mul_assoc, mul_comm (Polynomial.X ^ (a - i)), ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : j = a - i
    · subst h
      rw [if_pos rfl, if_pos rfl, mul_one, Nat.choose_symm hle]
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  by_cases hj : j ≤ a
  · rw [Finset.sum_eq_single (a - j)]
    · rw [hterm _ (by simp), if_pos (by omega)]
    · intro i hi hne
      rw [hterm i hi, if_neg (by rw [Finset.mem_range] at hi; omega)]
    · intro hnot
      rw [Finset.mem_range] at hnot
      omega
  · have hgt : a < j := by omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    rw [hterm i hi, if_neg (by rw [Finset.mem_range] at hi; omega)]

private lemma bernoulli_mul_neg_one_pow (m : ℕ) :
    (-1 : ℚ) ^ m * bernoulli m = bernoulli m + if m = 1 then 1 else 0 := by
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      norm_num [bernoulli_one]
    | succ m =>
      have hne : m + 2 ≠ 1 := by omega
      simp only [hne, ↓reduceIte, add_zero]
      rcases Nat.even_or_odd (m + 2) with hev | hodd
      · simp [hev.neg_one_pow]
      · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
        ring

private lemma invOp_hSeq (M : ℕ) : invOp hSeq M = hSeq M := by
  unfold invOp hSeq
  have hstep : ∀ m ∈ range (M + 1),
      (-1 : ℚ) ^ m * (Nat.choose (M + 1) (m + 1) : ℚ) *
        (((m + 1 : ℕ) : ℚ) * (-1 : ℚ) ^ m * bernoulli m) =
      ((M + 1 : ℕ) : ℚ) * ((Nat.choose M m : ℚ) * bernoulli m) := by
    intro m _
    have hsq : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
      rw [← mul_pow]; norm_num
    have habs : (Nat.choose (M + 1) (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) =
        ((M + 1 : ℕ) : ℚ) * (Nat.choose M m : ℚ) := by
      have := Nat.add_one_mul_choose_eq M m
      have hcast : ((M + 1 : ℕ) : ℚ) * (Nat.choose M m : ℚ) =
          (Nat.choose (M + 1) (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) := by
        exact_mod_cast this
      linarith
    calc (-1 : ℚ) ^ m * (Nat.choose (M + 1) (m + 1) : ℚ) *
          (((m + 1 : ℕ) : ℚ) * (-1 : ℚ) ^ m * bernoulli m)
        = ((-1 : ℚ) ^ m * (-1 : ℚ) ^ m) *
          ((Nat.choose (M + 1) (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ)) * bernoulli m := by ring
      _ = 1 * (((M + 1 : ℕ) : ℚ) * (Nat.choose M m : ℚ)) * bernoulli m := by rw [hsq, habs]
      _ = ((M + 1 : ℕ) : ℚ) * ((Nat.choose M m : ℚ) * bernoulli m) := by ring
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  have hsum : ∑ m ∈ range (M + 1), (Nat.choose M m : ℚ) * bernoulli m =
      (-1 : ℚ) ^ M * bernoulli M := by
    cases M with
    | zero => simp [bernoulli_zero]
    | succ M =>
      have hM : ∑ m ∈ range (M + 2), (Nat.choose (M + 1) m : ℚ) * bernoulli m =
          (∑ m ∈ range (M + 1), (Nat.choose (M + 1) m : ℚ) * bernoulli m) + bernoulli (M + 1) := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
      rw [hM]
      cases M with
      | zero =>
        norm_num [bernoulli_zero, bernoulli_one]
      | succ M =>
        have hsb := sum_bernoulli (M + 2)
        have hne : M + 2 ≠ 1 := by omega
        simp only [hne, ↓reduceIte] at hsb
        have hzero : ∑ m ∈ range (M + 2), (Nat.choose (M + 2) m : ℚ) * bernoulli m = 0 := hsb
        rw [hzero, zero_add]
        have := bernoulli_mul_neg_one_pow (M + 2)
        simp only [hne, ↓reduceIte, add_zero] at this
        exact this.symm
  rw [hsum]
  ring

private lemma invOp_basisSeq (n M : ℕ) : invOp (basisSeq n) M = basisSeq n M := by
  unfold invOp basisSeq
  by_cases hM : 2 * n ≤ M
  · simp only [hM, ↓reduceIte]
    set L := M - 2 * n with hLdef
    have hsum_eq :
        ∑ m ∈ range (M + 1),
          (-1 : ℚ) ^ m * (Nat.choose (M + 1) (m + 1) : ℚ) *
            (if 2 * n ≤ m then (Nat.choose (m - n) n : ℚ) else 0) =
        (-1 : ℚ) ^ M * ∑ j ∈ range (L + 1),
          (-1 : ℚ) ^ j * (Nat.choose (M + 1) j : ℚ) * (Nat.choose (L - j + n) n : ℚ) := by
      have h1 :
          ∑ m ∈ range (M + 1),
            (-1 : ℚ) ^ m * (Nat.choose (M + 1) (m + 1) : ℚ) *
              (if 2 * n ≤ m then (Nat.choose (m - n) n : ℚ) else 0) =
          ∑ m ∈ Ico (2 * n) (M + 1),
            (-1 : ℚ) ^ m * (Nat.choose (M + 1) (m + 1) : ℚ) * (Nat.choose (m - n) n : ℚ) := by
        trans (∑ m ∈ range (M + 1),
            if 2 * n ≤ m then (-1 : ℚ) ^ m * (Nat.choose (M + 1) (m + 1) : ℚ) * (Nat.choose (m - n) n : ℚ)
            else 0)
        · refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
        · rw [← Finset.sum_filter]
          congr 1; ext m; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [h1, Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => M - m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [mem_Ico] at hm; simp only [mem_range]; omega
      · intro m1 hm1 m2 hm2 heq; simp only [mem_Ico] at hm1 hm2; omega
      · intro j hj; simp only [mem_range] at hj; exact ⟨M - j, by simp only [mem_Ico]; omega, by omega⟩
      · intro m hm
        simp only [mem_Ico] at hm
        have hch : Nat.choose (M + 1) (m + 1) = Nat.choose (M + 1) (M - m) := by
          rw [← Nat.choose_symm (by omega : m + 1 ≤ M + 1)]
          congr 1; omega
        have hsub : L - (M - m) + n = m - n := by omega
        have hpow : (-1 : ℚ) ^ M * (-1 : ℚ) ^ (M - m) = (-1 : ℚ) ^ m := by
          have : (-1 : ℚ) ^ (M - m) * (-1 : ℚ) ^ m = (-1 : ℚ) ^ M := by
            rw [← pow_add, show M - m + m = M by omega]
          have hsq : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
            rw [← mul_pow]; norm_num
          have hsqM : (-1 : ℚ) ^ M * (-1 : ℚ) ^ M = 1 := by
            rw [← mul_pow]; norm_num
          calc (-1 : ℚ) ^ M * (-1 : ℚ) ^ (M - m)
              = ((-1 : ℚ) ^ (M - m) * (-1 : ℚ) ^ m) * (-1 : ℚ) ^ (M - m) := by rw [this]
            _ = (-1 : ℚ) ^ m * ((-1 : ℚ) ^ (M - m) * (-1 : ℚ) ^ (M - m)) := by ring
            _ = (-1 : ℚ) ^ m * 1 := by rw [← mul_pow]; norm_num
            _ = (-1 : ℚ) ^ m := mul_one _
        rw [hch, hsub]
        calc (-1 : ℚ) ^ m * (Nat.choose (M + 1) (M - m) : ℚ) * (Nat.choose (m - n) n : ℚ)
            = ((-1 : ℚ) ^ M * (-1 : ℚ) ^ (M - m)) * (Nat.choose (M + 1) (M - m) : ℚ) *
                (Nat.choose (m - n) n : ℚ) := by rw [hpow]
          _ = (-1 : ℚ) ^ M * ((-1 : ℚ) ^ (M - m) * (Nat.choose (M + 1) (M - m) : ℚ) *
                (Nat.choose (m - n) n : ℚ)) := by ring
    rw [hsum_eq]
    have hcoeff :
        ∑ j ∈ range (L + 1),
          (-1 : ℚ) ^ j * (Nat.choose (M + 1) j : ℚ) * (Nat.choose (L - j + n) n : ℚ) =
        coeff L ((1 - X : PowerSeries ℚ) ^ (M + 1) * negBinom n) := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        coeff i ((1 - X : PowerSeries ℚ) ^ (M + 1)) * coeff j (negBinom n)) L]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_one_sub_X_pow, coeff_negBinom]
    have hprod : (1 - X : PowerSeries ℚ) ^ (M + 1) * negBinom n =
        (1 - X : PowerSeries ℚ) ^ (M - n) := by
      have hsplit : M + 1 = (M - n) + (n + 1) := by omega
      rw [hsplit, pow_add, mul_assoc, one_sub_X_pow_mul_negBinom, mul_one]
    rw [hcoeff, hprod, coeff_one_sub_X_pow]
    have hch2 : Nat.choose (M - n) L = Nat.choose (M - n) n := by
      rw [← Nat.choose_symm (by omega : L ≤ M - n)]
      congr 1; omega
    have hpow2 : (-1 : ℚ) ^ M * (-1 : ℚ) ^ L = 1 := by
      rw [← pow_add]
      exact (show Even (M + L) from ⟨M - n, by omega⟩).neg_one_pow
    rw [hch2]
    calc (-1 : ℚ) ^ M * ((-1 : ℚ) ^ L * (Nat.choose (M - n) n : ℚ))
        = ((-1 : ℚ) ^ M * (-1 : ℚ) ^ L) * (Nat.choose (M - n) n : ℚ) := by ring
      _ = (Nat.choose (M - n) n : ℚ) := by rw [hpow2, one_mul]
  · simp only [hM, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro m hm
    rw [mem_range] at hm
    have hlt : ¬ (2 * n ≤ m) := by omega
    simp [hlt]

private lemma invOp_alpha_sum (M : ℕ) :
    invOp (fun m => ∑ r ∈ range (m / 2 + 1), alphaSeq r * basisSeq r m) M =
    ∑ r ∈ range (M / 2 + 1), alphaSeq r * basisSeq r M := by
  have hext : ∀ m ∈ range (M + 1),
      (∑ r ∈ range (m / 2 + 1), alphaSeq r * basisSeq r m) =
      ∑ r ∈ range (M / 2 + 1), alphaSeq r * basisSeq r m := by
    intro m hm
    rw [mem_range] at hm
    apply Finset.sum_subset
    · intro r hr; simp only [mem_range] at hr ⊢; omega
    · intro r _ hnot
      simp only [mem_range] at hnot
      have : ¬ (2 * r ≤ m) := by omega
      simp [basisSeq, this]
  unfold invOp
  have hrew :
      (∑ m ∈ range (M + 1),
        (-1 : ℚ) ^ m * (Nat.choose (M + 1) (m + 1) : ℚ) *
          (∑ r ∈ range (m / 2 + 1), alphaSeq r * basisSeq r m)) =
      ∑ m ∈ range (M + 1),
        (-1 : ℚ) ^ m * (Nat.choose (M + 1) (m + 1) : ℚ) *
          (∑ r ∈ range (M / 2 + 1), alphaSeq r * basisSeq r m) :=
    Finset.sum_congr rfl fun m hm => by rw [hext m hm]
  change (∑ m ∈ range (M + 1),
      (-1 : ℚ) ^ m * (Nat.choose (M + 1) (m + 1) : ℚ) *
        (∑ r ∈ range (m / 2 + 1), alphaSeq r * basisSeq r m)) = _
  rw [hrew]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hpull :
      ∑ m ∈ range (M + 1),
        (-1 : ℚ) ^ m * (Nat.choose (M + 1) (m + 1) : ℚ) * (alphaSeq r * basisSeq r m) =
      alphaSeq r * invOp (basisSeq r) M := by
    unfold invOp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hpull, invOp_basisSeq]

private lemma alphaSeq_eq_sum_hSeq (n : ℕ) :
    alphaSeq n = ∑ j ∈ range (n + 1), (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) * hSeq (2 * n - j) := by
  unfold alphaSeq OMA.S_mo_49878_c2.cSeq hSeq
  have hsq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  rw [← mul_assoc, hsq, one_mul]
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [mem_range] at hk ⊢; omega
  · intro k1 hk1 k2 hk2 heq; simp only [mem_range] at hk1 hk2; omega
  · intro j hj; simp only [mem_range] at hj; exact ⟨n - j, by simp only [mem_range]; omega, by omega⟩
  · intro k hk
    simp only [mem_range] at hk
    have hch : Nat.choose n k = Nat.choose n (n - k) := by
      rw [← Nat.choose_symm (by omega : k ≤ n)]
    have hidx : 2 * n - (n - k) = n + k := by omega
    have hpow : (-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ (n + k) = 1 := by
      rw [← pow_add]
      exact (show Even ((n - k) + (n + k)) from ⟨n, by omega⟩).neg_one_pow
    rw [hch, hidx]
    calc (Nat.choose n (n - k) : ℚ) * ((n + k + 1 : ℕ) : ℚ) * bernoulli (n + k)
        = ((-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ (n + k)) *
          ((Nat.choose n (n - k) : ℚ) * ((n + k + 1 : ℕ) : ℚ) * bernoulli (n + k)) := by
            rw [hpow, one_mul]
      _ = (-1 : ℚ) ^ (n - k) * (Nat.choose n (n - k) : ℚ) *
          (((n + k + 1 : ℕ) : ℚ) * (-1 : ℚ) ^ (n + k) * bernoulli (n + k)) := by ring

private lemma basis_ortho (n r : ℕ) :
    (∑ j ∈ range (n + 1), (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) * basisSeq r (2 * n - j)) =
    if r = n then 1 else 0 := by
  by_cases hgt : n < r
  · have hne : r ≠ n := by omega
    simp only [hne, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j _
    have : ¬ (2 * r ≤ 2 * n - j) := by omega
    simp [basisSeq, this]
  · by_cases heq : r = n
    · subst heq
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single 0]
      · simp [basisSeq, show 2 * r - r = r by omega]
      · intro j hj hj0
        rw [mem_range] at hj
        have : ¬ (2 * r ≤ 2 * r - j) := by omega
        simp [basisSeq, this]
      · intro h; simp at h
    · have hlt : r < n := by omega
      have hne : r ≠ n := heq
      simp only [hne, ↓reduceIte]
      set K := 2 * n - 2 * r with hKdef
      have hrew :
          (∑ j ∈ range (n + 1), (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) * basisSeq r (2 * n - j)) =
          ∑ j ∈ range (K + 1),
            (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) * (Nat.choose (K - j + r) r : ℚ) := by
        have hsub : ∀ j ∈ range (n + 1),
            (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) * basisSeq r (2 * n - j) =
            if j ≤ K then (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) * (Nat.choose (K - j + r) r : ℚ)
            else 0 := by
          intro j hj
          rw [mem_range] at hj
          unfold basisSeq
          by_cases hle : j ≤ K
          · have h2r : 2 * r ≤ 2 * n - j := by omega
            have hidx : 2 * n - j - r = K - j + r := by omega
            simp [hle, h2r, hidx]
          · cases r with
            | zero => omega
            | succ r' =>
              have h2r : ¬ (2 * (r' + 1) ≤ 2 * n - j) := by omega
              simp [hle, h2r]
        rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
        have hfilt : (range (n + 1)).filter (fun j => j ≤ K) = (range (K + 1)).filter (fun j => j ≤ n) := by
          ext j; simp only [mem_filter, mem_range]; omega
        rw [hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjn : j ≤ n
        · simp [hjn]
        · have hgt' : n < j := by omega
          simp [hjn, Nat.choose_eq_zero_of_lt hgt']
      rw [hrew]
      have hcoeff :
          (∑ j ∈ range (K + 1),
            (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) * (Nat.choose (K - j + r) r : ℚ)) =
          coeff K ((1 - X : PowerSeries ℚ) ^ n * negBinom r) := by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          coeff i ((1 - X : PowerSeries ℚ) ^ n) * coeff j (negBinom r)) K]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [coeff_one_sub_X_pow, coeff_negBinom]
      have hprod : (1 - X : PowerSeries ℚ) ^ n * negBinom r =
          (1 - X : PowerSeries ℚ) ^ (n - r - 1) := by
        have hsplit : n = (n - r - 1) + (r + 1) := by omega
        conv_lhs => rw [hsplit]
        rw [pow_add, mul_assoc, one_sub_X_pow_mul_negBinom, mul_one]
      rw [hcoeff, hprod, coeff_one_sub_X_pow]
      have hKgt : n - r - 1 < K := by omega
      rw [Nat.choose_eq_zero_of_lt hKgt]
      simp

private lemma inv_sym_zero (g : ℕ → ℚ)
    (hsym : ∀ M, invOp g M = g M)
    (heven : ∀ n, ∑ j ∈ range (n + 1), (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) * g (2 * n - j) = 0) :
    ∀ m, g m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd m with ⟨n, hn⟩ | ⟨n, hn⟩
    · have hm : m = 2 * n := by omega
      subst hm
      have h := heven n
      rw [Finset.sum_eq_single 0] at h
      · simpa using h
      · intro j hj hj0
        rw [mem_range] at hj
        have hlt : 2 * n - j < 2 * n := by omega
        rw [ih _ hlt, mul_zero]
      · intro h0; simp at h0
    · subst hn
      have h := hsym (2 * n + 1)
      unfold invOp at h
      rw [Finset.sum_eq_single (2 * n + 1)] at h
      · have hodd : (-1 : ℚ) ^ (2 * n + 1) = -1 := by
          rw [pow_succ, (show Even (2 * n) from ⟨n, by omega⟩).neg_one_pow]; ring
        rw [hodd, Nat.choose_self, Nat.cast_one] at h
        linarith
      · intro k hk hne
        rw [mem_range] at hk
        have hlt : k < 2 * n + 1 := by omega
        rw [ih _ hlt, mul_zero]
      · intro hnot; simp at hnot

private lemma edit1_identity (m : ℕ) :
    (∑ n ∈ range (m / 2 + 1),
      (-1 : ℚ) ^ n * OMA.S_mo_49878_c2.cSeq n * (Nat.choose (m - n) n : ℚ)) =
    (if m = 1 then (1 : ℚ) else 0) +
    (if Even m then ((m + 1 : ℕ) : ℚ) * bernoulli m else 0) := by
  let s : ℕ → ℚ := fun k => ∑ r ∈ range (k / 2 + 1), alphaSeq r * basisSeq r k
  let g : ℕ → ℚ := fun k => hSeq k - s k
  have hsym : ∀ M, invOp g M = g M := by
    intro M
    have hlin : invOp g M = invOp hSeq M - invOp s M := by
      unfold invOp g
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hlin, invOp_hSeq, invOp_alpha_sum]
  have heven : ∀ n, ∑ j ∈ range (n + 1), (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) * g (2 * n - j) = 0 := by
    intro n
    simp_rw [show ∀ j, g (2 * n - j) = hSeq (2 * n - j) - s (2 * n - j) from fun _ => rfl,
      mul_sub, Finset.sum_sub_distrib]
    rw [← alphaSeq_eq_sum_hSeq]
    have hseval : ∑ j ∈ range (n + 1), (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) * s (2 * n - j) = alphaSeq n := by
      have hext : ∀ j ∈ range (n + 1),
          s (2 * n - j) = ∑ r ∈ range (n + 1), alphaSeq r * basisSeq r (2 * n - j) := by
        intro j _
        apply Finset.sum_subset
        · intro r hr; simp only [mem_range] at hr ⊢; omega
        · intro r _ hnot
          simp only [mem_range] at hnot
          have : ¬ (2 * r ≤ 2 * n - j) := by omega
          simp [basisSeq, this]
      rw [Finset.sum_congr rfl fun j hj => by rw [hext j hj]]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ r ∈ range (n + 1),
          ∑ j ∈ range (n + 1),
            (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) * (alphaSeq r * basisSeq r (2 * n - j)) =
          alphaSeq r * (if r = n then 1 else 0) := by
        intro r _
        rw [← basis_ortho n r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl hterm]
      simp
    rw [hseval, sub_self]
  have hgz : g m = 0 := inv_sym_zero g hsym heven m
  have hsm : s m = hSeq m := by linarith [show g m = hSeq m - s m from rfl]
  have hlhs :
      (∑ n ∈ range (m / 2 + 1),
        (-1 : ℚ) ^ n * OMA.S_mo_49878_c2.cSeq n * (Nat.choose (m - n) n : ℚ)) = s m := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    have h2n : 2 * n ≤ m := by omega
    simp [alphaSeq, basisSeq, h2n]
  rw [hlhs, hsm]
  unfold hSeq
  rcases Nat.even_or_odd m with hev | hodd
  · have hne1 : m ≠ 1 := by rintro rfl; exact (by decide : ¬ Even 1) hev
    simp [hne1, hev, hev.neg_one_pow]
  · have hnev : ¬ Even m := Nat.not_even_iff_odd.mpr hodd
    simp only [hnev, ↓reduceIte, add_zero]
    by_cases hm1 : m = 1
    · subst hm1; norm_num [bernoulli_one]
    · have hgt : 1 < m := by
        rcases hodd with ⟨k, hk⟩
        omega
      simp [hm1, bernoulli_eq_zero_of_odd hodd hgt]

private lemma bm_mulVec_cSeq (N : ℕ) :
    (OMA.S_mo_49878_c2.Bm (N + 1)).mulVec (fun i : Fin (N + 1) => OMA.S_mo_49878_c2.cSeq i.val) =
    Pi.single 0 1 := by
  funext r
  simp only [Matrix.mulVec, dotProduct, OMA.S_mo_49878_c2.Bm, Matrix.of_apply]
  have hsum2 :
      (∑ k : Fin (N + 1),
        (if k.val ≤ r.val then (-1 : ℚ) ^ k.val * (Nat.choose (2 * r.val + 1 - k.val) k.val : ℚ) else 0) *
          OMA.S_mo_49878_c2.cSeq k.val) =
      ∑ k ∈ range ((2 * r.val + 1) / 2 + 1),
        (-1 : ℚ) ^ k * OMA.S_mo_49878_c2.cSeq k * (Nat.choose ((2 * r.val + 1) - k) k : ℚ) := by
    have hdiv : (2 * r.val + 1) / 2 = r.val := by omega
    rw [hdiv]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      (if k ≤ r.val then (-1 : ℚ) ^ k * (Nat.choose (2 * r.val + 1 - k) k : ℚ) else 0) *
        OMA.S_mo_49878_c2.cSeq k)]
    have hfilt :
        (∑ k ∈ range (N + 1),
          (if k ≤ r.val then (-1 : ℚ) ^ k * (Nat.choose (2 * r.val + 1 - k) k : ℚ) else 0) *
            OMA.S_mo_49878_c2.cSeq k) =
        ∑ k ∈ range (r.val + 1),
          (if k ≤ r.val then (-1 : ℚ) ^ k * (Nat.choose (2 * r.val + 1 - k) k : ℚ) else 0) *
            OMA.S_mo_49878_c2.cSeq k := by
      symm
      apply Finset.sum_subset
      · intro k hk; simp only [mem_range] at hk ⊢; omega
      · intro k _ hnot; simp only [mem_range] at hnot; simp [show ¬ (k ≤ r.val) by omega]
    rw [hfilt]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have hle : k ≤ r.val := by omega
    simp only [hle, ↓reduceIte]; ring
  rw [hsum2, edit1_identity (2 * r.val + 1)]
  have hnev : ¬ Even (2 * r.val + 1) := Nat.not_even_iff_odd.mpr ⟨r.val, rfl⟩
  simp only [hnev, ↓reduceIte, add_zero]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hne1 : 2 * r.val + 1 ≠ 1 := by
      intro h
      apply hr0
      apply Fin.ext
      change r.val = 0
      omega
    rw [if_neg hne1, Pi.single_eq_of_ne hr0]

private lemma bm_mulVec_unique (N : ℕ) (x : Fin (N + 1) → ℚ)
    (hx : (OMA.S_mo_49878_c2.Bm (N + 1)).mulVec x = Pi.single 0 1) :
    ∀ i : Fin (N + 1), x i = OMA.S_mo_49878_c2.cSeq i.val := by
  have hc := bm_mulVec_cSeq N
  have hzero : ∀ n, (hn : n < N + 1) →
      x ⟨n, hn⟩ = OMA.S_mo_49878_c2.cSeq n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have h1 := congrFun hx ⟨n, hn⟩
      have h2 := congrFun hc ⟨n, hn⟩
      have hdiff : ((OMA.S_mo_49878_c2.Bm (N + 1)).mulVec x) ⟨n, hn⟩ -
          ((OMA.S_mo_49878_c2.Bm (N + 1)).mulVec
            (fun i : Fin (N + 1) => OMA.S_mo_49878_c2.cSeq i.val)) ⟨n, hn⟩ = 0 := by
        rw [h1, h2, sub_self]
      simp only [Matrix.mulVec, dotProduct, OMA.S_mo_49878_c2.Bm, Matrix.of_apply,
        ← Finset.sum_sub_distrib, ← mul_sub] at hdiff
      rw [Finset.sum_eq_single ⟨n, hn⟩] at hdiff
      · have hch : Nat.choose (2 * n + 1 - n) n = n + 1 := by
          have : 2 * n + 1 - n = n + 1 := by omega
          rw [this, Nat.choose_succ_self_right]
        simp only [le_refl, ↓reduceIte, hch] at hdiff
        have hfac : (-1 : ℚ) ^ n * ((n + 1 : ℕ) : ℚ) ≠ 0 := by
          apply mul_ne_zero (pow_ne_zero _ (by norm_num))
          exact_mod_cast Nat.succ_ne_zero n
        have hsub : x ⟨n, hn⟩ - OMA.S_mo_49878_c2.cSeq n = 0 := (mul_eq_zero.mp hdiff).resolve_left hfac
        linarith
      · intro k _ hne
        by_cases hk : k.val ≤ n
        · have hlt : k.val < n := by
            by_contra h
            have heq : k.val = n := by omega
            exact hne (Fin.ext heq)
          have hxk : x k = OMA.S_mo_49878_c2.cSeq k.val := ih k.val hlt k.isLt
          rw [hxk, sub_self, mul_zero]
        · simp [hk]
      · intro hnot; simp at hnot
  intro i
  exact hzero i.val i.isLt

private lemma cSeq_even' (n : ℕ) :
    OMA.S_mo_49878_c2.cSeq (2 * n) = ∑ j ∈ range (n + 1),
      (Nat.choose (2 * n) (2 * j) : ℚ) * ((2 * n + 2 * j + 1 : ℕ) : ℚ) *
        bernoulli (2 * n + 2 * j) := by
  unfold OMA.S_mo_49878_c2.cSeq
  rw [(show Even (2 * n) from ⟨n, by omega⟩).neg_one_pow, one_mul]
  let f : ℕ → ℚ := fun k =>
    (Nat.choose (2 * n) k : ℚ) * ((2 * n + k + 1 : ℕ) : ℚ) * bernoulli (2 * n + k)
  have hsub : ∑ k ∈ range (2 * n + 1), f k =
      ∑ k ∈ (range (2 * n + 1)).filter Even, f k := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hnot
    rw [mem_filter, not_and] at hnot
    have hodd : Odd k := Nat.not_even_iff_odd.mp (hnot hk)
    have hodd_sum : Odd (2 * n + k) := (show Even (2 * n) from ⟨n, by omega⟩).add_odd hodd
    have hgt : 1 < 2 * n + k := by
      rcases hodd with ⟨t, ht⟩
      cases n with
      | zero =>
        rw [mem_range] at hk; omega
      | succ n => omega
    simp [f, bernoulli_eq_zero_of_odd hodd_sum hgt]
  change ∑ k ∈ range (2 * n + 1), f k = _
  rw [hsub]
  refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
  · intro k hk; simp only [mem_filter, mem_range] at hk ⊢; omega
  · intro k1 hk1 k2 hk2 heq
    simp only [mem_filter] at hk1 hk2
    rcases hk1.2 with ⟨a, ha⟩; rcases hk2.2 with ⟨b, hb⟩; omega
  · intro j hj
    simp only [mem_range] at hj
    exact ⟨2 * j, by simp only [mem_filter, mem_range]; exact ⟨by omega, ⟨j, by omega⟩⟩, by omega⟩
  · intro k hk
    simp only [mem_filter] at hk
    rcases hk.2 with ⟨a, ha⟩
    have h2 : 2 * (k / 2) = k := by omega
    simp [f, h2]

private lemma cSeq_odd (n : ℕ) :
    OMA.S_mo_49878_c2.cSeq (2 * n + 1) = (if n = 0 then (1 : ℚ) else 0) -
      ∑ j ∈ range (n + 1),
        (Nat.choose (2 * n + 1) (2 * j + 1) : ℚ) * ((2 * n + 2 * j + 3 : ℕ) : ℚ) *
          bernoulli (2 * n + 2 * j + 2) := by
  unfold OMA.S_mo_49878_c2.cSeq
  have hodd_pow : (-1 : ℚ) ^ (2 * n + 1) = -1 := by
    rw [pow_succ, (show Even (2 * n) from ⟨n, by omega⟩).neg_one_pow]; ring
  rw [hodd_pow]
  let f : ℕ → ℚ := fun k =>
    (Nat.choose (2 * n + 1) k : ℚ) * ((2 * n + 1 + k + 1 : ℕ) : ℚ) * bernoulli (2 * n + 1 + k)
  change -1 * ∑ k ∈ range (2 * n + 2), f k = _
  rw [Finset.sum_range_succ']
  have hf0 : -(f 0) = if n = 0 then (1 : ℚ) else 0 := by
    cases n with
    | zero => simp [f]; norm_num [bernoulli_one]
    | succ n =>
      have hodd : Odd (2 * (n + 1) + 1) := ⟨n + 1, by omega⟩
      simp [f, bernoulli_eq_zero_of_odd hodd (by omega)]
  have hrest : ∑ k ∈ range (2 * n + 1), f (k + 1) =
      ∑ j ∈ range (n + 1),
        (Nat.choose (2 * n + 1) (2 * j + 1) : ℚ) * ((2 * n + 2 * j + 3 : ℕ) : ℚ) *
          bernoulli (2 * n + 2 * j + 2) := by
    have hsub : ∑ k ∈ range (2 * n + 1), f (k + 1) =
        ∑ k ∈ (range (2 * n + 1)).filter Even, f (k + 1) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hnot
      rw [mem_filter, not_and] at hnot
      have hodd : Odd k := Nat.not_even_iff_odd.mp (hnot hk)
      have hodd_sum : Odd (2 * n + 1 + (k + 1)) := by
        rcases hodd with ⟨t, ht⟩; exact ⟨n + t + 1, by omega⟩
      simp [f, bernoulli_eq_zero_of_odd hodd_sum (by omega)]
    rw [hsub]
    refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_filter, mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 heq
      simp only [mem_filter] at hk1 hk2
      rcases hk1.2 with ⟨a, ha⟩; rcases hk2.2 with ⟨b, hb⟩; omega
    · intro j hj
      simp only [mem_range] at hj
      exact ⟨2 * j, by simp only [mem_filter, mem_range]; exact ⟨by omega, ⟨j, by omega⟩⟩, by omega⟩
    · intro k hk
      simp only [mem_filter] at hk
      rcases hk.2 with ⟨a, ha⟩
      have h1 : 2 * (k / 2) + 1 = k + 1 := by omega
      have h2 : 2 * n + 2 * (k / 2) + 3 = 2 * n + 1 + (k + 1) + 1 := by omega
      have h3 : 2 * n + 2 * (k / 2) + 2 = 2 * n + 1 + (k + 1) := by omega
      simp only [f, h1, h2, h3]
  linarith

private lemma am7_check :
    (OMA.S_mo_49878_c2.Am 7).mulVec ![(1 : ℚ), 1, 2, 8, 56, 608, 9440] = Pi.single 0 1 := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, OMA.S_mo_49878_c2.Am, Matrix.of_apply] <;>
    norm_num [Nat.choose]

private lemma cSeq_init_vals (i : Fin 8) :
    OMA.S_mo_49878_c2.cSeq i.val = ![(1 : ℚ), 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15] i := by
  have hbm := bm_mulVec_unique 7 ![(1 : ℚ), 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15] (by
    funext r
    fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, OMA.S_mo_49878_c2.Bm, Matrix.of_apply] <;>
      norm_num [Nat.choose])
  exact (hbm i).symm

private lemma cSeq_init_fact (i : Fin 8) :
    OMA.S_mo_49878_c2.cSeq i.val * (((i : ℕ) + 1).factorial : ℚ)
      = ![(1 : ℚ), 1, 2, 8, 64, 960, 24576, 989184] i := by
  rw [cSeq_init_vals i]
  fin_cases i <;> norm_num [Nat.factorial]

end OMA.P_mo_49878_c2

theorem OMA.solution : type_of% @OMA.S_mo_49878_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_49878_c2.bm_mulVec_cSeq
  · exact OMA.P_mo_49878_c2.bm_mulVec_unique
  · exact OMA.P_mo_49878_c2.edit1_identity
  · exact OMA.P_mo_49878_c2.cSeq_even'
  · exact OMA.P_mo_49878_c2.cSeq_odd
  · exact OMA.P_mo_49878_c2.am7_check
  · exact OMA.P_mo_49878_c2.cSeq_init_vals
  · exact OMA.P_mo_49878_c2.cSeq_init_fact
