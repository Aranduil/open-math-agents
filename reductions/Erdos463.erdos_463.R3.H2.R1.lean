import OMAReductions.R_Erdos463_erdos_463_R3

-- Reduction Erdos463.erdos_463.R3.H2.R1 of step Erdos463.erdos_463.R3.H2
-- Credit: @Cube-Oakley

/-!
# Exceptional windows in the odd part of Erdős 463

We count the translated intervals that survive a primorial sieve. A bound on the
second moment uses the Chinese remainder theorem and a spacing estimate for
off-diagonal pairs. The modulus in the spacing estimate is allowed to grow
during induction. This keeps all the coefficients nonnegative.

The parent notes of 27 and 29 November 2026 discuss two sieve cutoffs,
witnesses at endpoints, and a quotient condition. See also Meng Tong,
Erdos problems 385 and 463 for almost all integers, 2611.01517v2, for a
stronger almost-all estimate. The elementary lemmas here stand alone.

Theorem almost_all_shift is unconditional for both parities. The two open
hypotheses concern candidates for the last failed odd start before a success. The
boundary witness has the form pq with p prime and p at most the least prime
factor of q. Neither case follows from the density estimate.
-/

namespace OMA.R_Erdos463_erdos_463_R3_H2_R1

open Filter Finset

lemma coprime_congr {P a b : ℕ} (h : a ≡ b [MOD P]) :
    P.Coprime a ↔ P.Coprime b := by
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, h.gcd_eq,
    ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm]

lemma shifted_count (P i : ℕ) :
    #{n ∈ range P | P.Coprime (n + i)} = P.totient := by
  rw [← Nat.filter_coprime_Ico_eq_totient P i]
  apply card_bij (fun n _ => n + i)
  · intro n hn
    simp only [mem_filter, mem_range, mem_Ico] at *
    exact ⟨by omega, hn.2⟩
  · intro a _ b _ h
    exact Nat.add_right_cancel h
  · intro n hn
    simp only [mem_filter, mem_Ico] at hn
    refine ⟨n - i, ?_, by omega⟩
    rw [mem_filter, mem_range, Nat.sub_add_cancel hn.1.1]
    exact ⟨by omega, hn.2⟩

lemma pair_count_mul {A B : ℕ} (ha : 0 < A) (hb : 0 < B) (hab : A.Coprime B)
    (i j : ℕ) :
    #{n ∈ range (A * B) | (A * B).Coprime (n + i) ∧ (A * B).Coprime (n + j)} =
      #{a ∈ range A | A.Coprime (a + i) ∧ A.Coprime (a + j)} *
      #{b ∈ range B | B.Coprime (b + i) ∧ B.Coprime (b + j)} := by
  rw [← card_product]
  apply card_bij (fun n _ => (n % A, n % B))
  · intro n hn
    simp only [mem_product, mem_filter, mem_range, Nat.coprime_mul_iff_left] at *
    rw [coprime_congr ((Nat.mod_modEq n A).add_right i),
      coprime_congr ((Nat.mod_modEq n A).add_right j),
      coprime_congr ((Nat.mod_modEq n B).add_right i),
      coprime_congr ((Nat.mod_modEq n B).add_right j)]
    exact ⟨⟨Nat.mod_lt n ha, hn.2.1.1, hn.2.2.1⟩, Nat.mod_lt n hb, hn.2.1.2, hn.2.2.2⟩
  · intro n hn m hm h
    have hc : n ≡ m [MOD A * B] := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp
      ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    exact hc.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hn).1)
      (mem_range.mp (mem_filter.mp hm).1)
  · rintro ⟨a, b⟩ h
    simp only [mem_product, mem_filter, mem_range] at h
    let z := Nat.chineseRemainder hab a b
    refine ⟨z.val, ?_, ?_⟩
    · simp only [mem_filter, mem_range, Nat.coprime_mul_iff_left]
      rw [coprime_congr (z.property.1.add_right i), coprime_congr (z.property.2.add_right i),
        coprime_congr (z.property.1.add_right j), coprime_congr (z.property.2.add_right j)]
      exact ⟨Nat.chineseRemainder_lt_mul hab a b ha.ne' hb.ne',
        ⟨h.1.2.1, h.2.2.1⟩, h.1.2.2, h.2.2.2⟩
    · exact Prod.ext ((show z.val % A = a % A from z.property.1).trans (Nat.mod_eq_of_lt h.1.1))
        ((show z.val % B = b % B from z.property.2).trans (Nat.mod_eq_of_lt h.2.1))

lemma pair_count_prime {p : ℕ} (hp : p.Prime) (i j : ℕ) :
    #{n ∈ range p | p.Coprime (n + i) ∧ p.Coprime (n + j)} =
      p - 2 + if i ≡ j [MOD p] then 1 else 0 := by
  have h2 := hp.two_le
  by_cases hij : i ≡ j [MOD p]
  · rw [if_pos hij]
    simp only [coprime_congr (hij.add_left _), and_self, shifted_count, Nat.totient_prime hp]
    omega
  rw [if_neg hij]
  let A := fun k => (range p).filter fun n => p.Coprime (n + k)
  have hu : A i ∪ A j = range p := by
    ext n
    simp only [A, mem_union, mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun hn => ?_⟩
    by_cases hi : p.Coprime (n + i)
    · exact Or.inl ⟨hn, hi⟩
    refine Or.inr ⟨hn, hp.coprime_iff_not_dvd.mpr (fun hj => hij ?_)⟩
    have hni : n + i ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr
      (not_not.mp (mt hp.coprime_iff_not_dvd.mpr hi))
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl n)
      (hni.trans (Nat.modEq_zero_iff_dvd.mpr hj).symm)
  have he : A i ∩ A j =
      (range p).filter (fun n => p.Coprime (n + i) ∧ p.Coprime (n + j)) := by
    ext n
    simp only [A, mem_inter, mem_filter]
    tauto
  have h := card_union_add_card_inter (A i) (A j)
  have hc (k : ℕ) : (A k).card = p - 1 := (shifted_count p k).trans (Nat.totient_prime hp)
  rw [hu, card_range, he, hc, hc] at h
  omega

/-- Other points in the same residue class, with the diagonal removed. -/
lemma other_offsets {H i : ℕ} (hi : i ∈ range H) (k : ℕ) :
    k * #{j ∈ (range H).erase i | i ≡ j [MOD k]} ≤ H := by
  let s := (range H).filter fun j => i ≡ j [MOD k]
  have hc : s.card ≤ (range (H / k + 1)).card := by
    apply card_le_card_of_injOn (fun j => j / k)
    · intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hj).1).le))
    · intro a ha b hb h
      have hm : a % k = b % k := (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
      change a / k = b / k at h
      exact (Nat.mod_add_div a k).symm.trans (by rw [hm, h, Nat.mod_add_div])
  have he : ((range H).erase i).filter (fun j => i ≡ j [MOD k]) = s.erase i := by
    ext j
    simp only [s, mem_filter, mem_erase]
    tauto
  rw [card_range] at hc
  rw [he, card_erase_of_mem (show i ∈ s from mem_filter.mpr ⟨hi, Nat.ModEq.refl _⟩)]
  exact (Nat.mul_le_mul_left k (show s.card - 1 ≤ H / k from Nat.sub_le_iff_le_add.mpr hc)).trans (Nat.mul_div_le _ _)

/-- A prime adds a constant part and an extra term just at congruent offsets.
The second term can be absorbed by strengthening the modulus from k to k*p. -/
lemma off_diagonal {H i : ℕ} (hi : i ∈ range H) (w : ℕ) (P : ℕ) (hs : Squarefree P)
    (k : ℕ) (hk : k.Coprime P) :
    k * P * (∑ j ∈ (range H).erase i with i ≡ j [MOD k],
      #{n ∈ range P | P.Coprime (n + (w + i)) ∧ P.Coprime (n + (w + j))}) ≤
      H * P.totient ^ 2 := by
  induction P using induction_on_primes generalizing k with
  | zero => simp
  | one =>
    simpa using other_offsets hi k
  | prime_mul p A hp ih =>
    obtain ⟨hc, _, hA⟩ := Nat.squarefree_mul_iff.mp hs
    obtain ⟨hkp, hkA⟩ := Nat.coprime_mul_iff_right.mp hk
    let s := fun t => ((range H).erase i).filter fun j => i ≡ j [MOD t]
    let C := fun j => #{n ∈ range A | A.Coprime (n + (w + i)) ∧ A.Coprime (n + (w + j))}
    have he : (s k).filter (fun j => i ≡ j [MOD p]) = s (k * p) := by
      ext j
      simp only [s, mem_filter, and_assoc, Nat.modEq_and_modEq_iff_modEq_mul hkp]
    have hpair (j : ℕ) :
        #{n ∈ range (p * A) |
          (p * A).Coprime (n + (w + i)) ∧ (p * A).Coprime (n + (w + j))} =
          (p - 2) * C j + if i ≡ j [MOD p] then C j else 0 := by
      have hiff : w + i ≡ w + j [MOD p] ↔ i ≡ j [MOD p] :=
        ⟨Nat.ModEq.add_left_cancel (Nat.ModEq.refl w), fun h => h.add_left w⟩
      rw [pair_count_mul hp.pos (Nat.pos_of_ne_zero hA.ne_zero) hc, pair_count_prime hp,
        add_mul]
      simp [hiff, C]
    have ha : k * A * ∑ j ∈ s k, C j ≤ H * A.totient ^ 2 := ih hA k hkA
    have hb : k * p * A * ∑ j ∈ s (k * p), C j ≤ H * A.totient ^ 2 :=
      ih hA (k * p) (Nat.coprime_mul_iff_left.mpr ⟨hkA, hc⟩)
    have heq : p * (p - 2) + 1 = (p - 1) ^ 2 := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hp.two_le
      rw [hr, Nat.add_sub_cancel_left, show 2 + r - 1 = 1 + r by omega]
      ring
    simp_rw [hpair]
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, he, Nat.totient_mul hc, Nat.totient_prime hp]
    calc
      _ = p * (p - 2) * (k * A * ∑ j ∈ s k, C j) +
          k * p * A * ∑ j ∈ s (k * p), C j := by dsimp [s, C]; ring
      _ ≤ p * (p - 2) * (H * A.totient ^ 2) + H * A.totient ^ 2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ha) hb
      _ = _ := by rw [← add_one_mul, heq]; ring

lemma first_moment (H w P : ℕ) (X : ℕ → ℕ)
    (hx : ∀ n, X n = #{i ∈ range H | P.Coprime (n + (w + i))}) :
    ∑ n ∈ range P, X n = H * P.totient := by
  simp_rw [hx, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter, shifted_count]
  simp

lemma second_moment (H w P : ℕ) (hs : Squarefree P) (X : ℕ → ℕ)
    (hx : ∀ n, X n = #{i ∈ range H | P.Coprime (n + (w + i))}) :
    P * (∑ n ∈ range P, X n ^ 2) ≤ P * (H * P.totient) + (H * P.totient) ^ 2 := by
  let C := fun i j => #{n ∈ range P | P.Coprime (n + (w + i)) ∧ P.Coprime (n + (w + j))}
  have hexp (n : ℕ) :
      X n ^ 2 = ∑ i ∈ range H, ∑ j ∈ range H,
        if P.Coprime (n + (w + i)) ∧ P.Coprime (n + (w + j)) then 1 else 0 := by
    rw [sq, hx, card_filter, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs <;> first | rfl | tauto
  have hcnt : ∑ n ∈ range P, X n ^ 2 = ∑ i ∈ range H, ∑ j ∈ range H, C i j := by
    simp_rw [hexp]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [C, card_filter]
  rw [hcnt, mul_sum]
  calc
    _ ≤ ∑ _i ∈ range H, (P * P.totient + H * P.totient ^ 2) := by
      apply sum_le_sum
      intro i hi
      have hdiag : C i i = P.totient := by simp only [C, and_self, shifted_count]
      rw [← add_sum_erase _ (C i) hi, hdiag, mul_add]
      apply Nat.add_le_add_left
      simpa [C, Nat.ModEq, Nat.mod_one] using off_diagonal hi w P hs 1 (Nat.coprime_one_left _)
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring

lemma dist_sq (a b : ℕ) : Nat.dist a b ^ 2 + 2 * b * a = a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.dist_eq_sub_of_le (by omega), Nat.add_sub_cancel_left]
    ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.dist_eq_sub_of_le_right (by omega), Nat.add_sub_cancel_left]
    ring

/-- The variance over a full period is at most the mean. No asymptotic error. -/
theorem interval_variance (H w P : ℕ) (hs : Squarefree P) (X : ℕ → ℕ)
    (hx : ∀ n, X n = #{i ∈ range H | P.Coprime (n + (w + i))}) :
    ∑ n ∈ range P, Nat.dist (P * X n) (H * P.totient) ^ 2 ≤ P ^ 2 * H * P.totient := by
  have h := Finset.sum_congr (s₁ := range P) rfl
    (fun n _ => dist_sq (P * X n) (H * P.totient))
  simp_rw [sum_add_distrib, ← mul_sum, first_moment H w P X hx,
    mul_pow P, ← mul_sum, sum_const, card_range, smul_eq_mul] at h
  have h2 := Nat.mul_le_mul_left P (second_moment H w P hs X hx)
  linarith only [h, h2]

lemma totient_upper_mul (d n : ℕ) : (d * n).totient ≤ d * n.totient := by
  induction d using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [mul_assoc, mul_assoc]
    by_cases h : p ∣ a * n
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      exact Nat.mul_le_mul_left _ ih
    rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
    exact Nat.mul_le_mul (Nat.sub_le _ _) ih

/-- Group the reciprocal divisor sum into dyadic blocks. -/
lemma dyadic_totient (Q L : ℕ) (hh : ∀ d, 0 < d → d ≤ 2 ^ L → d ∣ Q) :
    L * Q.totient ≤ 2 * ∑ d ∈ range (2 ^ L), (Q / (d + 1)).totient := by
  induction L with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, mul_two] at hh ⊢
    specialize ih fun d hd hd' => hh d hd (by omega)
    rw [Nat.succ_mul, sum_range_add, mul_add]
    refine Nat.add_le_add ih ?_
    let M := 2 ^ l
    have hm : 0 < M := pow_pos (by decide) _
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      M * Q.totient = ∑ _d ∈ range M, Q.totient := by simp
      _ ≤ ∑ d ∈ range M, M * 2 * (Q / (M + d + 1)).totient := by
        apply sum_le_sum
        intro d hd
        have h := mem_range.mp hd
        have hle : M + d + 1 ≤ M + M := by omega
        have hdiv := hh (M + d + 1) (by omega) hle
        have ht := totient_upper_mul (M + d + 1) (Q / (M + d + 1))
        rw [Nat.mul_div_cancel' hdiv] at ht
        exact ht.trans (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by rw [← mul_sum, mul_assoc]

lemma large_sieve_modulus (P A : ℕ) (hp : 0 < P) :
    ∃ Q : ℕ, 0 < Q ∧ P ∣ Q ∧ A * Q.totient ≤ Q := by
  let L := 2 * A
  let Q := P * (2 ^ L).factorial
  have hq : 0 < Q := Nat.mul_pos hp (Nat.factorial_pos _)
  refine ⟨Q, hq, dvd_mul_right _ _, ?_⟩
  have hdiv : ∀ d, 0 < d → d ≤ 2 ^ L → d ∣ Q :=
    fun d hd h => dvd_mul_of_dvd_right (Nat.dvd_factorial hd h) _
  have hsub : (range (2 ^ L)).image (fun d => d + 1) ⊆ Q.divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨hdiv _ (Nat.succ_pos d) (mem_range.mp hd), hq.ne'⟩
  have he : (∑ d ∈ range (2 ^ L), (Q / (d + 1)).totient) ≤ Q := by
    have he' := sum_le_sum_of_subset (f := fun d => (Q / d).totient) hsub
    rw [sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h),
      Nat.sum_div_divisors, Nat.sum_totient] at he'
    exact he'
  have hl := (dyadic_totient Q L hdiv).trans (Nat.mul_le_mul_left 2 he)
  change 2 * A * Q.totient ≤ 2 * Q at hl
  rw [mul_assoc] at hl
  exact Nat.le_of_mul_le_mul_left hl (by decide)

/-- A coarse elementary substitute for a Mertens estimate. On adding the possible
odd prime 2r+3, use (2r+1)(2r+3) ≤ (2r+2)². -/
lemma primorial_ratio (r : ℕ) :
    primorial (2 * r + 2) ^ 2 ≤
      4 * (2 * r + 1) * (primorial (2 * r + 2)).totient ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) + 2 = (2 * r + 2 + 1) + 1 by omega,
      primorial_succ (by omega) ⟨r + 1, by omega⟩,
      show 2 * (r + 1) + 1 = 2 * r + 2 + 1 by omega]
    let m := 2 * r + 2
    let P := primorial m
    have he : primorial (m + 1) = if (m + 1).Prime then (m + 1) * P else P := by
      rw [primorial_eq_prod_primesLE, Nat.primesLE_succ]
      split
      · rw [prod_insert]
        · rfl
        simp [Nat.primesLE, Nat.primesBelow]
      · rfl
    rw [he]
    split
    · next hp =>
      have hd : ¬ m + 1 ∣ P := fun h =>
        (Nat.not_succ_le_self m) (hp.dvd_primorial_iff.mp h)
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hd, Nat.add_sub_cancel]
      have hle : (m + 1) * (2 * r + 1) ≤ m ^ 2 := by dsimp [m]; nlinarith
      calc
        _ = (m + 1) ^ 2 * P ^ 2 := mul_pow _ _ _
        _ ≤ (m + 1) ^ 2 * (4 * (2 * r + 1) * P.totient ^ 2) :=
          Nat.mul_le_mul_left _ ih
        _ = 4 * (m + 1) * ((m + 1) * (2 * r + 1)) * P.totient ^ 2 := by ring
        _ ≤ 4 * (m + 1) * m ^ 2 * P.totient ^ 2 := by gcongr
        _ = 4 * (m + 1) * (m * P.totient) ^ 2 := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))

lemma primorial_mean {H A : ℕ} (hh : 0 < H) (ha : 512 * A ^ 2 ≤ H) :
    8 * A * primorial (2 * H) ≤ H * (primorial (2 * H)).totient := by
  let P := primorial (2 * H)
  have h1 : P ^ 2 ≤ 8 * H * P.totient ^ 2 := by
    have h := primorial_ratio (H - 1)
    rw [show 2 * (H - 1) + 2 = 2 * H by omega] at h
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
  calc
    _ = (8 * A) ^ 2 * P ^ 2 := mul_pow _ _ _
    _ ≤ (8 * A) ^ 2 * (8 * H * P.totient ^ 2) := Nat.mul_le_mul_left _ h1
    _ = 512 * A ^ 2 * H * P.totient ^ 2 := by ring
    _ ≤ H * H * P.totient ^ 2 := by gcongr
    _ = (H * P.totient) ^ 2 := by ring

/-- At most a 1/(2A) fraction of starts have at most half the expected count. -/
lemma sparse_starts {H A P : ℕ} (hh : 0 < H) (hp : 0 < P) (hs : Squarefree P)
    (hmean : 8 * A * P ≤ H * P.totient) (w : ℕ) (X : ℕ → ℕ)
    (hx : ∀ n, X n = #{i ∈ range H | P.Coprime (n + (w + i))}) :
    2 * A * #{n ∈ range P | 2 * P * X n ≤ H * P.totient} ≤ P := by
  let S := (range P).filter fun n => 2 * P * X n ≤ H * P.totient
  let D := fun n => Nat.dist (P * X n) (H * P.totient) ^ 2
  let M := H * P.totient
  have hm : 0 < M := Nat.mul_pos hh (Nat.totient_pos.mpr hp)
  have hvar : (∑ n ∈ S, D n) ≤ P ^ 2 * H * P.totient :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans (interval_variance H w P hs X hx)
  have hle : S.card * M ^ 2 ≤ 4 * (P ^ 2 * H * P.totient) := by
    calc
      _ = ∑ _n ∈ S, M ^ 2 := by simp
      _ ≤ ∑ n ∈ S, 4 * D n := by
        apply sum_le_sum
        intro n hn
        have hn' := (mem_filter.mp hn).2
        rw [mul_assoc] at hn'
        have hd : M ≤ 2 * Nat.dist (P * X n) (H * P.totient) := by
          rw [Nat.dist_eq_sub_of_le (by omega)]
          dsimp [M]
          omega
        exact (Nat.pow_le_pow_left hd 2).trans_eq (by unfold D; ring)
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left 4 hvar
  change 2 * A * S.card ≤ P
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4 * P * M by positivity)
  calc
    _ = S.card * (8 * A * P) * M := by ring
    _ ≤ S.card * M * M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmean)
    _ = S.card * M ^ 2 := by ring
    _ ≤ _ := hle.trans_eq (by dsimp [M]; ring)

/-- A multiple of the first period has the same upper bound on its fraction. -/
lemma repeat_bound {A P Q : ℕ} (hp : 0 < P) (hd : P ∣ Q)
    (B : ℕ → Prop) [DecidablePred B] (hmod : ∀ n, B n → B (n % P))
    (h : A * #{n ∈ range P | B n} ≤ P) :
    A * #{n ∈ range Q | B n} ≤ Q := by
  have he : #{n ∈ range Q | B n} ≤
      (((range P).filter B) ×ˢ range (Q / P)).card := by
    apply card_le_card_of_injOn (fun n => (n % P, n / P))
    · intro n hn
      obtain ⟨hn, hb⟩ := mem_filter.mp hn
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hp), hmod n hb⟩,
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr
          (by rw [Nat.div_mul_cancel hd]; exact mem_range.mp hn))⟩
    · intro n _ m _ heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      exact (Nat.mod_add_div n P).symm.trans (by rw [h1, h2, Nat.mod_add_div])
  rw [card_product, card_range] at he
  exact (Nat.mul_le_mul_left A he).trans (by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ h).trans_eq (Nat.mul_div_cancel' hd))

lemma dense_starts {H A P Q : ℕ} (hh : 0 < H) (hp : 0 < P)
    (hs : 4 * A * P * Q.totient ≤ Q) (w : ℕ) (Y : ℕ → ℕ)
    (hy : ∀ n, Y n = #{i ∈ range H | Q.Coprime (n + (w + i))}) :
    2 * A * #{n ∈ range Q | H * P.totient ≤ 2 * P * Y n} ≤ Q := by
  let T := (range Q).filter fun n => H * P.totient ≤ 2 * P * Y n
  have he : T.card * H ≤ 2 * P * (H * Q.totient) := by
    calc
      _ = ∑ _n ∈ T, H := by simp
      _ ≤ ∑ n ∈ T, 2 * P * Y n := by
        apply sum_le_sum
        intro n hn
        exact (Nat.le_mul_of_pos_right H (Nat.totient_pos.mpr hp)).trans (mem_filter.mp hn).2
      _ ≤ ∑ n ∈ range Q, 2 * P * Y n := sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by rw [← mul_sum, first_moment H w Q Y hy]
  change 2 * A * T.card ≤ Q
  apply Nat.le_of_mul_le_mul_right _ hh
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left (2 * A) he).trans
    (le_trans (le_of_eq (show 2 * A * (2 * P * (H * Q.totient)) =
      4 * A * P * Q.totient * H by ring)) (Nat.mul_le_mul_right H hs))

/-- For H ≥ 512 A², in *every* sufficiently late block of a fixed length Q,
at most a 1/A fraction of starts have only primes among the survivors.
T can be any collection of such starts, indexed from the left end U. -/
theorem exceptional_windows {H A : ℕ} (hh : 0 < H) (ha : 512 * A ^ 2 ≤ H) :
    ∃ Q : ℕ, 0 < Q ∧ 2 ∣ Q ∧ ∀ U ≥ Q, ∀ T ⊆ range Q,
      (∀ r ∈ T, ∀ i < H, (primorial (2 * H)).Coprime (U + r + (H + 1 + i)) →
        (U + r + (H + 1 + i)).Prime) → A * T.card ≤ Q := by
  let P := primorial (2 * H)
  have hp : 0 < P := primorial_pos _
  obtain ⟨Q, hq, hd, hs⟩ := large_sieve_modulus P (4 * A * P) hp
  refine ⟨Q, hq, dvd_trans (Nat.prime_two.dvd_primorial_iff.mpr (by omega)) hd, ?_⟩
  intro U hu T ht hT
  let w := U + (H + 1)
  let X := fun n => #{i ∈ range H | P.Coprime (n + (w + i))}
  let Y := fun n => #{i ∈ range H | Q.Coprime (n + (w + i))}
  let B := fun n => 2 * P * X n ≤ H * P.totient
  let S := (range Q).filter B
  let D := (range Q).filter fun n => H * P.totient ≤ 2 * P * Y n
  have hsmall : 2 * A * S.card ≤ Q := by
    apply repeat_bound hp hd B
    · intro n hn
      have he : X (n % P) = X n := by
        dsimp [X]
        exact congrArg card (filter_congr fun i _ =>
          coprime_congr ((Nat.mod_modEq n P).add_right (w + i)))
      simpa only [B, he] using hn
    · exact sparse_starts hh hp (squarefree_primorial _) (primorial_mean hh ha) w X
        (fun _ => rfl)
  have hlarge : 2 * A * D.card ≤ Q := dense_starts hh hp hs w Y (fun _ => rfl)
  have hsub : T ⊆ S ∪ D := by
    intro r hr
    have hle : X r ≤ Y r := by
      apply card_le_card
      intro i hi
      obtain ⟨hi, hc⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi, ?_⟩
      have he : r + (w + i) = U + r + (H + 1 + i) := by dsimp [w]; omega
      rw [he] at hc ⊢
      have hpr := hT r hr i (mem_range.mp hi) hc
      exact Nat.coprime_comm.mpr (hpr.coprime_iff_not_dvd.mpr fun hd' =>
        (show Q < U + r + (H + 1 + i) by omega).not_ge (Nat.le_of_dvd hq hd'))
    rw [mem_union]
    rcases le_total (2 * P * X r) (H * P.totient) with h | h
    · exact Or.inl (mem_filter.mpr ⟨ht hr, h⟩)
    · exact Or.inr (mem_filter.mpr ⟨ht hr, h.trans (Nat.mul_le_mul_left _ hle)⟩)
  have hb := Nat.mul_le_mul_left (2 * A) ((card_le_card hsub).trans (card_union_le S D))
  rw [mul_add] at hb
  linarith only [hsmall, hlarge, hb]

lemma prime_survivors {n H : ℕ} (hh : 0 < H)
    (hbad : ¬ ∃ m : ℕ, m.Composite ∧ n + H < m ∧ m < n + m.minFac)
    (i : ℕ) (hi : i < H) (hc : (primorial (2 * H)).Coprime (n + (H + 1 + i))) :
    (n + (H + 1 + i)).Prime := by
  let m := n + (H + 1 + i)
  have hm : 1 < m := by dsimp [m]; omega
  have hp := Nat.minFac_prime hm.ne'
  have hrough : 2 * H < m.minFac := by
    by_contra! h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨_, hp, hp.dvd_primorial_iff.mpr h, Nat.minFac_dvd m⟩) hc
  by_contra h
  exact hbad ⟨m, ⟨hm, h⟩, by dsimp [m]; omega, by dsimp [m] at *; omega⟩

/-- Uniform block form of density one, with the actual strict inequalities.
Here K is arbitrary and does not change with the position of the block. -/
theorem few_bad_starts (K A : ℕ) :
    ∃ Q : ℕ, 0 < Q ∧ 2 ∣ Q ∧ ∀ U ≥ Q, ∀ T ⊆ range Q,
      (∀ r ∈ T, ¬ ∃ m : ℕ, m.Composite ∧
        U + r + K < m ∧ m < U + r + m.minFac) → A * T.card ≤ Q := by
  let H := K + 1 + 512 * A ^ 2
  have hh : 0 < H := by dsimp [H]; omega
  obtain ⟨Q, hq, he, hb⟩ := exceptional_windows (A := A) hh (by dsimp [H]; omega)
  refine ⟨Q, hq, he, fun U hu T ht hT => hb U hu T ht ?_⟩
  intro r hr
  apply prime_survivors hh
  rintro ⟨m, hm, hlo, hhi⟩
  exact hT r hr ⟨m, hm, by dsimp [H] at hlo; omega, hhi⟩

lemma initial_count (K : ℕ) :
    ∃ c : ℕ, ∀ N ≥ c, ∀ T ⊆ range N,
      (∀ n ∈ T, ¬ ∃ m : ℕ, m.Composite ∧ n + K < m ∧ m < n + m.minFac) →
        K * T.card ≤ N := by
  classical
  let B := fun n : ℕ => ¬ ∃ m : ℕ, m.Composite ∧ n + K < m ∧ m < n + m.minFac
  obtain ⟨Q, hq, _, hb⟩ := few_bad_starts K (2 * K)
  have hfull (t : ℕ) :
      2 * K * #{n ∈ range (Q + t * Q) | B n} ≤ 2 * K * Q + t * Q := by
    induction t with
    | zero =>
      simp only [zero_mul, add_zero]
      exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans_eq (card_range Q))
    | succ t ih =>
      let U := Q + t * Q
      have hblock : 2 * K * #{r ∈ range Q | B (U + r)} ≤ Q :=
        hb U (by dsimp [U]; omega) _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
      rw [Nat.succ_mul t Q, ← add_assoc, card_filter, sum_range_add, mul_add, ← add_assoc]
      rw [card_filter] at ih hblock
      exact Nat.add_le_add ih hblock
  refine ⟨2 * K * Q, fun N hn T ht he => ?_⟩
  have hsub : T ⊆ (range (Q + N / Q * Q)).filter B := by
    intro n nh
    have h1 := mem_range.mp (ht nh)
    have h2 := Nat.mod_add_div N Q
    rw [mul_comm Q (N / Q)] at h2
    have h3 := Nat.mod_lt N hq
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), he n nh⟩
  have hl := (Nat.mul_le_mul_left (2 * K) (card_le_card hsub)).trans (hfull (N / Q))
  have hdiv : N / Q * Q ≤ N := by rw [mul_comm]; exact Nat.mul_div_le _ _
  rw [mul_assoc] at hl
  omega

/-- An unconditional diverging, nondecreasing shift for the density-one variant.
For all large N, at most N / f(N) starts below N fail at their own shift. -/
theorem almost_all_shift :
    ∃ f : ℕ → ℕ, Monotone f ∧ Tendsto f atTop atTop ∧
      ∀ᶠ N in atTop, ∀ T ⊆ range N,
        (∀ n ∈ T, ¬ ∃ m : ℕ, m.Composite ∧ n + f n < m ∧ m < n + m.minFac) →
          f N * T.card ≤ N := by
  classical
  choose c hc using initial_count
  let f := fun n => Nat.findGreatest (fun a => c a ≤ n) n
  have hf : Monotone f := by
    intro n N h
    exact Nat.findGreatest_mono (fun _ ha => le_trans ha h) h
  refine ⟨f, hf, tendsto_atTop.2 ?_, ?_⟩
  · intro a
    filter_upwards [eventually_ge_atTop (c a), eventually_ge_atTop a] with n hc' ha
    exact Nat.le_findGreatest (P := fun x => c x ≤ n) ha hc'
  · filter_upwards [eventually_ge_atTop (c 0)] with N hN
    intro T hsub hT
    have hbound : c (f N) ≤ N :=
      Nat.findGreatest_spec (P := fun x => c x ≤ N) (Nat.zero_le _) hN
    apply hc (f N) N hbound T hsub
    intro n hn
    rintro ⟨m, hm, hl, hu⟩
    have := hf (mem_range.mp (hsub hn)).le
    exact hT n hn ⟨m, hm, by omega, hu⟩

lemma good_odd_cofinal (H b : ℕ) :
    ∃ k ≥ b, ∃ m : ℕ, m.Composite ∧ 2 * k + 1 + H < m ∧ m < 2 * k + 1 + m.minFac := by
  obtain ⟨f, _, hf, hden⟩ := almost_all_shift
  obtain ⟨x, hx⟩ := eventually_atTop.mp (hf.eventually (eventually_ge_atTop H))
  obtain ⟨y, hy⟩ := eventually_atTop.mp (hf.eventually (eventually_ge_atTop 5))
  obtain ⟨z, hz⟩ := eventually_atTop.mp hden
  let a := x + y + z + b + 1
  let T := (range a).image (fun i => 2 * (a + i) + 1)
  have ht : T ⊆ range (4 * a) := by
    intro t h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    rw [mem_range] at hi ⊢
    omega
  have hc : T.card = a := by
    unfold T
    rw [card_image_of_injective _ (by intro i j h; dsimp at h; omega), card_range]
  by_contra h
  have hsmall : f (4 * a) * T.card ≤ 4 * a := by
    apply hz (4 * a) (by dsimp [a]; omega) T ht
    intro r hr
    obtain ⟨i, _, rfl⟩ := mem_image.mp hr
    rintro ⟨m, hm, hlo, hhi⟩
    have := hx (2 * (a + i) + 1) (by dsimp [a]; omega)
    exact h ⟨a + i, by dsimp [a]; omega, m, hm, by omega, hhi⟩
  have hh := (Nat.mul_le_mul_right T.card (hy (4 * a) (by dsimp [a]; omega))).trans hsmall
  dsimp [a] at hc hh
  omega

/-- At the right edge of a failed run of odd starts there is a factor p of
the intervening even integer. The other apparent endpoint n+p is even. -/
lemma odd_boundary {k H : ℕ} (hh : 0 < H)
    (hbad : ¬ ∃ m : ℕ, m.Composite ∧ 2 * k + 1 + H < m ∧ m < 2 * k + 1 + m.minFac)
    (hnext : ∃ m : ℕ, m.Composite ∧ 2 * (k + 1) + 1 + H < m ∧
      m < 2 * (k + 1) + 1 + m.minFac) :
    ∃ p q : ℕ, p.Prime ∧ H + 1 < p ∧ 1 < q ∧ p ≤ q.minFac ∧
      2 * k + 2 = p * (q - 1) := by
  obtain ⟨m, hm, hlo, hhi⟩ := hnext
  have hm' : 1 < m := hm.1
  let p := m.minFac
  let q := m / p
  have hp : p.Prime := Nat.minFac_prime hm'.ne'
  have ht : 2 * k + 1 + p ≤ m :=
    le_of_not_gt fun h => hbad ⟨m, hm, by omega, h⟩
  have hpH : H + 1 < p := by dsimp [p]; omega
  have h2 : p ≠ 2 := by omega
  have hodd : ¬ 2 ∣ m := fun h =>
    h2 (le_antisymm (Nat.minFac_le_of_dvd (by decide) h) hp.two_le)
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two h2
  have hmEq : m = 2 * k + 2 + p := by
    change m < 2 * (k + 1) + 1 + p at hhi
    have hne : m ≠ 2 * k + 1 + p := fun he => hodd ⟨k + a + 1, by omega⟩
    omega
  have hmul : p * q = m := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hq : 1 < q := hp.one_lt.trans_le (Nat.minFac_le_div (by omega) hm.2)
  refine ⟨p, q, hp, hpH, hq, ?_, ?_⟩
  · have hd : q ∣ m := ⟨p, by rw [mul_comm, hmul]⟩
    exact Nat.minFac_le_of_dvd (Nat.minFac_prime hq.ne').two_le
      ((Nat.minFac_dvd q).trans hd)
  · rw [Nat.mul_sub, mul_one, hmul]
    omega

/-- Test just the first multiple of a prime r strictly past the start. -/
lemma next_multiple {n H r : ℕ} (hr : r.Prime) (hrn : r ≤ n)
    (hpos : 0 < n % r) (hgap : n % r + H < r) (hrough : r ≤ (n / r + 1).minFac) :
    ∃ m : ℕ, m.Composite ∧ n + H < m ∧ m < n + m.minFac := by
  let s := n / r + 1
  have hs : 1 < s := Nat.succ_lt_succ (Nat.div_pos hrn hr.pos)
  have hm : 1 < r * s := one_lt_mul_of_lt_of_le hr.one_lt hs.le
  have hfac : r ≤ (r * s).minFac := by
    apply (Nat.le_minFac.mpr ?_).resolve_left hm.ne'
    intro t ht h
    rcases ht.dvd_mul.mp h with h | h
    · rw [← hr.minFac_eq]
      exact Nat.minFac_le_of_dvd ht.two_le h
    · exact hrough.trans (Nat.minFac_le_of_dvd ht.two_le h)
  have hsum : r * s + n % r = n + r := by
    dsimp [s]
    rw [mul_add, mul_one]
    have := Nat.mod_add_div n r
    omega
  exact ⟨r * s, ⟨hm, Nat.not_prime_mul hr.ne_one hs.ne'⟩, by omega, by omega⟩

/-- Prime quotient at the right endpoint. The short window has no composite
survivor. Seek another prime whose first multiple has a rough quotient. -/
def H1 : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ᶠ q : ℕ in atTop, q.Prime →
    ∀ p : ℕ, p.Prime → H + 1 < p → p ≤ q →
      let n := p * (q - 1) - 1
      (∀ i < H, (primorial (2 * H)).Coprime (n + (H + 1 + i)) →
        (n + (H + 1 + i)).Prime) →
      ∃ r : ℕ, r.Prime ∧ r ≤ n ∧ 0 < n % r ∧ n % r + H < r ∧
        r ≤ (n / r + 1).minFac

/-- Composite quotient at the right endpoint. Its least prime factor is at
least p, so this case concerns endpoints with at least three prime factors. -/
def H2 : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ᶠ q : ℕ in atTop, q.Composite →
    ∀ p : ℕ, p.Prime → H + 1 < p → p ≤ q.minFac →
      let n := p * (q - 1) - 1
      (∀ i < H, (primorial (2 * H)).Coprime (n + (H + 1 + i)) →
        (n + (H + 1 + i)).Prime) →
      ∃ r : ℕ, r.Prime ∧ r ≤ n ∧ 0 < n % r ∧ n % r + H < r ∧
        r ≤ (n / r + 1).minFac

theorem main : H1 → H2 → OMA.R_Erdos463_erdos_463_R3.H2 := by
  classical
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  obtain ⟨t, ht⟩ := eventually_atTop.mp (h1.and h2)
  have hgoal (K : ℕ) : ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, m.Composite ∧
      2 * k + 1 + K < m ∧ m < 2 * k + 1 + m.minFac := by
    let H := K + t + 1
    have hh : 0 < H := Nat.succ_pos _
    obtain ⟨hp, hc⟩ := ht H (by dsimp [H]; omega)
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hp.and hc)
    filter_upwards [eventually_ge_atTop (b * b)] with k hk
    by_contra hbad
    have hprop (j : ℕ) (hj : k ≤ j) :
        ¬ ∃ m : ℕ, m.Composite ∧ 2 * j + 1 + H < m ∧ m < 2 * j + 1 + m.minFac := by
      induction j, hj using Nat.le_induction with
      | base =>
        rintro ⟨m, hm, hl, hu⟩
        exact hbad ⟨m, hm, by dsimp [H] at hl; omega, hu⟩
      | succ j hj ih =>
        intro hg
        obtain ⟨p, q, hpr, hph, hq, hpq, he⟩ := odd_boundary hh ih hg
        have hle := hpq.trans (Nat.minFac_le (by omega))
        have hbound : b ≤ q := by
          by_contra! hs
          have hsq := Nat.mul_le_mul hs.le hs.le
          have hmul := Nat.mul_le_mul hle (Nat.sub_le q 1)
          omega
        have hsurv := prime_survivors hh ih
        have heq : p * (q - 1) - 1 = 2 * j + 1 := by omega
        rcases em q.Prime with h | h
        · have hr := (hb q hbound).1 h p hpr hph hle
          dsimp only at hr
          rw [heq] at hr
          obtain ⟨r, hrp, hrle, hrpos, hgap, hrough⟩ := hr hsurv
          exact ih (next_multiple hrp hrle hrpos hgap hrough)
        · have hr := (hb q hbound).2 ⟨hq, h⟩ p hpr hph hpq
          dsimp only at hr
          rw [heq] at hr
          obtain ⟨r, hrp, hrle, hrpos, hgap, hrough⟩ := hr hsurv
          exact ih (next_multiple hrp hrle hrpos hgap hrough)
    obtain ⟨j, hj, hg⟩ := good_odd_cofinal H k
    exact hprop j hj hg
  choose c hc using fun a => eventually_atTop.mp (hgoal a)
  let f := fun k => Nat.findGreatest (fun a => c a ≤ k) k
  refine ⟨f, tendsto_atTop.2 ?_, ?_⟩
  · intro a
    filter_upwards [eventually_ge_atTop (c a), eventually_ge_atTop a] with n hn ha
    exact Nat.le_findGreatest (P := fun x => c x ≤ n) ha hn
  · filter_upwards [eventually_ge_atTop (c 0)] with k hk
    exact hc (f k) k (Nat.findGreatest_spec (P := fun x => c x ≤ k) (Nat.zero_le _) hk)

end OMA.R_Erdos463_erdos_463_R3_H2_R1
