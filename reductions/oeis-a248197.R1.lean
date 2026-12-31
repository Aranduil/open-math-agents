import OMAStatements.S_oeis_a248197

-- Reduction oeis-a248197.R1 of A248197: Least positive integer m such that m + n divides prime(prime(m)) + prime(prime(n)).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a248197_R1

open OMA.S_oeis_a248197
open scoped Classical

/- For each n take the pairs (m, x) on the required congruence in the open
interval between the neighbors of the double prime. R counts pairs where
x has no prime factor at most its cube root. A row is the set of pairs
for a fixed n. For a row with R survivors give each subset of size j
weight 4^j, up to size K = floor (7R/8). W is the total weight.

The first estimate only needs the distribution of R on a dyadic block.
It bounds the sum of the row averages of (7 / 10)^j. -/
def H1 : Prop :=
  let C := fun n : ℕ => (Finset.Ico 1 (n * (n - 1))).sigma fun m =>
    (Finset.Ioo (prime (prime m - 1)) (prime (prime m + 1))).filter
      fun x => m + n ∣ x + prime (prime n)
  let R := fun n => ((C n).filter fun u => u.2 < Nat.minFac u.2 ^ 3).card
  let K := fun n => 7 * R n / 8
  let W := fun n => ∑ i ∈ Finset.range (K n + 1), 4^i * (R n).choose i
  ∀ h : ℕ, 4 ≤ h →
    (∑ n ∈ Finset.Ico (2^h) (2^(h + 1)), (∑ j ∈ Finset.range (K n + 1),
      (4 * (7 / 10 : ℚ))^j * ((R n).choose j : ℚ)) / (W n : ℚ)) < 1

/- The second estimate concerns subsets of entries with two prime factors.
D counts the entries with a factorization into two primes above the
cube root. At each positive size j compare the weighted counts of
all-semiprime subsets with all subsets across the block. Every positive sample size
is strictly below the number of survivors. The comparison is allowed to fail on
individual rows. -/
def H2 : Prop :=
  let C := fun n : ℕ => (Finset.Ico 1 (n * (n - 1))).sigma fun m =>
    (Finset.Ioo (prime (prime m - 1)) (prime (prime m + 1))).filter
      fun x => m + n ∣ x + prime (prime n)
  let R := fun n => ((C n).filter fun u => u.2 < Nat.minFac u.2 ^ 3).card
  let D := fun n => ((C n).filter fun u =>
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ u.2 < a^3 ∧ u.2 = a * b).card
  let K := fun n => 7 * R n / 8
  let W := fun n => ∑ i ∈ Finset.range (K n + 1), 4^i * (R n).choose i
  ∀ h : ℕ, 4 ≤ h → ∀ j : ℕ, 0 < j →
    (∑ n ∈ Finset.Ico (2^h) (2^(h + 1)) with j ≤ K n,
      ((D n).choose j : ℚ) / (W n : ℚ)) ≤
    (7 / 10 : ℚ)^j * ∑ n ∈ Finset.Ico (2^h) (2^(h + 1)) with j ≤ K n,
      ((R n).choose j : ℚ) / (W n : ℚ)

-- The strict endpoints leave exactly one possible prime index.
lemma only_prime {m x : ℕ} (hx : Nat.Prime x)
    (hlo : prime (prime m - 1) < x) (hhi : x < prime (prime m + 1)) :
    x = prime (prime m) := by
  have hp : 2 ≤ prime m := (Nat.prime_nth_prime _).two_le
  have hm : Nat.nth Nat.Prime (Nat.count Nat.Prime x) = x := Nat.nth_count hx
  unfold prime at hlo hhi
  rw [← hm] at hlo hhi
  have hl : (prime m - 1) - 1 < Nat.count Nat.Prime x :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hlo
  have hu : Nat.count Nat.Prime x < (prime m + 1) - 1 :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hhi
  have hc : Nat.count Nat.Prime x = prime m - 1 := by omega
  rw [hc] at hm
  exact hm.symm

-- A composite survivor can have only two prime factors with multiplicity.
lemma rough_pair {x : ℕ} (hx : 1 < x) (hr : x < x.minFac ^ 3) (hc : ¬ Nat.Prime x) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ x < a^3 ∧ x = a * b := by
  let a := x.minFac
  let b := x / a
  have pa : Nat.Prime a := Nat.minFac_prime (by omega)
  have hab : a * b = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have ha : a ≤ b := by
    have hi : a * a ≤ x := by
      rw [← pow_two]
      exact Nat.minFac_sq_le_self (by omega) hc
    exact Nat.le_of_mul_le_mul_left (hi.trans_eq hab.symm) pa.pos
  have hb : b.Prime := by
    by_contra hn
    have hb2 : 1 < b := lt_of_lt_of_le pa.one_lt ha
    have hi : b.minFac * b.minFac ≤ b := by
      rw [← pow_two]
      exact Nat.minFac_sq_le_self (by omega) hn
    have hle : a ≤ b.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega : b ≠ 1)).two_le
      ((Nat.minFac_dvd b).trans ⟨a, by rw [mul_comm, hab]⟩)
    have hsq : a * a ≤ b := (Nat.mul_le_mul hle hle).trans hi
    have hd := Nat.mul_le_mul_left a hsq
    rw [hab, ← mul_assoc, ← pow_two, ← pow_succ] at hd
    exact hr.not_ge hd
  exact ⟨a, b, pa, hb, ha, hr, hab.symm⟩

-- A row without a witness would send every survivor into the factor count.
lemma witness_of_counts (n : ℕ) :
  let C := fun n : ℕ => (Finset.Ico 1 (n * (n - 1))).sigma fun m =>
    (Finset.Ioo (prime (prime m - 1)) (prime (prime m + 1))).filter
      fun x => m + n ∣ x + prime (prime n)
  let R := fun n => ((C n).filter fun u => u.2 < Nat.minFac u.2 ^ 3).card
  let D := fun n => ((C n).filter fun u =>
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ u.2 < a^3 ∧ u.2 = a * b).card
  D n < R n → ∃ m, 0 < m ∧ m < n * (n - 1) ∧ m + n ∣ prime (prime m) + prime (prime n) := by
  intro C R D h
  by_contra hnone
  apply h.not_ge
  apply Finset.card_le_card
  rintro ⟨m, x⟩ hu
  obtain ⟨hmem, hr⟩ := Finset.mem_filter.mp hu
  apply Finset.mem_filter.mpr
  refine ⟨hmem, ?_⟩
  obtain ⟨hm, hx⟩ := Finset.mem_sigma.mp hmem
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hm
  obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hx
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hi
  have hx1 : 1 < x := lt_trans (Nat.prime_nth_prime _).one_lt hlo
  apply rough_pair hx1 hr
  intro hp
  apply hnone
  exact ⟨m, hl, hu, by rw [← only_prime hp hlo hhi]; exact hd⟩

-- Regroup row sums by sample size even when the cutoffs differ.
lemma column_sum (S : Finset ℕ) (K W F : ℕ → ℕ) (b : ℚ) :
    (∑ n ∈ S, (∑ j ∈ Finset.range (K n + 1), b^j * ((F n).choose j : ℚ)) / (W n : ℚ)) =
    ∑ j ∈ Finset.range (S.sup K + 1), b^j *
      ∑ n ∈ S with j ≤ K n, ((F n).choose j : ℚ) / (W n : ℚ) := by
  simp_rw [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm (s := Finset.range (S.sup K + 1))]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_div]
  simp only [← mul_div_assoc]
  rw [← Finset.sum_filter]
  have hs : (Finset.range (S.sup K + 1)).filter (fun j => j ≤ K n) =
      Finset.range (K n + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have h : K n ≤ S.sup K := Finset.le_sup hn
    omega
  rw [hs]

-- Apply each sample estimate with its nonnegative weight.
lemma column_bound (S : Finset ℕ) (K W R D : ℕ → ℕ) {b c : ℚ} (hb : 0 ≤ b)
    (hc : ∀ j : ℕ, (∑ n ∈ S with j ≤ K n, ((D n).choose j : ℚ) / (W n : ℚ)) ≤
      c^j * ∑ n ∈ S with j ≤ K n, ((R n).choose j : ℚ) / (W n : ℚ)) :
    (∑ n ∈ S, (∑ j ∈ Finset.range (K n + 1), b^j * ((D n).choose j : ℚ)) / (W n : ℚ)) ≤
    ∑ n ∈ S, (∑ j ∈ Finset.range (K n + 1), (b * c)^j * ((R n).choose j : ℚ)) / (W n : ℚ) := by
  rw [column_sum, column_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc j) (pow_nonneg hb _)

-- If D is at least R on a row, its normalized sum alone is at least one.
lemma sampled_bound (S : Finset ℕ) (K W R D : ℕ → ℕ) {b : ℕ} {c : ℚ}
    (hw : ∀ n, W n = ∑ j ∈ Finset.range (K n + 1), b^j * (R n).choose j)
    (hs : (∑ n ∈ S, (∑ j ∈ Finset.range (K n + 1),
      ((b : ℚ)*c)^j * ((R n).choose j : ℚ)) / (W n : ℚ)) < 1)
    (hc : ∀ j : ℕ, (∑ n ∈ S with j ≤ K n, ((D n).choose j : ℚ) / (W n : ℚ)) ≤
      c^j * ∑ n ∈ S with j ≤ K n, ((R n).choose j : ℚ) / (W n : ℚ))
    {n : ℕ} (hn : n ∈ S) : D n < R n := by
  by_contra! h
  have hpos : 0 < W n := by
    rw [hw]
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨0, by simp, by simp⟩
  have htotal := lt_of_le_of_lt (column_bound S K W R D (b:=(b : ℚ)) (by positivity) hc) hs
  apply htotal.not_ge
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun i => (∑ j ∈ Finset.range (K i + 1), (b : ℚ)^j * ((D i).choose j : ℚ)) / (W i : ℚ))
    (fun _ _ => by positivity) hn)
  apply (one_le_div (by exact_mod_cast hpos : (0:ℚ) < W n)).mpr
  rw [hw]
  push_cast
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose j h) (by positivity)

lemma large (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 16 ≤ n) :
    ∃ m, 0 < m ∧ m < n * (n - 1) ∧ m + n ∣ prime (prime m) + prime (prime n) := by
  let C := fun n : ℕ => (Finset.Ico 1 (n * (n - 1))).sigma fun m =>
    (Finset.Ioo (prime (prime m - 1)) (prime (prime m + 1))).filter
      fun x => m + n ∣ x + prime (prime n)
  let R := fun n => ((C n).filter fun u => u.2 < Nat.minFac u.2 ^ 3).card
  let D := fun n => ((C n).filter fun u =>
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ u.2 < a^3 ∧ u.2 = a * b).card
  let K := fun n => 7 * R n / 8
  let W := fun n => ∑ i ∈ Finset.range (K n + 1), 4^i * (R n).choose i
  have hlog : 4 ≤ n.log2 := by
    by_contra! h
    have he : 2^(n.log2 + 1) ≤ 2^4 := Nat.pow_le_pow_right (by decide) (by omega)
    have hx : n < 2^4 := Nat.lt_log2_self.trans_le he
    omega
  have he : n ∈ Finset.Ico (2^n.log2) (2^(n.log2 + 1)) :=
    Finset.mem_Ico.mpr ⟨Nat.log2_self_le (by omega), Nat.lt_log2_self⟩
  apply witness_of_counts n
  refine sampled_bound _ K W R D (b := 4) (c := 7 / 10) (fun _ => rfl)
    (h₁ _ hlog) ?_ he
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · exact h₂ _ hlog _ hj

-- Verify the small inputs separately by checking the ranks of explicit primes.
lemma prime_at {m x : ℕ} (hp : Nat.Prime x) (h : Nat.count Nat.Prime x = m - 1) :
    prime m = x := by
  unfold prime
  rw [← h, Nat.nth_count hp]

lemma small {n : ℕ} (hn : 0 < n) (hle : n ≤ 2) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ prime (prime m) + prime (prime n) := by
  interval_cases n
  · refine ⟨1, by decide, ?_⟩
    norm_num [prime, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  · refine ⟨9, by decide, ?_⟩
    have p9 : prime 9 = 23 := prime_at (by norm_num) (by decide +kernel)
    have p23 : prime 23 = 83 := prime_at (by norm_num) (by decide +kernel)
    rw [p9, p23]
    norm_num [prime, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma initial {n : ℕ} (hn : 2 < n) (hu : n < 16) :
    ∃ m : ℕ, 0 < m ∧ m < n * (n-1) ∧ m + n ∣ prime (prime m) + prime (prime n) := by
  have p1 : prime 1 = 2 := prime_at (by norm_num) (by decide +kernel)
  have p2 : prime 2 = 3 := prime_at (by norm_num) (by decide +kernel)
  have p3 : prime 3 = 5 := prime_at (by norm_num) (by decide +kernel)
  have p4 : prime 4 = 7 := prime_at (by norm_num) (by decide +kernel)
  have p5 : prime 5 = 11 := prime_at (by norm_num) (by decide +kernel)
  have p6 : prime 6 = 13 := prime_at (by norm_num) (by decide +kernel)
  have p7 : prime 7 = 17 := prime_at (by norm_num) (by decide +kernel)
  have p8 : prime 8 = 19 := prime_at (by norm_num) (by decide +kernel)
  have p9 : prime 9 = 23 := prime_at (by norm_num) (by decide +kernel)
  have p10 : prime 10 = 29 := prime_at (by norm_num) (by decide +kernel)
  have p11 : prime 11 = 31 := prime_at (by norm_num) (by decide +kernel)
  have p12 : prime 12 = 37 := prime_at (by norm_num) (by decide +kernel)
  have p13 : prime 13 = 41 := prime_at (by norm_num) (by decide +kernel)
  have p14 : prime 14 = 43 := prime_at (by norm_num) (by decide +kernel)
  have p15 : prime 15 = 47 := prime_at (by norm_num) (by decide +kernel)
  have p17 : prime 17 = 59 := prime_at (by norm_num) (by decide +kernel)
  have p19 : prime 19 = 67 := prime_at (by norm_num) (by decide +kernel)
  have p20 : prime 20 = 71 := prime_at (by norm_num) (by decide +kernel)
  have p23 : prime 23 = 83 := prime_at (by norm_num) (by decide +kernel)
  have p29 : prime 29 = 109 := prime_at (by norm_num) (by decide +kernel)
  have p31 : prime 31 = 127 := prime_at (by norm_num) (by decide +kernel)
  have p37 : prime 37 = 157 := prime_at (by norm_num) (by decide +kernel)
  have p41 : prime 41 = 179 := prime_at (by norm_num) (by decide +kernel)
  have p43 : prime 43 = 191 := prime_at (by norm_num) (by decide +kernel)
  have p47 : prime 47 = 211 := prime_at (by norm_num) (by decide +kernel)
  have p59 : prime 59 = 277 := prime_at (by norm_num) (by decide +kernel)
  have p71 : prime 71 = 353 := prime_at (by norm_num) (by decide +kernel)
  interval_cases n
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [p4, p7, p3, p5]
    decide
  · refine ⟨1, by decide, by decide, ?_⟩
    rw [p1, p2, p4, p7]
    decide
  · refine ⟨17, by decide, by decide, ?_⟩
    rw [p17, p59, p5, p11]
    decide
  · refine ⟨12, by decide, by decide, ?_⟩
    rw [p12, p37, p6, p13]
    decide
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [p3, p5, p7, p17]
    decide
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [p4, p7, p8, p19]
    decide
  · refine ⟨2, by decide, by decide, ?_⟩
    rw [p2, p3, p9, p23]
    decide
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [p4, p7, p10, p29]
    decide
  · refine ⟨15, by decide, by decide, ?_⟩
    rw [p15, p47, p11, p31]
    decide
  · refine ⟨6, by decide, by decide, ?_⟩
    rw [p6, p13, p12, p37]
    decide
  · refine ⟨1, by decide, by decide, ?_⟩
    rw [p1, p2, p13, p41]
    decide
  · refine ⟨20, by decide, by decide, ?_⟩
    rw [p20, p71, p14, p43]
    decide
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [p4, p7, p15, p47]
    decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248197.main := by
  intro h₁ h₂
  have bounded : ∀ n : ℕ, 2 < n →
      ∃ m : ℕ, 0 < m ∧ m < n * (n - 1) ∧ m + n ∣ prime (prime m) + prime (prime n) := by
    intro n hn
    rcases lt_or_ge n 16 with hu | hl
    · exact initial hn hu
    · exact large h₁ h₂ hl
  refine ⟨?_, bounded⟩
  intro n hn
  rcases le_or_gt n 2 with hu | hl
  · exact small hn hu
  · obtain ⟨m,hm,_,hd⟩ := bounded n hl
    exact ⟨m,hm,hd⟩

end OMA.R_oeis_a248197_R1
