import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2


-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H3
-- Credit: @ReSparkOS
--
-- The step says: a = padicValNat 2 n is bounded for unitary perfect n whose only repeated odd prime
-- is 3, when a = 8k mod 16k for one of k = 541, 601, 587.
-- This reduction splits it into its classes, one hypothesis per k (a an odd multiple of 4328, 4808, 4696).
-- In the class of k, 2^(8k) + 1 divides 2^a + 1, and each class has its own obstruction, which uses
-- only prime factors of 2^(8k) + 1 (taken from factordb.com and re-verified), not the exponent of 3:
--   H(k = 541): forced primes P28 (prime factor of 2^4328 + 1); 19 <- P28 (prime factor of 2^4328 + 1); contradiction: 5 divides both P28 + 1 and 19 + 1.
--   H(k = 601): forced primes P28 (prime factor of 2^4808 + 1); 17863 <- P28 (prime factor of 2^4808 + 1); contradiction: 11 divides both P28 + 1 and 17863 + 1.
--   H(k = 587): forced primes 131489 (prime factor of 2^4696 + 1); P30 (prime factor of 2^4696 + 1); contradiction: 5 divides both 131489 + 1 and P30 + 1.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H3_R1

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 4328 mod 8656. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 8656 = 4328 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 4808 mod 9616. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 9616 = 4808 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 4696 mod 9392. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 9392 = 4696 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨A1 + A2 + A3, fun n x0 x1 ⟨k, hk, hc⟩ => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · have := h1 n x0 x1 (by omega)
    omega
  · have := h2 n x0 x1 (by omega)
    omega
  · have := h3 n x0 x1 (by omega)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H3_R1

namespace Child1


-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H3.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 4328, so 2^4328 + 1 divides 2^a + 1.
-- Forced simple primes of n: 4975304872015884192244033889 (prime factor of 2^4328 + 1); 19 <- 4975304872015884192244033889 (prime factor of 2^4328 + 1).
-- Contradiction: 5 divides both 4975304872015884192244033889 + 1 and 19 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

@[simp] theorem prime_28484406989713 : Nat.Prime 28484406989713 := by
  refine lucas_primality 28484406989713 (5 : ZMod 28484406989713) (by reduce_mod_char) fun q hq hd => ?_
  rw [show 28484406989713 - 1 = List.prod [2 ^ 4, 3 ^ 4, 17 ^ 1, 19 ^ 1, 109 ^ 1, 624271 ^ 1] by norm_num] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by first | simp | norm_num)).mp (hq.dvd_of_dvd_pow hqx) <;> push_cast <;> reduce_mod_char <;> decide

theorem prime_4975304872015884192244033889 : Nat.Prime 4975304872015884192244033889 := by
  refine lucas_primality 4975304872015884192244033889 (3 : ZMod 4975304872015884192244033889) (by reduce_mod_char) fun q hq hd => ?_
  rw [show 4975304872015884192244033889 - 1 = List.prod [2 ^ 5, 13 ^ 1, 541 ^ 1, 3559 ^ 1, 218069 ^ 1, 28484406989713 ^ 1] by norm_num] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by first | simp | norm_num)).mp (hq.dvd_of_dvd_pow hqx) <;> push_cast <;> reduce_mod_char <;> decide

/-- `a` is not an odd multiple of `4328` when a power of `3` is the only repeated odd prime power. -/
theorem k_d4328 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 4328 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 4328 = (2 ^ 200) ^ 21 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4975304872015884192244033889 : 4975304872015884192244033889 ∈ P :=
    S2 4975304872015884192244033889 prime_4975304872015884192244033889 (by norm_num) (hnz (by norm_num)) (R 4975304872015884192244033889 (by norm_num))
  have g19 : 19 ∈ P :=
    S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4975304872015884192244033889 g4975304872015884192244033889 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4975304872015884192244033889 g4975304872015884192244033889 19 g19 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem child1_solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H3_R1.H1 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 4328) = 4328 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d4328 hP E (two_pow_add_one_dvd_of_odd_mul (d := 4328) hD)

end Child1

namespace Child2


-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H3.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 4808, so 2^4808 + 1 divides 2^a + 1.
-- Forced simple primes of n: 1551683025454905306461456353 (prime factor of 2^4808 + 1); 17863 <- 1551683025454905306461456353 (prime factor of 2^4808 + 1).
-- Contradiction: 11 divides both 1551683025454905306461456353 + 1 and 17863 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

@[simp] theorem prime_95504749 : Nat.Prime 95504749 := by
  refine lucas_primality 95504749 (11 : ZMod 95504749) (by reduce_mod_char) fun q hq hd => ?_
  rw [show 95504749 - 1 = List.prod [2 ^ 2, 3 ^ 1, 67 ^ 1, 118787 ^ 1] by norm_num] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by first | simp | norm_num)).mp (hq.dvd_of_dvd_pow hqx) <;> push_cast <;> reduce_mod_char <;> decide

theorem prime_1551683025454905306461456353 : Nat.Prime 1551683025454905306461456353 := by
  refine lucas_primality 1551683025454905306461456353 (5 : ZMod 1551683025454905306461456353) (by reduce_mod_char) fun q hq hd => ?_
  rw [show 1551683025454905306461456353 - 1 = List.prod [2 ^ 5, 3 ^ 2, 601 ^ 1, 5666407 ^ 1, 16565453 ^ 1, 95504749 ^ 1] by norm_num] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by first | simp | norm_num)).mp (hq.dvd_of_dvd_pow hqx) <;> push_cast <;> reduce_mod_char <;> decide

/-- `a` is not an odd multiple of `4808` when a power of `3` is the only repeated odd prime power. -/
theorem k_d4808 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 4808 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 4808 = (2 ^ 200) ^ 24 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1551683025454905306461456353 : 1551683025454905306461456353 ∈ P :=
    S2 1551683025454905306461456353 prime_1551683025454905306461456353 (by norm_num) (hnz (by norm_num)) (R 1551683025454905306461456353 (by norm_num))
  have g17863 : 17863 ∈ P :=
    S1 17863 (by norm_num) (by norm_num) (hnz (by norm_num)) 1551683025454905306461456353 g1551683025454905306461456353 (by norm_num)
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1551683025454905306461456353 g1551683025454905306461456353 17863 g17863 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem child2_solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H3_R1.H2 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 4808) = 4808 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d4808 hP E (two_pow_add_one_dvd_of_odd_mul (d := 4808) hD)

end Child2

namespace Child3


-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H3.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H3.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 4696, so 2^4696 + 1 divides 2^a + 1.
-- Forced simple primes of n: 131489 (prime factor of 2^4696 + 1); 957329954441330777289506711969 (prime factor of 2^4696 + 1).
-- Contradiction: 5 divides both 131489 + 1 and 957329954441330777289506711969 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

@[simp] theorem prime_49284901 : Nat.Prime 49284901 := by
  refine lucas_primality 49284901 (2 : ZMod 49284901) (by reduce_mod_char) fun q hq hd => ?_
  rw [show 49284901 - 1 = List.prod [2 ^ 2, 3 ^ 2, 5 ^ 2, 7 ^ 1, 7823 ^ 1] by norm_num] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by first | simp | norm_num)).mp (hq.dvd_of_dvd_pow hqx) <;> push_cast <;> reduce_mod_char <;> decide

theorem prime_957329954441330777289506711969 : Nat.Prime 957329954441330777289506711969 := by
  refine lucas_primality 957329954441330777289506711969 (3 : ZMod 957329954441330777289506711969) (by reduce_mod_char) fun q hq hd => ?_
  rw [show 957329954441330777289506711969 - 1 = List.prod [2 ^ 5, 11 ^ 1, 157 ^ 1, 587 ^ 1, 5477 ^ 1, 8951 ^ 1, 12213863 ^ 1, 49284901 ^ 1] by norm_num] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by first | simp | norm_num)).mp (hq.dvd_of_dvd_pow hqx) <;> push_cast <;> reduce_mod_char <;> decide

/-- `a` is not an odd multiple of `4696` when a power of `3` is the only repeated odd prime power. -/
theorem k_d4696 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 4696 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 4696 = (2 ^ 200) ^ 23 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g131489 : 131489 ∈ P :=
    S2 131489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 131489 (by norm_num))
  have g957329954441330777289506711969 : 957329954441330777289506711969 ∈ P :=
    S2 957329954441330777289506711969 prime_957329954441330777289506711969 (by norm_num) (hnz (by norm_num)) (R 957329954441330777289506711969 (by norm_num))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 131489 g131489 957329954441330777289506711969 g957329954441330777289506711969 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem child3_solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H3_R1.H3 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 4696) = 4696 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d4696 hP E (two_pow_add_one_dvd_of_odd_mul (d := 4696) hD)

end Child3


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2.H3 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H3_R1.main
    Child1.child1_solution Child2.child2_solution Child3.child3_solution
