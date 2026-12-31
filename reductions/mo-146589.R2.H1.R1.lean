import OMAReductions.R_mo_146589_R2

/-!
Write `R` for the product of the distinct primes dividing `n`, and `B` for
the product of those primes minus one. Euler's identity `φ(n) R = n B`
turns the test congruence into `n² B = 2 R` modulo `σ(n)`. If `n = b r²`,
then `2 b² R B³` must be a fourth power modulo `σ(n)`, with witness `b r B`.

For twice a square, the geometric divisor sum at two has an even number
of terms and vanishes modulo three. The test then forces all prime factors
of `n` to be two modulo three and their number to be odd.
The cardinality argument adapts the residue-one case in `mo-146589.R1.H2.R1`.
-/

namespace OMA.R_mo_146589_R2_H1_R1

open ArithmeticFunction Finset

private def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private def totientFactors (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p - 1)

private def fourthPowerCondition (b n : ℕ) : Prop :=
  ∃ x : ZMod (sigma 1 n),
    x ^ 4 = 2 * (b : ZMod (sigma 1 n)) ^ 2 * (radical n : ZMod (sigma 1 n)) *
      (totientFactors n : ZMod (sigma 1 n)) ^ 3

/-- Euler's totient product gives a fourth-power residue condition for both square families. -/
theorem fourth_power_of_test (b r : ℕ)
    (ht : b * r ^ 2 * (b * r ^ 2).totient ≡ 2 [MOD sigma 1 (b * r ^ 2)]) :
    fourthPowerCondition b (b * r ^ 2) := by
  let n := b * r ^ 2
  let M := ZMod (sigma 1 n)
  have ht' : (n : M) * (n.totient : M) = 2 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff (n * n.totient) 2 (sigma 1 n)).mpr ht
  have htprod : (n.totient : M) * (radical n : M) = (n : M) * (totientFactors n : M) := by
    have h := congrArg (fun x : ℕ => (x : ZMod (sigma 1 n))) (Nat.totient_mul_prod_primeFactors n)
    change ((n.totient * radical n : ℕ) : ZMod (sigma 1 n)) =
      ((n * totientFactors n : ℕ) : ZMod (sigma 1 n)) at h
    simpa only [Nat.cast_mul] using h
  have hn : (n : M) = (b : M) * (r : M) ^ 2 := by
    change ((b * r ^ 2 : ℕ) : ZMod (sigma 1 n)) = _
    rw [Nat.cast_mul, Nat.cast_pow]
  have hs : (n : M) ^ 2 * (totientFactors n : M) = 2 * (radical n : M) := by
    linear_combination (radical n : M) * ht' - (n : M) * htprod
  refine ⟨(b : M) * (r : M) * (totientFactors n : M), ?_⟩
  rw [hn] at hs
  linear_combination (b : M) ^ 2 * (totientFactors n : M) ^ 3 * hs

private theorem sum_even_binary (k : ℕ) :
    (∑ i ∈ range (2 * k), (2 : ZMod 3) ^ i) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, zero_add, pow_succ]
    calc
      _ = (2 : ZMod 3) ^ (2 * k) * (1 + 2) := by ring
      _ = 0 := by rw [show (1 + 2 : ZMod 3) = 0 by decide, mul_zero]

private theorem three_dvd_twice_square_sigma {r : ℕ} (hr : r ≠ 0) :
    3 ∣ sigma 1 (2 * r ^ 2) := by
  let n := 2 * r ^ 2
  have hn : n ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero 2 hr)
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right _ _, hn⟩
  have he : n.factorization 2 + 1 = 2 * (r.factorization 2 + 1) := by
    dsimp only [n]
    rw [Nat.factorization_mul (by decide) (pow_ne_zero 2 hr), Nat.factorization_pow]
    simp [Finsupp.add_apply, Finsupp.smul_apply, Nat.prime_two.factorization_self, two_mul,
      add_comm, add_left_comm]
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  apply dvd_trans _ (Finset.dvd_prod_of_mem _ h2)
  apply (ZMod.natCast_eq_zero_iff _ 3).mp
  push_cast
  simpa only [Nat.mul_one, he, Nat.cast_ofNat] using sum_even_binary (r.factorization 2 + 1)

/-- A modulus divisible by three forces all prime factors to be `-1` modulo three.
Their cardinality is odd, as follows from the totient product. -/
theorem mod_three_structure {n : ℕ} (h : n * n.totient ≡ 2 [MOD 3]) :
    (∀ p ∈ n.primeFactors, p % 3 = 2) ∧ Odd n.primeFactors.card := by
  have hnd : ¬ 3 ∣ n * n.totient := fun hd =>
    (by decide : ¬ 3 ∣ 2) ((h.dvd_iff dvd_rfl).mp hd)
  have hn : ¬ 3 ∣ n := fun hd => hnd (dvd_mul_of_dvd_left hd _)
  have ht : ¬ 3 ∣ n.totient := fun hd => hnd (dvd_mul_of_dvd_right hd _)
  have hres (p : ℕ) (hp : p ∈ n.primeFactors) : p % 3 = 2 := by
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hzero : ¬ 3 ∣ p := fun hd => hn (hd.trans hdiv)
    have hone : ¬ 3 ∣ p - 1 := by
      intro hd
      rw [← Nat.totient_prime hprime] at hd
      exact ht (hd.trans (Nat.totient_dvd_of_dvd hdiv))
    rw [Nat.dvd_iff_mod_eq_zero] at hzero hone
    have := hprime.one_le
    omega
  refine ⟨hres, ?_⟩
  have hpz (p : ℕ) (hp : p ∈ n.primeFactors) : (p : ZMod 3) = -1 := by
    have hm : p ≡ 2 [MOD 3] := by simpa [Nat.ModEq] using hres p hp
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hm).trans (by decide)
  have hrad : (radical n : ZMod 3) = (-1) ^ n.primeFactors.card := by
    rw [radical, Nat.cast_prod, ← prod_const]
    exact prod_congr rfl hpz
  have hfac : (totientFactors n : ZMod 3) = 1 := by
    rw [totientFactors, Nat.cast_prod]
    calc
      _ = ∏ p ∈ n.primeFactors, (1 : ZMod 3) := by
        apply prod_congr rfl
        intro p hp
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, hpz p hp, Nat.cast_one]
        decide
      _ = 1 := prod_const_one
  have hf : (n.totient : ZMod 3) * (-1) ^ n.primeFactors.card = n := by
    have hh := congrArg (fun x : ℕ => (x : ZMod 3)) (Nat.totient_mul_prod_primeFactors n)
    change ((n.totient * radical n : ℕ) : ZMod 3) = (n * totientFactors n : ℕ) at hh
    simpa only [Nat.cast_mul, hrad, hfac, mul_one] using hh
  have hnz : (n : ZMod 3) ≠ 0 := fun hz => hn ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have hn2 : (n : ZMod 3) ^ 2 = 1 :=
    (by decide : ∀ a : ZMod 3, a ≠ 0 → a ^ 2 = 1) _ hnz
  have hp : (n : ZMod 3) * n.totient = -1 := by
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    push_cast at hh
    exact hh.trans (by decide)
  have hneg : (-1 : ZMod 3) * (-1) ^ n.primeFactors.card = 1 := by
    calc
      _ = ((n : ZMod 3) * n.totient) * (-1) ^ n.primeFactors.card :=
        congrArg (fun x => x * (-1) ^ n.primeFactors.card) hp.symm
      _ = (n : ZMod 3) ^ 2 := by rw [mul_assoc, hf, pow_two]
      _ = 1 := hn2
  obtain he | ho := Nat.even_or_odd n.primeFactors.card
  · rw [he.neg_one_pow] at hneg
    exact (by decide : (-1 : ZMod 3) * 1 ≠ 1) hneg |>.elim
  · exact ho

/-- Square inputs that pass the fourth-power test. -/
def H1 : Prop := ∀ r : ℕ, 3 < r → fourthPowerCondition 1 (r ^ 2) →
  (3 ∣ sigma 1 (r ^ 2) →
    (∀ p ∈ (r ^ 2).primeFactors, p % 3 = 2) ∧ Odd (r ^ 2).primeFactors.card) →
  ¬ (r ^ 2 * (r ^ 2).totient ≡ 2 [MOD sigma 1 (r ^ 2)])

/-- Twice-square inputs that pass the fourth-power and modulo-three tests. -/
def H2 : Prop := ∀ r : ℕ, 2 < r → fourthPowerCondition 2 (2 * r ^ 2) →
  (∀ p ∈ (2 * r ^ 2).primeFactors, p % 3 = 2) → Odd (2 * r ^ 2).primeFactors.card →
  ¬ (2 * r ^ 2 * (2 * r ^ 2).totient ≡ 2 [MOD sigma 1 (2 * r ^ 2)])

theorem main : H1 → H2 → OMA.R_mo_146589_R2.H1 := by
  intro square twice r b hr hb hn test
  rcases hb with rfl | rfl
  · have hr' : 3 < r := by
      by_contra! h
      interval_cases r <;> norm_num at hn
    simp only [one_mul] at test
    have hquartic : fourthPowerCondition 1 (r ^ 2) := by
      simpa only [one_mul] using fourth_power_of_test 1 r (by simpa only [one_mul] using test)
    exact square r hr' hquartic (fun hd => mod_three_structure (test.of_dvd hd)) test
  · have hr' : 2 < r := by
      by_contra! h
      interval_cases r
      norm_num at hn
    have hstruct := mod_three_structure (test.of_dvd (three_dvd_twice_square_sigma (by omega)))
    exact twice r hr' (fourth_power_of_test 2 r test) hstruct.1 hstruct.2 test

end OMA.R_mo_146589_R2_H1_R1
