import OMAReductions.R_oeis_a338790_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @yi908478-oss
-- Related finite branch: @qwe75983, PR 383243 (the two primes have product at least 65).
-- Source: https://oeis.org/A338790
-- Background: Broughan, Delbourgo and Zhou
-- https://www.sciencedirect.com/science/article/pii/S0022314X13002801

/-!
For a solution with n = 2 mod 4, the prime 3 is forced by sigma(2).
A product inequality for all solutions n > 1 then gives a lower bound
using just 2, 3 and two distinct primes congruent to 1 modulo 4.
This is an elementary formal bound, not a record numerical exclusion.
-/


namespace RadicalPair

open Finset ArithmeticFunction OMA.S_oeis_a338790

private theorem local_factor (p e : ℕ) (hp : 2 ≤ p) :
    (∑ i ∈ range (e+1), p ^ i) * (p-1) < p^e * p := by
  have h := geom_sum_mul_add (p-1) (e+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ] at h
  exact Nat.lt_of_succ_le h.le

theorem product_bound {n : ℕ} (hn : n ≠ 0) (he : n.primeFactors.Nonempty)
    (hs : rad n ^ 2 = sigma 1 n) :
    (∏ p ∈ n.primeFactors, p * (p-1)) < n := by
  have h : sigma 1 n * (∏ p ∈ n.primeFactors, (p-1)) < n * rad n := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn, rad]
    simp only [Nat.mul_one]
    apply lt_of_lt_of_eq _ (congrArg (· * (∏ p ∈ n.primeFactors, p))
      (Nat.prod_primeFactors_pow_factorization hn).symm)
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_lt_prod_of_nonempty ?_ ?_ he
    · intro p hp
      have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
      apply Nat.mul_pos _ (by omega)
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨0, mem_range.mpr (by omega), by simp⟩
    · intro p hp
      exact local_factor p _ (Nat.prime_of_mem_primeFactors hp).two_le
  rw [prod_mul_distrib]
  change rad n * _ < _
  apply Nat.lt_of_mul_lt_mul_right (a := rad n)
  rw [← hs, sq, mul_assoc, mul_comm (rad n) (rad n * _)] at h
  exact h

theorem three_forced {n : ℕ} (hn : n % 4 = 2)
    (hs : rad n ^ 2 = sigma 1 n) : 3 ∈ n.primeFactors := by
  have h : 3 ∣ sigma 1 n := by
    have hc : Nat.Coprime 2 (n/2) := Nat.coprime_two_left.mpr ⟨n/4, by omega⟩
    have ht : sigma 1 2 = 3 := by
      have h0 := sigma_one_apply_prime_pow (i := 1) Nat.prime_two
      simpa using h0
    rw [show n = 2 * (n/2) from by omega, isMultiplicative_sigma.map_mul_of_coprime hc, ht]
    exact dvd_mul_right _ _
  rw [← hs] at h
  have h3 := Nat.prime_three.dvd_of_dvd_pow h
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    h3.trans (Nat.prod_primeFactors_dvd n), by omega⟩

private theorem min_pair {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hp4 : p % 4 = 1) (hr4 : r % 4 = 1) :
    3120 ≤ p*(p-1) * (r*(r-1)) := by
  have fact (q : ℕ) (hq : q.Prime) (hq4 : q % 4 = 1) :
      20 ≤ q*(q-1) ∧ (q = 5 ∨ 156 ≤ q*(q-1)) := by
    have h2 := hq.two_le
    have h9 : q ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hq)
    constructor
    · exact Nat.mul_le_mul (show 5 ≤ q by omega) (show 4 ≤ q-1 by omega)
    · by_cases h : q = 5
      · exact Or.inl h
      exact Or.inr (Nat.mul_le_mul (show 13 ≤ q by omega) (show 12 ≤ q-1 by omega))
  obtain ⟨a, ha⟩ := fact p hp hp4
  obtain ⟨b, hb⟩ := fact r hr hr4
  rcases ha with hp5 | hp13
  · exact Nat.mul_le_mul a (hb.resolve_left (fun hr5 => hpr (hp5.trans hr5.symm)))
  · exact Nat.mul_le_mul hp13 b

theorem lower_bound {n p r : ℕ} (hn : n % 4 = 2)
    (hs : rad n ^ 2 = sigma 1 n) (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hpr : p ≠ r) (hp4 : p % 4 = 1) (hr4 : r % 4 = 1) : 37440 < n := by
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, by omega⟩
  have h3 := three_forced hn hs
  have sub : ({2,3,p,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact h2
    · exact h3
    · exact hp
    · exact hr
  refine lt_of_le_of_lt ?_ (product_bound (by omega) ⟨2, h2⟩ hs)
  apply le_trans _ (prod_le_prod_of_subset_of_one_le sub (fun _ _ => Nat.zero_le _)
    (fun q hq _ => Nat.mul_pos (Nat.prime_of_mem_primeFactors hq).pos
      (Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt)))
  rw [prod_insert (by simp; omega), prod_insert (by simp; omega),
      prod_insert (by simpa only [mem_singleton] using hpr), prod_singleton]
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 6
    (min_pair (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hr) hpr hp4 hr4))

end RadicalPair

theorem OMA.solution : OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro n _ hu hn _ hs _ ⟨p, r, hp, hr, hpr, hp4, hr4, he, hf, _⟩
  have nz : n ≠ 0 := by omega
  have a := Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_iff_one_le_factorization nz).mpr
    (by omega), nz⟩
  have b := Nat.mem_primeFactors.mpr ⟨hr, (hr.dvd_iff_one_le_factorization nz).mpr
    (by omega), nz⟩
  have h := RadicalPair.lower_bound hn hs a b hpr hp4 hr4
  omega
