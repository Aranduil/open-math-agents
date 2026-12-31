import OMAReductions.R_oeis_a071387_R1_H2_R3

-- Step oeis-a071387.R1.H2.R3.H1
-- Credit: @sashaMSU
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402969
-- The maximal-divisor argument and the computation at 2520 are adapted
-- from @kumagi's descent lemma in the parent reduction.

open Nat Finset

/-- We can prescribe any divisor m with q absent from its totient.
Even a single factor q in x is allowed. All primes in the cofactor
are 1 modulo q, so it avoids every y with q absent from its totient. -/
theorem OMA.totient_descent_support {x m q : ℕ} (hx : 0 < x) (hm : m ∣ x)
    (hq : q.Prime) (hφ : q ∣ x.totient) (hbase : ¬ q ∣ m.totient)
    (hsq : ¬ q ^ 2 ∣ x) :
    ∃ a b : ℕ, 0 < a ∧ a < x ∧ m ∣ a ∧ x = a * b ∧ ¬ q ∣ a.totient ∧
      (∀ p : ℕ, p.Prime → p ∣ b → q ∣ p - 1) ∧
      ∀ y : ℕ, ¬ q ∣ y.totient → y.Coprime b := by
  let D := x.divisors.filter fun a => m ∣ a ∧ ¬ q ∣ a.totient
  have hn : D.Nonempty := ⟨m, mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hm, hx.ne'⟩, dvd_refl _, hbase⟩⟩
  let a := D.max' hn
  obtain ⟨ha, hma, havoid⟩ := mem_filter.mp (show a ∈ D from D.max'_mem hn)
  have hax := (Nat.mem_divisors.mp ha).1
  have hap := Nat.pos_of_dvd_of_pos hax hx
  have hlt : a < x := lt_of_le_of_ne (Nat.le_of_dvd hx hax)
    (fun e => havoid (e.symm ▸ hφ))
  obtain ⟨b, he⟩ := hax
  have support (p : ℕ) (hp : p.Prime) (hpb : p ∣ b) : q ∣ p - 1 := by
    have hpa : p * a ∣ x := by
      rw [he, mul_comm p]
      exact Nat.mul_dvd_mul_left a hpb
    have forced : q ∣ (p * a).totient := by
      by_contra hgood
      have hmem : p * a ∈ D := mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hpa, hx.ne'⟩, hma.trans (dvd_mul_left a p), hgood⟩
      exact (not_lt_of_ge (D.le_max' _ hmem)) (by
        change a < p * a
        simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hap)
    by_cases h : p ∣ a
    · rw [totient_mul_of_prime_of_dvd hp h] at forced
      have hqp := (hq.dvd_mul.mp forced).resolve_right havoid
      apply False.elim
      apply hsq
      rw [Nat.pow_two]
      exact Nat.dvd_trans (Nat.mul_dvd_mul hqp (Nat.dvd_trans hqp h)) hpa
    · rw [totient_mul_of_prime_of_not_dvd hp h] at forced
      exact (hq.dvd_mul.mp forced).resolve_right havoid
  refine ⟨a, b, hap, hlt, hma, he, havoid, support, ?_⟩
  intro y hy
  apply Nat.coprime_of_dvd
  intro p hp hpy hpb
  apply hy
  have hd := support p hp hpb
  rw [← totient_prime hp] at hd
  exact hd.trans (totient_dvd_of_dvd hpy)

theorem OMA.solution : OMA.R_oeis_a071387_R1_H2_R3.H1 := by
  intro x q hx hd hq hφ hmiss
  have hbase : ¬ q ∣ (2520 : ℕ).totient := by
    have e : (2520 : ℕ).totient = 576 := by
      rw [show (2520 : ℕ) = 2^3 * 3^2 * 5 * 7 by decide,
        totient_mul (by decide), totient_mul (by decide), totient_mul (by decide),
        totient_prime_pow prime_two (by decide), totient_prime_pow prime_three (by decide),
        totient_prime (by decide : Nat.Prime 5), totient_prime (by decide : Nat.Prime 7)]
      decide
    rw [e]
    intro hh
    exact hmiss ((hq.dvd_of_dvd_pow (show q ∣ 2520^2 from hh.trans (by decide))).trans hd)
  have hsq : ¬ q ^ 2 ∣ x := by
    rw [Nat.pow_two]
    exact fun h => hmiss (Nat.dvd_trans (Nat.dvd_mul_right q q) h)
  obtain ⟨a, b, ha, hl, hma, he, havoid, _, hc⟩ :=
    OMA.totient_descent_support hx hd hq hφ hbase hsq
  refine ⟨a, b, ha, hl, hma, he, ?_⟩
  intro y hy
  exact hc y (by rw [hy]; exact havoid)
