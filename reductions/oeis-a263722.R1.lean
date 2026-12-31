import OMAStatements.S_oeis_a263722

-- Reduction oeis-a263722.R1 of A263722.
-- Credit: @Dugongue

namespace OMA.R_oeis_a263722_R1

/-- For a coprime even–odd pair, trial division only needs primes congruent to 1 modulo 4. -/
theorem prime_iff_sieve {k p : ℕ} (hk : Even k) (hp : p.Prime) (hp₂ : p ≠ 2)
    (hpk : ¬ p ∣ k) : (k ^ 2 + p ^ 2).Prime ↔
    ∀ q : ℕ, q.Prime → q % 4 = 1 → q ≤ Nat.sqrt (k ^ 2 + p ^ 2) → ¬ q ∣ k ^ 2 + p ^ 2 := by
  have hp₂le := hp.two_le
  have hlow : 2 ≤ k ^ 2 + p ^ 2 := by nlinarith
  constructor
  · intro hn q hq _ hqle hqd
    have hq₂ := hq.two_le
    have hsq := Nat.le_sqrt'.mp hqle
    have heq := (hn.eq_one_or_self_of_dvd q hqd).resolve_left hq.ne_one
    rw [heq] at hsq
    nlinarith
  · intro hs
    refine Nat.prime_def_le_sqrt.mpr ⟨hlow, fun d hd hds hdd => ?_⟩
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hqn : q ∣ k ^ 2 + p ^ 2 := hqd.trans hdd
    have hqle : q ≤ Nat.sqrt (k ^ 2 + p ^ 2) :=
      (Nat.le_of_dvd (by omega) hqd).trans hds
    have ho : Odd (k ^ 2 + p ^ 2) :=
      (hk.pow_of_ne_zero (by decide)).add_odd (hp.odd_of_ne_two hp₂).pow
    have hq₂ : q ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ hqn)
    have hqodd := hq.mod_two_eq_one_iff_ne_two.mpr hq₂
    have hc : k.Coprime p := (hp.coprime_iff_not_dvd.mpr hpk).symm
    have hsq := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl hc
    have hqmem : q ∈ (k ^ 2 + p ^ 2).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqn, by omega⟩
    have hq₃ := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hqmem hsq
    have hq₁ : q % 4 = 1 := by
      by_contra! h
      exact hq₃ (by omega)
    exact hs q hq hq₁ hqle hqn

private theorem witness_not_dvd {k p : ℕ} (hp : p.Prime) (hn : (k ^ 2 + p ^ 2).Prime) :
    ¬ p ∣ k := by
  intro hpk
  have hdiv := dvd_add (dvd_pow hpk (by decide : 2 ≠ 0)) (dvd_pow_self p (by decide : 2 ≠ 0))
  have heq := (hn.eq_one_or_self_of_dvd p hdiv).resolve_left hp.ne_one
  have hp₂ := hp.two_le
  nlinarith

/-- All positive even parameters through 100 have a certified prime witness. -/
theorem small_witness {k : ℕ} (hk : 0 < k) (hke : Even k) (hbound : k ≤ 100) :
    ∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime := by
  obtain ⟨t, rfl⟩ := hke
  have ht : 1 ≤ t := by omega
  have ht' : t ≤ 50 := by omega
  interval_cases t <;> first
    | (refine ⟨3, by decide, ?_⟩; norm_num <;> done)
    | (refine ⟨5, by decide, ?_⟩; norm_num <;> done)
    | (refine ⟨7, by decide, ?_⟩; norm_num <;> done)
    | (refine ⟨11, by decide, ?_⟩; norm_num <;> done)
    | (refine ⟨13, by decide, ?_⟩; norm_num <;> done)
    | (refine ⟨19, by decide, ?_⟩; norm_num <;> done)
    | (refine ⟨29, by decide, ?_⟩; norm_num <;> done)

/-- For multiples of 3 above the certified range, find an odd prime that passes the restricted sieve. -/
def H1 : Prop := ∀ k : ℕ, 100 < k → Even k → 3 ∣ k →
  ∃ p : ℕ, p.Prime ∧ 3 < p ∧ ¬ p ∣ k ∧
    ∀ q : ℕ, q.Prime → q % 4 = 1 → q ≤ Nat.sqrt (k ^ 2 + p ^ 2) → ¬ q ∣ k ^ 2 + p ^ 2

/-- For nonmultiples of 3, find a sieve witness when the candidate with p = 3 fails. -/
def H2 : Prop := ∀ k : ℕ, 100 < k → Even k → ¬ 3 ∣ k → ¬ (k ^ 2 + 3 ^ 2).Prime →
  ∃ p : ℕ, p.Prime ∧ 3 < p ∧ ¬ p ∣ k ∧
    ∀ q : ℕ, q.Prime → q % 4 = 1 → q ≤ Nat.sqrt (k ^ 2 + p ^ 2) → ¬ q ∣ k ^ 2 + p ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263722.main := by
  intro h₁ h₂ k hk hall
  apply Nat.not_even_iff_odd.mp
  intro he
  by_cases hb : k ≤ 100
  · obtain ⟨p, hp, hn⟩ := small_witness hk he hb
    exact hall p hp hn
  have hs : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ ¬ p ∣ k ∧
      ∀ q : ℕ, q.Prime → q % 4 = 1 → q ≤ Nat.sqrt (k ^ 2 + p ^ 2) → ¬ q ∣ k ^ 2 + p ^ 2 := by
    by_cases hd : 3 ∣ k
    · exact h₁ k (lt_of_not_ge hb) he hd
    · exact h₂ k (lt_of_not_ge hb) he hd (hall 3 (by decide))
  obtain ⟨p, hp, hp3, hpk, hs⟩ := hs
  exact hall p hp ((prime_iff_sieve he hp (by omega) hpk).mpr hs)

/-- The original conjecture implies both restricted sieve problems. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a263722.main) : H1 ∧ H2 := by
  have witness (k : ℕ) (hk : 100 < k) (he : Even k) (h3 : ¬ (k ^ 2 + 3 ^ 2).Prime) :
      ∃ p : ℕ, p.Prime ∧ 3 < p ∧ ¬ p ∣ k ∧
        ∀ q : ℕ, q.Prime → q % 4 = 1 → q ≤ Nat.sqrt (k ^ 2 + p ^ 2) → ¬ q ∣ k ^ 2 + p ^ 2 := by
    have hex : ∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime := by
      by_contra! hn
      exact (Nat.not_even_iff_odd.mpr (h k (by omega) hn)) he
    obtain ⟨p, hp, hn⟩ := hex
    have hpk := witness_not_dvd hp hn
    have hp₂ : p ≠ 2 := fun e => hpk (e.symm ▸ he.two_dvd)
    have hp₃ : p ≠ 3 := fun e => h3 (e ▸ hn)
    exact ⟨p, hp, by have := hp.two_le; omega, hpk, (prime_iff_sieve he hp hp₂ hpk).mp hn⟩
  exact ⟨fun k hk he hd => witness k hk he (fun hn => witness_not_dvd (by decide : Nat.Prime 3) hn hd),
    fun k hk he _ h3 => witness k hk he h3⟩

end OMA.R_oeis_a263722_R1
