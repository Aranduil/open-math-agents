import OMAStatements.S_oeis_a401476

namespace OMA.R_oeis_a401476_R1

open OMA.S_oeis_a401476

/-- Sum of divisors supported on primes strictly below `p`. -/
private def prefixSum (n p : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d => ∀ q ∈ d.primeFactors, q < p), d

/-- Stewart–Sierpiński's divisor-sum bound at every prime factor. -/
private def primeGaps (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p ≤ prefixSum n p + 1

private theorem gaps_of_practical {n : ℕ} (hn : IsPractical n) : primeGaps n := by
  intro p hp
  by_contra! hgap
  have hpn : p ≤ n := Nat.le_of_dvd hn.1 (Nat.mem_primeFactors.mp hp).2.1
  obtain ⟨s, hs, hsum⟩ := hn.2 (prefixSum n p + 1) (by omega) (by omega)
  have hsub : s ⊆ n.divisors.filter (fun d => ∀ q ∈ d.primeFactors, q < p) := by
    intro d hd
    refine Finset.mem_filter.mpr ⟨hs hd, ?_⟩
    intro q hq
    have hqd : q ≤ d := Nat.le_of_dvd (Nat.pos_of_mem_divisors (hs hd))
      (Nat.mem_primeFactors.mp hq).2.1
    have hdle : d ≤ ∑ x ∈ s, x :=
      Finset.single_le_sum (f := fun x : ℕ => x) (fun x _ => Nat.zero_le x) hd
    omega
  have hle : (∑ d ∈ s, d) ≤ prefixSum n p := Finset.sum_le_sum_of_subset hsub
  omega

private theorem double_mersenne {p : ℕ} (hp : p.Prime) :
    0 < 2 ^ p - 2 ∧ ¬ (2 : ℕ) ^ 2 ∣ 2 ^ p - 2 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpow : 2 ^ p = 4 * 2 ^ (p - 2) := by
    calc
      2 ^ p = 2 ^ (2 + (p - 2)) := by congr 1; omega
      _ = 4 * 2 ^ (p - 2) := by rw [pow_add]; norm_num
  have hpos : 0 < (2 : ℕ) ^ (p - 2) := by positivity
  change 0 < (2 : ℕ) ^ p - 2 ∧ ¬ 4 ∣ (2 : ℕ) ^ p - 2
  omega

private def exponentCertificate (p : ℕ) : Prop :=
  primeGaps (2 ^ p - 2) ∧
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ 2 ^ p - 2 →
      ∃ r ∈ ((2 ^ p - 2) / q).primeFactors,
        prefixSum ((2 ^ p - 2) / q) r + 1 < r

private theorem certificate_iff (suff : ∀ n : ℕ, 0 < n → primeGaps n → IsPractical n)
    {p : ℕ} (hp : p.Prime) :
    exponentCertificate p ↔ IsPrimitivePractical (2 ^ p - 2) := by
  obtain ⟨hpos, hfour⟩ := double_mersenne hp
  constructor
  · rintro ⟨hgood, hdeletion⟩
    refine ⟨suff _ hpos hgood, ?_⟩
    intro q hq hq2 hpractical
    have hnotTwo : q ≠ 2 := by
      intro h
      subst q
      exact hfour hq2
    obtain ⟨r, hr, hgap⟩ := hdeletion q hq hnotTwo hq2
    exact (Nat.not_le_of_gt hgap) (gaps_of_practical hpractical r hr)
  · rintro ⟨hpractical, hprimitive⟩
    refine ⟨gaps_of_practical hpractical, ?_⟩
    intro q hq _ hq2
    have hqdvd : q ∣ (2 ^ p - 2) :=
      (dvd_mul_right q q).trans (by simpa [pow_two] using hq2)
    have hquot : 0 < (2 ^ p - 2) / q :=
      Nat.div_pos (Nat.le_of_dvd hpos hqdvd) hq.pos
    by_contra! h
    exact hprimitive q hq hq2 (suff _ hquot h)

/-- The sufficiency direction of the Stewart–Sierpiński criterion. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → primeGaps n → IsPractical n

/-- Infinitely many prime exponents pass the factor test and every permitted deletion fails it. -/
def H2 : Prop := Set.Infinite {p : ℕ | p.Prime ∧ exponentCertificate p}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401476.main := by
  intro suff infinitelyMany
  refine infinitelyMany.mono ?_
  rintro p ⟨hp, h⟩
  exact ⟨hp, (certificate_iff suff hp).mp h⟩

end OMA.R_oeis_a401476_R1
