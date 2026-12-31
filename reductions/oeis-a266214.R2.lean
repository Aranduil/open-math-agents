import OMAStatements.S_oeis_a266214

-- Reduction oeis-a266214.R2 of A266214: Numbers n that are not coprime to the numerator of zeta(2*n)/(Pi^(2*n)).
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! # Reduction oeis-a266214.R2: odd factors vs even factors

The target is the conjunction of (i) `g n ≠ 1` iff `n = 2m` with `m ≠ 1` and `m` not a sum of
two powers of 2, and (ii) every `g n` is a power of 2, where `g n = gcd n (num (r n))` and
`r n = 2^(2n-1) * B(2n) / (2n)!`.

As Chris Boyd's OEIS comment explains, the two kinds of prime factor of `g n` are genuinely
different problems:

* odd primes: for an odd prime `p` to divide `g n` its multiplicity in the Bernoulli numerator
  must exceed its multiplicity in `(2n)!`; this is an irregular-prime multiplicity question
  (open; verified by the author of this reduction with exact arithmetic for all `n ≤ 5000`).
* the prime 2: by von Staudt-Clausen `v_2(B(2n)) = -1`, and Legendre's formula gives
  `v_2((2n)!) = 2n - s_2(n)`, hence `v_2(num (r n)) = s_2(n) - 2`.  So `g n` is even exactly
  when `n` is even and `s_2(n/2) ≥ 3`, and `s_2(m) ≥ 3` iff `m ≠ 1` is not a sum of two powers
  of 2.  This is a finite 2-adic computation (no irregular-prime input).

Split:
* `H1` (odd factors): no odd prime divides `g n`.
* `H2` (even factor): for even `n`, `2 ∣ g n` iff `n/2 ≠ 1` and `n/2` is not a sum of two
  powers of 2.
`main` derives both conclusion parts from these: `H1` alone makes every `g n` a power of 2, and
`H1` with `H2` pins down exactly when that power is `≠ 1`. -/

namespace OMA.R_oeis_a266214_R2

open OMA.S_oeis_a266214

/-- Odd-factor case: no odd prime divides `g n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ g n

/-- Even-factor case: for even `n`, the factor 2 divides `g n` exactly when `n / 2 ≠ 1` and
`n / 2` is not a sum of two powers of 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Even n → (2 ∣ g n ↔ n / 2 ≠ 1 ∧ ¬ IsSumTwoPow2 (n / 2))

/-- A positive natural number with no odd prime divisor is a power of 2. -/
private lemma pow2_of_no_odd {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ m) : ∃ k : ℕ, m = 2 ^ k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact ⟨0, rfl⟩
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
      have hp2 : p = 2 := by
        by_contra hne
        exact h p hp hne hpd
      subst hp2
      have hmul : 2 * (m / 2) = m := Nat.mul_div_cancel' hpd
      have hpos : 1 ≤ m / 2 := by
        rcases hpd with ⟨c, rfl⟩
        have hc : c ≠ 0 := by
          intro hc
          rw [hc, mul_zero] at hm
          omega
        omega
      have hlt' : m / 2 < m := Nat.div_lt_self (by omega) (by norm_num)
      obtain ⟨k, hk⟩ := ih (m / 2) hlt' hpos
        (fun q hq hq2 hqd => h q hq hq2 (by rw [← hmul]; exact dvd_mul_of_dvd_right hqd 2))
      exact ⟨k + 1, by rw [pow_succ', ← hk, hmul]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266214.main := by
  intro h1 h2
  constructor
  · intro n hn
    constructor
    · intro hg
      have hpos : 0 < g n := Nat.gcd_pos_of_pos_left _ (by omega)
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
      have hp2 : p = 2 := by
        by_contra hne
        exact h1 n hn p hp hne hpd
      have h2dvd : 2 ∣ g n := by rw [← hp2]; exact hpd
      have h2dvdn : 2 ∣ n := h2dvd.trans (Nat.gcd_dvd_left n _)
      have heven : Even n := even_iff_two_dvd.mpr h2dvdn
      exact ⟨heven, (h2 n hn heven).mp h2dvd⟩
    · rintro ⟨heven, hne1, hns⟩
      have h2dvd : 2 ∣ g n := (h2 n hn heven).mpr ⟨hne1, hns⟩
      intro hg1
      rw [hg1] at h2dvd
      norm_num at h2dvd
  · intro n hn
    have hno : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ g n := fun p hp hp2 => h1 n hn p hp hp2
    exact pow2_of_no_odd (Nat.succ_le_of_lt (Nat.gcd_pos_of_pos_left _ (by omega))) hno

end OMA.R_oeis_a266214_R2
