import OMAStatements.S_oeis_a309389

/-!
# A309389: the only thing to prove is that the small divisors are used up

`b_p(n)` is the least positive divisor of `p·T(n-1)` not yet used, and the
conjecture is that for large primes `p` every odd prime `q ≠ p` is a fixed point.
Two facts are needed at index `q - 1`, and they are of completely different
character:

* **`q` is still available there.**  This is elementary and is PROVED IN THE GLUE
  below.  Since `T(q-1) = q(q-1)/2` and `q` is odd, `q ∣ p·T(q-1)`, so `q` is a
  candidate.  And `q` cannot have been taken earlier: for `1 ≤ j < q - 1`, if
  `q ∣ p·T(j)` then, as `q ≠ p` are both prime, `q ∣ j(j+1)/2`, hence
  `q ∣ j(j+1)`, hence `q ∣ j` or `q ∣ j+1`, forcing `j ≥ q - 1`.  The index `j = 0`
  is separate because `p·T(0) = 0` and everything divides `0`; there the greedy
  rule gives `a 0 = 1 ≠ q`.
* **Every divisor below `q` has already appeared.**  This is the real content and
  it is `H2`.

That the second is the whole difficulty is visible in the data.  Computing the
greedy sequence directly: for `p = 11` (the sequence A309389 itself) every odd
prime `q < 400` is a fixed point, but `q = 433, 449, 577, 673` are NOT, and in
each case the value taken is *smaller* than `q` — `b(433) = 396`, `b(449) = 352`,
`b(577) = 528`, `b(673) = 616` — i.e. a divisor below `q` had not yet been used.
That is exactly the failure of `H2`, never the availability of `q`.  The failures
also thin out as `p` grows, which is why the conjecture is stated for large `p`:
for `q < 320` the exceptions are `q = 17, 193, 257` at `p = 3`; `73, 97, 193` at
`p = 5`; `41, 97, 193, 257` at `p = 7`; `41` at `p = 19`; `193` at `p = 23`; and
none at `p = 11, 13, 17, 29, 31`.  Over `q < 700` there are no exceptions at all
for `p = 101`, `p = 1009` or `p = 10007`.  The exceptional `q` are consistently
those with `q - 1` highly divisible by `2` (17, 41, 73, 97, 193, 257, 433, 449,
577, 673), which is where `T(q-1) = q(q-1)/2` is poorest in small divisors.

`H1` is the separate, easily overlooked obligation that the greedy sequence
exists at all: the statement says `∃ a, IsGreedy p a`, and `IsGreedy` demands a
*least* element of the candidate set at every index, so one must know the set is
never empty.

Source: https://oeis.org/A309389 (Navarrete–Orellana).
-/

namespace OMA.R_oeis_a309389_R1

open OMA.S_oeis_a309389

/-- **The greedy sequence exists** for every large prime. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → Odd p → ∃ a : ℕ → ℕ, IsGreedy p a

/-- **The small divisors are used up by index `q - 1`.** -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ a : ℕ → ℕ, IsGreedy p a →
    ∀ q : ℕ, q.Prime → Odd q → q ≠ p →
      ∀ d : ℕ, 0 < d → d < q → d ∣ p * ((q - 1) * (q - 1 + 1) / 2) →
        ∃ j, j < q - 1 ∧ a j = d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309389.main := by
  intro h1 h2
  obtain ⟨P, hP⟩ := h1
  refine ⟨P, ?_⟩
  intro p hpP hp hodd
  obtain ⟨a, ha⟩ := hP p hpP hp hodd
  refine ⟨a, ha, ?_⟩
  intro q hq hqodd hqp
  -- `q` is odd and prime, hence at least 3
  have hq2 : q ≠ 2 := by rintro rfl; simp [Nat.odd_iff] at hqodd
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hqp' : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  -- the first term is 1
  have ha0 : a 0 = 1 := by
    have h0 : IsLeast {d : ℕ | 0 < d} (a 0) := by simpa using ha 0
    exact h0.unique ⟨by simp, fun d hd => hd⟩
  -- `q` never occurs before index `q - 1`
  have hnot : ∀ j, j < q - 1 → a j ≠ q := by
    intro j hj hji
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [ha0] at hji; omega
    · have hdvd : a j ∣ p * (j * (j + 1) / 2) := (ha j).1.2.1
      rw [hji] at hdvd
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with hbad | hgood
      · exact hqp' hbad
      · obtain ⟨c, hc⟩ : 2 ∣ j * (j + 1) := (Nat.even_mul_succ_self j).two_dvd
        have hdiv : j * (j + 1) / 2 = c := by omega
        rw [hdiv] at hgood
        have hq2c : q ∣ j * (j + 1) := by rw [hc]; exact Dvd.dvd.mul_left hgood 2
        rcases (Nat.Prime.dvd_mul hq).mp hq2c with h | h
        · have := Nat.le_of_dvd hj1 h; omega
        · have := Nat.le_of_dvd (by omega) h; omega
  -- `q` divides `p * T(q-1)`
  have hqsucc : q - 1 + 1 = q := by omega
  obtain ⟨m, hm⟩ : 2 ∣ q - 1 := by
    rcases Nat.odd_iff.mp hqodd with h
    omega
  have hTdvd : q ∣ p * ((q - 1) * (q - 1 + 1) / 2) := by
    rw [hqsucc, hm]
    have hcalc : 2 * m * q / 2 = m * q := by
      rw [Nat.mul_assoc]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [hcalc]
    exact Dvd.dvd.mul_left (dvd_mul_left q m) p
  -- so `q` is the least candidate at index `q - 1`
  refine (ha (q - 1)).unique ⟨⟨by omega, hTdvd, hnot⟩, ?_⟩
  rintro d ⟨hd0, hddvd, hdnew⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨j, hj, hja⟩ := h2 p hp hodd a ha q hq hqodd hqp d hd0 hlt hddvd
  exact hdnew j hj hja

end OMA.R_oeis_a309389_R1
