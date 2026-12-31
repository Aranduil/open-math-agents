import OMAStatements.S_oeis_a258778

/-!
# A258778: two-digit witnesses `r(p - r) + 1`

The claim: every prime `p ≥ 5` is an absolute prime in some base
`b < p - 1`.  (Base `p - 1` always works, since `p = 11` there.)

**The witness used here.**  Take `b = p - r` with `2 ≤ r` and `2r < p`.  Then
`r < b`, so `p = 1·b + r` has the two base-`b` digits `1, r`.  Its digit
permutations are `p` itself and `r·b + 1 = r(p - r) + 1`.  So `p` is an
absolute prime in base `p - r < p - 1` as soon as `r(p - r) + 1` is prime.
The target follows from

* `H1`: for every prime `5 ≤ p ≤ 10⁸` some `2 ≤ r < p/2` makes `r(p - r) + 1`
  prime.  This is a finite statement.
* `H2`: the same for every prime `p > 10⁸`.  The open tail.

The glue proves the digit computation, the two permutations and the `sInf`
bound.

**Search.**  For all 5,761,453 primes `5 ≤ p ≤ 10⁸`, trying `r = 2, 3, …` in
turn (deterministic Miller–Rabin), a witness was always found.  The worst case
needed 100 tries, at `p = 78676151`.  `H2` is a statement about the quadratic
polynomial `r(p - r) + 1 = -r² + pr + 1` taking a prime value at some
`r < p/2`, a Bunyakovsky-type question with about `p/2` chances.  Heuristically
it holds with overwhelming room, but it is out of reach of current methods.
-/

namespace OMA.R_oeis_a258778_R1

open OMA.S_oeis_a258778

/-- Base `p - r` gives two digits, and both permutations are prime. -/
private theorem absPrime_of_witness {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) (hrp : 2 * r < p)
    (hs : (r * (p - r) + 1).Prime) : IsAbsPrime (p - r) p := by
  have hb : 1 < p - r := by omega
  have hrb : r < p - r := by omega
  have hdig : Nat.digits (p - r) p = [r, 1] := by
    generalize hbdef : p - r = b at hb hrb ⊢
    have hpe : p = r + b * 1 := by omega
    rw [hpe, Nat.digits_add b hb r 1 hrb (Or.inr one_ne_zero),
      Nat.digits_of_lt b 1 one_ne_zero hb]
  intro l hl
  rw [hdig] at hl
  rw [List.mem_permutations, List.perm_pair] at hl
  rcases hl with rfl | rfl
  · have : Nat.ofDigits (p - r) [r, 1] = p := by
      simp [Nat.ofDigits]
      omega
    rw [this]; exact hp
  · have : Nat.ofDigits (p - r) [1, r] = r * (p - r) + 1 := by
      simp [Nat.ofDigits]
      ring
    rw [this]; exact hs

/-- The searched range. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 10 ^ 8 →
  ∃ r : ℕ, 2 ≤ r ∧ 2 * r < p ∧ (r * (p - r) + 1).Prime

/-- The open tail. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 10 ^ 8 < p →
  ∃ r : ℕ, 2 ≤ r ∧ 2 * r < p ∧ (r * (p - r) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258778.main := by
  intro h1 h2 n hn
  have hp : (pr n).Prime := Nat.prime_nth_prime (n - 1)
  have h5 : 5 ≤ pr n := by
    have hmono := (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone
      (show 2 ≤ n - 1 by omega)
    rw [Nat.nth_prime_two_eq_five] at hmono
    exact hmono
  obtain ⟨r, hr, hrp, hs⟩ : ∃ r : ℕ, 2 ≤ r ∧ 2 * r < pr n ∧ (r * (pr n - r) + 1).Prime := by
    rcases le_or_gt (pr n) (10 ^ 8) with hle | hgt
    · exact h1 _ hp h5 hle
    · exact h2 _ hp hgt
  have habs := absPrime_of_witness hp hr hrp hs
  have hle : a n ≤ pr n - r := Nat.sInf_le ⟨by omega, habs⟩
  omega

end OMA.R_oeis_a258778_R1
