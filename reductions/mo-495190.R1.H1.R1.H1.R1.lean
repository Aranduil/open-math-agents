import OMAReductions.R_mo_495190_R1_H1_R1

/-!
For `p = 2r + 1` with `r` an odd prime, one of the prime factors `2` and `r`
of `p-1` is a quadratic nonresidue, since their product represents `-1`.
Neither has order at most two. For `p = 4r + 1`, the supplementary law makes
`2` a quadratic nonresidue, and `p` cannot divide `2^4-1 = 15`.
In each case the two power tests force order `p-1`.
-/

namespace OMA.R_mo_495190_R1_H1_R1_H1_R1

private theorem order_from_powers {p r k : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hk : 0 < k) (hsize : p - 1 = 2 ^ k * r) {a : ZMod p} (ha : a ≠ 0)
    (hhalf : a ^ (p / 2) ≠ 1) (hsmall : a ^ (2 ^ k) ≠ 1) :
    orderOf a = p.totient := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Nat.totient_prime hp]
  obtain ⟨t, ht⟩ := ZMod.orderOf_dvd_card_sub_one ha
  have hodd : Odd t := by
    by_contra h
    obtain ⟨u, hu⟩ := Nat.not_odd_iff_even.mp h
    have hmul : p - 1 = 2 * (orderOf a * u) := by
      rw [ht, hu]
      ring
    have hpdiv : p / 2 = orderOf a * u := by omega
    exact hhalf (orderOf_dvd_iff_pow_eq_one.mp ⟨u, hpdiv⟩)
  have hcop : t.Coprime (2 ^ k) := (Nat.coprime_pow_right_iff hk _ _).mpr hodd.coprime_two_right
  have htdiv : t ∣ r := hcop.dvd_mul_left.mp (by rw [← hsize, ht]; exact dvd_mul_left _ _)
  rcases (Nat.dvd_prime hr).mp htdiv with h | h
  · simpa [h] using ht.symm
  · have horder : orderOf a = 2 ^ k := by
      apply Nat.eq_of_mul_eq_mul_right hr.pos
      simpa only [h] using ht.symm.trans hsize
    exact (hsmall (horder ▸ pow_orderOf_eq_one a)).elim

private theorem cast_ne_zero {p q : ℕ} (hpos : 0 < q) (hlt : q < p) : (q : ZMod p) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
  omega

private theorem cast_sq_ne_one {p q : ℕ} (hp : p.Prime) (hq : 1 < q) (hlt : q < p - 1) :
    (q : ZMod p) ^ 2 ≠ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  have hneg : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.sub_add_cancel hp1.le)
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at h
    exact eq_neg_of_add_eq_zero_left h
  intro hs
  rcases sq_eq_one_iff.mp hs with h | h
  · have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (show q < p by omega), ZMod.val_one] at hval
    omega
  · rw [← hneg] at h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (show q < p by omega),
      ZMod.val_natCast_of_lt (show p - 1 < p by omega)] at hval
    omega

private theorem twice_prime {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hro : Odd r)
    (hsize : p - 1 = 2 * r) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p.totient := by
  have hr2 := hr.two_le
  have hp2 : 2 < p := by omega
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨hp2⟩
  have hprod : (2 : ZMod p) * (r : ZMod p) = -1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) (show 2 * r + 1 = p by omega)
    push_cast at h
    rw [ZMod.natCast_self] at h
    exact eq_neg_of_add_eq_zero_left h
  have hhalf : p / 2 = r := by omega
  have help (q : ℕ) (hq : q.Prime) (hb : q < p - 1) (hpow : (q : ZMod p) ^ r ≠ 1) :
      ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p.totient := by
    have hlt : q < p := by omega
    refine ⟨q, hq, hlt, order_from_powers hp hr (k := 1) (by decide) (by simpa using hsize)
      (cast_ne_zero hq.pos hlt) (hhalf ▸ hpow) ?_⟩
    exact cast_sq_ne_one hp hq.one_lt hb
  by_cases h₂ : (2 : ZMod p) ^ r = 1
  · apply help r hr (by omega)
    intro h
    have hm := congrArg (fun a : ZMod p => a ^ r) hprod
    rw [mul_pow, h₂, h, mul_one, hro.neg_one_pow] at hm
    exact ZMod.neg_one_ne_one hm.symm
  · exact help 2 Nat.prime_two (by omega) (by simpa using h₂)

private theorem four_times_prime {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hro : Odd r)
    (hsize : p - 1 = 4 * r) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p.totient := by
  have hr2 := hr.two_le
  have hro' := Nat.odd_iff.mp hro
  have hp2 : 2 < p := by omega
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by simpa using cast_ne_zero (q := 2) (by decide) hp2
  have hnonsq : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)]
    omega
  have hsmall : (2 : ZMod p) ^ 4 ≠ 1 := by
    intro h
    have hz : ((15 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h
    have hd := (ZMod.natCast_eq_zero_iff 15 p).mp hz
    have hle := Nat.le_of_dvd (by decide : 0 < 15) hd
    have hp13 : 13 ≤ p := by omega
    have h13 : p = 13 := by omega
    exact (by decide : ¬ 13 ∣ 15) (h13 ▸ hd)
  refine ⟨2, Nat.prime_two, hp2, ?_⟩
  change orderOf (2 : ZMod p) = p.totient
  exact order_from_powers hp hr (k := 2) (by decide) (by simpa using hsize) htwo
    (fun h => hnonsq ((ZMod.euler_criterion p htwo).mpr h)) hsmall

/-- The residual primes congruent to 3 modulo 4, after the safe-prime case. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p → p % 4 = 3 →
    (¬ ∃ r : ℕ, r.Prime ∧ Odd r ∧ p - 1 = 2 * r) →
    (¬ ∃ t : ℕ, p.totient = 2 ^ (t + 1)) →
    ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p.totient

/-- The residual primes congruent to 1 modulo 4, after the four-times-prime case. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p → p % 4 = 1 →
    (¬ ∃ r : ℕ, r.Prime ∧ Odd r ∧ p - 1 = 4 * r) →
    (¬ ∃ t : ℕ, p.totient = 2 ^ (t + 1)) →
    ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p.totient

theorem main : H1 → H2 → OMA.R_mo_495190_R1_H1_R1.H1 := by
  intro h1 h2 p hp ho ht
  have hpar := Nat.odd_iff.mp ho
  rcases (show p % 4 = 3 ∨ p % 4 = 1 by omega) with h | h
  · by_cases hs : ∃ r : ℕ, r.Prime ∧ Odd r ∧ p - 1 = 2 * r
    · obtain ⟨r, hr, hro, hsize⟩ := hs
      exact twice_prime hp hr hro hsize
    · exact h1 p hp ho h hs ht
  · by_cases hs : ∃ r : ℕ, r.Prime ∧ Odd r ∧ p - 1 = 4 * r
    · obtain ⟨r, hr, hro, hsize⟩ := hs
      exact four_times_prime hp hr hro hsize
    · exact h2 p hp ho h hs ht

end OMA.R_mo_495190_R1_H1_R1_H1_R1
