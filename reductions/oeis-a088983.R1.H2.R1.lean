import OMAReductions.R_oeis_a088983_R1
import Mathlib

/-!
In the late-center branch of A088983.R1 both N-2 and N-3 lie in the interval.
Writing N = 6*2^a*3^b, their cofactors are 2^a*3^(b+1)-1 and
2^(a+1)*3^b-1. If both exponents of either cofactor base have a
common divisor d > 1, lifting the exponent forces its prime-power
part at any prime dividing x-1 to be at most (x-1)*d < x^d-1.
Thus a mixed center requires two simultaneous coprimalities.
-- Credit: @sunidhiashtekar
-/

namespace SixRunPowerNeighbors

private theorem growth {x n : ℕ} (hx : 4 ≤ x) (hn : 2 ≤ n) :
    (x + 1) * n + 1 < x ^ n := by
  induction n, hn using Nat.le_induction with
  | base => nlinarith [Nat.mul_self_le_mul_self (show 2 ≤ x - 2 by omega),
                        Nat.sub_add_cancel (show 2 ≤ x by omega)]
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right x (show (x+1)*n+2 ≤ x^n by omega),
               Nat.mul_le_mul_right ((x+1)*n) (show 1 ≤ x by omega)]

private theorem prime_base {p e s w : ℕ} (hp : p.Prime) (hs : 1 < s)
    (hd : s ∣ w) (he : p^e = w) : p ∣ s := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (he ▸ hd : s ∣ p^e)
  rcases k with _ | k
  · simp_all
  · rw [hk, pow_succ]
    exact dvd_mul_left _ _

private theorem bound_of_val {p e w s n : ℕ} [Fact p.Prime] (he : p^e = w)
    (hs : 0 < s) (hn : 0 < n)
    (hv : padicValNat p w = padicValNat p s + padicValNat p n) :
    w ≤ s*n := by
  rw [← he, padicValNat.prime_pow] at hv
  rw [← he, hv, pow_add]
  exact Nat.mul_le_mul (Nat.le_of_dvd hs pow_padicValNat_dvd)
    (Nat.le_of_dvd hn pow_padicValNat_dvd)

theorem sub_not_prime_power {x n : ℕ} (hx : 4 ≤ x) (hxe : Even x) (hn : 2 ≤ n) :
    ¬ IsPrimePow (x^n - 1) := by
  intro bad
  obtain ⟨p, e, hp, _, he⟩ := (isPrimePow_nat_iff _).mp bad
  have hd : x-1 ∣ x^n-1 := by simpa using (Nat.sub_dvd_pow_sub_pow x 1 n)
  have hpd := prime_base hp (show 1 < x-1 by omega) hd he
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨u, hu⟩ := hxe
    omega
  have hpx : ¬ p ∣ x := by
    intro h
    have : p ∣ x - (x-1) := Nat.dvd_sub h hpd
    have : p ∣ 1 := by simpa [show x-(x-1)=1 by omega] using this
    exact hp.not_dvd_one this
  let : Fact p.Prime := ⟨hp⟩
  have hv := padicValNat.pow_sub_pow (hp.odd_of_ne_two hp2) (show 1 < x by omega)
    hpd hpx (show n ≠ 0 by omega)
  simp only [one_pow] at hv
  have hb := bound_of_val he (show 0 < x-1 by omega) (show 0 < n by omega) hv
  have := Nat.mul_le_mul_right n (show x-1 ≤ x+1 by omega)
  have := growth hx hn
  omega


private theorem coprime_exponents {u v p : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hp : p = 2 ∨ p = 3)
    (card : (p * (2^u * 3^v - 1)).primeFactors.card = 2) : Nat.Coprime u v := by
  let d := u.gcd v
  by_contra h
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ hu
  have hd : 2 ≤ d := by
    change ¬ d = 1 at h
    omega
  obtain ⟨i, hi⟩ := Nat.gcd_dvd_left u v
  obtain ⟨j, hj⟩ := Nat.gcd_dvd_right u v
  change u = d * i at hi
  change v = d * j at hj
  have hi0 : i ≠ 0 := by rintro rfl; simp_all
  have hj0 : j ≠ 0 := by rintro rfl; simp_all
  let x := 2^i * 3^j
  have hx : 4 ≤ x := by
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i by omega)
    have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ j by omega)
    dsimp [x]
    exact (by decide : 4 ≤ 2^1 * 3^1).trans (Nat.mul_le_mul h2 h3)
  have htwo : 2 ∣ x := dvd_mul_of_dvd_left (dvd_pow_self 2 hi0) _
  have hthree : 3 ∣ x := dvd_mul_of_dvd_right (dvd_pow_self 3 hj0) _
  have hp' : p.Prime := hp.elim (fun e => e ▸ Nat.prime_two) (fun e => e ▸ Nat.prime_three)
  have hdpx : p ∣ x^d := (hp.elim (fun e => e ▸ htwo) (fun e => e ▸ hthree)).trans
    (dvd_pow_self x hdpos.ne')
  have hxpos : 0 < x^d := pow_pos (by omega) _
  have hcop : p.Coprime (x^d-1) := by
    apply hp'.coprime_iff_not_dvd.mpr
    intro hs
    have diff := Nat.dvd_sub hdpx hs
    rw [show x^d - (x^d-1) = 1 by omega] at diff
    exact hp'.not_dvd_one diff
  have heq : x^d = 2^u * 3^v := by
    rw [hi, hj, Nat.mul_comm d i, Nat.mul_comm d j, pow_mul, pow_mul, ← mul_pow]
  rw [← heq, hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
      hp'.primeFactors, Finset.card_singleton] at card
  exact sub_not_prime_power hx (even_iff_two_dvd.mpr htwo) hd
    (isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega))

end SixRunPowerNeighbors

namespace OMA.R_oeis_a088983_R1_H2_R1

/-- Centers with only one copy of 2 or of 3. -/
def H1 : Prop := ∀ a b t : ℕ, (a = 0 ∨ b = 0) → 3 ≤ t → t < 6 →
  (∀ i < 6, (({2,3,5,7,11,13,31,61} : Finset ℕ).filter
    (fun r => (6 * 2^(a%60) * 3^(b%60) + i) % r = t%r)).card ≤ 2) →
  let k := 6*2^a*3^b - t
  k ∉ ({91,141,142,143,212,213,214,323,324,2302,2303} : Finset ℕ) →
    ∃ i < 6, (k+i).primeFactors.card ≠ 2

/-- All remaining centers satisfy two simultaneous coprimality constraints. -/
def H2 : Prop := ∀ a b t : ℕ, 0 < a → 0 < b → Nat.Coprime a (b+1) →
  Nat.Coprime (a+1) b → 3 ≤ t → t < 6 → (∀ i < 6, (({2,3,5,7,11,13,31,61} : Finset ℕ).filter
    (fun r => (6 * 2^(a%60) * 3^(b%60) + i) % r = t%r)).card ≤ 2) →
  let k := 6*2^a*3^b - t
  k ∉ ({91,141,142,143,212,213,214,323,324,2302,2303} : Finset ℕ) →
    ∃ i < 6, (k+i).primeFactors.card ≠ 2

theorem main : H1 → H2 → OMA.R_oeis_a088983_R1.H2 := by
  intro axis interior a b t ht ht' screen
  by_cases edge : a = 0 ∨ b = 0
  · exact axis a b t edge ht ht' screen
  push Not at edge
  dsimp only
  intro absent
  by_contra! run
  let c := 6*2^a*3^b
  have hc : 6 ≤ c := by
    dsimp [c]
    have ha : 0 < 2^a := by positivity
    have hb : 0 < 3^b := by positivity
    nlinarith [Nat.mul_le_mul (show 1 ≤ 2^a by omega) (show 1 ≤ 3^b by omega)]
  have cardAt (i : ℕ) (hi : i < 6) : (c-t+i).primeFactors.card = 2 := run i hi
  have ca := cardAt (t-2) (by omega)
  have cb := cardAt (t-3) (by omega)
  rw [show c-t+(t-2) = c-2 by omega] at ca
  rw [show c-t+(t-3) = c-3 by omega] at cb
  have e2 : c = 2 * (2^a * 3^(b+1)) := by dsimp [c]; rw [pow_succ]; ring
  have e3 : c = 3 * (2^(a+1) * 3^b) := by dsimp [c]; rw [pow_succ]; ring
  rw [e2, show 2 * (2^a*3^(b+1)) - 2 = 2 * (2^a*3^(b+1) - 1) by omega] at ca
  rw [e3, show 3 * (2^(a+1)*3^b) - 3 = 3 * (2^(a+1)*3^b - 1) by omega] at cb
  have ha : 0 < a := Nat.pos_of_ne_zero edge.1
  have hb : 0 < b := Nat.pos_of_ne_zero edge.2
  have hab := SixRunPowerNeighbors.coprime_exponents ha (Nat.zero_lt_succ b) (Or.inl rfl) ca
  have hba := SixRunPowerNeighbors.coprime_exponents (Nat.zero_lt_succ a) hb (Or.inr rfl) cb
  obtain ⟨i, hi, fail⟩ := interior a b t ha hb hab hba ht ht' screen absent
  exact fail (cardAt i hi)

end OMA.R_oeis_a088983_R1_H2_R1
