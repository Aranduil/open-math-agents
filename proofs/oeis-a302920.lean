import OMAStatements.S_oeis_a302920
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-!
A counterexample to the prime-square conjecture of Zhi-Wei Sun, 15 April 2018.
https://oeis.org/A302920 and https://mathoverflow.net/questions/356789
Credit: @MOAI-cloud

The necessary condition on primes dividing x² + 2y² is classical. See also
OEIS A301471, and @vavo's note 2585470 for A302920 on the Left to Solve desk.
Instead of certifying the primality of each obstruction, we remove common
inert prime squares by descent within any divisor coprime to its cofactor.
The resulting table only needs integer remainders and gcds. The input prime
itself is certified using the Lucas criterion.
-/

namespace SquarePrimes

private def bad (d : ℕ) : Prop := d % 8 = 5 ∨ d % 8 = 7

private theorem pull {a b : ℕ} (h : bad (a*b)) (ha : ¬ bad a) : bad b := by
  unfold bad at *
  rw [Nat.mul_mod] at h
  have : a%8 = 0 ∨ a%8 = 1 ∨ a%8 = 2 ∨ a%8 = 3 ∨ a%8 = 4 ∨ a%8 = 6 := by omega
  rcases this with H | H | H | H | H | H <;> rw [H] at h <;> omega

private theorem bad_prime (d : ℕ) (hd : bad d) :
    ∃ q : ℕ, q.Prime ∧ bad q ∧ q ∣ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hpos : 1 < d := by unfold bad at hd; omega
    have hq := Nat.minFac_prime hpos.ne'
    have hdiv := Nat.minFac_dvd d
    by_cases h : bad d.minFac
    · exact ⟨_, hq, h, hdiv⟩
    have h' : bad (d / d.minFac) := pull (by rwa [Nat.mul_div_cancel' hdiv]) h
    obtain ⟨q, hq1, hq2, hq3⟩ := ih _ (Nat.div_lt_self (by omega) hq.one_lt) h'
    exact ⟨q, hq1, hq2, hq3.trans (Nat.div_dvd_of_dvd hdiv)⟩

/-- An inert prime that divides a norm must divide both coordinates. -/
private theorem divide_both {p x y : ℕ} (hp : p.Prime) (hb : bad p)
    (h : p ∣ x^2 + 2*y^2) : p ∣ x ∧ p ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast := (ZMod.natCast_eq_zero_iff _ p).mpr h
  push_cast at hcast
  have hy : (y : ZMod p) = 0 := by
    by_contra hn
    have hs : IsSquare (-2 : ZMod p) := by
      refine ⟨(x : ZMod p) / y, ?_⟩
      field_simp
      linear_combination -hcast
    unfold bad at hb
    have hsq := (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mp hs
    omega
  have hx : (x : ZMod p) = 0 := by simpa [hy] using hcast
  exact ⟨(ZMod.natCast_eq_zero_iff _ p).mp hx, (ZMod.natCast_eq_zero_iff _ p).mp hy⟩

/-- A unitary divisor of a norm cannot be 5 or 7 modulo 8.
This lets the certificate use arbitrary divisors without proving their primality. -/
private theorem forbid (d s x y : ℕ) (hd : bad d) (hc : Nat.Coprime d s)
    (he : x^2 + 2*y^2 = d*s) : False := by
  induction d using Nat.strong_induction_on generalizing x y with
  | h d ih =>
    obtain ⟨q,hq,hb,hdiv⟩ := bad_prime d hd
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := divide_both (x := x) (y := y) hq hb
      (by rw [he]; exact dvd_mul_of_dvd_left hdiv s)
    have hds : q^2 ∣ d*s := ⟨a^2+2*b^2, by rw [← he]; ring⟩
    have hdd := ((hc.of_dvd_left hdiv).pow_left 2).dvd_of_dvd_mul_right hds
    have hgt : 1 < q^2 := one_lt_pow₀ hq.one_lt (by decide)
    obtain ⟨u,hu⟩ := hdd
    have hsmall : u < d := by
      have hdu : u = d / q^2 := by rw [hu, Nat.mul_div_cancel_left _ (by omega : 0 < q^2)]
      rw [hdu]
      exact Nat.div_lt_self (by unfold bad at hd; omega) hgt
    have hu' : bad u := by
      rw [hu] at hd
      apply pull hd
      unfold bad at *
      rw [Nat.pow_mod]
      rcases hb with h | h <;> rw [h] <;> decide
    apply ih u hsmall a b hu' (hc.of_dvd_left ⟨q^2, by rw [hu, Nat.mul_comm]⟩)
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q^2)
    rw [hu] at he
    linear_combination he

private def checkRow (p z d : ℕ) : Bool :=
  let r := p^2 - 3*2^z
  decide ((d % 8 = 5 ∨ d % 8 = 7) ∧ d ∣ r ∧ d.gcd (r/d) = 1)

private theorem exclude (p : ℕ) (ds : List ℕ)
    (hlim : p^2 < 3*2^ds.length)
    (ht : (List.range ds.length).all (fun z => checkRow p z (ds.getD z 0)) = true)
    (x y z : ℕ) (h : x^2+2*y^2+3*2^z=p^2) : False := by
  have hz : z < ds.length := by
    by_contra! hge
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    omega
  have hrow := List.all_eq_true.mp ht z (List.mem_range.mpr hz)
  unfold checkRow at hrow
  dsimp only at hrow
  obtain ⟨hb, hd, hc⟩ := of_decide_eq_true hrow
  apply forbid _ _ x y hb (Nat.coprime_iff_gcd_eq_one.mpr hc)
  rw [Nat.mul_div_cancel' hd]
  omega

/-- Binary exponentiation with an explicit bit budget for kernel reduction. -/
private def pw (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, n => ((pw p a t (n/2))^2 * a^(n%2))%p

private theorem pw_cast (p a t n : ℕ) (hn : n < 2^t) :
    (pw p a t n : ZMod p) = (a : ZMod p)^n := by
  induction t generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [show n = 0 by omega, pw, Nat.cast_one, pow_zero]
  | succ t ih =>
    rw [pow_succ] at hn
    rw [pw, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih _ (by omega), ← pow_mul, ← pow_add, show n/2 * 2 + n%2 = n by omega]

private theorem certify (p a : ℕ) (qs : List ℕ)
    (bounds : p < 2^64 ∧ qs.prod = p-1 ∧ pw p a 64 (p-1) = 1 ∧
      qs.all (fun q => decide (pw p a 64 ((p-1)/q) % p ≠ 1 % p)) = true)
    (good : ∀ r ∈ qs, Nat.Prime r) : Nat.Prime p := by
  obtain ⟨hb, hp, hfirst, hothers⟩ := bounds
  apply lucas_primality p (a : ZMod p)
  · rw [← pw_cast p a 64 (p-1) (by omega), hfirst, Nat.cast_one]
  intro q hq hdiv
  rw [← hp] at hdiv
  obtain ⟨r, hr, hqr⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp hdiv
  have he := (Nat.prime_dvd_prime_iff_eq hq (good r hr)).mp hqr
  subst r
  have hlt : (p-1)/q < 2^64 := (Nat.div_le_self _ _).trans_lt (by omega)
  rw [← pw_cast p a 64 _ hlt]
  intro h
  have heq := (ZMod.natCast_eq_natCast_iff (pw p a 64 ((p-1)/q)) 1 p).mp
    (by simpa only [Nat.cast_one] using h)
  exact of_decide_eq_true (List.all_eq_true.mp hothers q hr) heq

private theorem cert2 : Nat.Prime 2 := by norm_num

private theorem cert3 : Nat.Prime 3 := by norm_num

private theorem cert11 : Nat.Prime 11 := by norm_num

private theorem cert13 : Nat.Prime 13 := by norm_num

private theorem cert5 : Nat.Prime 5 := by norm_num

private theorem cert23 : Nat.Prime 23 := by norm_num

private theorem cert337 : Nat.Prime 337 := by norm_num

private theorem cert1637 : Nat.Prime 1637 := by norm_num

private theorem cert126883871 : Nat.Prime 126883871 := by
  apply certify 126883871 7 [2, 5, 23, 337, 1637] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert5
  · exact cert23
  · exact cert337
  · exact cert1637

private theorem cert217732722637 : Nat.Prime 217732722637 := by
  apply certify 217732722637 2 [2, 2, 3, 11, 13, 126883871] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert2
  · exact cert3
  · exact cert11
  · exact cert13
  · exact cert126883871

private theorem cert1306396335823 : Nat.Prime 1306396335823 := by
  apply certify 1306396335823 3 [2, 3, 217732722637] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert217732722637

/-- Entry z is a unitary divisor of p² − 3·2^z congruent to 5 or 7 modulo 8. -/
private def divisors : List ℕ :=
  [2207, 119888543, 8090439023, 5, 503, 53, 13, 5, 1233983,
   509, 109, 5, 43214687, 71, 23, 7517, 47, 26981,
   13, 5, 18366595693, 4133, 9534336887, 5, 5089631, 23, 4127,
   5, 488701, 719, 13, 5, 168788567, 268232183, 37, 32577653,
   23, 207191, 191325714623, 5, 18595631, 11621, 13, 5, 3671,
   197, 109, 5, 71, 431, 5179597, 5, 2677, 3074837,
   13, 29, 588312709, 53, 23, 5, 27551, 4871, 47,
   5, 383, 269, 13, 5, 181, 23, 37, 5,
   1871, 311, 167, 125, 138143, 113098914941, 13]

theorem counterexample :
    ¬ (∀ p : ℕ, Nat.Prime p → ∃ x y z : ℕ, x^2 + 2*y^2 + 3*2^z = p^2) := by
  intro h
  obtain ⟨x, y, z, he⟩ := h 1306396335823 cert1306396335823
  exact exclude 1306396335823 divisors (by decide +kernel) (by decide +kernel) x y z he

end SquarePrimes

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a302920.main) :=
  SquarePrimes.counterexample
