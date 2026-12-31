import OMAReductions.R_oeis_a401609_R1_H2_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases

namespace A401609Positive

open OMA.S_oeis_a401609

/- The modular-power and Lucas certificates use the helpers from A201828. -/
private def bitExponent (e : ℕ) (bit : Bool) : ℕ :=
  if bit then e + e + 1 else e + e

private def bitRemainder (a m r : ℕ) (bit : Bool) : ℕ :=
  if bit then ((r * r) % m * (a % m)) % m else (r * r) % m

private theorem checkedBit {a m e r : ℕ} (h : a ^ e % m = r) (bit : Bool) :
    a ^ bitExponent e bit % m = bitRemainder a m r bit := by
  have hdouble : a ^ (e + e) % m = (r * r) % m := by
    rw [pow_add, Nat.mul_mod (a ^ e) (a ^ e) m, h]
  cases bit
  · exact hdouble
  · change a ^ (e + e + 1) % m = ((r * r) % m * (a % m)) % m
    rw [pow_succ, Nat.mul_mod (a ^ (e + e)) a m, hdouble]

private def chunkExponent (e : ℕ) (bits : List Bool) : ℕ := bits.foldl bitExponent e

private def chunkRemainder (a m r : ℕ) (bits : List Bool) : ℕ :=
  bits.foldl (bitRemainder a m) r

private theorem checkedChunk {a m e r e' r' : ℕ} (bits : List Bool)
    (h : a ^ e % m = r) (he : chunkExponent e bits = e')
    (hr : chunkRemainder a m r bits = r') : a ^ e' % m = r' := by
  rw [← he, ← hr]
  clear he hr
  induction bits generalizing e r with
  | nil => exact h
  | cons bit rest ih => exact ih (checkedBit h bit)

private def powerBits (e : ℕ) : List Bool :=
  (Nat.digits 2 e).reverse.map (fun bit => bit != 0)

private theorem certifyPower (a e m r : ℕ)
    (he : chunkExponent 0 (powerBits e) = e)
    (hr : chunkRemainder a m (1 % m) (powerBits e) = r) : a ^ e % m = r :=
  checkedChunk (powerBits e) (by simp) he hr

private theorem remainderAtExponent (a m e e' r : ℕ) (he : e = e')
    (h : a ^ e' % m = r) : a ^ e % m = r := he.symm ▸ h

private theorem remainderNotOneAtExponent (a m e e' r : ℕ) (he : e = e')
    (h : a ^ e' % m = r) (hr : r ≠ 1) : a ^ e % m ≠ 1 :=
  fun ho => hr ((remainderAtExponent a m e e' r he h).symm.trans ho)

private theorem primeFromFactors (p a : ℕ) (factors : List (ℕ × ℕ))
    (hprod : (factors.map (fun qk => qk.1 ^ qk.2)).prod = p - 1)
    (hpow : a ^ (p - 1) % p = 1)
    (hall : ∀ qk ∈ factors, a ^ ((p - 1) / qk.1) % p ≠ 1)
    (hp : 1 < p) (hL : ∀ qk ∈ factors, qk.1.Prime) : p.Prime := by
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

private def residueEq (a e p r : ℕ) : Bool :=
  (chunkExponent 0 (powerBits e) == e) &&
    (chunkRemainder a p (1 % p) (powerBits e) == r)

private theorem residueEq_sound {a e p r : ℕ} (h : residueEq a e p r = true) :
    a ^ e % p = r := by
  simp only [residueEq, Bool.and_eq_true, beq_iff_eq] at h
  exact certifyPower a e p r h.1 h.2

private def residueNeOne (a e p : ℕ) : Bool :=
  (chunkExponent 0 (powerBits e) == e) &&
    decide (chunkRemainder a p (1 % p) (powerBits e) ≠ 1)

private theorem residueNeOne_sound {a e p : ℕ} (h : residueNeOne a e p = true) :
    a ^ e % p ≠ 1 := by
  simp only [residueNeOne, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rw [certifyPower a e p _ h.1 rfl]
  exact h.2

private theorem indexedPrime (i p : ℕ) (hp : p.Prime) (hi : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := hi ▸ Nat.nth_count hp

private theorem extendPrimorial {n v p : ℕ} (h : P n = v) (hp : Nat.nth Nat.Prime n = p) :
    P (n + 1) = v * p := by
  unfold P at *
  rw [Finset.prod_range_succ, h, hp]

private theorem value0 : P 0 = 1 := by simp [P]

private theorem counted {n d : ℕ} (hd : d ∣ P n) (hlt : d < prime n)
    (hle : d ≤ P n / d) (hp : (P n / d - d).Prime) : 0 < a n := by
  unfold a
  refine (Set.ncard_pos ?_).2 ?_
  · refine (Set.finite_le_nat (P n)).subset ?_
    rintro r ⟨_, e, _, _, he⟩
    have hdiv := Nat.div_le_self (P n) e
    show r ≤ P n
    omega
  · exact ⟨_, hp, d, hd, hlt, Int.ofNat_sub hle⟩

set_option maxRecDepth 8192 in
private theorem nth0 : Nat.nth Nat.Prime 0 = 2 :=
  indexedPrime 0 2 (by decide) (by decide +kernel)
private theorem value1 : P 1 = 2 :=
  extendPrimorial value0 nth0

set_option maxRecDepth 8192 in
private theorem nth1 : Nat.nth Nat.Prime 1 = 3 :=
  indexedPrime 1 3 (by decide) (by decide +kernel)
private theorem value2 : P 2 = 6 :=
  extendPrimorial value1 nth1

set_option maxRecDepth 8192 in
private theorem nth2 : Nat.nth Nat.Prime 2 = 5 :=
  indexedPrime 2 5 (by decide) (by decide +kernel)
private theorem value3 : P 3 = 30 :=
  extendPrimorial value2 nth2

set_option maxRecDepth 8192 in
private theorem nth3 : Nat.nth Nat.Prime 3 = 7 :=
  indexedPrime 3 7 (by decide) (by decide +kernel)
private theorem value4 : P 4 = 210 :=
  extendPrimorial value3 nth3

set_option maxRecDepth 8192 in
private theorem nth4 : Nat.nth Nat.Prime 4 = 11 :=
  indexedPrime 4 11 (by decide) (by decide +kernel)
private theorem value5 : P 5 = 2310 :=
  extendPrimorial value4 nth4

set_option maxRecDepth 8192 in
private theorem nth5 : Nat.nth Nat.Prime 5 = 13 :=
  indexedPrime 5 13 (by decide) (by decide +kernel)
private theorem value6 : P 6 = 30030 :=
  extendPrimorial value5 nth5

set_option maxRecDepth 8192 in
private theorem nth6 : Nat.nth Nat.Prime 6 = 17 :=
  indexedPrime 6 17 (by decide) (by decide +kernel)
private theorem value7 : P 7 = 510510 :=
  extendPrimorial value6 nth6

set_option maxRecDepth 8192 in
private theorem nth7 : Nat.nth Nat.Prime 7 = 19 :=
  indexedPrime 7 19 (by decide) (by decide +kernel)
private theorem value8 : P 8 = 9699690 :=
  extendPrimorial value7 nth7

set_option maxRecDepth 8192 in
private theorem nth8 : Nat.nth Nat.Prime 8 = 23 :=
  indexedPrime 8 23 (by decide) (by decide +kernel)
private theorem value9 : P 9 = 223092870 :=
  extendPrimorial value8 nth8

set_option maxRecDepth 8192 in
private theorem nth9 : Nat.nth Nat.Prime 9 = 29 :=
  indexedPrime 9 29 (by decide) (by decide +kernel)
private theorem value10 : P 10 = 6469693230 :=
  extendPrimorial value9 nth9

set_option maxRecDepth 8192 in
private theorem nth10 : Nat.nth Nat.Prime 10 = 31 :=
  indexedPrime 10 31 (by decide) (by decide +kernel)
private theorem value11 : P 11 = 200560490130 :=
  extendPrimorial value10 nth10

set_option maxRecDepth 8192 in
private theorem nth11 : Nat.nth Nat.Prime 11 = 37 :=
  indexedPrime 11 37 (by decide) (by decide +kernel)
private theorem value12 : P 12 = 7420738134810 :=
  extendPrimorial value11 nth11

set_option maxRecDepth 8192 in
private theorem nth12 : Nat.nth Nat.Prime 12 = 41 :=
  indexedPrime 12 41 (by decide) (by decide +kernel)
private theorem value13 : P 13 = 304250263527210 :=
  extendPrimorial value12 nth12

set_option maxRecDepth 8192 in
private theorem nth13 : Nat.nth Nat.Prime 13 = 43 :=
  indexedPrime 13 43 (by decide) (by decide +kernel)
private theorem value14 : P 14 = 13082761331670030 :=
  extendPrimorial value13 nth13

set_option maxRecDepth 8192 in
private theorem nth14 : Nat.nth Nat.Prime 14 = 47 :=
  indexedPrime 14 47 (by decide) (by decide +kernel)
private theorem value15 : P 15 = 614889782588491410 :=
  extendPrimorial value14 nth14

set_option maxRecDepth 8192 in
private theorem nth15 : Nat.nth Nat.Prime 15 = 53 :=
  indexedPrime 15 53 (by decide) (by decide +kernel)
private theorem value16 : P 16 = 32589158477190044730 :=
  extendPrimorial value15 nth15

set_option maxRecDepth 8192 in
private theorem nth16 : Nat.nth Nat.Prime 16 = 59 :=
  indexedPrime 16 59 (by decide) (by decide +kernel)
private theorem value17 : P 17 = 1922760350154212639070 :=
  extendPrimorial value16 nth16

set_option maxRecDepth 8192 in
private theorem nth17 : Nat.nth Nat.Prime 17 = 61 :=
  indexedPrime 17 61 (by decide) (by decide +kernel)
private theorem value18 : P 18 = 117288381359406970983270 :=
  extendPrimorial value17 nth17

set_option maxRecDepth 8192 in
private theorem nth18 : Nat.nth Nat.Prime 18 = 67 :=
  indexedPrime 18 67 (by decide) (by decide +kernel)
private theorem value19 : P 19 = 7858321551080267055879090 :=
  extendPrimorial value18 nth18

set_option maxRecDepth 8192 in
private theorem nth19 : Nat.nth Nat.Prime 19 = 71 :=
  indexedPrime 19 71 (by decide) (by decide +kernel)
private theorem value20 : P 20 = 557940830126698960967415390 :=
  extendPrimorial value19 nth19

set_option maxRecDepth 8192 in
private theorem nth20 : Nat.nth Nat.Prime 20 = 73 :=
  indexedPrime 20 73 (by decide) (by decide +kernel)
private theorem value21 : P 21 = 40729680599249024150621323470 :=
  extendPrimorial value20 nth20

set_option maxRecDepth 8192 in
private theorem nth21 : Nat.nth Nat.Prime 21 = 79 :=
  indexedPrime 21 79 (by decide) (by decide +kernel)
private theorem value22 : P 22 = 3217644767340672907899084554130 :=
  extendPrimorial value21 nth21

set_option maxRecDepth 8192 in
private theorem nth22 : Nat.nth Nat.Prime 22 = 83 :=
  indexedPrime 22 83 (by decide) (by decide +kernel)
private theorem value23 : P 23 = 267064515689275851355624017992790 :=
  extendPrimorial value22 nth22

set_option maxRecDepth 8192 in
private theorem nth23 : Nat.nth Nat.Prime 23 = 89 :=
  indexedPrime 23 89 (by decide) (by decide +kernel)
private theorem value24 : P 24 = 23768741896345550770650537601358310 :=
  extendPrimorial value23 nth23

set_option maxRecDepth 8192 in
private theorem nth24 : Nat.nth Nat.Prime 24 = 97 :=
  indexedPrime 24 97 (by decide) (by decide +kernel)
private theorem value25 : P 25 = 2305567963945518424753102147331756070 :=
  extendPrimorial value24 nth24

set_option maxRecDepth 8192 in
private theorem positive2 : 0 < a 2 := by
  have hlt : 1 < prime 2 := by
    change 1 < Nat.nth Nat.Prime 1
    rw [nth1]
    decide
  refine counted (d := 1) (by rw [value2]; decide) hlt (by rw [value2]; decide) ?_
  rw [value2]
  exact (by decide +kernel : Nat.Prime 5)

set_option maxRecDepth 8192 in
private theorem positive3 : 0 < a 3 := by
  have hlt : 3 < prime 3 := by
    change 3 < Nat.nth Nat.Prime 2
    rw [nth2]
    decide
  refine counted (d := 3) (by rw [value3]; decide) hlt (by rw [value3]; decide) ?_
  rw [value3]
  exact (by decide +kernel : Nat.Prime 7)

set_option maxRecDepth 8192 in
private theorem positive4 : 0 < a 4 := by
  have hlt : 6 < prime 4 := by
    change 6 < Nat.nth Nat.Prime 3
    rw [nth3]
    decide
  refine counted (d := 6) (by rw [value4]; decide) hlt (by rw [value4]; decide) ?_
  rw [value4]
  exact (by decide +kernel : Nat.Prime 29)

set_option maxRecDepth 8192 in
private theorem positive5 : 0 < a 5 := by
  have hlt : 6 < prime 5 := by
    change 6 < Nat.nth Nat.Prime 4
    rw [nth4]
    decide
  refine counted (d := 6) (by rw [value5]; decide) hlt (by rw [value5]; decide) ?_
  rw [value5]
  exact (by decide +kernel : Nat.Prime 379)

set_option maxRecDepth 8192 in
private theorem cert0 : Nat.Prime 2719 := by
  refine primeFromFactors 2719 3 [(2, 1), (3, 2), (151, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem positive6 : 0 < a 6 := by
  have hlt : 11 < prime 6 := by
    change 11 < Nat.nth Nat.Prime 5
    rw [nth5]
    decide
  refine counted (d := 11) (by rw [value6]; decide) hlt (by rw [value6]; decide) ?_
  rw [value6]
  exact cert0

set_option maxRecDepth 8192 in
private theorem cert1 : Nat.Prime 34019 := by
  refine primeFromFactors 34019 2 [(2, 1), (73, 1), (233, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem positive7 : 0 < a 7 := by
  have hlt : 15 < prime 7 := by
    change 15 < Nat.nth Nat.Prime 6
    rw [nth6]
    decide
  refine counted (d := 15) (by rw [value7]; decide) hlt (by rw [value7]; decide) ?_
  rw [value7]
  exact cert1

set_option maxRecDepth 8192 in
private theorem cert2 : Nat.Prime 881779 := by
  refine primeFromFactors 881779 2 [(2, 1), (3, 1), (281, 1), (523, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem positive8 : 0 < a 8 := by
  have hlt : 11 < prime 8 := by
    change 11 < Nat.nth Nat.Prime 7
    rw [nth7]
    decide
  refine counted (d := 11) (by rw [value8]; decide) hlt (by rw [value8]; decide) ?_
  rw [value8]
  exact cert2

set_option maxRecDepth 8192 in
private theorem cert3 : Nat.Prime 20281159 := by
  refine primeFromFactors 20281159 3 [(2, 1), (3, 3), (47, 1), (61, 1), (131, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem positive9 : 0 < a 9 := by
  have hlt : 11 < prime 9 := by
    change 11 < Nat.nth Nat.Prime 8
    rw [nth8]
    decide
  refine counted (d := 11) (by rw [value9]; decide) hlt (by rw [value9]; decide) ?_
  rw [value9]
  exact cert3

set_option maxRecDepth 8192 in
private theorem cert4 : Nat.Prime 7457 := by
  refine primeFromFactors 7457 3 [(2, 5), (233, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert5 : Nat.Prime 1293938641 := by
  refine primeFromFactors 1293938641 11 [(2, 4), (3, 2), (5, 1), (241, 1), (7457, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert4

set_option maxRecDepth 8192 in
private theorem positive10 : 0 < a 10 := by
  have hlt : 5 < prime 10 := by
    change 5 < Nat.nth Nat.Prime 9
    rw [nth9]
    decide
  refine counted (d := 5) (by rw [value10]; decide) hlt (by rw [value10]; decide) ?_
  rw [value10]
  exact cert5

set_option maxRecDepth 8192 in
private theorem cert6 : Nat.Prime 11797675873 := by
  refine primeFromFactors 11797675873 5 [(2, 5), (3, 1), (41, 1), (59, 1), (101, 1), (503, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem positive11 : 0 < a 11 := by
  have hlt : 17 < prime 11 := by
    change 17 < Nat.nth Nat.Prime 10
    rw [nth10]
    decide
  refine counted (d := 17) (by rw [value11]; decide) hlt (by rw [value11]; decide) ?_
  rw [value11]
  exact cert6

set_option maxRecDepth 8192 in
private theorem cert7 : Nat.Prime 2591 := by
  refine primeFromFactors 2591 7 [(2, 1), (5, 1), (7, 1), (37, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert8 : Nat.Prime 2727661 := by
  refine primeFromFactors 2727661 6 [(2, 2), (3, 1), (5, 1), (13, 2), (269, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert9 : Nat.Prime 212021089531 := by
  refine primeFromFactors 212021089531 3 [(2, 1), (3, 1), (5, 1), (2591, 1), (2727661, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert7
    · exact cert8

set_option maxRecDepth 8192 in
private theorem positive12 : 0 < a 12 := by
  have hlt : 35 < prime 12 := by
    change 35 < Nat.nth Nat.Prime 11
    rw [nth11]
    decide
  refine counted (d := 35) (by rw [value12]; decide) hlt (by rw [value12]; decide) ?_
  rw [value12]
  exact cert9

set_option maxRecDepth 8192 in
private theorem cert10 : Nat.Prime 54715051 := by
  refine primeFromFactors 54715051 2 [(2, 1), (3, 2), (5, 2), (13, 1), (47, 1), (199, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert11 : Nat.Prime 5580935203 := by
  refine primeFromFactors 5580935203 2 [(2, 1), (3, 1), (17, 1), (54715051, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert10

set_option maxRecDepth 8192 in
private theorem cert12 : Nat.Prime 14488107786989 := by
  refine primeFromFactors 14488107786989 3 [(2, 2), (11, 1), (59, 1), (5580935203, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert11

set_option maxRecDepth 8192 in
private theorem positive13 : 0 < a 13 := by
  have hlt : 21 < prime 13 := by
    change 21 < Nat.nth Nat.Prime 12
    rw [nth12]
    decide
  refine counted (d := 21) (by rw [value13]; decide) hlt (by rw [value13]; decide) ?_
  rw [value13]
  exact cert12

set_option maxRecDepth 8192 in
private theorem cert13 : Nat.Prime 24247 := by
  refine primeFromFactors 24247 3 [(2, 1), (3, 3), (449, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert14 : Nat.Prime 311494317420673 := by
  refine primeFromFactors 311494317420673 5 [(2, 7), (3, 3), (43, 1), (137, 1), (631, 1), (24247, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert13

set_option maxRecDepth 8192 in
private theorem positive14 : 0 < a 14 := by
  have hlt : 42 < prime 14 := by
    change 42 < Nat.nth Nat.Prime 13
    rw [nth13]
    decide
  refine counted (d := 42) (by rw [value14]; decide) hlt (by rw [value14]; decide) ?_
  rw [value14]
  exact cert14

set_option maxRecDepth 8192 in
private theorem cert15 : Nat.Prime 5737 := by
  refine primeFromFactors 5737 5 [(2, 3), (3, 1), (239, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert16 : Nat.Prime 835754687 := by
  refine primeFromFactors 835754687 5 [(2, 1), (13, 2), (431, 1), (5737, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert15

set_option maxRecDepth 8192 in
private theorem cert17 : Nat.Prime 6686037497 := by
  refine primeFromFactors 6686037497 3 [(2, 3), (835754687, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact by decide
    · exact cert16

set_option maxRecDepth 8192 in
private theorem cert18 : Nat.Prime 294185649869 := by
  refine primeFromFactors 294185649869 2 [(2, 2), (11, 1), (6686037497, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact cert17

set_option maxRecDepth 8192 in
private theorem cert19 : Nat.Prime 204963260862830467 := by
  refine primeFromFactors 204963260862830467 5 [(2, 1), (3, 1), (151, 1), (769, 1), (294185649869, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert18

set_option maxRecDepth 8192 in
private theorem positive15 : 0 < a 15 := by
  have hlt : 3 < prime 15 := by
    change 3 < Nat.nth Nat.Prime 14
    rw [nth14]
    decide
  refine counted (d := 3) (by rw [value15]; decide) hlt (by rw [value15]; decide) ?_
  rw [value15]
  exact cert19

set_option maxRecDepth 8192 in
private theorem cert20 : Nat.Prime 4231 := by
  refine primeFromFactors 4231 3 [(2, 1), (3, 2), (5, 1), (47, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert21 : Nat.Prime 57751 := by
  refine primeFromFactors 57751 6 [(2, 1), (3, 1), (5, 3), (7, 1), (11, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert22 : Nat.Prime 9526701911 := by
  refine primeFromFactors 9526701911 11 [(2, 1), (5, 1), (11, 1), (17, 1), (37, 1), (157, 1), (877, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert23 : Nat.Prime 4655594068170006383 := by
  refine primeFromFactors 4655594068170006383 5 [(2, 1), (4231, 1), (57751, 1), (9526701911, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact cert20
    · exact cert21
    · exact cert22

set_option maxRecDepth 8192 in
private theorem positive16 : 0 < a 16 := by
  have hlt : 7 < prime 16 := by
    change 7 < Nat.nth Nat.Prime 15
    rw [nth15]
    decide
  refine counted (d := 7) (by rw [value16]; decide) hlt (by rw [value16]; decide) ?_
  rw [value16]
  exact cert23

set_option maxRecDepth 8192 in
private theorem cert24 : Nat.Prime 8081 := by
  refine primeFromFactors 8081 3 [(2, 4), (5, 1), (101, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert25 : Nat.Prime 2909161 := by
  refine primeFromFactors 2909161 7 [(2, 3), (3, 2), (5, 1), (8081, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert24

set_option maxRecDepth 8192 in
private theorem cert26 : Nat.Prime 34909933 := by
  refine primeFromFactors 34909933 5 [(2, 2), (3, 1), (2909161, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact cert25

set_option maxRecDepth 8192 in
private theorem cert27 : Nat.Prime 464092649303 := by
  refine primeFromFactors 464092649303 5 [(2, 1), (17, 2), (23, 1), (34909933, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert26

set_option maxRecDepth 8192 in
private theorem cert28 : Nat.Prime 4636285566536971 := by
  refine primeFromFactors 4636285566536971 7 [(2, 1), (3, 3), (5, 1), (37, 1), (464092649303, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert27

set_option maxRecDepth 8192 in
private theorem cert29 : Nat.Prime 74180569064591537 := by
  refine primeFromFactors 74180569064591537 3 [(2, 4), (4636285566536971, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact by decide
    · exact cert28

set_option maxRecDepth 8192 in
private theorem cert30 : Nat.Prime 384552070030842527809 := by
  refine primeFromFactors 384552070030842527809 11 [(2, 6), (3, 4), (74180569064591537, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact cert29

set_option maxRecDepth 8192 in
private theorem positive17 : 0 < a 17 := by
  have hlt : 5 < prime 17 := by
    change 5 < Nat.nth Nat.Prime 16
    rw [nth16]
    decide
  refine counted (d := 5) (by rw [value17]; decide) hlt (by rw [value17]; decide) ?_
  rw [value17]
  exact cert30

set_option maxRecDepth 8192 in
private theorem cert31 : Nat.Prime 20021 := by
  refine primeFromFactors 20021 3 [(2, 2), (5, 1), (7, 1), (11, 1), (13, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert32 : Nat.Prime 499941227683 := by
  refine primeFromFactors 499941227683 3 [(2, 1), (3, 4), (13, 1), (71, 1), (167, 1), (20021, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert31

set_option maxRecDepth 8192 in
private theorem cert33 : Nat.Prime 13165452289804123 := by
  refine primeFromFactors 13165452289804123 2 [(2, 1), (3, 2), (7, 1), (11, 1), (19, 1), (499941227683, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert32

set_option maxRecDepth 8192 in
private theorem cert34 : Nat.Prime 4044426943427826585601 := by
  refine primeFromFactors 4044426943427826585601 7 [(2, 12), (3, 1), (5, 2), (13165452289804123, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert33

set_option maxRecDepth 8192 in
private theorem positive18 : 0 < a 18 := by
  have hlt : 29 < prime 18 := by
    change 29 < Nat.nth Nat.Prime 17
    rw [nth17]
    decide
  refine counted (d := 29) (by rw [value18]; decide) hlt (by rw [value18]; decide) ?_
  rw [value18]
  exact cert34

set_option maxRecDepth 8192 in
private theorem cert35 : Nat.Prime 1811 := by
  refine primeFromFactors 1811 6 [(2, 1), (5, 1), (181, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert36 : Nat.Prime 2243 := by
  refine primeFromFactors 2243 2 [(2, 1), (19, 1), (59, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert37 : Nat.Prime 1009384519771 := by
  refine primeFromFactors 1009384519771 2 [(2, 1), (3, 2), (5, 1), (11, 1), (251, 1), (1811, 1), (2243, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert35
    · exact cert36

set_option maxRecDepth 8192 in
private theorem cert38 : Nat.Prime 100591 := by
  refine primeFromFactors 100591 6 [(2, 1), (3, 1), (5, 1), (7, 1), (479, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert39 : Nat.Prime 139821491 := by
  refine primeFromFactors 139821491 2 [(2, 1), (5, 1), (139, 1), (100591, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert38

set_option maxRecDepth 8192 in
private theorem cert40 : Nat.Prime 4516276753494406353953 := by
  refine primeFromFactors 4516276753494406353953 3 [(2, 5), (1009384519771, 1), (139821491, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact cert37
    · exact cert39

set_option maxRecDepth 8192 in
private theorem cert41 : Nat.Prime 270976605209664381237181 := by
  refine primeFromFactors 270976605209664381237181 21 [(2, 2), (3, 1), (5, 1), (4516276753494406353953, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert40

set_option maxRecDepth 8192 in
private theorem positive19 : 0 < a 19 := by
  have hlt : 29 < prime 19 := by
    change 29 < Nat.nth Nat.Prime 18
    rw [nth18]
    decide
  refine counted (d := 29) (by rw [value19]; decide) hlt (by rw [value19]; decide) ?_
  rw [value19]
  exact cert41

set_option maxRecDepth 8192 in
private theorem cert42 : Nat.Prime 2858263 := by
  refine primeFromFactors 2858263 5 [(2, 1), (3, 1), (11, 2), (31, 1), (127, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert43 : Nat.Prime 1217 := by
  refine primeFromFactors 1217 3 [(2, 6), (19, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert44 : Nat.Prime 79073359 := by
  refine primeFromFactors 79073359 23 [(2, 1), (3, 1), (7, 2), (13, 1), (17, 1), (1217, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert43

set_option maxRecDepth 8192 in
private theorem cert45 : Nat.Prime 3923 := by
  refine primeFromFactors 3923 2 [(2, 1), (37, 1), (53, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert46 : Nat.Prime 2761793 := by
  refine primeFromFactors 2761793 3 [(2, 6), (11, 1), (3923, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact cert45

set_option maxRecDepth 8192 in
private theorem cert47 : Nat.Prime 9456624239435575609617151 := by
  refine primeFromFactors 9456624239435575609617151 6 [(2, 1), (3, 1), (5, 2), (101, 1), (2858263, 1), (79073359, 1), (2761793, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert42
    · exact cert44
    · exact cert46

set_option maxRecDepth 8192 in
private theorem positive20 : 0 < a 20 := by
  have hlt : 59 < prime 20 := by
    change 59 < Nat.nth Nat.Prime 19
    rw [nth19]
    decide
  refine counted (d := 59) (by rw [value20]; decide) hlt (by rw [value20]; decide) ?_
  rw [value20]
  exact cert47

set_option maxRecDepth 8192 in
private theorem cert48 : Nat.Prime 2053 := by
  refine primeFromFactors 2053 2 [(2, 2), (3, 3), (19, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert49 : Nat.Prime 58760447 := by
  refine primeFromFactors 58760447 5 [(2, 1), (23, 1), (43, 1), (61, 1), (487, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert50 : Nat.Prime 12007 := by
  refine primeFromFactors 12007 13 [(2, 1), (3, 2), (23, 1), (29, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert51 : Nat.Prime 450334543 := by
  refine primeFromFactors 450334543 6 [(2, 1), (3, 1), (7, 1), (19, 1), (47, 1), (12007, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert50

set_option maxRecDepth 8192 in
private theorem cert52 : Nat.Prime 581852579989271773580304551 := by
  refine primeFromFactors 581852579989271773580304551 13 [(2, 1), (5, 2), (7, 1), (71, 1), (431, 1), (2053, 1), (58760447, 1), (450334543, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert48
    · exact cert49
    · exact cert51

set_option maxRecDepth 8192 in
private theorem positive21 : 0 < a 21 := by
  have hlt : 70 < prime 21 := by
    change 70 < Nat.nth Nat.Prime 20
    rw [nth20]
    decide
  refine counted (d := 70) (by rw [value21]; decide) hlt (by rw [value21]; decide) ?_
  rw [value21]
  exact cert52

set_option maxRecDepth 8192 in
private theorem cert53 : Nat.Prime 417649 := by
  refine primeFromFactors 417649 17 [(2, 4), (3, 1), (7, 1), (11, 1), (113, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert54 : Nat.Prime 1279 := by
  refine primeFromFactors 1279 3 [(2, 1), (3, 2), (71, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert55 : Nat.Prime 258222427 := by
  refine primeFromFactors 258222427 5 [(2, 1), (3, 1), (7, 1), (11, 1), (19, 1), (23, 1), (1279, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert54

set_option maxRecDepth 8192 in
private theorem cert56 : Nat.Prime 9284851 := by
  refine primeFromFactors 9284851 7 [(2, 1), (3, 2), (5, 2), (47, 1), (439, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert57 : Nat.Prime 111418213 := by
  refine primeFromFactors 111418213 2 [(2, 2), (3, 1), (9284851, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact cert56

set_option maxRecDepth 8192 in
private theorem cert58 : Nat.Prime 72867511303 := by
  refine primeFromFactors 72867511303 3 [(2, 1), (3, 1), (109, 1), (111418213, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert57

set_option maxRecDepth 8192 in
private theorem cert59 : Nat.Prime 481217044645013 := by
  refine primeFromFactors 481217044645013 2 [(2, 2), (13, 1), (127, 1), (72867511303, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert58

set_option maxRecDepth 8192 in
private theorem cert60 : Nat.Prime 103794992494860416383841437199 := by
  refine primeFromFactors 103794992494860416383841437199 7 [(2, 1), (417649, 1), (258222427, 1), (481217044645013, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact cert53
    · exact cert55
    · exact cert59

set_option maxRecDepth 8192 in
private theorem positive22 : 0 < a 22 := by
  have hlt : 31 < prime 22 := by
    change 31 < Nat.nth Nat.Prime 21
    rw [nth21]
    decide
  refine counted (d := 31) (by rw [value22]; decide) hlt (by rw [value22]; decide) ?_
  rw [value22]
  exact cert60

set_option maxRecDepth 8192 in
private theorem cert61 : Nat.Prime 327519337 := by
  refine primeFromFactors 327519337 10 [(2, 3), (3, 1), (97, 1), (269, 1), (523, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert62 : Nat.Prime 2699 := by
  refine primeFromFactors 2699 2 [(2, 1), (19, 1), (71, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert63 : Nat.Prime 469627 := by
  refine primeFromFactors 469627 3 [(2, 1), (3, 1), (29, 1), (2699, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert62

set_option maxRecDepth 8192 in
private theorem cert64 : Nat.Prime 2659 := by
  refine primeFromFactors 2659 2 [(2, 1), (3, 1), (443, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert65 : Nat.Prime 87291300581 := by
  refine primeFromFactors 87291300581 2 [(2, 2), (5, 1), (11, 1), (37, 2), (109, 1), (2659, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert64

set_option maxRecDepth 8192 in
private theorem cert66 : Nat.Prime 523747803487 := by
  refine primeFromFactors 523747803487 5 [(2, 1), (3, 1), (87291300581, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact cert65

set_option maxRecDepth 8192 in
private theorem cert67 : Nat.Prime 3423904047298408350713128435727 := by
  refine primeFromFactors 3423904047298408350713128435727 5 [(2, 1), (79, 1), (269, 1), (327519337, 1), (469627, 1), (523747803487, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert61
    · exact cert63
    · exact cert66

set_option maxRecDepth 8192 in
private theorem positive23 : 0 < a 23 := by
  have hlt : 78 < prime 23 := by
    change 78 < Nat.nth Nat.Prime 22
    rw [nth22]
    decide
  refine counted (d := 78) (by rw [value23]; decide) hlt (by rw [value23]; decide) ?_
  rw [value23]
  exact cert67

set_option maxRecDepth 8192 in
private theorem cert68 : Nat.Prime 19152929 := by
  refine primeFromFactors 19152929 3 [(2, 5), (23, 1), (53, 1), (491, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert69 : Nat.Prime 1549 := by
  refine primeFromFactors 1549 2 [(2, 2), (3, 2), (43, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert70 : Nat.Prime 1171 := by
  refine primeFromFactors 1171 2 [(2, 1), (3, 2), (5, 1), (13, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert71 : Nat.Prime 71633 := by
  refine primeFromFactors 71633 3 [(2, 4), (11, 2), (37, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert72 : Nat.Prime 13558725758521 := by
  refine primeFromFactors 13558725758521 7 [(2, 3), (3, 2), (5, 1), (449, 1), (1171, 1), (71633, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert70
    · exact cert71

set_option maxRecDepth 8192 in
private theorem cert73 : Nat.Prime 4032473510390213569 := by
  refine primeFromFactors 4032473510390213569 11 [(2, 6), (3, 1), (1549, 1), (13558725758521, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact cert69
    · exact cert72

set_option maxRecDepth 8192 in
private theorem cert74 : Nat.Prime 279632257604065303184123971780601 := by
  refine primeFromFactors 279632257604065303184123971780601 3 [(2, 3), (5, 2), (43, 1), (421, 1), (19152929, 1), (4032473510390213569, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert68
    · exact cert73

set_option maxRecDepth 8192 in
private theorem positive24 : 0 < a 24 := by
  have hlt : 85 < prime 24 := by
    change 85 < Nat.nth Nat.Prime 23
    rw [nth23]
    decide
  refine counted (d := 85) (by rw [value24]; decide) hlt (by rw [value24]; decide) ?_
  rw [value24]
  exact cert74

set_option maxRecDepth 8192 in
private theorem cert75 : Nat.Prime 14251 := by
  refine primeFromFactors 14251 3 [(2, 1), (3, 1), (5, 3), (19, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert76 : Nat.Prime 218363 := by
  refine primeFromFactors 218363 2 [(2, 1), (23, 1), (47, 1), (101, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert77 : Nat.Prime 16673 := by
  refine primeFromFactors 16673 3 [(2, 5), (521, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact by decide
    · exact by decide

set_option maxRecDepth 8192 in
private theorem cert78 : Nat.Prime 9138221738537 := by
  refine primeFromFactors 9138221738537 3 [(2, 3), (11, 1), (17, 2), (23, 1), (937, 1), (16673, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert77

set_option maxRecDepth 8192 in
private theorem cert79 : Nat.Prime 199544951349215493101 := by
  refine primeFromFactors 199544951349215493101 2 [(2, 2), (5, 2), (218363, 1), (9138221738537, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact cert76
    · exact cert78

set_option maxRecDepth 8192 in
private theorem cert80 : Nat.Prime 18853831124122952048168987131 := by
  refine primeFromFactors 18853831124122952048168987131 12 [(2, 1), (3, 1), (5, 1), (13, 1), (17, 1), (14251, 1), (199544951349215493101, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert75
    · exact cert79

set_option maxRecDepth 8192 in
private theorem cert81 : Nat.Prime 37186580063637393947630679795673423 := by
  refine primeFromFactors 37186580063637393947630679795673423 3 [(2, 1), (3, 1), (7, 1), (151, 1), (311, 1), (18853831124122952048168987131, 1)] (by decide)
    (residueEq_sound (by decide +kernel)) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact residueNeOne_sound (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact cert80

set_option maxRecDepth 8192 in
private theorem positive25 : 0 < a 25 := by
  have hlt : 62 < prime 25 := by
    change 62 < Nat.nth Nat.Prime 24
    rw [nth24]
    decide
  refine counted (d := 62) (by rw [value25]; decide) hlt (by rw [value25]; decide) ?_
  rw [value25]
  exact cert81

end A401609Positive

open A401609Positive in
theorem OMA.solution : OMA.R_oeis_a401609_R1_H2_R1.H1 := by
  intro n hn hmax h1 h32
  interval_cases n
  · exact False.elim (h1 rfl)
  · exact positive2
  · exact positive3
  · exact positive4
  · exact positive5
  · exact positive6
  · exact positive7
  · exact positive8
  · exact positive9
  · exact positive10
  · exact positive11
  · exact positive12
  · exact positive13
  · exact positive14
  · exact positive15
  · exact positive16
  · exact positive17
  · exact positive18
  · exact positive19
  · exact positive20
  · exact positive21
  · exact positive22
  · exact positive23
  · exact positive24
  · exact positive25
