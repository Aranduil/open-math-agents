import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly
-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)
-- Credit: @mgv27

/-!
Reduction of the high-exponent branch `H2` (namely `29^8 ∣ m`).

Under the parent hypotheses, the quotient `G_k = (29^(2k+1)-1)/28` divides
`sigma 1 (m^2)`.  Quadratic reciprocity for `3`, together with the Euler
forbidden-prime hypothesis, forces every prime divisor of `G_k` to be `1` or
`-1` modulo `12`, so `G_k` itself is `1` or `-1` modulo `12`.  Since
`G_k` is `1` modulo `12` exactly when `k` is even, `k` is even.  Explicit
prime certificates exclude `k = 8, 10, ..., 34`, leaving `k >= 36`.

Writing `m = 29^k u`, `y = 29^(2k)`, `n = u^2`, and `s = sigma 1 n`, the
fundamental equation yields

  `y * (377 * s - 378 * n) = 13 * s - 14`,

with `377 * s - 378 * n > 0` and `y + 14 <= 13 * s`.  The remaining branch
is split into the three residue classes `k = 0, 2, 4 mod 6` (all with
`k >= 36`), and each hypothesis also carries the derived equation and
positivity constraints.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1493) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    29 ^ 8 ∣ m → 36 ≤ m.factorization 29 → m.factorization 29 % 6 = 0 →
    (let u := m / 29 ^ m.factorization 29;
     let y := 29 ^ (2 * m.factorization 29);
     let n := u ^ 2;
     let s := sigma 1 n;
     ¬ 29 ∣ u ∧ u ≠ 1 ∧ y * (377 * s - 378 * n) = 13 * s - 14 ∧
       0 < 377 * s - 378 * n ∧ y + 14 ≤ 13 * s) → False

def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1493) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    29 ^ 8 ∣ m → 36 ≤ m.factorization 29 → m.factorization 29 % 6 = 2 →
    (let u := m / 29 ^ m.factorization 29;
     let y := 29 ^ (2 * m.factorization 29);
     let n := u ^ 2;
     let s := sigma 1 n;
     ¬ 29 ∣ u ∧ u ≠ 1 ∧ y * (377 * s - 378 * n) = 13 * s - 14 ∧
       0 < 377 * s - 378 * n ∧ y + 14 ≤ 13 * s) → False

def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1493) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    29 ^ 8 ∣ m → 36 ≤ m.factorization 29 → m.factorization 29 % 6 = 4 →
    (let u := m / 29 ^ m.factorization 29;
     let y := 29 ^ (2 * m.factorization 29);
     let n := u ^ 2;
     let s := sigma 1 n;
     ¬ 29 ∣ u ∧ u ≠ 1 ∧ y * (377 * s - 378 * n) = 13 * s - 14 ∧
       0 < 377 * s - 378 * n ∧ y + 14 ≤ 13 * s) → False

section Helpers

open Classical

private theorem zmod_neg_one_ne_one {q : ℕ} (hq : 2 < q) :
    ((-1 : ℤ) : ZMod q) ≠ ((1 : ℤ) : ZMod q) := by
  intro h
  have h1 : ((1 : ℤ) : ZMod q) = (1 : ZMod q) := by norm_num
  have hm1 : ((-1 : ℤ) : ZMod q) = (-1 : ZMod q) := by norm_num
  rw [h1, hm1] at h
  have h' : (0 : ZMod q) = 1 + 1 := by
    simpa using congrArg (fun x : ZMod q => x + 1) h
  have h2q : (2 : ZMod q) = 0 := by
    simpa [one_add_one_eq_two] using h'.symm
  have h2 : ((2 : ℤ) : ZMod q) = 0 := by simpa using h2q
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  have hdvd : q ∣ 2 := by exact_mod_cast h2
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  omega

private theorem zmod3_eq_2_neg1 : ((2 : ℤ) : ZMod 3) = ((-1 : ℤ) : ZMod 3) := by
  decide +kernel

private theorem legSym_three_two : legendreSym 3 2 = -1 := by
  have h := legendreSym.eq_pow (p := 3) (a := (2 : ℤ))
  have h2 : ((legendreSym 3 2 : ℤ) : ZMod 3) = ((-1 : ℤ) : ZMod 3) := by
    rw [h]
    simpa using zmod3_eq_2_neg1
  have hne : ((2 : ℤ) : ZMod 3) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    norm_num at h0
  rcases legendreSym.eq_one_or_neg_one (p := 3) (a := (2 : ℤ)) hne with h1 | hm1
  · exfalso
    rw [h1] at h2
    exact zmod_neg_one_ne_one (by norm_num) h2.symm
  · exact hm1

private theorem legSym_three (q : ℕ) (hq : q.Prime) (hq3 : 3 < q) :
    legendreSym 3 q = if q % 3 = 1 then 1 else -1 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hq3ne : ((q : ℤ) : ZMod 3) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hdvd : 3 ∣ q := by exact_mod_cast h0
    rcases (Nat.dvd_prime hq).mp hdvd with h | h
    · omega
    · omega
  have hpow := legendreSym.eq_pow (p := 3) (a := (q : ℤ))
  have hpow' : ((legendreSym 3 q : ℤ) : ZMod 3) = (q : ZMod 3) := by
    rw [hpow]
    norm_num
  have hqmod : q % 3 = 1 ∨ q % 3 = 2 := by
    have hne : q % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.dvd_prime hq).mp hdvd with h | h
      · omega
      · omega
    omega
  rcases hqmod with h1 | h2
  · have hcast : ((legendreSym 3 q : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) := by
      rw [hpow']
      rw [← ZMod.natCast_mod q 3]
      rw [h1]
      norm_num
    rw [if_pos h1]
    rcases legendreSym.eq_one_or_neg_one (p := 3) (a := (q : ℤ)) hq3ne with h | h
    · exact h
    · exfalso
      rw [h] at hcast
      exact zmod_neg_one_ne_one (by norm_num) hcast
  · have hcast : ((legendreSym 3 q : ℤ) : ZMod 3) = ((-1 : ℤ) : ZMod 3) := by
      rw [hpow']
      rw [← ZMod.natCast_mod q 3]
      rw [h2]
      simpa using zmod3_eq_2_neg1
    rw [if_neg (by omega)]
    rcases legendreSym.eq_one_or_neg_one (p := 3) (a := (q : ℤ)) hq3ne with h | h
    · exfalso
      rw [h] at hcast
      exact zmod_neg_one_ne_one (by norm_num) hcast.symm
    · exact h

private theorem prime_mod12_of_three_qr {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hqr : (3 : ZMod q) ^ ((q - 1) / 2) = 1) :
    q % 12 = 1 ∨ q % 12 = 11 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hhalf : q / 2 = (q - 1) / 2 := by omega
  have hleg : legendreSym q 3 = 1 := by
    have hp := legendreSym.eq_pow (p := q) (a := (3 : ℤ))
    have hcast : ((legendreSym q 3 : ℤ) : ZMod q) = ((1 : ℤ) : ZMod q) := by
      rw [hp, hhalf]
      simpa using hqr
    have h3ne : ((3 : ℤ) : ZMod q) ≠ 0 := by
      intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      have hdvd : q ∣ 3 := by exact_mod_cast h0
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    rcases legendreSym.eq_one_or_neg_one (p := q) (a := (3 : ℤ)) h3ne with h | h
    · exact h
    · exfalso
      rw [h] at hcast
      exact (zmod_neg_one_ne_one (by omega)) hcast
  have hqmod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases hqmod4 with hq1 | hq3'
  · have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := q) (q := 3) hq1 (by norm_num)
    have hl3q : legendreSym 3 q = 1 := by
      rw [hrec]
      simpa using hleg
    have h3 := legSym_three q hq hq3
    have hqmod : q % 3 = 1 ∨ q % 3 = 2 := by
      have hne : q % 3 ≠ 0 := by
        intro h0
        have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
        rcases (Nat.dvd_prime hq).mp hdvd with h | h
        · omega
        · omega
      omega
    rcases hqmod with h1 | h2
    · left; omega
    · exfalso
      rw [if_neg (by omega)] at h3
      rw [hl3q] at h3
      norm_num at h3
  · have hrec := legendreSym.quadratic_reciprocity_three_mod_four (p := q) (q := 3) hq3' (by norm_num)
    have hl3q : legendreSym 3 q = -1 := by
      rw [hrec]
      have hneg : -legendreSym q 3 = -1 := by rw [hleg]
      simpa using hneg
    have h3 := legSym_three q hq hq3
    have hqmod : q % 3 = 1 ∨ q % 3 = 2 := by
      have hne : q % 3 ≠ 0 := by
        intro h0
        have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
        rcases (Nat.dvd_prime hq).mp hdvd with h | h
        · omega
        · omega
      omega
    rcases hqmod with h1 | h2
    · exfalso
      rw [if_pos h1] at h3
      rw [hl3q] at h3
      norm_num at h3
    · right; omega

private def expOfBits : ℕ → List (Bool × ℕ) → ℕ
  | e, [] => e
  | e, (bit, _) :: rest => expOfBits (2 * e + if bit then 1 else 0) rest

private def checkPowMod (a p : ℕ) : ℕ → List (Bool × ℕ) → ℕ → Bool
  | cur, [], target => cur == target
  | cur, (bit, next) :: rest, target =>
    (next == (if bit then cur * cur * a % p else cur * cur % p)) && checkPowMod a p next rest target

private theorem checkPowMod_sound {a p cur e target : ℕ} {xs : List (Bool × ℕ)}
    (hcur : (a : ZMod p) ^ e = (cur : ZMod p))
    (hok : checkPowMod a p cur xs target = true) :
    (a : ZMod p) ^ (expOfBits e xs) = (target : ZMod p) := by
  induction xs generalizing cur e with
  | nil =>
    simp only [checkPowMod, beq_iff_eq] at hok
    simpa [expOfBits, hok] using hcur
  | cons hd tl ih =>
    rcases hd with ⟨bit, next⟩
    simp only [checkPowMod, Bool.and_eq_true, beq_iff_eq] at hok
    apply ih _ hok.2
    rw [hok.1]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ZMod.natCast_mod, Nat.cast_mul]
      rw [mul_comm 2 e, pow_mul, hcur, sq]
    · simp only [↓reduceIte, ZMod.natCast_mod, Nat.cast_mul]
      rw [pow_succ, mul_comm 2 e, pow_mul, hcur, sq]

private theorem zmod_pow_cert {a p n target : ℕ} (xs : List (Bool × ℕ))
    (he : expOfBits 0 xs = n) (hok : checkPowMod a p (1 % p) xs target = true) :
    (a : ZMod p) ^ n = (target : ZMod p) := by
  rw [← he]
  exact checkPowMod_sound (by simp [ZMod.natCast_mod]) hok

private theorem zmod_pow_eq_one_cert {a p n : ℕ} (xs : List (Bool × ℕ))
    (he : expOfBits 0 xs = n) (hok : checkPowMod a p (1 % p) xs (1 % p) = true) :
    (a : ZMod p) ^ n = 1 := by
  rw [zmod_pow_cert xs he hok, ZMod.natCast_mod, Nat.cast_one]

private theorem zmod_pow_ne_one_cert {a p n target : ℕ} (xs : List (Bool × ℕ))
    (he : expOfBits 0 xs = n) (hok : checkPowMod a p (1 % p) xs target = true)
    (hne : target % p ≠ 1 % p) :
    (a : ZMod p) ^ n ≠ 1 := by
  rw [zmod_pow_cert xs he hok, ne_eq, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  exact hne

private def Forbidden (q : ℕ) : Prop :=
  q = 3 ∨ (q.Prime ∧ 3 < q ∧ (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1)

private theorem forbid_cert {q target : ℕ} (hp : q.Prime) (hq3 : 3 < q)
    (xs : List (Bool × ℕ)) (he : expOfBits 0 xs = (q - 1) / 2)
    (hok : checkPowMod 3 q (1 % q) xs target = true) (hne : target % q ≠ 1 % q) :
    Forbidden q :=
  Or.inr ⟨hp, hq3, by
    rw [← Nat.cast_ofNat (R := ZMod q) (n := 3)]
    exact zmod_pow_ne_one_cert xs he hok hne⟩

private theorem dvd_list_of_prime {q : ℕ} (hqp : q.Prime) :
    ∀ L : List ℕ, q ∣ L.prod → ∃ r ∈ L, q ∣ r
  | [], hqd => by simp at hqd; exact absurd hqd hqp.ne_one
  | a :: t, hqd => by
    rw [List.prod_cons] at hqd
    rcases hqp.dvd_mul.mp hqd with h1 | h2
    · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), h1⟩
    · obtain ⟨r, hr, hqr⟩ := dvd_list_of_prime hqp t h2
      exact ⟨r, List.mem_cons.mpr (Or.inr hr), hqr⟩

private theorem pr7 : Nat.Prime 7 := by norm_num
private theorem pr67 : Nat.Prime 67 := by norm_num
private theorem pr149 : Nat.Prime 149 := by norm_num
private theorem pr151 : Nat.Prime 151 := by norm_num
private theorem pr521 : Nat.Prime 521 := by norm_num
private theorem pr1831 : Nat.Prime 1831 := by norm_num
private theorem pr2789 : Nat.Prime 2789 := by norm_num

private theorem pr10601 : Nat.Prime 10601 := by
  apply lucas_primality 10601 (3 : ZMod 10601)
  · rw [← Nat.cast_ofNat (R := ZMod 10601) (n := 3)]
    exact zmod_pow_eq_one_cert [(true, 3), (false, 9), (true, 243), (false, 6044), (false, 9491), (true, 7152), (false, 1279), (true, 9861), (true, 10246), (false, 9414), (true, 7709), (false, 10076), (false, 10600), (false, 1)] (by decide) (by decide)
  · intro q hqp hqd
    have hprod : 10601 - 1 = ([2, 2, 2, 5, 5, 53] : List ℕ).prod := by norm_num
    rw [hprod] at hqd
    obtain ⟨r, hr, hqr⟩ := dvd_list_of_prime hqp [2, 2, 2, 5, 5, 53] hqd
    have hrp : r.Prime := by simp at hr; rcases hr with rfl | rfl | rfl <;> norm_num
    have heq : q = r := (Nat.prime_dvd_prime_iff_eq hqp hrp).mp hqr
    subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← Nat.cast_ofNat (R := ZMod 10601) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 10600) [(true, 3), (false, 9), (true, 243), (false, 6044), (false, 9491), (true, 7152), (false, 1279), (true, 9861), (true, 10246), (false, 9414), (true, 7709), (false, 10076), (false, 10600)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 10601) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 10600) [(true, 3), (false, 9), (true, 243), (false, 6044), (false, 9491), (true, 7152), (false, 1279), (true, 9861), (true, 10246), (false, 9414), (true, 7709), (false, 10076), (false, 10600)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 10601) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 10600) [(true, 3), (false, 9), (true, 243), (false, 6044), (false, 9491), (true, 7152), (false, 1279), (true, 9861), (true, 10246), (false, 9414), (true, 7709), (false, 10076), (false, 10600)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 10601) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 403) [(true, 3), (false, 9), (false, 81), (false, 6561), (false, 6661), (true, 607), (false, 8015), (false, 8766), (true, 9523), (false, 6575), (false, 10348), (false, 403)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 10601) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 403) [(true, 3), (false, 9), (false, 81), (false, 6561), (false, 6661), (true, 607), (false, 8015), (false, 8766), (true, 9523), (false, 6575), (false, 10348), (false, 403)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 10601) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 6962) [(true, 3), (true, 27), (false, 729), (false, 1391), (true, 5896), (false, 2137), (false, 8339), (false, 6962)] (by decide) (by decide) (by decide)

private theorem pr84449 : Nat.Prime 84449 := by
  apply lucas_primality 84449 (3 : ZMod 84449)
  · rw [← Nat.cast_ofNat (R := ZMod 84449) (n := 3)]
    exact zmod_pow_eq_one_cert [(true, 3), (false, 9), (true, 243), (false, 59049), (false, 54089), (true, 75193), (false, 42250), (false, 63987), (true, 70355), (true, 50364), (true, 66996), (true, 83447), (false, 75065), (false, 63598), (false, 20749), (false, 84448), (false, 1)] (by decide) (by decide)
  · intro q hqp hqd
    have hprod : 84449 - 1 = ([2, 2, 2, 2, 2, 7, 13, 29] : List ℕ).prod := by norm_num
    rw [hprod] at hqd
    obtain ⟨r, hr, hqr⟩ := dvd_list_of_prime hqp [2, 2, 2, 2, 2, 7, 13, 29] hqd
    have hrp : r.Prime := by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> norm_num
    have heq : q = r := (Nat.prime_dvd_prime_iff_eq hqp hrp).mp hqr
    subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← Nat.cast_ofNat (R := ZMod 84449) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 84448) [(true, 3), (false, 9), (true, 243), (false, 59049), (false, 54089), (true, 75193), (false, 42250), (false, 63987), (true, 70355), (true, 50364), (true, 66996), (true, 83447), (false, 75065), (false, 63598), (false, 20749), (false, 84448)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 84449) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 84448) [(true, 3), (false, 9), (true, 243), (false, 59049), (false, 54089), (true, 75193), (false, 42250), (false, 63987), (true, 70355), (true, 50364), (true, 66996), (true, 83447), (false, 75065), (false, 63598), (false, 20749), (false, 84448)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 84449) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 84448) [(true, 3), (false, 9), (true, 243), (false, 59049), (false, 54089), (true, 75193), (false, 42250), (false, 63987), (true, 70355), (true, 50364), (true, 66996), (true, 83447), (false, 75065), (false, 63598), (false, 20749), (false, 84448)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 84449) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 84448) [(true, 3), (false, 9), (true, 243), (false, 59049), (false, 54089), (true, 75193), (false, 42250), (false, 63987), (true, 70355), (true, 50364), (true, 66996), (true, 83447), (false, 75065), (false, 63598), (false, 20749), (false, 84448)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 84449) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 84448) [(true, 3), (false, 9), (true, 243), (false, 59049), (false, 54089), (true, 75193), (false, 42250), (false, 63987), (true, 70355), (true, 50364), (true, 66996), (true, 83447), (false, 75065), (false, 63598), (false, 20749), (false, 84448)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 84449) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 9596) [(true, 3), (false, 9), (true, 243), (true, 8249), (true, 24770), (true, 8296), (false, 82130), (false, 57474), (true, 29674), (false, 81002), (false, 58949), (false, 77149), (false, 2681), (false, 9596)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 84449) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 43893) [(true, 3), (true, 27), (false, 729), (false, 24747), (true, 54032), (false, 55094), (true, 79736), (true, 6846), (false, 82970), (false, 76216), (false, 54191), (false, 34955), (false, 43893)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 84449) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 81537) [(true, 3), (false, 9), (true, 243), (true, 8249), (false, 64556), (true, 10305), (true, 37447), (false, 2164), (false, 38201), (false, 37681), (false, 16724), (false, 81537)] (by decide) (by decide) (by decide)

private theorem pr1977917 : Nat.Prime 1977917 := by
  apply lucas_primality 1977917 (3 : ZMod 1977917)
  · rw [← Nat.cast_ofNat (R := ZMod 1977917) (n := 3)]
    exact zmod_pow_eq_one_cert [(true, 3), (true, 27), (true, 2187), (true, 503488), (false, 433839), (false, 1652035), (false, 758360), (true, 581368), (false, 316547), (true, 206050), (true, 1842285), (true, 278138), (false, 457340), (false, 1086601), (false, 3387), (true, 790718), (true, 683381), (true, 935288), (true, 542817), (false, 1977916), (false, 1)] (by decide) (by decide)
  · intro q hqp hqd
    have hprod : 1977917 - 1 = ([2, 2, 17, 17, 29, 59] : List ℕ).prod := by norm_num
    rw [hprod] at hqd
    obtain ⟨r, hr, hqr⟩ := dvd_list_of_prime hqp [2, 2, 17, 17, 29, 59] hqd
    have hrp : r.Prime := by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> norm_num
    have heq : q = r := (Nat.prime_dvd_prime_iff_eq hqp hrp).mp hqr
    subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← Nat.cast_ofNat (R := ZMod 1977917) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 1977916) [(true, 3), (true, 27), (true, 2187), (true, 503488), (false, 433839), (false, 1652035), (false, 758360), (true, 581368), (false, 316547), (true, 206050), (true, 1842285), (true, 278138), (false, 457340), (false, 1086601), (false, 3387), (true, 790718), (true, 683381), (true, 935288), (true, 542817), (false, 1977916)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 1977917) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 1977916) [(true, 3), (true, 27), (true, 2187), (true, 503488), (false, 433839), (false, 1652035), (false, 758360), (true, 581368), (false, 316547), (true, 206050), (true, 1842285), (true, 278138), (false, 457340), (false, 1086601), (false, 3387), (true, 790718), (true, 683381), (true, 935288), (true, 542817), (false, 1977916)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 1977917) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 841) [(true, 3), (true, 27), (true, 2187), (false, 827135), (false, 707510), (false, 1143657), (true, 940920), (true, 877426), (false, 1861981), (false, 1210081), (true, 1671861), (true, 245550), (true, 1919933), (true, 1033985), (true, 556811), (false, 1977888), (false, 841)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 1977917) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 841) [(true, 3), (true, 27), (true, 2187), (false, 827135), (false, 707510), (false, 1143657), (true, 940920), (true, 877426), (false, 1861981), (false, 1210081), (true, 1671861), (true, 245550), (true, 1919933), (true, 1033985), (true, 556811), (false, 1977888), (false, 841)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 1977917) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 1706296) [(true, 3), (false, 9), (false, 81), (false, 6561), (false, 1510464), (true, 1824068), (false, 1759979), (true, 1774852), (false, 1758526), (false, 1778603), (true, 800870), (true, 1275590), (false, 383884), (true, 724362), (true, 1389603), (false, 1622600), (false, 1706296)] (by decide) (by decide) (by decide)
    · rw [← Nat.cast_ofNat (R := ZMod 1977917) (n := 3)]
      exact zmod_pow_ne_one_cert (target := 1780838) [(true, 3), (false, 9), (false, 81), (false, 6561), (false, 1510464), (false, 1926634), (true, 1905271), (false, 358760), (true, 1211894), (true, 1866666), (true, 897079), (true, 772772), (false, 1885427), (true, 1705142), (false, 918919), (false, 1780838)] (by decide) (by decide) (by decide)

private theorem forb7 : Forbidden 7 :=
  forbid_cert (target := 6) pr7 (by decide) [(true, 3), (true, 6)] (by decide) (by decide) (by decide)
private theorem forb67 : Forbidden 67 :=
  forbid_cert (target := 66) pr67 (by decide) [(true, 3), (false, 9), (false, 14), (false, 62), (false, 25), (true, 66)] (by decide) (by decide) (by decide)
private theorem forb149 : Forbidden 149 :=
  forbid_cert (target := 148) pr149 (by decide) [(true, 3), (false, 9), (false, 81), (true, 15), (false, 76), (true, 44), (false, 148)] (by decide) (by decide) (by decide)
private theorem forb151 : Forbidden 151 :=
  forbid_cert (target := 150) pr151 (by decide) [(true, 3), (false, 9), (false, 81), (true, 53), (false, 91), (true, 79), (true, 150)] (by decide) (by decide) (by decide)
private theorem forb521 : Forbidden 521 :=
  forbid_cert (target := 520) pr521 (by decide) [(true, 3), (false, 9), (false, 81), (false, 309), (false, 138), (false, 288), (true, 315), (false, 235), (false, 520)] (by decide) (by decide) (by decide)
private theorem forb1831 : Forbidden 1831 :=
  forbid_cert (target := 1830) pr1831 (by decide) [(true, 3), (true, 27), (true, 356), (false, 397), (false, 143), (true, 924), (false, 530), (false, 757), (true, 1669), (true, 1830)] (by decide) (by decide) (by decide)
private theorem forb2789 : Forbidden 2789 :=
  forbid_cert (target := 2788) pr2789 (by decide) [(true, 3), (false, 9), (true, 243), (false, 480), (true, 2317), (true, 1781), (true, 2604), (false, 757), (false, 1304), (true, 167), (false, 2788)] (by decide) (by decide) (by decide)
private theorem forb10601 : Forbidden 10601 :=
  forbid_cert (target := 10600) pr10601 (by decide) [(true, 3), (false, 9), (true, 243), (false, 6044), (false, 9491), (true, 7152), (false, 1279), (true, 9861), (true, 10246), (false, 9414), (true, 7709), (false, 10076), (false, 10600)] (by decide) (by decide) (by decide)
private theorem forb84449 : Forbidden 84449 :=
  forbid_cert (target := 84448) pr84449 (by decide) [(true, 3), (false, 9), (true, 243), (false, 59049), (false, 54089), (true, 75193), (false, 42250), (false, 63987), (true, 70355), (true, 50364), (true, 66996), (true, 83447), (false, 75065), (false, 63598), (false, 20749), (false, 84448)] (by decide) (by decide) (by decide)
private theorem forb1977917 : Forbidden 1977917 :=
  forbid_cert (target := 1977916) pr1977917 (by decide) [(true, 3), (true, 27), (true, 2187), (true, 503488), (false, 433839), (false, 1652035), (false, 758360), (true, 581368), (false, 316547), (true, 206050), (true, 1842285), (true, 278138), (false, 457340), (false, 1086601), (false, 3387), (true, 790718), (true, 683381), (true, 935288), (true, 542817), (false, 1977916)] (by decide) (by decide) (by decide)

private theorem pr29 : Nat.Prime 29 := by norm_num

private def geom (p e : ℕ) : ℕ := ∑ i ∈ range (e + 1), p ^ i

private theorem geom_eq (p e : ℕ) : geom p e = ∑ i ∈ range (e + 1), p ^ i := rfl

private theorem mul_geom (k : ℕ) : 28 * geom 29 (2*k) = 29^(2*k+1) - 1 := by
  have h := geom_sum_mul_of_one_le (x := 29) (by norm_num) (2*k+1)
  have hcomm : 28 * geom 29 (2*k) =
      (∑ i ∈ range (2*k+1), (29:ℕ)^i) * (29 - 1) := by
    rw [show (29:ℕ) - 1 = 28 by norm_num, mul_comm]
    rfl
  rw [hcomm]
  exact h

private theorem dvd_geom_of_cert {q k : ℕ} (hcop : Nat.Coprime q 28)
    (xs : List (Bool × ℕ)) (he : expOfBits 0 xs = 2 * k + 1)
    (hok : checkPowMod 29 q (1 % q) xs (1 % q) = true) :
    q ∣ geom 29 (2 * k) := by
  have h1 : (29 : ZMod q) ^ (2 * k + 1) = 1 := by
    rw [← Nat.cast_ofNat (R := ZMod q) (n := 29)]
    exact zmod_pow_eq_one_cert xs he hok
  have hmul : 28 * geom 29 (2 * k) + 1 = 29 ^ (2 * k + 1) := by
    have hge : 1 ≤ 29 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have := mul_geom k
    omega
  have hcast : ((28 * geom 29 (2 * k) : ℕ) : ZMod q) = 0 := by
    have h' : ((28 * geom 29 (2 * k) + 1 : ℕ) : ZMod q) = ((29 ^ (2 * k + 1) : ℕ) : ZMod q) :=
      congrArg (Nat.cast : ℕ → ZMod q) hmul
    push_cast at h'
    rw [h1] at h'
    exact add_right_cancel (b := (1 : ZMod q)) (by simpa using h')
  have hdvd28 : q ∣ 28 * geom 29 (2 * k) := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  exact hcop.dvd_of_dvd_mul_left hdvd28

private theorem seven_dvd_geom_of_dvd {k : ℕ} (h7 : 7 ∣ 2 * k + 1) :
    7 ∣ geom 29 (2 * k) := by
  rw [← ZMod.natCast_eq_zero_iff, geom_eq, Nat.cast_sum]
  have h29 : (29 : ZMod 7) = 1 := by decide
  have hsum : (∑ i ∈ range (2 * k + 1), ((29 ^ i : ℕ) : ZMod 7)) = ((2 * k + 1 : ℕ) : ZMod 7) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, h29, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  rw [hsum, ZMod.natCast_eq_zero_iff]
  exact h7

private theorem pow29_odd_mod12 (k : ℕ) : 29 ^ (2*k+1) % 12 = 5 := by
  have hsq : (29^2) % 12 = 1 := by norm_num
  have hpow : ((29^2)^k) % 12 = 1 := by
    rw [Nat.pow_mod, hsq]
    norm_num
  have heq : 29 ^ (2*k+1) = 29 * (29^2)^k := by
    rw [show 2*k+1 = 1 + 2*k by omega, pow_add, pow_mul]
    ring
  rw [heq, Nat.mul_mod, hpow]

private theorem pow29_even_mod12 (k : ℕ) : 29 ^ (2*k+2) % 12 = 1 := by
  have heq : 2*k+2 = 2*(k+1) := by omega
  rw [heq, pow_mul, Nat.pow_mod]
  norm_num

private theorem geom_odd (k : ℕ) : geom 29 (2*k) % 2 = 1 := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    have hstep : geom 29 (2*(k+1)) =
        geom 29 (2*k) + 29^(2*k+1) + 29^(2*k+2) := by
      rw [geom, geom]
      rw [show 2 * (k + 1) + 1 = 2*k+1+2 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hb : 29^(2*k+1) % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have hc : 29^(2*k+2) % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    rw [hstep]
    omega

private theorem geom_mod12 (k : ℕ) :
    geom 29 (2*k) % 12 = if k % 2 = 0 then 1 else 7 := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    have hstep : geom 29 (2*(k+1)) =
        geom 29 (2*k) + 29^(2*k+1) + 29^(2*k+2) := by
      rw [geom, geom]
      rw [show 2 * (k + 1) + 1 = 2*k+1+2 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hb : 29^(2*k+1) % 12 = 5 := pow29_odd_mod12 k
    have hc : 29^(2*k+2) % 12 = 1 := pow29_even_mod12 k
    rw [hstep]
    by_cases hk : k % 2 = 0
    · have hih : geom 29 (2*k) % 12 = 1 := by rw [ih, if_pos hk]
      rw [if_neg (by omega : ¬ (k+1) % 2 = 0)]
      omega
    · have hih : geom 29 (2*k) % 12 = 7 := by rw [ih, if_neg hk]
      rw [if_pos (by omega : (k+1) % 2 = 0)]
      omega

private theorem prod_mod12 {s : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ p ∈ s, f p % 12 = 1 ∨ f p % 12 = 11) :
    (∏ p ∈ s, f p) % 12 = 1 ∨ (∏ p ∈ s, f p) % 12 = 11 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa := h a (Finset.mem_insert_self a s)
    have hfs := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    rw [Nat.mul_mod]
    rcases hfa with hfa | hfa <;> rcases hfs with hfs | hfs <;> rw [hfa, hfs] <;> norm_num

private theorem pow_mod12_one_eleven (a e : ℕ)
    (h : a % 12 = 1 ∨ a % 12 = 11) :
    a ^ e % 12 = 1 ∨ a ^ e % 12 = 11 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases h with h | h <;> rcases ih with ih | ih <;> rw [h, ih] <;> norm_num

private theorem sigma_geom {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d = ∏ p ∈ n.primeFactors, geom p (n.factorization p) := by
  simpa [geom_eq, sigma_one_apply] using
    (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn)

private theorem geom_dvd_sigma {m : ℕ} (hm0 : m ≠ 0) (hm29 : 29 ∣ m) :
    geom 29 (2 * m.factorization 29) ∣ sigma 1 (m ^ 2) := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hfac : (m ^ 2).factorization 29 = 2 * m.factorization 29 := by
    simp [Nat.factorization_pow]
  have hmem : 29 ∈ (m ^ 2).primeFactors := by
    rw [Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0)]
    exact Nat.mem_primeFactors.mpr ⟨pr29, hm29, hm0⟩
  have hdvd : geom 29 ((m ^ 2).factorization 29) ∣
      ∏ p ∈ (m ^ 2).primeFactors, geom p ((m ^ 2).factorization p) :=
    Finset.dvd_prod_of_mem (fun p => geom p ((m ^ 2).factorization p)) hmem
  rw [hfac] at hdvd
  rwa [sigma_one_apply, sigma_geom hm2]

private theorem sigma_sq_eq {m k : ℕ} (hm0 : m ≠ 0) (hfk : m.factorization 29 = k) :
    sigma 1 (m ^ 2) = geom 29 (2 * k) * sigma 1 ((m / 29 ^ k) ^ 2) := by
  let u := m / 29 ^ k
  have hdvd : 29 ^ k ∣ m := by
    have := (pr29.pow_dvd_iff_le_factorization hm0).mpr (le_of_eq hfk.symm)
    exact this
  have hmu : 29 ^ k * u = m := Nat.mul_div_cancel' hdvd
  have hnotdvd : ¬ 29 ∣ u := by
    intro hdu
    have hd : 29 ^ (k+1) ∣ m := by
      have hmul : 29 ^ k * 29 ∣ 29 ^ k * u := Nat.mul_dvd_mul_left (29 ^ k) hdu
      have hpow : 29 ^ (k+1) = 29 ^ k * 29 := by rw [pow_succ]
      rw [hpow, ← hmu]
      exact hmul
    have hle := (pr29.pow_dvd_iff_le_factorization hm0).mp hd
    omega
  have hcop : Nat.Coprime (29 ^ k) u := by
    have hcu : Nat.Coprime 29 u := pr29.coprime_iff_not_dvd.mpr hnotdvd
    exact hcu.pow_left k
  have hmsq : m ^ 2 = (29 ^ k) ^ 2 * u ^ 2 := by
    rw [← hmu]
    ring
  have hcop2 : Nat.Coprime ((29 ^ k) ^ 2) (u ^ 2) := hcop.pow 2 2
  have hsig : sigma 1 (m ^ 2) =
      sigma 1 ((29 ^ k) ^ 2) * sigma 1 (u ^ 2) := by
    rw [hmsq]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop2
  have hpow : (29 ^ k) ^ 2 = 29 ^ (2 * k) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hsig, hpow, sigma_one_apply_prime_pow pr29]
  rfl

private theorem factorization_29_not_dvd_div {m k : ℕ} (hm0 : m ≠ 0)
    (hfk : m.factorization 29 = k) : ¬ 29 ∣ m / 29 ^ k := by
  intro hdu
  have hdvd : 29 ^ k ∣ m := (pr29.pow_dvd_iff_le_factorization hm0).mpr (le_of_eq hfk.symm)
  have hmu : 29 ^ k * (m / 29 ^ k) = m := Nat.mul_div_cancel' hdvd
  have hd : 29 ^ (k+1) ∣ m := by
    have hmul : 29 ^ k * 29 ∣ 29 ^ k * (m / 29 ^ k) := Nat.mul_dvd_mul_left (29 ^ k) hdu
    have hpow : 29 ^ (k+1) = 29 ^ k * 29 := by rw [pow_succ]
    rw [hpow, ← hmu]
    exact hmul
  have hle := (pr29.pow_dvd_iff_le_factorization hm0).mp hd
  omega

private theorem u_ne_one {m k : ℕ} (hm0 : m ≠ 0) (hfk : m.factorization 29 = k)
    (hhex : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1493) :
    m / 29 ^ k ≠ 1 := by
  intro hu1
  have hdvd : 29 ^ k ∣ m := (pr29.pow_dvd_iff_le_factorization hm0).mpr (le_of_eq hfk.symm)
  have hmu : 29 ^ k * (m / 29 ^ k) = m := Nat.mul_div_cancel' hdvd
  have hm29k : m = 29 ^ k := by rw [← hmu, hu1, mul_one]
  rcases hhex with ⟨q, hq, hqdiv, hqne, hqle⟩
  have hq29 : q ∣ 29 := by
    rw [hm29k] at hqdiv
    exact hq.dvd_of_dvd_pow hqdiv
  rcases (Nat.dvd_prime pr29).mp hq29 with h | h
  · exact (hq.ne_one h).elim
  · exact hqne h

private theorem banned_contra {m q : ℕ} (hm0 : m ≠ 0) (hm29 : 29 ∣ m)
    (hforb : Forbidden q)
    (avoidF : ∀ q, Forbidden q → ¬ q ∣ sigma 1 (m ^ 2))
    (hdiv : q ∣ geom 29 (2 * m.factorization 29)) : False := by
  have hg : geom 29 (2 * m.factorization 29) ∣ sigma 1 (m ^ 2) :=
    geom_dvd_sigma hm0 hm29
  exact avoidF q hforb (dvd_trans hdiv hg)

private theorem fundamental_pack {m k : ℕ} (hm0 : m ≠ 0) (hm29 : 29 ∣ m)
    (hfk : m.factorization 29 = k)
    (hhex : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1493)
    (h26 : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) :
    let u := m / 29 ^ k
    let y := 29 ^ (2 * k)
    let n := u ^ 2
    let s := sigma 1 n
    ¬ 29 ∣ u ∧ u ≠ 1 ∧ y * (377 * s - 378 * n) = 13 * s - 14 ∧
      0 < 377 * s - 378 * n ∧ y + 14 ≤ 13 * s := by
  let u := m / 29 ^ k
  let y := 29 ^ (2 * k)
  let n := u ^ 2
  let s := sigma 1 n
  have hdvd : 29 ^ k ∣ m := (pr29.pow_dvd_iff_le_factorization hm0).mpr (le_of_eq hfk.symm)
  have hmu : 29 ^ k * u = m := Nat.mul_div_cancel' hdvd
  have hnot29 : ¬ 29 ∣ u := factorization_29_not_dvd_div hm0 hfk
  have hune1 : u ≠ 1 := u_ne_one hm0 hfk hhex
  have hsig : sigma 1 (m ^ 2) = geom 29 (2 * k) * s := by
    have h := sigma_sq_eq hm0 hfk
    simpa [s, n, u] using h
  have hmsq : m ^ 2 = y * n := by
    rw [← hmu]
    dsimp [y, n, u]
    rw [mul_pow]
    congr 1
    rw [← pow_mul]
    congr 1
    omega
  have hle : m ^ 2 ≤ sigma 1 (m ^ 2) := by
    by_contra hlt
    have hsub : sigma 1 (m ^ 2) - m ^ 2 = 0 := by omega
    rw [hsub] at h26
    have hm29le : 29 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hm29
    have hm2ge : 841 ≤ m ^ 2 := by
      have hsq : 29 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm29le 2
      norm_num at hsq ⊢
      omega
    omega
  have hm2pos : 1 ≤ m ^ 2 := by
    have hm29le : 29 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hm29
    have hsq : 29 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm29le 2
    norm_num at hsq ⊢
    omega
  have h26lin : 26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2 := by
    have hsub := Nat.sub_add_cancel hle
    have hcalc : 26 * sigma 1 (m ^ 2) =
        26 * (sigma 1 (m ^ 2) - m ^ 2) + 26 * m ^ 2 := by
      calc 26 * sigma 1 (m ^ 2)
          = 26 * ((sigma 1 (m ^ 2) - m ^ 2) + m ^ 2) := by rw [hsub]
        _ = 26 * (sigma 1 (m ^ 2) - m ^ 2) + 26 * m ^ 2 := by ring
    rw [hcalc, h26]
    omega
  have hG1 : 28 * geom 29 (2 * k) + 1 = 29 * y := by
    have hmul := mul_geom k
    have hy : 29 ^ (2 * k + 1) = 29 * y := by
      dsimp [y]
      rw [pow_succ, Nat.mul_comm]
    have hposy : 1 ≤ 29 * y := by
      have : 0 < 29 * y := Nat.mul_pos (by norm_num) (pow_pos (by norm_num) _)
      omega
    omega
  have hArel : 28 * (geom 29 (2 * k) * s) + s = 29 * y * s := by
    calc 28 * (geom 29 (2 * k) * s) + s
        = (28 * geom 29 (2 * k) + 1) * s := by ring
      _ = (29 * y) * s := by rw [hG1]
      _ = 29 * y * s := by ring
  set A := geom 29 (2 * k) * s with hAdef
  set P := y * s with hPdef
  set Q := y * n with hQdef
  have hAr : 28 * A + s = 29 * P := by
    rw [hAdef, hPdef]
    calc 28 * (geom 29 (2*k) * s) + s = 29 * y * s := hArel
      _ = 29 * (y * s) := by ring
  have hBr : 26 * A + 1 = 27 * Q := by
    rw [← hsig, ← hmsq]
    exact h26lin
  have hlin : 377 * P + 14 = 378 * Q + 13 * s := by linarith
  have hpos : 378 * n ≤ 377 * s := by
    by_contra hnot
    have hlt : 377 * s < 378 * n := Nat.lt_of_not_ge hnot
    have hypos : 0 < y := pow_pos (by norm_num) _
    have hlt2 : 377 * P < 378 * Q := by
      have hm := (Nat.mul_lt_mul_left hypos).mpr hlt
      calc 377 * P = y * (377 * s) := by dsimp [P]; ring
        _ < y * (378 * n) := hm
        _ = 378 * Q := by dsimp [Q]; ring
    have hle13 : 13 * s ≤ 13 := by linarith
    have hs1 : s = 1 := by
      have hsge : 1 ≤ s := by
        have hu0 : u ≠ 0 := by
          intro hu0
          have : m = 0 := by rw [← hmu, hu0, mul_zero]
          exact hm0 this
        have hn0 : n ≠ 0 := pow_ne_zero 2 hu0
        exact sigma_pos 1 n hn0
      linarith
    have hn1 : n = 1 := (sigma_eq_one_iff 1 n).mp hs1
    have hu1 : u = 1 := (Nat.pow_eq_one.mp hn1).resolve_right (by norm_num)
    exact hune1 hu1
  have hu0 : u ≠ 0 := by
    intro h0
    have : m = 0 := by rw [← hmu, h0, mul_zero]
    exact hm0 this
  have hn0 : n ≠ 0 := pow_ne_zero 2 hu0
  have hsge : 1 ≤ s := sigma_pos 1 n hn0
  have hs2 : 2 ≤ s := by
    by_contra h
    have hs1 : s = 1 := by omega
    have hn1 : n = 1 := (sigma_eq_one_iff 1 n).mp hs1
    have hu1 : u = 1 := (Nat.pow_eq_one.mp hn1).resolve_right (by norm_num)
    exact hune1 hu1
  have h14 : 14 ≤ 13 * s := by omega
  have hleY : 378 * (y * n) ≤ 377 * (y * s) := by
    have hm := Nat.mul_le_mul_left y hpos
    ring_nf at hm ⊢
    exact hm
  have hleft : y * (377 * s - 378 * n) = 377 * (y * s) - 378 * (y * n) := by
    rw [Nat.mul_sub_left_distrib]
    ring_nf
  have hEq : y * (377 * s - 378 * n) = 13 * s - 14 := by
    rw [hleft]
    omega
  have hdpos : 0 < 377 * s - 378 * n := by
    by_contra hnot
    have hzero : 377 * s - 378 * n = 0 := by omega
    rw [hzero, mul_zero] at hEq
    have hs14 : 13 * s = 14 := by omega
    omega
  have hy14 : y + 14 ≤ 13 * s := by
    have hyle : y ≤ 13 * s - 14 := by
      have hm := Nat.mul_le_mul_left y hdpos
      have hmy : y * 1 ≤ 13 * s - 14 := by
        calc y * 1 = y := mul_one y
          _ ≤ y * (377 * s - 378 * n) := by simpa using hm
          _ = 13 * s - 14 := hEq
      simpa using hmy
    omega
  dsimp only
  exact ⟨hnot29, hune1, hEq, hdpos, hy14⟩

private theorem factorization_even {m : ℕ} (hm0 : m ≠ 0) (hm29 : 29 ∣ m)
    (h3s : ¬ 3 ∣ sigma 1 (m ^ 2))
    (hEuler : ∀ q : ℕ, q.Prime → 3 < q →
      (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) :
    m.factorization 29 % 2 = 0 := by
  let G := geom 29 (2 * m.factorization 29)
  have hGdvd : G ∣ sigma 1 (m ^ 2) := geom_dvd_sigma hm0 hm29
  have hGne : G ≠ 0 := by
    intro h0
    have h1 : 1 ≤ G := by
      have hmem0 : (0 : ℕ) ∈ Finset.range (2 * m.factorization 29 + 1) := by simp
      have hle := Finset.single_le_sum (f := fun i : ℕ => (29 : ℕ) ^ i)
        (fun i _ => Nat.zero_le _) hmem0
      simpa [G, geom] using hle
    omega
  have hqmod : ∀ q ∈ G.primeFactors, q % 12 = 1 ∨ q % 12 = 11 := by
    intro q hqmem
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqG : q ∣ G := Nat.dvd_of_mem_primeFactors hqmem
    have hqSig : q ∣ sigma 1 (m ^ 2) := dvd_trans hqG hGdvd
    have hqne3 : q ≠ 3 := by
      intro h3q
      subst q
      exact h3s hqSig
    have hqne2 : q ≠ 2 := by
      intro h2q
      subst q
      have hmod : G % 2 = 1 := geom_odd (m.factorization 29)
      have hdvd2 : 2 ∣ G := hqG
      have hmod0 : G % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd2
      omega
    have hqgt : 3 < q := by
      have h2le : 2 ≤ q := hqprime.two_le
      omega
    have hpow : (3 : ZMod q) ^ ((q - 1) / 2) = 1 := by
      by_contra hne
      exact hEuler q hqprime hqgt hne hqSig
    exact prime_mod12_of_three_qr hqprime hqgt hpow
  have hprod : (∏ p ∈ G.primeFactors, p ^ G.factorization p) % 12 = 1 ∨
      (∏ p ∈ G.primeFactors, p ^ G.factorization p) % 12 = 11 := by
    refine prod_mod12 ?_
    intro p hp
    exact pow_mod12_one_eleven p (G.factorization p) (hqmod p hp)
  have hGmod : G % 12 = 1 ∨ G % 12 = 11 := by
    have hfac := Nat.prod_primeFactors_pow_factorization (n := G) hGne
    rw [hfac]
    exact hprod
  have hgeom := geom_mod12 (m.factorization 29)
  by_cases hkm : m.factorization 29 % 2 = 0
  · exact hkm
  · exfalso
    rw [if_neg hkm] at hgeom
    rcases hGmod with h | h
    · have h' : geom 29 (2 * m.factorization 29) % 12 = 1 := h
      rw [hgeom] at h'
      norm_num at h'
    · have h' : geom 29 (2 * m.factorization 29) % 12 = 11 := h
      rw [hgeom] at h'
      norm_num at h'

private theorem small_k_contra {m : ℕ} (hm0 : m ≠ 0) (hm29 : 29 ∣ m)
    (h3s : ¬ 3 ∣ sigma 1 (m ^ 2))
    (hEuler : ∀ q : ℕ, q.Prime → 3 < q →
      (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (h8 : 8 ≤ m.factorization 29) (h36 : m.factorization 29 < 36)
    (heven : m.factorization 29 % 2 = 0) : False := by
  have avoidF : ∀ q, Forbidden q → ¬ q ∣ sigma 1 (m ^ 2) := by
    intro q hq
    rcases hq with rfl | ⟨hqp, hq3, hqbad⟩
    · exact h3s
    · exact hEuler q hqp hq3 hqbad
  obtain ⟨j, hj, hj4, hj17⟩ : ∃ j : ℕ, m.factorization 29 = 2 * j ∧ 4 ≤ j ∧ j ≤ 17 :=
    ⟨m.factorization 29 / 2, by omega, by omega, by omega⟩
  have hk_eq : ∀ n, j = n → m.factorization 29 = 2 * n := fun _ h => by rw [hj, h]
  interval_cases j
  · have hk : m.factorization 29 = 8 := hk_eq 4 rfl
    have hdiv : 1977917 ∣ geom 29 (2 * m.factorization 29) := by
      rw [hk]; exact dvd_geom_of_cert (by decide) [(true, 29), (false, 841), (false, 707281), (false, 1534906), (true, 1)] (by decide) (by decide)
    exact banned_contra hm0 hm29 forb1977917 avoidF hdiv
  · have hk : m.factorization 29 = 10 := hk_eq 5 rfl
    have hdiv : 7 ∣ geom 29 (2 * m.factorization 29) := by
      rw [hk]; exact seven_dvd_geom_of_dvd (by decide)
    exact banned_contra hm0 hm29 forb7 avoidF hdiv
  · have hk : m.factorization 29 = 12 := hk_eq 6 rfl
    have hdiv : 151 ∣ geom 29 (2 * m.factorization 29) := by
      rw [hk]; exact dvd_geom_of_cert (by decide) [(true, 29), (true, 78), (false, 44), (false, 124), (true, 1)] (by decide) (by decide)
    exact banned_contra hm0 hm29 forb151 avoidF hdiv
  · have hk : m.factorization 29 = 14 := hk_eq 7 rfl
    have hdiv : 84449 ∣ geom 29 (2 * m.factorization 29) := by
      rw [hk]; exact dvd_geom_of_cert (by decide) [(true, 29), (true, 24389), (true, 70222), (false, 67725), (true, 1)] (by decide) (by decide)
    exact banned_contra hm0 hm29 forb84449 avoidF hdiv
  · have hk : m.factorization 29 = 16 := hk_eq 8 rfl
    have hdiv : 67 ∣ geom 29 (2 * m.factorization 29) := by
      rw [hk]; exact dvd_geom_of_cert (by decide) [(true, 29), (false, 37), (false, 29), (false, 37), (false, 29), (true, 1)] (by decide) (by decide)
    exact banned_contra hm0 hm29 forb67 avoidF hdiv
  · have hk : m.factorization 29 = 18 := hk_eq 9 rfl
    have hdiv : 149 ∣ geom 29 (2 * m.factorization 29) := by
      rw [hk]; exact dvd_geom_of_cert (by decide) [(true, 29), (false, 96), (false, 127), (true, 30), (false, 6), (true, 1)] (by decide) (by decide)
    exact banned_contra hm0 hm29 forb149 avoidF hdiv
  · have hk : m.factorization 29 = 20 := hk_eq 10 rfl
    have hdiv : 2789 ∣ geom 29 (2 * m.factorization 29) := by
      rw [hk]; exact dvd_geom_of_cert (by decide) [(true, 29), (false, 841), (true, 843), (false, 2243), (false, 2482), (true, 1)] (by decide) (by decide)
    exact banned_contra hm0 hm29 forb2789 avoidF hdiv
  · have hk : m.factorization 29 = 22 := hk_eq 11 rfl
    have hdiv : 67 ∣ geom 29 (2 * m.factorization 29) := by
      rw [hk]; exact dvd_geom_of_cert (by decide) [(true, 29), (false, 37), (true, 37), (true, 37), (false, 29), (true, 1)] (by decide) (by decide)
    exact banned_contra hm0 hm29 forb67 avoidF hdiv
  · have hk : m.factorization 29 = 24 := hk_eq 12 rfl
    have hdiv : 7 ∣ geom 29 (2 * m.factorization 29) := by
      rw [hk]; exact seven_dvd_geom_of_dvd (by decide)
    exact banned_contra hm0 hm29 forb7 avoidF hdiv
  · have hk : m.factorization 29 = 26 := hk_eq 13 rfl
    have hdiv : 10601 ∣ geom 29 (2 * m.factorization 29) := by
      rw [hk]; exact dvd_geom_of_cert (by decide) [(true, 29), (true, 3187), (false, 1211), (true, 8498), (false, 1992), (true, 1)] (by decide) (by decide)
    exact banned_contra hm0 hm29 forb10601 avoidF hdiv
  · have hk : m.factorization 29 = 28 := hk_eq 14 rfl
    have hdiv : 67 ∣ geom 29 (2 * m.factorization 29) := by
      rw [hk]; exact dvd_geom_of_cert (by decide) [(true, 29), (true, 1), (true, 29), (false, 37), (false, 29), (true, 1)] (by decide) (by decide)
    exact banned_contra hm0 hm29 forb67 avoidF hdiv
  · have hk : m.factorization 29 = 30 := hk_eq 15 rfl
    have hdiv : 1831 ∣ geom 29 (2 * m.factorization 29) := by
      rw [hk]; exact dvd_geom_of_cert (by decide) [(true, 29), (true, 586), (true, 1506), (true, 1693), (false, 734), (true, 1)] (by decide) (by decide)
    exact banned_contra hm0 hm29 forb1831 avoidF hdiv
  · have hk : m.factorization 29 = 32 := hk_eq 16 rfl
    have hdiv : 521 ∣ geom 29 (2 * m.factorization 29) := by
      rw [hk]; exact dvd_geom_of_cert (by decide) [(true, 29), (false, 320), (false, 284), (false, 422), (false, 423), (false, 226), (true, 1)] (by decide) (by decide)
    exact banned_contra hm0 hm29 forb521 avoidF hdiv
  · have hk : m.factorization 29 = 34 := hk_eq 17 rfl
    have hdiv : 67 ∣ geom 29 (2 * m.factorization 29) := by
      rw [hk]; exact dvd_geom_of_cert (by decide) [(true, 29), (false, 37), (false, 29), (false, 37), (true, 37), (false, 29), (true, 1)] (by decide) (by decide)
    exact banned_contra hm0 hm29 forb67 avoidF hdiv
end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 m hodd hcard h29 h841 hmin hex h3p h7p hEuler
    h3s h5s h7s h17s h19s h29s h31s h41s h43s h53s h67s h13 h4 h26 h8dvd
  have hm0 : m ≠ 0 := hodd.pos.ne'
  have heven : m.factorization 29 % 2 = 0 := factorization_even hm0 h29 h3s hEuler
  have hk8 : 8 ≤ m.factorization 29 :=
    (pr29.pow_dvd_iff_le_factorization hm0).mp h8dvd
  have hk36 : 36 ≤ m.factorization 29 :=
    Nat.le_of_not_lt fun hlt => small_k_contra hm0 h29 h3s hEuler hk8 hlt heven
  have hpack := fundamental_pack (k := m.factorization 29) hm0 h29 rfl hex h26
  have hmod : m.factorization 29 % 6 = 0 ∨ m.factorization 29 % 6 = 2 ∨
      m.factorization 29 % 6 = 4 := by
    have h6 : ∀ n : ℕ, n % 2 = 0 → n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 4 := fun n hn => by omega
    exact h6 _ heven
  rcases hmod with h0m | h2m | h4m
  · exact h1 m hodd hcard h29 h841 hmin hex h3p h7p hEuler
      h3s h5s h7s h17s h19s h29s h31s h41s h43s h53s h67s h13 h4 h26 h8dvd
      hk36 h0m hpack
  · exact h2 m hodd hcard h29 h841 hmin hex h3p h7p hEuler
      h3s h5s h7s h17s h19s h29s h31s h41s h43s h53s h67s h13 h4 h26 h8dvd
      hk36 h2m hpack
  · exact h3 m hodd hcard h29 h841 hmin hex h3p h7p hEuler
      h3s h5s h7s h17s h19s h29s h31s h41s h43s h53s h67s h13 h4 h26 h8dvd
      hk36 h4m hpack

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
