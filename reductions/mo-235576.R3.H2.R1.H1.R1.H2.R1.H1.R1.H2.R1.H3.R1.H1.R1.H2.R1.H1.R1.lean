import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly
-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)

/-!
Splitting the band `61 <= p1 <= 67` into the subcases `61 | m` and `67 | m`.

The Euler and abundancy obstructions exclude all small exponents of `61` and
`67` in the cofactor `m`: every valid exponent of `61` in `m` is at least `9`
and every valid exponent of `67` in `m` is at least `3`. The two surviving
cases are stated as `H1` (with `61 | m`) and `H2` (with all primes at least
`67`, hence `67 | m`). Large prime certificates are checked with Lucas
certificates.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1

open Finset ArithmeticFunction

section
open Classical

private def binaryPow (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let y := binaryPow a p k (n/2)
    (y*y*(if n%2 = 0 then 1 else a))%p

private theorem binaryPow_val {a p k n : ℕ} (lt : n < 2^k) :
    ((binaryPow a p k n : ℕ) : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing n with
  | zero => simp at lt; simp [binaryPow, lt]
  | succ k ih =>
    rw [pow_succ] at lt
    rw [binaryPow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih (by omega), ← pow_add]
    split
    · rw [Nat.cast_one, mul_one]
      congr 1
      omega
    · rw [← pow_succ]
      congr 1
      omega

private theorem binaryPow_test {a p k n : ℕ} (lt : n < 2^k) :
    (a : ZMod p)^n = 1 ↔ binaryPow a p k n % p = 1 % p := by
  rw [← binaryPow_val lt, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  rfl

private theorem primeMember {q : ℕ} {s : List {n : ℕ // n.Prime}}
    (hq : q.Prime) (dvd : q ∣ (s.map Subtype.val).prod) : q ∈ s.map Subtype.val := by
  induction s with
  | nil => exact (hq.not_dvd_one (by simpa using dvd)).elim
  | cons p s ih =>
    rw [List.map_cons, List.prod_cons, hq.dvd_mul] at dvd
    rcases dvd with h | h
    · exact List.mem_cons.mpr (.inl (((Nat.dvd_prime p.2).mp h).resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (.inr (ih h))

private theorem certify {p : ℕ} (a k : ℕ) (s : List {n : ℕ // n.Prime})
    (ok : (decide (p-1 < 2^k ∧ (s.map Subtype.val).prod = p-1 ∧ binaryPow a p k (p-1) % p = 1 % p)
      && (s.map Subtype.val).all (fun q => binaryPow a p k ((p-1)/q) % p != 1 % p)) = true) :
    Nat.Prime p := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at ok
  obtain ⟨⟨lt, prod, pow⟩, all⟩ := ok
  refine lucas_primality p (a : ZMod p) ((binaryPow_test lt).mpr pow) ?_
  intro q hq dvd
  rw [ne_eq, binaryPow_test ((Nat.div_le_self (p-1) q).trans_lt lt)]
  exact all q (primeMember hq (by rw [prod]; exact dvd))

private theorem pr2 : Nat.Prime 2 := by norm_num
private theorem pr3 : Nat.Prime 3 := by norm_num
private theorem pr5 : Nat.Prime 5 := by norm_num
private theorem pr7 : Nat.Prime 7 := by norm_num
private theorem pr13 : Nat.Prime 13 := by norm_num
private theorem pr31 : Nat.Prime 31 := by norm_num
private theorem pr61 : Nat.Prime 61 := by norm_num
private theorem pr67 : Nat.Prime 67 := by norm_num
private theorem pr97 : Nat.Prime 97 := by norm_num
private theorem pr103 : Nat.Prime 103 := by norm_num
private theorem pr199 : Nat.Prime 199 := by norm_num
private theorem pr523 : Nat.Prime 523 := by norm_num
private theorem pr761 : Nat.Prime 761 := by norm_num
private theorem pr2399 : Nat.Prime 2399 := by norm_num
private theorem pr187123 : Nat.Prime 187123 :=
  certify 2 18 [⟨2,pr2⟩,⟨3,pr3⟩,⟨13,pr13⟩,⟨2399,pr2399⟩] (by decide +kernel)
private theorem pr52379047267 : Nat.Prime 52379047267 :=
  certify 2 36 [⟨2,pr2⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨13,pr13⟩,⟨31,pr31⟩,⟨61,pr61⟩,⟨97,pr97⟩,⟨523,pr523⟩] (by decide +kernel)

private def Forbidden (q : ℕ) : Prop :=
  q = 3 ∨ (q.Prime ∧ 3 < q ∧ (3 : ZMod q) ^ ((q-1)/2) ≠ 1)

private theorem forbid {q : ℕ} (k : ℕ) (hp : q.Prime)
    (ok : 3 < q ∧ (q-1)/2 < 2^k ∧ binaryPow 3 q k ((q-1)/2) % q ≠ 1 % q) : Forbidden q := by
  refine Or.inr ⟨hp, ok.1, ?_⟩
  rw [ne_eq, ← Nat.cast_ofNat (R := ZMod q) (n := 3), binaryPow_test ok.2.1]
  exact ok.2.2

private theorem forbidden5 : Forbidden 5 := forbid 3 pr5 (by decide +kernel)
private theorem forbidden103 : Forbidden 103 := forbid 7 pr103 (by decide +kernel)
private theorem forbidden199 : Forbidden 199 := forbid 8 pr199 (by decide +kernel)
private theorem forbidden761 : Forbidden 761 := forbid 10 pr761 (by decide +kernel)
private theorem forbidden187123 : Forbidden 187123 := forbid 18 pr187123 (by decide +kernel)
private theorem forbidden52379047267 : Forbidden 52379047267 :=
  forbid 36 pr52379047267 (by decide +kernel)

private def geom (p e : ℕ) : ℕ :=
  if 1 < p then (p^(e+1)-1)/(p-1) else ∑ i ∈ range (e+1), p^i

private theorem geom_eq (p e : ℕ) : geom p e = ∑ i ∈ range (e+1), p^i := by
  unfold geom
  split
  next h =>
    rw [← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (show 0 < p-1 by omega)]
  next => rfl

private theorem sigma_geom {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d = ∏ p ∈ n.primeFactors, geom p (n.factorization p) := by
  simpa [geom_eq, sigma_one_apply] using
    (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn)

private theorem geom_dvd_sigma {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    geom p (n.factorization p) ∣ sigma 1 n := by
  rw [sigma_one_apply, sigma_geom hn]
  exact Finset.dvd_prod_of_mem (fun q => geom q (n.factorization q)) hp

private theorem exp_obstruction {m p e q : ℕ} (hm0 : m ≠ 0)
    (hfac : (m ^ 2).factorization p = e) (hmem : p ∈ (m ^ 2).primeFactors)
    (hqe : q ∣ geom p e) (hqf : Forbidden q)
    (avoid : ∀ r, Forbidden r → ¬ r ∣ sigma 1 (m ^ 2)) : False := by
  have h1 : geom p ((m ^ 2).factorization p) ∣ sigma 1 (m ^ 2) :=
    geom_dvd_sigma (pow_ne_zero 2 hm0) hmem
  rw [hfac] at h1
  exact avoid q hqf (hqe.trans h1)

private theorem dvd_geom61_2 : 3 ∣ geom 61 2 := by norm_num [geom_eq]
private theorem dvd_geom61_4 : 5 ∣ geom 61 4 := by norm_num [geom_eq]
private theorem dvd_geom61_6 : 52379047267 ∣ geom 61 6 := by norm_num [geom_eq]
private theorem dvd_geom61_8 : 3 ∣ geom 61 8 := by norm_num [geom_eq]
private theorem dvd_geom61_10 : 199 ∣ geom 61 10 := by norm_num [geom_eq]
private theorem dvd_geom61_12 : 187123 ∣ geom 61 12 := by norm_num [geom_eq]
private theorem dvd_geom61_14 : 3 ∣ geom 61 14 := by norm_num [geom_eq]
private theorem dvd_geom61_16 : 103 ∣ geom 61 16 := by norm_num [geom_eq]
private theorem dvd_geom67_4 : 761 ∣ geom 67 4 := by norm_num [geom_eq]

/-- Subcase `61 ∣ m`, with all small exponents of `61` already excluded. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 61 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 67) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    61 ∣ m → 61 ^ 9 ∣ m → False

/-- Subcase where `61` does not divide `m`: all primes are at least `67`, and
all small exponents of `67` are already excluded. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 61 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 67) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    (∀ p : ℕ, p.Prime → p ∣ m → 67 ≤ p) → 67 ∣ m → 67 ^ 3 ∣ m → False

theorem main : H1 → H2 →
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hodd hc6 hlb hle hm3 hm7 hr29 hr83 he hn3 hn5 hn7 hn17 hn19 hn29
    hn31 hn41 hn43 hn53 hn67 h13 h4d heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have mem_sq : ∀ p : ℕ, p.Prime → p ∣ m → p ∈ (m ^ 2).primeFactors := by
    intro p hp hpd
    exact Nat.mem_primeFactors.mpr ⟨hp, by rw [pow_two]; exact dvd_mul_of_dvd_left hpd m,
      pow_ne_zero 2 hm0⟩
  have fac_sq : ∀ p : ℕ, (m ^ 2).factorization p = 2 * m.factorization p := by
    intro p
    simp [Nat.factorization_pow]
  have avoid : ∀ q : ℕ, Forbidden q → ¬ q ∣ sigma 1 (m ^ 2) := by
    intro q hq
    rcases hq with rfl | ⟨qp, hgt, htest⟩
    · exact hn3
    · exact he q qp hgt htest
  by_cases h61 : 61 ∣ m
  · have h61pow : 61 ^ 9 ∣ m := by
      rw [Nat.Prime.pow_dvd_iff_le_factorization pr61 hm0]
      have hsmall : ∀ k : ℕ, m.factorization 61 = k → k < 9 → False := by
        intro k hk hk9
        have hpos : 0 < m.factorization 61 := pr61.factorization_pos_of_dvd hm0 h61
        have hmem61 : 61 ∈ (m ^ 2).primeFactors := mem_sq 61 pr61 h61
        have hfac61 : (m ^ 2).factorization 61 = 2 * m.factorization 61 := fac_sq 61
        interval_cases k
        · omega
        · have h2 : (m ^ 2).factorization 61 = 2 := by omega
          exact exp_obstruction hm0 h2 hmem61 dvd_geom61_2 (Or.inl rfl) avoid
        · have h4 : (m ^ 2).factorization 61 = 4 := by omega
          exact exp_obstruction hm0 h4 hmem61 dvd_geom61_4 forbidden5 avoid
        · have h6 : (m ^ 2).factorization 61 = 6 := by omega
          exact exp_obstruction hm0 h6 hmem61 dvd_geom61_6 forbidden52379047267 avoid
        · have h8 : (m ^ 2).factorization 61 = 8 := by omega
          exact exp_obstruction hm0 h8 hmem61 dvd_geom61_8 (Or.inl rfl) avoid
        · have h10 : (m ^ 2).factorization 61 = 10 := by omega
          exact exp_obstruction hm0 h10 hmem61 dvd_geom61_10 forbidden199 avoid
        · have h12 : (m ^ 2).factorization 61 = 12 := by omega
          exact exp_obstruction hm0 h12 hmem61 dvd_geom61_12 forbidden187123 avoid
        · have h14 : (m ^ 2).factorization 61 = 14 := by omega
          exact exp_obstruction hm0 h14 hmem61 dvd_geom61_14 (Or.inl rfl) avoid
        · have h16 : (m ^ 2).factorization 61 = 16 := by omega
          exact exp_obstruction hm0 h16 hmem61 dvd_geom61_16 forbidden103 avoid
      by_contra hlt
      exact hsmall (m.factorization 61) rfl (by omega)
    exact h1 m hodd hc6 hlb hle hm3 hm7 hr29 hr83 he hn3 hn5 hn7 hn17 hn19 hn29
      hn31 hn41 hn43 hn53 hn67 h13 h4d heq h61 h61pow
  · have hlb67 : ∀ p : ℕ, p.Prime → p ∣ m → 67 ≤ p := by
      intro p hp hpd
      have hlo := hlb p hp hpd
      by_contra hnot
      have hle66 : p ≤ 66 := by omega
      interval_cases p
      · exact h61 hpd
      all_goals revert hp; decide
    obtain ⟨q, hqp, hqd, hqle⟩ := hle
    have hq67 : 67 ≤ q := hlb67 q hqp hqd
    have hqeq : q = 67 := by omega
    subst q
    have h67pow : 67 ^ 3 ∣ m := by
      rw [Nat.Prime.pow_dvd_iff_le_factorization pr67 hm0]
      have hsq : 67 ^ 2 ∣ m := hm3 67 pr67 hqd (by decide)
      have h2le : 2 ≤ m.factorization 67 :=
        (Nat.Prime.pow_dvd_iff_le_factorization pr67 hm0).mp hsq
      have hge : 3 ≤ m.factorization 67 := by
        by_contra hlt3
        have hv2 : m.factorization 67 = 2 := by omega
        have hmem67 : 67 ∈ (m ^ 2).primeFactors := mem_sq 67 pr67 hqd
        have hfac67 : (m ^ 2).factorization 67 = 2 * m.factorization 67 := fac_sq 67
        have h4 : (m ^ 2).factorization 67 = 4 := by omega
        exact exp_obstruction hm0 h4 hmem67 dvd_geom67_4 forbidden761 avoid
      exact hge
    exact h2 m hodd hc6 hlb ⟨67, pr67, hqd, by decide⟩ hm3 hm7 hr29 hr83 he hn3 hn5
      hn7 hn17 hn19 hn29 hn31 hn41 hn43 hn53 hn67 h13 h4d heq hlb67 hqd h67pow

end

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
