import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @Qwert-ly
-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)

/-!
# `p1 = 43` (5 prime factors): branches after `43^12 ∣ m^2`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2` into four
self-contained branches: `43^12 ∣ m^2` with `71 ∥ m` and `35729 ∣ m` (`H1`),
`71 ∥ m` without `35729` (`H2`), `71^4 ∣ m` (`H3`), and all remaining prime
factors at least `73` (`H4`).

The abundancy model, Lucas primality certificates, forbidden factors and the
exponent exclusions for `43^4, 43^6, 43^8, 43^10` and `71^4, 71^6` are
extracted from the existing certificate proof.  No tree sweeps are used here.
-/

section
namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Classical
open Finset ArithmeticFunction

private def primeRatio (p e : ℕ) : ℚ :=
  ((p : ℚ) - ((p : ℚ) ^ e)⁻¹) / ((p : ℚ) - 1)

private def primeLimit (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem primeRatio_nonneg {p e : ℕ} (hp : 2 ≤ p) : 0 ≤ primeRatio p e := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpow : (1 : ℚ) ≤ (p : ℚ) ^ e := one_le_pow₀ (by linarith)
  have hinv : ((p : ℚ) ^ e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
  exact div_nonneg (by linarith) (by linarith)

private theorem primeRatio_mono {p a b : ℕ} (hp : 2 ≤ p) (h : a ≤ b) :
    primeRatio p a ≤ primeRatio p b := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have lePow : (p : ℚ) ^ a ≤ (p : ℚ) ^ b := pow_le_pow_right₀ (by linarith) h
  have hinv : ((p : ℚ) ^ b)⁻¹ ≤ ((p : ℚ) ^ a)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr lePow
  exact div_le_div_of_nonneg_right (sub_le_sub_left hinv _) (by linarith)

private theorem primeRatio_lt_limit {p e : ℕ} (hp : 2 ≤ p) : primeRatio p e < primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold primeRatio primeLimit
  exact div_lt_div_of_pos_right (sub_lt_self _ (by positivity)) (by linarith)

private theorem primeLimit_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (by linarith)

private theorem primeLimit_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    primeLimit q ≤ primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold primeLimit
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private theorem sigma_primeRatio {p e : ℕ} (hp : p.Prime) :
    (sigma 1 (p ^ e) : ℚ) / (p : ℚ) ^ e = primeRatio p e := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hp1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have geo := geom_sum_mul (p : ℚ) (e + 1)
  rw [pow_succ] at geo
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  unfold primeRatio
  field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ) - 1 ≠ 0 by linarith]
  linear_combination geo

private theorem one_le_primeRatio {p e : ℕ} (hp : 2 ≤ p) : 1 ≤ primeRatio p e := by
  exact (show primeRatio p 0 = 1 by
    have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
    simp [primeRatio, div_self (show (p : ℚ) - 1 ≠ 0 by linarith)]) ▸
    primeRatio_mono hp (Nat.zero_le e)

private theorem stepRatio {p : ℕ} (hp : 2 ≤ p) :
    primeRatio p 1 = 1 + ((p : ℚ)⁻¹) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold primeRatio
  field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ) - 1 ≠ 0 by linarith]
  ring

private def C : ℚ := 27/26

/- Lucas primality certificates. -/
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

private theorem pr5 : Nat.Prime 5 := by norm_num
private theorem pr7 : Nat.Prime 7 := by norm_num
private theorem pr19 : Nat.Prime 19 := by norm_num
private theorem pr31 : Nat.Prime 31 := by norm_num
private theorem pr41 : Nat.Prime 41 := by norm_num
private theorem pr43 : Nat.Prime 43 := by norm_num
private theorem pr67 : Nat.Prime 67 := by norm_num
private theorem pr79 : Nat.Prime 79 := by norm_num
private theorem pr4219 : Nat.Prime 4219 := by norm_num
private theorem pr2 : Nat.Prime 2 := by norm_num
private theorem pr11 : Nat.Prime 11 := by norm_num
private theorem pr37 : Nat.Prime 37 := by norm_num
private theorem pr3500201 : Nat.Prime 3500201 := certify 3 22 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨5,pr5⟩,⟨5,pr5⟩,⟨11,pr11⟩,⟨37,pr37⟩,⟨43,pr43⟩] (by decide +kernel)
private theorem pr3 : Nat.Prime 3 := by norm_num
private theorem pr397 : Nat.Prime 397 := by norm_num
private theorem pr35729 : Nat.Prime 35729 := by norm_num
private theorem pr1276597171 : Nat.Prime 1276597171 := certify 31 31 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨397,pr397⟩,⟨35729,pr35729⟩] (by decide +kernel)
private theorem pr17 : Nat.Prime 17 := by norm_num
private theorem pr88129 : Nat.Prime 88129 := certify 11 17 [⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨17,pr17⟩] (by decide +kernel)
private theorem pr2643871 : Nat.Prime 2643871 := certify 3 22 [⟨2,pr2⟩,⟨3,pr3⟩,⟨5,pr5⟩,⟨88129,pr88129⟩] (by decide +kernel)
private theorem pr3664405207 : Nat.Prime 3664405207 := certify 3 32 [⟨2,pr2⟩,⟨3,pr3⟩,⟨3,pr3⟩,⟨7,pr7⟩,⟨11,pr11⟩,⟨2643871,pr2643871⟩] (by decide +kernel)
private def Forbidden (q : ℕ) : Prop :=
  q = 3 ∨ (q.Prime ∧ 3 < q ∧ (3 : ZMod q) ^ ((q-1)/2) ≠ 1)

private theorem forbid {q : ℕ} (k : ℕ) (hp : q.Prime)
    (ok : 3 < q ∧ (q-1)/2 < 2^k ∧ binaryPow 3 q k ((q-1)/2) % q ≠ 1 % q) : Forbidden q := by
  refine Or.inr ⟨hp, ok.1, ?_⟩
  rw [ne_eq, ← Nat.cast_ofNat (R := ZMod q) (n := 3), binaryPow_test ok.2.1]
  exact ok.2.2

private def banned : List {q : ℕ // Forbidden q} :=
  [⟨3, Or.inl rfl⟩,
   ⟨5, forbid 3 pr5 (by decide +kernel)⟩,
   ⟨7, forbid 3 pr7 (by decide +kernel)⟩,
   ⟨19, forbid 5 pr19 (by decide +kernel)⟩,
   ⟨31, forbid 5 pr31 (by decide +kernel)⟩,
   ⟨41, forbid 6 pr41 (by decide +kernel)⟩,
   ⟨43, forbid 6 pr43 (by decide +kernel)⟩,
   ⟨67, forbid 7 pr67 (by decide +kernel)⟩,
   ⟨79, forbid 7 pr79 (by decide +kernel)⟩,
   ⟨4219, forbid 13 pr4219 (by decide +kernel)⟩,
   ⟨3500201, forbid 22 pr3500201 (by decide +kernel)⟩,
   ⟨1276597171, forbid 31 pr1276597171 (by decide +kernel)⟩,
   ⟨3664405207, forbid 32 pr3664405207 (by decide +kernel)⟩]

private def geom (p e : ℕ) : ℕ :=
  if 1 < p then (p^(e+1)-1)/(p-1) else ∑ i ∈ range (e+1), p^i

private def ValidExp (p e : ℕ) : Prop :=
  Even e ∧ ∀ q, Forbidden q → ¬ q ∣ geom p e

private def firstExp (p : ℕ) : ℕ := if p%3 = 1 ∨ p%7 = 2 ∨ p%7 = 4 then 4 else 2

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

private theorem sigma_ratio {n : ℕ} (npos : n ≠ 0) :
    (∏ p ∈ n.primeFactors, primeRatio p (n.factorization p)) = (sigma 1 n : ℚ) / n := by
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) :
      primeRatio p (n.factorization p) =
          (geom p (n.factorization p) : ℚ) / (p : ℚ)^n.factorization p := by
    rw [← sigma_primeRatio (Nat.prime_of_mem_primeFactors hp)]
    simp [sigma_one_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), geom_eq]
  calc
    _ = ∏ p ∈ n.primeFactors, (geom p (n.factorization p) : ℚ) / (p : ℚ)^n.factorization p :=
      Finset.prod_congr rfl hs
    _ = (∑ d ∈ n.divisors, d : ℕ) / (n : ℚ) := by
      rw [Finset.prod_div_distrib, sigma_geom npos, Nat.cast_prod]
      congr 1
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization npos).symm
    _ = (sigma 1 n : ℚ) / n := by simp [sigma_one_apply]

private theorem pr71 : Nat.Prime 71 := by norm_num

private theorem fbd3 : Forbidden 3 := Or.inl rfl
private theorem fbd5 : Forbidden 5 := forbid 3 pr5 (by decide +kernel)
private theorem fbd7 : Forbidden 7 := forbid 3 pr7 (by decide +kernel)
private theorem fbd3500201 : Forbidden 3500201 := forbid 22 pr3500201 (by decide +kernel)
private theorem fbd3664405207 : Forbidden 3664405207 := forbid 32 pr3664405207 (by decide +kernel)

private theorem f43_4 : ¬ ValidExp 43 4 := fun h =>
  h.2 3500201 fbd3500201 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

private theorem f43_6 : ¬ ValidExp 43 6 := fun h =>
  h.2 7 fbd7 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

private theorem f43_8 : ¬ ValidExp 43 8 := fun h =>
  h.2 3 fbd3 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

private theorem f43_10 : ¬ ValidExp 43 10 := fun h =>
  h.2 3664405207 fbd3664405207 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

private theorem f71_4 : ¬ ValidExp 71 4 := fun h =>
  h.2 5 fbd5 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

private theorem f71_6 : ¬ ValidExp 71 6 := fun h =>
  h.2 7 fbd7 (Nat.dvd_of_mod_eq_zero (by decide +kernel))

private theorem ratio_bound : C < primeRatio 43 12 * ((70 : ℚ) / 69) := by
  unfold C primeRatio
  norm_num

private theorem eq_of_sub {n s : ℕ} (hn : 2 ≤ n) (h : 26 * (s - n) = n - 1) :
    26 * s + 1 = 27 * n := by
  have hsn : n ≤ s := by
    by_contra hlt
    have hlt' : s < n := not_le.mp hlt
    have h1 : s - n = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt')
    rw [h1] at h
    omega
  have h2 : s - n + n = s := Nat.sub_add_cancel hsn
  omega

private theorem ratio_lt_C {n : ℕ} (pos : n ≠ 0) (eq' : 26 * sigma 1 n + 1 = 27 * n) :
    (sigma 1 n : ℚ) / n < C := by
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero pos
  have eqq : 26 * (sigma 1 n : ℚ) + 1 = 27 * (n : ℚ) := by exact_mod_cast eq'
  unfold C
  rw [div_lt_div_iff₀ hnq (by norm_num : (0 : ℚ) < 26)]
  linarith

private theorem primeFactors_sq {m n : ℕ} (hn : n = m ^ 2) :
    n.primeFactors = m.primeFactors := by
  rw [hn]
  exact Nat.primeFactors_pow m (by decide)

private theorem valid_exp {m n : ℕ} (pos : n ≠ 0) (pf : n.primeFactors = m.primeFactors)
    (hn : n = m ^ 2) (avoid : ∀ q, Forbidden q → ¬ q ∣ sigma 1 (m ^ 2))
    (q : ℕ) (hq : q ∈ n.primeFactors) : ValidExp q (n.factorization q) := by
  refine ⟨?_, ?_⟩
  · have hmq := hq
    rw [pf] at hmq
    obtain ⟨qp, qd, _⟩ := Nat.mem_primeFactors.mp hmq
    have eqf : n.factorization q = 2 * m.factorization q := by
      rw [hn]
      simp [Nat.factorization_pow]
    exact Nat.even_iff.mpr (by omega)
  · intro r bad dvd
    apply avoid r bad
    rw [← hn]
    rw [sigma_one_apply, sigma_geom pos]
    exact dvd.trans (Finset.dvd_prod_of_mem (fun j => geom j (n.factorization j)) hq)

private theorem exp43_ge12 {m n : ℕ} (hm0 : m ≠ 0) (hn : n = m ^ 2)
    (h43m2 : 43 ^ 2 ∣ m) (hvalid : ValidExp 43 (n.factorization 43)) :
    12 ≤ n.factorization 43 := by
  have hfm : 2 ≤ m.factorization 43 := (pr43.pow_dvd_iff_le_factorization hm0).mp h43m2
  have heqf : n.factorization 43 = 2 * m.factorization 43 := by
    rw [hn]
    simp [Nat.factorization_pow]
  have hge4 : 4 ≤ n.factorization 43 := by omega
  by_contra hlt
  have hlt' : n.factorization 43 < 12 := by omega
  have he := Nat.even_iff.mp hvalid.1
  have hcases : n.factorization 43 = 4 ∨ n.factorization 43 = 6 ∨
      n.factorization 43 = 8 ∨ n.factorization 43 = 10 := by omega
  rcases hcases with h | h | h | h
  · exact f43_4 (h ▸ hvalid)
  · exact f43_6 (h ▸ hvalid)
  · exact f43_8 (h ▸ hvalid)
  · exact f43_10 (h ▸ hvalid)

private theorem pow12_of_exp {m n : ℕ} (pos : n ≠ 0) (hn : n = m ^ 2)
    (h43_ge12 : 12 ≤ n.factorization 43) : 43 ^ 12 ∣ m ^ 2 := by
  have hdvd : 43 ^ 12 ∣ n := (pr43.pow_dvd_iff_le_factorization pos).mpr h43_ge12
  rwa [hn] at hdvd

private theorem no_mid_prime {m n q : ℕ} (hm0 : m ≠ 0) (pos : n ≠ 0)
    (pf : n.primeFactors = m.primeFactors)
    (h43mem : 43 ∈ n.primeFactors)
    (h43_ge12 : 12 ≤ n.factorization 43)
    (hval_prod : (∏ r ∈ n.primeFactors, primeRatio r (n.factorization r)) < C)
    (hq : q.Prime) (hqd : q ∣ m) (hgt : 43 < q) (hqle : q ≤ 69) : False := by
  have hqmem : q ∈ n.primeFactors := by
    rw [pf]
    exact Nat.mem_primeFactors.mpr ⟨hq, hqd, hm0⟩
  have hqne : q ≠ 43 := by omega
  have hqerase : q ∈ n.primeFactors.erase 43 := Finset.mem_erase.mpr ⟨hqne, hqmem⟩
  have hsplit : primeRatio 43 (n.factorization 43) * primeRatio q (n.factorization q)
      ≤ ∏ r ∈ n.primeFactors, primeRatio r (n.factorization r) := by
    rw [← Finset.mul_prod_erase n.primeFactors (fun r => primeRatio r (n.factorization r)) h43mem]
    rw [← Finset.mul_prod_erase (n.primeFactors.erase 43) (fun r => primeRatio r (n.factorization r)) hqerase]
    rw [← mul_assoc]
    apply le_mul_of_one_le_right
    · apply mul_nonneg
      · linarith [one_le_primeRatio (p := 43) (e := n.factorization 43) (by norm_num : 2 ≤ 43)]
      · linarith [one_le_primeRatio (p := q) (e := n.factorization q) hq.two_le]
    · apply Finset.one_le_prod
      intro r hr
      obtain ⟨_, hr1⟩ := Finset.mem_erase.mp hr
      obtain ⟨_, hr2⟩ := Finset.mem_erase.mp hr1
      exact one_le_primeRatio (Nat.mem_primeFactors.mp hr2).1.two_le
  have h43mono : primeRatio 43 12 ≤ primeRatio 43 (n.factorization 43) :=
    primeRatio_mono (by norm_num : 2 ≤ 43) h43_ge12
  have hqpos : 0 < n.factorization q := hq.factorization_pos_of_dvd pos (Nat.dvd_of_mem_primeFactors hqmem)
  have hqmono : primeRatio q 1 ≤ primeRatio q (n.factorization q) :=
    primeRatio_mono hq.two_le (by omega)
  have hqratio : ((70 : ℚ) / 69) ≤ primeRatio q (n.factorization q) := by
    have hstep := stepRatio (p := q) hq.two_le
    have hq69 : (q : ℚ) ≤ 69 := by exact_mod_cast hqle
    have hqposq : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
    have hinv : (69 : ℚ)⁻¹ ≤ (q : ℚ)⁻¹ :=
      (inv_le_inv₀ (by norm_num : (0 : ℚ) < 69) hqposq).mpr hq69
    calc ((70 : ℚ) / 69) = 1 + (69 : ℚ)⁻¹ := by norm_num
      _ ≤ 1 + (q : ℚ)⁻¹ := by linarith
      _ = primeRatio q 1 := hstep.symm
      _ ≤ primeRatio q (n.factorization q) := hqmono
  have hmul : primeRatio 43 12 * ((70 : ℚ) / 69)
      ≤ primeRatio 43 (n.factorization 43) * primeRatio q (n.factorization q) :=
    mul_le_mul h43mono hqratio (by norm_num)
      (by linarith [one_le_primeRatio (p := 43) (e := n.factorization 43) (by norm_num : 2 ≤ 43)])
  linarith [ratio_bound, hmul, hsplit, hval_prod]

private theorem pow4_of_71sq {m n : ℕ} (hm0 : m ≠ 0) (hn : n = m ^ 2)
    (h71sq : 71 ^ 2 ∣ m) (h71v : ValidExp 71 (n.factorization 71)) : 71 ^ 4 ∣ m := by
  have hfm2 : 2 ≤ m.factorization 71 := (pr71.pow_dvd_iff_le_factorization hm0).mp h71sq
  have h71eqf : n.factorization 71 = 2 * m.factorization 71 := by
    rw [hn]
    simp [Nat.factorization_pow]
  by_contra hnot
  have hlt4 : m.factorization 71 < 4 := by
    by_contra hge4
    exact hnot ((pr71.pow_dvd_iff_le_factorization hm0).mpr (Nat.le_of_not_lt hge4))
  have he := Nat.even_iff.mp h71v.1
  have hcases : n.factorization 71 = 4 ∨ n.factorization 71 = 6 := by omega
  rcases hcases with h | h
  · exact f71_4 (h ▸ h71v)
  · exact f71_6 (h ▸ h71v)

private theorem no_small_prime {m n p : ℕ} (hm0 : m ≠ 0) (pos : n ≠ 0)
    (pf : n.primeFactors = m.primeFactors)
    (h43mem : 43 ∈ n.primeFactors)
    (h43_ge12 : 12 ≤ n.factorization 43)
    (hval_prod : (∏ r ∈ n.primeFactors, primeRatio r (n.factorization r)) < C)
    (h71 : ¬ 71 ∣ m) (hp : p.Prime) (hpd : p ∣ m)
    (hge43 : 43 ≤ p) (hne43 : p ≠ 43) (hlt73 : p < 73) : False := by
  have hpgt : 43 < p := lt_of_le_of_ne hge43 (Ne.symm hne43)
  have hpne2 : p ≠ 2 := by omega
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hpne2)
  have hpne71 : p ≠ 71 := fun h => h71 (h ▸ hpd)
  have hple69 : p ≤ 69 := by omega
  exact no_mid_prime hm0 pos pf h43mem h43_ge12 hval_prod hp hpd hpgt hple69

def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    (∀ p : ℕ, p.Prime → p ∣ m → 43 ≤ p) →
    43 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    43 ^ 12 ∣ m ^ 2 ∧ 71 ∣ m ∧ ¬ 71 ^ 2 ∣ m ∧ 35729 ∣ m → False

def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    (∀ p : ℕ, p.Prime → p ∣ m → 43 ≤ p) →
    43 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    43 ^ 12 ∣ m ^ 2 ∧ 71 ∣ m ∧ ¬ 71 ^ 2 ∣ m ∧ ¬ 35729 ∣ m → False

def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    (∀ p : ℕ, p.Prime → p ∣ m → 43 ≤ p) →
    43 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    43 ^ 12 ∣ m ^ 2 ∧ 71 ^ 4 ∣ m → False

def H4 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    (∀ p : ℕ, p.Prime → p ∣ m → 43 ≤ p) →
    43 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    43 ^ 12 ∣ m ^ 2 ∧ (∀ p : ℕ, p.Prime → p ∣ m → p = 43 ∨ 73 ≤ p) → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 m hodd hcard hge h43 hm3 hm7 hEuler
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4d heq
  have hm0 : m ≠ 0 := by
    intro h
    rw [h] at hodd
    exact absurd (Nat.odd_iff.mp hodd) (by decide)
  let n := m ^ 2
  have hn : n = m ^ 2 := rfl
  have pos : n ≠ 0 := by
    rw [hn]
    exact pow_ne_zero _ hm0
  have heq_n : 26 * (sigma 1 n - n) = n - 1 := heq
  have h43_le_m : 43 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h43
  have hm_le_n : m ≤ n := by
    rw [hn]
    calc m = m * 1 := (mul_one m).symm
      _ ≤ m * m := Nat.mul_le_mul_left m (Nat.pos_of_ne_zero hm0)
      _ = m ^ 2 := (pow_two m).symm
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 43) (le_trans h43_le_m hm_le_n)
  have eq' : 26 * sigma 1 n + 1 = 27 * n := eq_of_sub hn2 heq_n
  have hval : (sigma 1 n : ℚ) / n < C := ratio_lt_C pos eq'
  have pf : n.primeFactors = m.primeFactors := primeFactors_sq hn
  have h43mem : 43 ∈ n.primeFactors := by
    rw [pf]
    exact Nat.mem_primeFactors.mpr ⟨pr43, h43, hm0⟩
  have avoid : ∀ q, Forbidden q → ¬ q ∣ sigma 1 (m ^ 2) := by
    intro q hq
    rcases hq with h | ⟨qp, gt, test⟩
    · exact h.symm ▸ hs3
    · exact hEuler q qp gt test
  have hvalid : ∀ q ∈ n.primeFactors, ValidExp q (n.factorization q) :=
    fun q hq => valid_exp pos pf hn avoid q hq
  have hval_prod : (∏ q ∈ n.primeFactors, primeRatio q (n.factorization q)) < C := by
    rw [sigma_ratio pos]
    exact hval
  have h43m2 : 43 ^ 2 ∣ m := hm3 43 pr43 h43 (by decide)
  have h43_valid : ValidExp 43 (n.factorization 43) := hvalid 43 h43mem
  have h43_ge12 : 12 ≤ n.factorization 43 := exp43_ge12 hm0 hn h43m2 h43_valid
  have hA : 43 ^ 12 ∣ m ^ 2 := pow12_of_exp pos hn h43_ge12
  by_cases h71dvd : 71 ∣ m
  · have h71mem : 71 ∈ n.primeFactors := by
      rw [pf]
      exact Nat.mem_primeFactors.mpr ⟨pr71, h71dvd, hm0⟩
    have h71v : ValidExp 71 (n.factorization 71) := hvalid 71 h71mem
    by_cases h71sq : 71 ^ 2 ∣ m
    · have h71_4 : 71 ^ 4 ∣ m := pow4_of_71sq hm0 hn h71sq h71v
      exact h3 m hodd hcard hge h43 hm3 hm7 hEuler hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4d heq ⟨hA, h71_4⟩
    · by_cases h35729dvd : 35729 ∣ m
      · exact h1 m hodd hcard hge h43 hm3 hm7 hEuler hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4d heq
          ⟨hA, h71dvd, h71sq, h35729dvd⟩
      · exact h2 m hodd hcard hge h43 hm3 hm7 hEuler hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4d heq
          ⟨hA, h71dvd, h71sq, h35729dvd⟩
  · have hcond : ∀ p : ℕ, p.Prime → p ∣ m → p = 43 ∨ 73 ≤ p := by
      intro p hp hpd
      by_cases hp43 : p = 43
      · exact Or.inl hp43
      · right
        by_contra hnot
        have hlt73 : p < 73 := not_le.mp hnot
        exact no_small_prime hm0 pos pf h43mem h43_ge12 hval_prod h71dvd hp hpd
          (hge p hp hpd) hp43 hlt73
    exact h4 m hodd hcard hge h43 hm3 hm7 hEuler hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4d heq ⟨hA, hcond⟩

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
