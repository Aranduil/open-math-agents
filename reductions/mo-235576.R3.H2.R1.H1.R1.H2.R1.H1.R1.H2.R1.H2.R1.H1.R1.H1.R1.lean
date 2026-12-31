import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly
-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)

/-!
Reduction of the odd perfect number subcase `H1`.

Writing `m = 29^2 * x` with `29` not dividing `x`, the exact odd perfect number
equation becomes `19096587 * x^2 = 19046066 * sigma 1 (x^2) + 1`, and the prime
`732541 = sigma 1 (29^4)` forces `x^2 = 357063^2 (mod 732541)`.  The least
prime factor `p` of `x` satisfies `379 <= p <= 1493`, and if `padicValNat p x = 1`
then every prime factor of `p^2 + p + 1` is `1 mod 12`, forcing `p = 11 mod 12`.
The remaining cases are split into `H1` (`padicValNat p x = 1`) and `H2`
(`2 <= padicValNat p x`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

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
    (29 ^ 2 ∣ m ∧ ¬ 29 ^ 3 ∣ m) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m / 29 ^ 2 ∧
      (∀ r : ℕ, r.Prime → r ∣ m / 29 ^ 2 → p ≤ r) ∧
      379 ≤ p ∧ p ≤ 1493 ∧ padicValNat p (m / 29 ^ 2) = 1 ∧ p % 12 = 11 ∧
      732541 ∣ (m / 29 ^ 2) ^ 2 - 357063 ^ 2) → False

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
    (29 ^ 2 ∣ m ∧ ¬ 29 ^ 3 ∣ m) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m / 29 ^ 2 ∧
      (∀ r : ℕ, r.Prime → r ∣ m / 29 ^ 2 → p ≤ r) ∧
      379 ≤ p ∧ p ≤ 1493 ∧ 2 ≤ padicValNat p (m / 29 ^ 2) ∧
      732541 ∣ (m / 29 ^ 2) ^ 2 - 357063 ^ 2) → False

section Helpers
open Classical

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma pr29 : Nat.Prime 29 := by norm_num

private lemma sigma_29_4 : sigma 1 (29 ^ 4) = 732541 := by
  rw [sigma_one_apply_prime_pow pr29]
  norm_num [Finset.sum_range_succ]

private lemma prod_ge_pow_card {s : Finset ℕ} {f : ℕ → ℕ} {c : ℕ}
    (hf : ∀ x ∈ s, c ≤ f x) : c ^ s.card ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
    exact Nat.mul_le_mul (hf a (Finset.mem_insert_self a t))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma x_ge_of_min {m x : ℕ} (hm0 : m ≠ 0) (hx0 : x ≠ 0)
    (hcard : m.primeFactors.card = 5) (hmx : m = 29 ^ 2 * x)
    (h29dvd : 29 ∣ m) (h29x : ¬ 29 ∣ x)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q) :
    357063 ≤ x := by
  have hpf : x.primeFactors = m.primeFactors.erase 29 := by
    ext r
    simp only [Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hrp, hrx, hxne⟩
      have hrm : r ∣ m := by
        obtain ⟨k, hk⟩ := hrx
        exact ⟨29 ^ 2 * k, by rw [hmx, hk]; ring⟩
      refine ⟨?_, hrp, hrm, hm0⟩
      intro h29eq
      apply h29x
      rw [h29eq] at hrx
      exact hrx
    · rintro ⟨hrne, hrp, hrm, hmne⟩
      have hrm' : r ∣ 29 ^ 2 * x := by rwa [hmx] at hrm
      rcases (hrp.dvd_mul).mp hrm' with h | h
      · exfalso
        have h29 : r ∣ 29 := hrp.dvd_of_dvd_pow h
        exact hrne ((Nat.prime_dvd_prime_iff_eq hrp pr29).mp h29)
      · exact ⟨hrp, h, hx0⟩
  have h29mem : 29 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨pr29, h29dvd, hm0⟩
  have hcl : x.primeFactors.card = 4 := by
    rw [hpf, Finset.card_erase_of_mem h29mem, hcard]
  have hprof : ∀ r ∈ x.primeFactors, 379 ≤ r := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrx := Nat.dvd_of_mem_primeFactors hr
    have hrm : r ∣ m := by
      obtain ⟨k, hk⟩ := hrx
      exact ⟨29 ^ 2 * k, by rw [hmx, hk]; ring⟩
    have hrne : r ≠ 29 := by
      intro h
      apply h29x
      rw [h] at hrx
      exact hrx
    exact (hmin r hrp hrm).resolve_left hrne
  have hprod_eq := Nat.prod_primeFactors_pow_factorization hx0
  have hprod_le : ∏ r ∈ x.primeFactors, r ≤
      ∏ r ∈ x.primeFactors, r ^ x.factorization r := by
    apply Finset.prod_le_prod
    · intro r hr; exact Nat.zero_le r
    · intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrx := Nat.dvd_of_mem_primeFactors hr
      have he1 : 1 ≤ x.factorization r := (hrp.dvd_iff_one_le_factorization hx0).mp hrx
      obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x.factorization r ≠ 0)
      rw [he, pow_succ']
      calc r = r * 1 := by rw [mul_one]
        _ ≤ r * r ^ e := Nat.mul_le_mul_left r (Nat.one_le_pow e r hrp.pos)
  have hlow : 379 ^ x.primeFactors.card ≤ ∏ r ∈ x.primeFactors, r :=
    prod_ge_pow_card hprof
  calc 357063 ≤ 379 ^ 4 := by norm_num
    _ = 379 ^ x.primeFactors.card := by rw [hcl]
    _ ≤ ∏ r ∈ x.primeFactors, r := hlow
    _ ≤ ∏ r ∈ x.primeFactors, r ^ x.factorization r := hprod_le
    _ = x := hprod_eq.symm

private lemma sigma_29_4_mul {m x : ℕ} (hmx : m = 29 ^ 2 * x) (h29x : ¬ 29 ∣ x) :
    sigma 1 (m ^ 2) = 732541 * sigma 1 (x ^ 2) := by
  have hmsq : m ^ 2 = 29 ^ 4 * x ^ 2 := by rw [hmx]; ring
  have hcop : Nat.Coprime (29 ^ 4) (x ^ 2) :=
    (pr29.coprime_iff_not_dvd.mpr h29x).pow 4 2
  rw [hmsq, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_29_4]

private lemma eq_A_x2 {m x : ℕ} (hm0 : m ≠ 0) (hmx : m = 29 ^ 2 * x)
    (h29x : ¬ 29 ∣ x)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) :
    19096587 * x ^ 2 = 19046066 * sigma 1 (x ^ 2) + 1 := by
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have hsigge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsigge, h27m] at heq ⊢
    linarith only [heq]
  have hsig := sigma_29_4_mul hmx h29x
  have hmsq : m ^ 2 = 707281 * x ^ 2 := by
    have h29four : (29 : ℕ) ^ 4 = 707281 := by norm_num
    have hmsq' : m ^ 2 = 29 ^ 4 * x ^ 2 := by rw [hmx]; ring
    rw [hmsq', h29four]
  rw [hsig, hmsq] at h27
  omega

private lemma modEq_732541 {m x : ℕ} (hm0 : m ≠ 0) (hx0 : x ≠ 0)
    (hmx : m = 29 ^ 2 * x) (h29x : ¬ 29 ∣ x)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) :
    Nat.ModEq 732541 (x ^ 2) (357063 ^ 2) := by
  have hA := eq_A_x2 hm0 hmx h29x heq
  have hdiv1 : 732541 ∣ 19096587 * x ^ 2 - 1 := by
    refine ⟨26 * sigma 1 (x ^ 2), ?_⟩
    rw [show (19046066 : ℕ) = 26 * 732541 by norm_num] at hA
    omega
  have hdiv2 : 732541 ∣ 19096587 * 357063 ^ 2 - 1 :=
    ⟨3323636485922, by norm_num⟩
  have hA1 : 1 ≤ 19096587 * x ^ 2 := by
    have : 0 < 19096587 * x ^ 2 :=
      Nat.mul_pos (by norm_num) (pow_pos (Nat.pos_of_ne_zero hx0) 2)
    omega
  have hm1 : 19096587 * x ^ 2 ≡ 1 [MOD 732541] :=
    ((Nat.modEq_iff_dvd' hA1).mpr hdiv1).symm
  have hm2 : 19096587 * 357063 ^ 2 ≡ 1 [MOD 732541] :=
    ((Nat.modEq_iff_dvd' (by norm_num : (1 : ℕ) ≤ 19096587 * 357063 ^ 2)).mpr hdiv2).symm
  have hmul : 19096587 * x ^ 2 ≡ 19096587 * 357063 ^ 2 [MOD 732541] := hm1.trans hm2.symm
  exact Nat.ModEq.cancel_left_of_coprime
    (by decide : Nat.gcd 732541 19096587 = 1) hmul

private lemma sigma_pow_two_dvd {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hd : p ∣ m) (hexp : padicValNat p m = 1) :
    sigma 1 (p ^ 2) ∣ sigma 1 (m ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  let y := m / p
  have hmy : m = p * y := (Nat.mul_div_cancel' hd).symm
  have hpnd : ¬ p ∣ y := by
    intro hpy
    have h2 : p ^ 2 ∣ m := by
      rw [hmy]
      obtain ⟨k, hk⟩ := hpy
      exact ⟨k, by rw [hk]; ring⟩
    have hle : 2 ≤ padicValNat p m :=
      (padicValNat_dvd_iff_le (p := p) (a := m) (n := 2) hm0).mp h2
    omega
  have hcop_py : Nat.Coprime p y := hp.coprime_iff_not_dvd.mpr hpnd
  have hcop : Nat.Coprime (p ^ 2) (y ^ 2) := hcop_py.pow 2 2
  have hmsq : m ^ 2 = p ^ 2 * y ^ 2 := by rw [hmy]; ring
  have hsig : sigma 1 (m ^ 2) = sigma 1 (p ^ 2) * sigma 1 (y ^ 2) := by
    rw [hmsq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  rw [hsig]
  exact dvd_mul_right _ _

private lemma mod12_of_mod3_eq_one {r : ℕ} (hr : r.Prime) (hr3 : 3 < r)
    (hr3m : r % 3 = 1) (hpow : (3 : ZMod r) ^ ((r - 1) / 2) = 1) : r % 12 = 1 := by
  have hrne3 : r ≠ 3 := by omega
  have hrne2 : r ≠ 2 := by omega
  have hodd : r % 2 = 1 := hr.eq_two_or_odd.resolve_left hrne2
  have hexp : (3 : ZMod r) ^ (r / 2) = 1 := by
    have hdiv : (r - 1) / 2 = r / 2 := by omega
    rwa [hdiv] at hpow
  have : Fact r.Prime := ⟨hr⟩
  have h3nz : (3 : ZMod r) ≠ 0 := by
    intro h0
    have hdvd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h0
    have : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp hdvd
    omega
  have hsq : IsSquare (3 : ZMod r) := (ZMod.euler_criterion (p := r) h3nz).mpr hexp
  have h4 : r % 4 = 1 ∨ r % 4 = 3 := by
    have := Nat.mod_lt r (by norm_num : 0 < 4)
    omega
  rcases h4 with h4 | h4
  · omega
  · exfalso
    have : Fact (3 : ℕ).Prime := ⟨by norm_num⟩
    have hrec := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := r) (q := 3)
      h4 (by norm_num) hrne3
    have h3sq : IsSquare ((r : ℕ) : ZMod 3) := by
      refine ⟨1, ?_⟩
      rw [← ZMod.natCast_mod r 3, hr3m]
      norm_num
    exact (hrec.mp hsq) h3sq

private lemma prime_dvd_p2_add_p_one_mod12 {m p r : ℕ} (hm0 : m ≠ 0)
    (hp : p.Prime) (hp3 : 3 < p) (hpm : p ∣ m) (hpexp : padicValNat p m = 1)
    (hEuler : ∀ q : ℕ, q.Prime → 3 < q →
      (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (h3s : ¬ 3 ∣ sigma 1 (m ^ 2))
    (hr : r.Prime) (hrN : r ∣ p ^ 2 + p + 1) : r % 12 = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hN_dvd : p ^ 2 + p + 1 ∣ sigma 1 (p ^ 2) := by
    rw [sigma_one_apply_prime_pow hp]
    have hsum : (∑ k ∈ Finset.range 3, p ^ k) = p ^ 2 + p + 1 := by
      simp [Finset.sum_range_succ]
      ring
    rw [hsum]
  have hsig_dvd : r ∣ sigma 1 (m ^ 2) :=
    dvd_trans hrN (dvd_trans hN_dvd (sigma_pow_two_dvd hm0 hp hpm hpexp))
  have hr_ne3 : r ≠ 3 := by
    intro h
    subst h
    exact h3s hsig_dvd
  have hpodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega : p ≠ 2))
  have hNodd : Odd (p ^ 2 + p + 1) := (hpodd.pow.add_odd hpodd).add_one
  have hr_ne2 : r ≠ 2 := by
    intro h
    subst h
    exact hNodd.not_two_dvd_nat hrN
  have hr3 : 3 < r := by
    have hr2 := hr.two_le
    omega
  have hpow : (3 : ZMod r) ^ ((r - 1) / 2) = 1 := by
    by_contra hne
    exact hEuler r hr hr3 hne hsig_dvd
  have hpne : r ≠ p := by
    intro h
    rw [h] at hrN
    have hd0 : p ∣ p ^ 2 + p := ⟨p + 1, by ring⟩
    have hd1 : p ∣ p ^ 2 + p + 1 := hrN
    have hsub : p ∣ (p ^ 2 + p + 1) - (p ^ 2 + p) :=
      Nat.dvd_sub hd1 hd0
    have h1 : p ∣ 1 := by simpa using hsub
    exact hp.not_dvd_one h1
  have hp0 : (p : ZMod r) ≠ 0 := by
    intro h0
    have hd : r ∣ p := (ZMod.natCast_eq_zero_iff p r).mp h0
    exact hpne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd)
  have hsum : (p : ZMod r) ^ 2 + (p : ZMod r) + 1 = 0 := by
    have hcast : ((p ^ 2 + p + 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff (p ^ 2 + p + 1) r).mpr hrN
    rw [← hcast]
    push_cast
    ring
  have hp3eq : (p : ZMod r) ^ 3 = 1 := by
    have hmul : ((p : ZMod r) - 1) * ((p : ZMod r) ^ 2 + (p : ZMod r) + 1) =
        (p : ZMod r) ^ 3 - 1 := by ring
    rw [hsum, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hp1 : (p : ZMod r) ≠ 1 := by
    intro h1
    rw [h1] at hsum
    norm_num at hsum
    have h3z : ((3 : ℕ) : ZMod r) = 0 := by simpa using hsum
    have hd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h3z
    exact hr_ne3 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp hd)
  have hpowcard : (p : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp0
  have hr3m : r % 3 = 1 := by
    have hlt := Nat.mod_lt r (by norm_num : 0 < 3)
    have hne0 : r % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
      have : 3 = r := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hr).mp hd
      exact hr_ne3 this.symm
    have hne2 : r % 3 ≠ 2 := by
      intro h2
      have hr_eq : r = 3 * (r / 3) + 2 := by
        have := Nat.div_add_mod r 3
        omega
      have hk : r - 1 = 3 * (r / 3) + 1 := by omega
      have h := hpowcard
      rw [hk, pow_add, pow_mul, hp3eq, one_pow, one_mul, pow_one] at h
      exact hp1 h
    omega
  exact mod12_of_mod3_eq_one hr hr3 hr3m hpow

private lemma mod12_one_of_primeFactors {N : ℕ} (hN0 : N ≠ 0)
    (h : ∀ r : ℕ, r.Prime → r ∣ N → r % 12 = 1) : N % 12 = 1 := by
  have hprod := Nat.prod_primeFactors_pow_factorization hN0
  have hcast : ((N : ℕ) : ZMod 12) = ((1 : ℕ) : ZMod 12) := by
    rw [hprod]
    push_cast
    apply Finset.prod_eq_one
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    have hmod := h r hrp hrd
    have hr1 : (r : ZMod 12) = 1 := by
      rw [← ZMod.natCast_mod r 12, hmod]
      norm_num
    rw [hr1, one_pow]
  have hres := (ZMod.natCast_eq_natCast_iff' N 1 12).mp hcast
  simpa using hres

private lemma mod12_eq_eleven {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hp3m : p % 3 = 2) (hN : (p ^ 2 + p + 1) % 12 = 1) : p % 12 = 11 := by
  have hpodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega : p ≠ 2))
  have h12dvd : 12 ∣ p ^ 2 + p := by
    have h0 : (p ^ 2 + p) % 12 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero h0
  have h12dvd' : 12 ∣ p * (p + 1) := by
    have : p ^ 2 + p = p * (p + 1) := by ring
    rwa [this] at h12dvd
  have h3d : 3 ∣ p + 1 := by
    have h3p : 3 ∣ p * (p + 1) := dvd_trans (by norm_num : (3 : ℕ) ∣ 12) h12dvd'
    rcases (by norm_num : Nat.Prime 3).dvd_mul.mp h3p with h | h
    · exfalso
      have : p % 3 = 0 := Nat.mod_eq_zero_of_dvd h
      omega
    · exact h
  have h4d : 4 ∣ p + 1 := by
    have h4p : 4 ∣ p * (p + 1) := dvd_trans (by norm_num : (4 : ℕ) ∣ 12) h12dvd'
    have hcp : Nat.Coprime p 4 := by
      have h2 : Nat.Coprime p (2 ^ 2) := hpodd.coprime_two_right.pow_right 2
      simpa using h2
    exact (hcp.symm.dvd_mul_left).mp h4p
  have h12 : 12 ∣ p + 1 := by
    have h34 : Nat.Coprime 3 4 := by decide
    have := h34.mul_dvd_of_dvd_of_dvd h3d h4d
    simpa using this
  obtain ⟨q, hq⟩ := h12
  have hq1 : 1 ≤ q := by omega
  have hp_eq : p = 12 * (q - 1) + 11 := by omega
  have : p % 12 = 11 := by
    rw [hp_eq]
    omega
  exact this

end Helpers

theorem main : H1 → H2 →
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m hodd hcard h29 h841 hmin hex h3e h7e hEuler h3s h5s h7s
    h17s h19s h29s h31s h41s h43s h53s h67s h13 h4 h26 h29ex
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hodd
  let x := m / 29 ^ 2
  have hmx : m = 29 ^ 2 * x := (Nat.mul_div_cancel' h29ex.1).symm
  have h29x : ¬ 29 ∣ x := by
    intro h
    have h3 : 29 ^ 3 ∣ m := by
      obtain ⟨k, hk⟩ := h
      refine ⟨k, ?_⟩
      rw [hmx, hk]
      ring
    exact h29ex.2 h3
  have hx0 : x ≠ 0 := by
    intro hx
    apply hm0
    rw [hmx, hx, mul_zero]
  have hxm : x ∣ m := ⟨29 ^ 2, by rw [hmx]; ring⟩
  have hxge := x_ge_of_min hm0 hx0 hcard hmx h29 h29x hmin
  have hmod := modEq_732541 hm0 hx0 hmx h29x h26
  have hx2ge : 357063 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hxge 2
  have hdvd : 732541 ∣ x ^ 2 - 357063 ^ 2 :=
    (Nat.modEq_iff_dvd' hx2ge).mp hmod.symm
  have hx1 : x ≠ 1 := by omega
  let p := Nat.minFac x
  have hp : p.Prime := Nat.minFac_prime hx1
  have hp_dvd : p ∣ x := Nat.minFac_dvd x
  have hp_le : ∀ r : ℕ, r.Prime → r ∣ x → p ≤ r := by
    intro r hr hrd
    exact Nat.minFac_le_of_dvd hr.two_le hrd
  have hpm : p ∣ m := dvd_trans hp_dvd hxm
  have hp_ne29 : p ≠ 29 := by
    intro h
    apply h29x
    rw [h] at hp_dvd
    exact hp_dvd
  have hp_ge : 379 ≤ p := by
    have h := hmin p hp hpm
    exact h.resolve_left hp_ne29
  have hp_le1493 : p ≤ 1493 := by
    obtain ⟨q, hqp, hqm, hqne, hqle⟩ := hex
    have hqx : q ∣ x := by
      have hqm' : q ∣ 29 ^ 2 * x := by rwa [hmx] at hqm
      rcases (hqp.dvd_mul).mp hqm' with hh | hh
      · exfalso
        have h29d : q ∣ 29 := hqp.dvd_of_dvd_pow hh
        have hq29 : q = 29 := (Nat.prime_dvd_prime_iff_eq hqp pr29).mp h29d
        exact hqne hq29
      · exact hh
    exact le_trans (Nat.minFac_le_of_dvd hqp.two_le hqx) hqle
  have : Fact p.Prime := ⟨hp⟩
  have hp1le : 1 ≤ padicValNat p x := one_le_padicValNat_of_dvd hx0 hp_dvd
  by_cases h1exp : padicValNat p x = 1
  · have hp12 : p % 12 = 11 := by
      have hp29not : ¬ p ∣ 29 ^ 2 := by
        intro hd
        have h29d : p ∣ 29 := hp.dvd_of_dvd_pow hd
        exact hp_ne29 ((Nat.prime_dvd_prime_iff_eq hp pr29).mp h29d)
      have hpad_m : padicValNat p m = 1 := by
        rw [hmx, padicValNat.mul (by norm_num) hx0]
        have h0 : padicValNat p (29 ^ 2) = 0 := padicValNat.eq_zero_of_not_dvd hp29not
        rw [h0, zero_add, h1exp]
      have hp3gt : 3 < p := by omega
      have hp3m : p % 3 = 2 := by
        have hp3lt := Nat.mod_lt p (by norm_num : 0 < 3)
        have hne0 : p % 3 ≠ 0 := by
          intro h0
          have h3d : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
          have hp_eq : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp h3d
          omega
        have hne1 : p % 3 ≠ 1 := by
          intro h1m
          have hsq : p ^ 2 ∣ m := h3e p hp hpm h1m
          have hsq' : p ^ 2 ∣ 29 ^ 2 * x := by rwa [hmx] at hsq
          have hcp : Nat.Coprime p 29 := by
            have hnd : ¬ p ∣ 29 := by
              intro hd
              exact hp_ne29 ((Nat.prime_dvd_prime_iff_eq hp pr29).mp hd)
            exact hp.coprime_iff_not_dvd.mpr hnd
          have hcop : Nat.Coprime (p ^ 2) (29 ^ 2) := hcp.pow 2 2
          have hpx2 : p ^ 2 ∣ x := (hcop.dvd_mul_left).mp hsq'
          have hle2 : 2 ≤ padicValNat p x :=
            (padicValNat_dvd_iff_le (p := p) (a := x) (n := 2) hx0).mp hpx2
          omega
        omega
      have hN0 : p ^ 2 + p + 1 ≠ 0 := by
        have : p ^ 2 + p + 1 = (p ^ 2 + p) + 1 := rfl
        rw [this]
        exact Nat.succ_ne_zero _
      have hNmod : (p ^ 2 + p + 1) % 12 = 1 := by
        apply mod12_one_of_primeFactors hN0
        intro r hr hrN
        exact prime_dvd_p2_add_p_one_mod12 hm0 hp hp3gt hpm hpad_m hEuler h3s hr hrN
      exact mod12_eq_eleven hp hp3gt hp3m hNmod
    refine h1 m hodd hcard h29 h841 hmin hex h3e h7e hEuler h3s h5s h7s
      h17s h19s h29s h31s h41s h43s h53s h67s h13 h4 h26 h29ex ?_
    exact ⟨p, hp, hp_dvd, hp_le, hp_ge, hp_le1493, h1exp, hp12, hdvd⟩
  · have h2le : 2 ≤ padicValNat p x := by omega
    refine h2 m hodd hcard h29 h841 hmin hex h3e h7e hEuler h3s h5s h7s
      h17s h19s h29s h31s h41s h43s h53s h67s h13 h4 h26 h29ex ?_
    exact ⟨p, hp, hp_dvd, hp_le, hp_ge, hp_le1493, h2le, hdvd⟩

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
