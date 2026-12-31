import OMAReductions.R_oeis_a001013_R1_H2_R1
import Mathlib

/-!
For a composite integer k > 256 with k - 1 also composite, k mod 576 in {0, 1, 64, 513},
and k * (k - 1) a Jordan-Polya number (product of factorials >= 2!), every prime divisor p
of k * (k - 1) brings its full factorial p! into k * (k - 1). Ruling out 3-smooth values
of k * (k - 1) via the Catalan-type equations 2^a - 3^b = ±1 forces a prime factor p ≥ 5
and hence 5! | k * (k - 1), yielding 2880 | k * (k - 1). Splitting by the parity of k
separates the even case (k ≡ 0 or 64 mod 576) from the odd case (k ≡ 1 or 513 mod 576).
-/

namespace OMA.R_oeis_a001013_R1_H2_R1_H1_R1

open OMA.S_oeis_a001013

section Helpers

private lemma factorial_dvd_of_prime_dvd {n p : ℕ} (hn : IsJordanPolya n)
    (hp : p.Prime) (hd : p ∣ n) : p.factorial ∣ n := by
  rcases hn with ⟨s, hge, rfl⟩
  clear hge
  have hex : ∃ j ∈ s, p ∣ j.factorial := by
    induction s using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero] at hd
      exact absurd (Nat.le_of_dvd Nat.one_pos hd) (by have := hp.two_le; omega)
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons] at hd
      rcases hp.dvd_mul.mp hd with ha | hs
      · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
      · obtain ⟨j, hj, hpj⟩ := ih hs
        exact ⟨j, Multiset.mem_cons_of_mem hj, hpj⟩
  obtain ⟨j, hj, hpj⟩ := hex
  have hle : p ≤ j := hp.dvd_factorial.mp hpj
  exact (Nat.factorial_dvd_factorial hle).trans (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hj))

private lemma eq_pow_two_mul_pow_three_of_primes_le_three :
    ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p ≤ 3) →
      ∃ a b : ℕ, n = 2 ^ a * 3 ^ b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hpos hle
    by_cases hn1 : n = 1
    · exact ⟨0, 0, by simp [hn1]⟩
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      have hp3 : p ≤ 3 := hle p hp hpn
      have hp_cases : p = 2 ∨ p = 3 := by
        have := hp.two_le
        omega
      rcases hpn with ⟨m, rfl⟩
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · simp at hpos
        · exact h
      have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
      have hm_le : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ 3 :=
        fun q hq hqm => hle q hq (dvd_mul_of_dvd_right hqm p)
      obtain ⟨a, b, hm_eq⟩ := ih m hm_lt hm_pos hm_le
      rcases hp_cases with rfl | rfl
      · exact ⟨a + 1, b, by rw [hm_eq]; ring⟩
      · exact ⟨a, b + 1, by rw [hm_eq]; ring⟩

private lemma three_pow_mod_eight (b : ℕ) :
    (b % 2 = 0 → 3 ^ b % 8 = 1) ∧ (b % 2 = 1 → 3 ^ b % 8 = 3) := by
  induction b with
  | zero => simp
  | succ b ih =>
    refine ⟨?_, ?_⟩
    · intro h; rw [pow_succ, Nat.mul_mod, ih.2 (by omega)]
    · intro h; rw [pow_succ, Nat.mul_mod, ih.1 (by omega)]

private lemma exists_prime_ge_five_dvd {k : ℕ} (hk : 256 < k)
    (hmod : k % 576 ∈ ([0, 1, 64, 513] : List ℕ)) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ k * (k - 1) := by
  by_contra hno
  push Not at hno
  have hle3 : ∀ p : ℕ, p.Prime → p ∣ k * (k - 1) → p ≤ 3 := by
    intro p hp hdvd
    have hlt5 : p < 5 := by
      by_contra hge5
      exact hno p hp (by omega) hdvd
    have hp4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
    omega
  obtain ⟨a1, b1, hk_eq⟩ := eq_pow_two_mul_pow_three_of_primes_le_three k (by omega)
    (fun p hp hpk => hle3 p hp (dvd_mul_of_dvd_left hpk _))
  obtain ⟨a2, b2, hk1_eq⟩ := eq_pow_two_mul_pow_three_of_primes_le_three (k - 1) (by omega)
    (fun p hp hpk1 => hle3 p hp (dvd_mul_of_dvd_right hpk1 _))
  have hcop : Nat.Coprime k (k - 1) := by
    have h1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have ha_zero : a1 = 0 ∨ a2 = 0 := by
    by_contra hboth
    push Not at hboth
    have h2k : 2 ∣ k := by rw [hk_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 hboth.1) _
    have h2k1 : 2 ∣ k - 1 := by rw [hk1_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 hboth.2) _
    have h21 : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h2k h2k1
    omega
  have hb_zero : b1 = 0 ∨ b2 = 0 := by
    by_contra hboth
    push Not at hboth
    have h3k : 3 ∣ k := by rw [hk_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 hboth.1) _
    have h3k1 : 3 ∣ k - 1 := by rw [hk1_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 hboth.2) _
    have h31 : 3 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h3k h3k1
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmod
  rcases hmod with h0 | h1 | h64 | h513
  · have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    have h3k : 3 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    have ha2 : a2 = 0 := by
      rcases ha_zero with ha1 | ha2
      · exfalso
        rw [hk_eq, ha1, pow_zero, one_mul] at h2k
        have hcop23 : Nat.Coprime 2 (3 ^ b1) := Nat.Coprime.pow_right b1 (by decide)
        have h21 : 2 ∣ 1 := hcop23.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h2k
        omega
      · exact ha2
    have hb2 : b2 = 0 := by
      rcases hb_zero with hb1 | hb2
      · exfalso
        rw [hk_eq, hb1, pow_zero, mul_one] at h3k
        have hcop32 : Nat.Coprime 3 (2 ^ a1) := Nat.Coprime.pow_right a1 (by decide)
        have h31 : 3 ∣ 1 := hcop32.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h3k
        omega
      · exact hb2
    rw [ha2, hb2] at hk1_eq
    omega
  · have h2k1 : 2 ∣ k - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h3k1 : 3 ∣ k - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have ha1 : a1 = 0 := by
      rcases ha_zero with ha1 | ha2
      · exact ha1
      · exfalso
        rw [hk1_eq, ha2, pow_zero, one_mul] at h2k1
        have hcop23 : Nat.Coprime 2 (3 ^ b2) := Nat.Coprime.pow_right b2 (by decide)
        have h21 : 2 ∣ 1 := hcop23.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h2k1
        omega
    have hb1 : b1 = 0 := by
      rcases hb_zero with hb1 | hb2
      · exact hb1
      · exfalso
        rw [hk1_eq, hb2, pow_zero, mul_one] at h3k1
        have hcop32 : Nat.Coprime 3 (2 ^ a2) := Nat.Coprime.pow_right a2 (by decide)
        have h31 : 3 ∣ 1 := hcop32.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h3k1
        omega
    rw [ha1, hb1] at hk_eq
    omega
  · have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    have h3k1 : 3 ∣ k - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have ha2 : a2 = 0 := by
      rcases ha_zero with ha1 | ha2
      · exfalso
        rw [hk_eq, ha1, pow_zero, one_mul] at h2k
        have hcop23 : Nat.Coprime 2 (3 ^ b1) := Nat.Coprime.pow_right b1 (by decide)
        have h21 : 2 ∣ 1 := hcop23.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h2k
        omega
      · exact ha2
    have hb1 : b1 = 0 := by
      rcases hb_zero with hb1 | hb2
      · exact hb1
      · exfalso
        rw [hk1_eq, hb2, pow_zero, mul_one] at h3k1
        have hcop32 : Nat.Coprime 3 (2 ^ a2) := Nat.Coprime.pow_right a2 (by decide)
        have h31 : 3 ∣ 1 := hcop32.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h3k1
        omega
    rw [hb1, pow_zero, mul_one] at hk_eq
    rw [ha2, pow_zero, one_mul] at hk1_eq
    have h8k : k % 8 = 0 := by omega
    have hmod8 : 3 ^ b2 % 8 = 7 := by omega
    have h38 := three_pow_mod_eight b2
    have hb2_cases : b2 % 2 = 0 ∨ b2 % 2 = 1 := by omega
    rcases hb2_cases with h | h
    · have := h38.1 h; omega
    · have := h38.2 h; omega
  · have h3k : 3 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    have h2k1 : 2 ∣ k - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have ha1 : a1 = 0 := by
      rcases ha_zero with ha1 | ha2
      · exact ha1
      · exfalso
        rw [hk1_eq, ha2, pow_zero, one_mul] at h2k1
        have hcop23 : Nat.Coprime 2 (3 ^ b2) := Nat.Coprime.pow_right b2 (by decide)
        have h21 : 2 ∣ 1 := hcop23.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h2k1
        omega
    have hb2 : b2 = 0 := by
      rcases hb_zero with hb1 | hb2
      · exfalso
        rw [hk_eq, hb1, pow_zero, mul_one] at h3k
        have hcop32 : Nat.Coprime 3 (2 ^ a1) := Nat.Coprime.pow_right a1 (by decide)
        have h31 : 3 ∣ 1 := hcop32.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h3k
        omega
      · exact hb2
    rw [ha1, pow_zero, one_mul] at hk_eq
    rw [hb2, pow_zero, mul_one] at hk1_eq
    have h8k1 : (k - 1) % 8 = 0 := by omega
    have h3b1_mod8 : 3 ^ b1 % 8 = 1 := by omega
    have hb1_even : b1 % 2 = 0 := by
      by_contra hodd
      have h1 : b1 % 2 = 1 := by omega
      have := (three_pow_mod_eight b1).2 h1
      omega
    obtain ⟨c, hc⟩ : ∃ c, b1 = 2 * c := ⟨b1 / 2, by omega⟩
    have hc_pos : 0 < c := by
      by_contra hc0
      have hc' : c = 0 := by omega
      rw [hc, hc'] at hk_eq
      omega
    have hdiff : (3 ^ c - 1) * (3 ^ c + 1) = 2 ^ a2 := by
      have h1 : 1 ≤ 3 ^ c := Nat.one_le_pow c 3 (by decide)
      have h2 : (3 ^ c - 1) * (3 ^ c + 1) = 3 ^ (2 * c) - 1 := by
        zify [h1, Nat.one_le_pow (2 * c) 3 (by decide)]
        rw [mul_comm 2 c, pow_mul]
        ring
      rw [h2, ← hc, ← hk_eq, hk1_eq]
    have hdvd_minus : 3 ^ c - 1 ∣ 2 ^ a2 := ⟨3 ^ c + 1, hdiff.symm⟩
    have hdvd_plus : 3 ^ c + 1 ∣ 2 ^ a2 := ⟨3 ^ c - 1, by rw [mul_comm]; exact hdiff.symm⟩
    obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_minus
    obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_plus
    have hdiff2 : 2 ^ v = 2 ^ u + 2 := by
      have h1 : 1 ≤ 3 ^ c := Nat.one_le_pow c 3 (by decide)
      omega
    have huv : u < v := by
      by_contra hge
      have hle : 2 ^ v ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hu_le1 : u ≤ 1 := by
      by_contra hge2
      have h4u : 4 ∣ 2 ^ u := Nat.pow_dvd_pow 2 (show 2 ≤ u by omega)
      have h4v : 4 ∣ 2 ^ v := Nat.pow_dvd_pow 2 (show 2 ≤ v by omega)
      have h42 : 4 ∣ 2 := (Nat.dvd_add_right h4u).mp (hdiff2 ▸ h4v)
      omega
    have hu_ne0 : u ≠ 0 := by
      intro hu0
      rw [hu0, pow_zero] at hu
      have h3c2 : 3 ^ c = 2 := by
        have h1 : 1 ≤ 3 ^ c := Nat.one_le_pow c 3 (by decide)
        omega
      have h3ge : 3 ≤ 3 ^ c := by
        calc 3 = 3 ^ 1 := by ring
          _ ≤ 3 ^ c := Nat.pow_le_pow_right (by decide) hc_pos
      omega
    have hu1 : u = 1 := by omega
    rw [hu1, pow_one] at hu
    have h3c3 : 3 ^ c = 3 := by
      have h1 : 1 ≤ 3 ^ c := Nat.one_le_pow c 3 (by decide)
      omega
    have hc1 : c = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ c := by omega
      have h9 : 9 ≤ 3 ^ c := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ c := Nat.pow_le_pow_right (by decide) hge2
      omega
    rw [hc, hc1] at hk_eq
    omega

private lemma dvd_2880 {k : ℕ} (hk : 256 < k)
    (hmod : k % 576 ∈ ([0, 1, 64, 513] : List ℕ))
    (hjp : IsJordanPolya (k * (k - 1))) : 2880 ∣ k * (k - 1) := by
  obtain ⟨p, hp, hp5, hpdvd⟩ := exists_prime_ge_five_dvd hk hmod
  have hfact : p.factorial ∣ k * (k - 1) := factorial_dvd_of_prime_dvd hjp hp hpdvd
  have h5_dvd : 5 ∣ k * (k - 1) :=
    (by decide : 5 ∣ Nat.factorial 5).trans ((Nat.factorial_dvd_factorial hp5).trans hfact)
  have h576_dvd : 576 ∣ k * (k - 1) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmod
    rcases hmod with h0 | h1 | h64 | h513
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
    · have h64k : 64 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
      have h9k1 : 9 ∣ k - 1 := Nat.dvd_of_mod_eq_zero (by omega)
      rcases h64k with ⟨u, hu⟩
      rcases h9k1 with ⟨v, hv⟩
      exact ⟨u * v, by rw [hv, hu]; ring⟩
    · have h9k : 9 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
      have h64k1 : 64 ∣ k - 1 := Nat.dvd_of_mod_eq_zero (by omega)
      rcases h9k with ⟨u, hu⟩
      rcases h64k1 with ⟨v, hv⟩
      exact ⟨u * v, by rw [hv, hu]; ring⟩
  exact (by decide : Nat.Coprime 576 5).mul_dvd_of_dvd_of_dvd h576_dvd h5_dvd

end Helpers

/-- Even case: k > 256 composite with k - 1 composite, k ≡ 0 or 64 (mod 576),
    2880 | k * (k - 1), and k * (k - 1) is Jordan-Polya with every prime divisor
    bringing its factorial. -/
def H1 : Prop :=
  ∀ k : ℕ, 256 < k → ¬ k.Prime → ¬ (k - 1).Prime → (k % 576 = 0 ∨ k % 576 = 64) →
    2880 ∣ k * (k - 1) →
    (∀ p : ℕ, p.Prime → p ∣ k * (k - 1) → p.factorial ∣ k * (k - 1)) →
    IsJordanPolya (k * (k - 1)) → IsJordanPolya k

/-- Odd case: no composite k > 256 with k - 1 composite, k ≡ 1 or 513 (mod 576),
    2880 | k * (k - 1), and k * (k - 1) Jordan-Polya exists. -/
def H2 : Prop :=
  ∀ k : ℕ, 256 < k → ¬ k.Prime → ¬ (k - 1).Prime → (k % 576 = 1 ∨ k % 576 = 513) →
    2880 ∣ k * (k - 1) →
    (∀ p : ℕ, p.Prime → p ∣ k * (k - 1) → p.factorial ∣ k * (k - 1)) →
    IsJordanPolya (k * (k - 1)) → False

theorem main : H1 → H2 → OMA.R_oeis_a001013_R1_H2_R1.H1 := by
  intro h1 h2 k hk hkp hk1p hmod hjp
  have h2880 := dvd_2880 hk hmod hjp
  have hfac : ∀ p : ℕ, p.Prime → p ∣ k * (k - 1) → p.factorial ∣ k * (k - 1) :=
    fun p hp hd => factorial_dvd_of_prime_dvd hjp hp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmod
  rcases hmod with h0 | h1' | h64 | h513
  · exact h1 k hk hkp hk1p (Or.inl h0) h2880 hfac hjp
  · exact (h2 k hk hkp hk1p (Or.inl h1') h2880 hfac hjp).elim
  · exact h1 k hk hkp hk1p (Or.inr h64) h2880 hfac hjp
  · exact (h2 k hk hkp hk1p (Or.inr h513) h2880 hfac hjp).elim

end OMA.R_oeis_a001013_R1_H2_R1_H1_R1
