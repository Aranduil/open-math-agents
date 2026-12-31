import FormalConjectures.Wikipedia.PierpontPrime
import Mathlib

/-!
A sparse case of Max Alekseyev's OEIS A107655 conjecture would imply
infinitude of Pierpont primes. The divisor-count formulation builds on
@baenregod's A107655.R1. Here only powers of two can trigger the small
witness requirement. H1 has a construction from Fermat's little theorem.

The transfer excludes ten divisors modulo three. Every prime factor of
each remaining small witness has predecessor dividing a power of 24.
-/
namespace OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R2

private theorem primePowerCard {p e : ℕ} (hp : p.Prime) :
    (p^e).divisors.card = e+1 := by
  simp [Nat.divisors_prime_pow hp]

private theorem two_le_card {a : ℕ} (ha : 1 < a) : 2 ≤ a.divisors.card := by
  have h := Nat.one_mem_divisors.mpr (show a ≠ 0 by omega)
  have hpos := Finset.card_pos.mpr ⟨1,h⟩
  have hne := (Nat.divisors_card_eq_one_iff a).not.mpr (by omega)
  omega

private theorem primeCard {a d : ℕ} (hd : d.Prime) (h : a.divisors.card = d) :
    ∃ p : ℕ, p.Prime ∧ a = p^(d-1) := by
  induction a using Nat.recOnPosPrimePosCoprime with
  | zero => have := hd.two_le; simp at h; omega
  | one => have := hd.two_le; simp at h; omega
  | prime_pow p e hp he =>
    rw [primePowerCard hp] at h
    exact ⟨p,hp,by rw [← h]; simp⟩
  | coprime a b ha hb hc _ _ =>
    rw [hc.card_divisors_mul] at h
    have hab := hd.eq_one_or_self_of_dvd _ (h ▸ dvd_mul_right _ _)
    rcases hab with hab | hab
    · have := two_le_card ha; omega
    · rw [← h] at hab
      have hlt : a.divisors.card * 1 < a.divisors.card * b.divisors.card :=
        Nat.mul_lt_mul_of_pos_left (by have := two_le_card hb; omega) (by have := two_le_card ha; omega)
      simp at hlt
      omega

private theorem tenShape {m : ℕ} (h : m.divisors.card = 10) :
    (∃ p : ℕ, p.Prime ∧ m = p^9) ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p^4*q := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at h
  | one => simp at h
  | prime_pow p e hp he =>
    rw [primePowerCard hp] at h
    exact Or.inl ⟨p,hp,by rw [show e = 9 by omega]⟩
  | coprime a b ha hb hc _ _ =>
    rw [hc.card_divisors_mul] at h
    have ha2 := two_le_card ha
    have hb2 := two_le_card hb
    have had : a.divisors.card ∣ 10 := h ▸ dvd_mul_right _ _
    have hva : a.divisors.card = 2 ∨ a.divisors.card = 5 := by
      have hv := Nat.le_of_dvd (by decide : 0<10) had
      have hlt := Nat.mul_lt_mul_of_pos_left (show 1 < b.divisors.card by omega) (by omega : 0<a.divisors.card)
      simp at hlt
      interval_cases k : a.divisors.card <;> simp_all
    rcases hva with hv | hv
    · have hb5 : b.divisors.card = 5 := by rw [hv] at h; omega
      obtain ⟨q,hq,hq'⟩ := primeCard Nat.prime_two hv
      obtain ⟨p,hp,hp'⟩ := primeCard (by decide : Nat.Prime 5) hb5
      simp at hq' hp'
      subst a; subst b
      exact Or.inr ⟨p,q,hp,hq,by rintro rfl; simp [hp.ne_one] at hc, mul_comm ..⟩
    · have hb' : b.divisors.card = 2 := by rw [hv] at h; omega
      obtain ⟨p,hp,hp'⟩ := primeCard (by decide : Nat.Prime 5) hv
      obtain ⟨q,hq,hq'⟩ := primeCard Nat.prime_two hb'
      simp at hq' hp'
      subst a; subst b
      exact Or.inr ⟨p,q,hp,hq,by rintro rfl; simp [hp.ne_one] at hc, rfl⟩


private theorem two_or_five {p n : ℕ} (hp : p.Prime) (hd : p ∣ 10^n) : p = 2 ∨ p = 5 := by
  have h := hp.dvd_of_dvd_pow hd
  change p ∣ 2*5 at h
  rcases hp.dvd_mul.mp h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h)

theorem noTen {n m : ℕ} (hn : 17 ≤ n) (hd : m.divisors.card = 10) :
    m.totient ≠ 10^n := by
  intro he
  have hbig := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  rcases tenShape hd with ⟨p,hp,rfl⟩ | ⟨p,q,hp,hq,hpq,rfl⟩
  · rw [Nat.totient_prime_pow hp (by decide)] at he
    have hdiv : p ∣ 10^n := he ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 9-1 ≠ 0)) _
    rcases two_or_five hp hdiv with rfl | rfl <;> norm_num at he hbig <;> omega
  · rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr (fun h => hpq
        ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))).pow_left 4),
        Nat.totient_prime_pow hp (by decide), Nat.totient_prime hq] at he
    have hdiv : p ∣ 10^n := he ▸ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 4-1 ≠ 0)) _) _
    have hmod : 10^n % 3 = 1 := by
      have h := (show Nat.ModEq 3 10 1 by decide).pow n
      simpa [Nat.ModEq] using h
    have hq2 := hq.two_le
    rcases two_or_five hp hdiv with rfl | rfl <;> norm_num at he hbig
    all_goals
      have h3 : 3 ∣ q := by omega
      have hq3 := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp h3
      omega

theorem pierpontFactors {n m : ℕ} (hn : 17 ≤ n) (hm : 1 < m)
    (he : m.totient = m.divisors.card^n) (hd : m.divisors.card ≤ 12)
    {p : ℕ} (hp : p ∈ m.primeFactors) : ∃ a b : ℕ, p = 2^a * 3^b + 1 := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hm2 : m ≠ 2 := by
    rintro rfl
    rw [show (2:ℕ).totient = 1 by decide, show (2:ℕ).divisors.card = 2 by decide] at he
    have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : n ≠ 0)
    omega
  have hEven := Nat.totient_even (by omega : 2 < m)
  rw [he, Nat.even_pow] at hEven
  have hnot : m.divisors.card ≠ 10 := by intro h; exact noTen hn h (h ▸ he)
  have hlow := two_le_card hm
  have hdiv : m.divisors.card ∣ 24 := by
    obtain ⟨k,hk⟩ := hEven.1
    have hcases : m.divisors.card = 2 ∨ m.divisors.card = 4 ∨ m.divisors.card = 6 ∨ m.divisors.card = 8 ∨ m.divisors.card = 12 := by omega
    rcases hcases with h|h|h|h|h <;> rw [h] <;> decide
  have hsub := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
  rw [Nat.totient_prime hp', he] at hsub
  have hprod : p-1 ∣ (2^(3*n)) * (3^n) := by
    have h := hsub.trans (pow_dvd_pow_of_dvd hdiv n)
    simpa only [show (24:ℕ)=2^3*3 by decide, mul_pow, ←pow_mul] using h
  obtain ⟨u,v,hu,hv,huv⟩ := exists_dvd_and_dvd_of_dvd_mul hprod
  obtain ⟨a,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨b,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hv
  exact ⟨a,b,by have := hp'.two_le; omega⟩

def H1 : Prop := ∀ B : ℕ, ∃ n ≥ B, ∃ e : ℕ, 0 < e ∧
  (2^e : ℕ).totient = (2^e : ℕ).divisors.card ^ n

def H2 : Prop := ∀ n : ℕ, 17 ≤ n →
  (∃ e : ℕ, 0 < e ∧ (2^e : ℕ).totient = (2^e : ℕ).divisors.card ^ n) →
  ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m.divisors.card ≤ 12

theorem main : H1 → H2 → type_of% @PierpontPrime.infinitely_many_pierpont_primes := by
  intro hunbounded hsmall
  classical
  change Set.Infinite {p : ℕ | p.Prime ∧ ∃ a b : ℕ, p = 2^a*3^b+1}
  intro hf
  let s := hf.toFinset
  let bound := ∏ p ∈ s, p^12
  obtain ⟨n,hn,hex⟩ := hunbounded (bound+17)
  obtain ⟨m,hm,he,hd⟩ := hsmall n (by omega) hex
  have hs : m.primeFactors ⊆ s := by
    intro p hp
    apply hf.mem_toFinset.mpr
    exact ⟨Nat.prime_of_mem_primeFactors hp,pierpontFactors (by omega) hm he hd hp⟩
  have hm0 : m ≠ 0 := by omega
  have hbound : m ≤ bound := calc
    m = ∏ p ∈ m.primeFactors, p^m.factorization p := Nat.prod_primeFactors_pow_factorization hm0
    _ ≤ ∏ p ∈ m.primeFactors, p^12 := by
      apply Finset.prod_le_prod' (fun p hp => ?_)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hc := Finset.card_le_card (Nat.divisors_subset_of_dvd hm0 (Nat.ordProj_dvd m p))
      change (p^(m.factorization p)).divisors.card ≤ m.divisors.card at hc
      rw [primePowerCard hp'] at hc
      exact Nat.pow_le_pow_right hp'.pos (by omega)
    _ ≤ bound := by
      exact Finset.prod_le_prod_of_subset_of_one_le hs (by intros; omega) (by
        intro p hp _
        have hmem := hf.mem_toFinset.mp hp
        exact one_le_pow₀ hmem.1.one_le)
  have hlarge : n < 2^n := Nat.lt_two_pow_self
  have hpow := Nat.pow_le_pow_left (two_le_card hm) n
  have := Nat.totient_le m
  omega

end OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R2
