import OMAReductions.R_oeis_a384004_R1_H2_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
Reduce OMA.R_oeis_a384004_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 (10 ≤ card(pf k), 4 ≤ card(pf l)) by:
1. Extending the primorial-square lower bound for powerful numbers to r = 17..20:
   - 17 ≤ card → 3697007364125150395769095287048934090464900 ≤ k;
   - 18 ≤ card → 13756564401909684622656803563109083750619892900 ≤ k;
   - 19 ≤ card → 61753217600172574271106391194796676956532699228100 ≤ k;
   - 20 ≤ card → 311297969922469946900647318012970048537881336808852100 ≤ k.
2. Splitting 10 ≤ k.primeFactors.card into three disjoint cases: 10, 11, and ≥ 12.
-/

namespace OMA.R_oeis_a384004_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
open OMA.S_oeis_a384004

private def smoothObstruct' (P : Finset ℕ) (n : ℕ) : Prop :=
  ∀ t, 0 < t → t.primeFactors ⊆ P →
    ((Finset.Icc 1 t).filter (fun m => m.primeFactors ⊆ P)).card = n → ∃ p ∈ P, ¬ p ∣ t

private def elig' (n k : ℕ) : Prop :=
  1519 < n ∧ 20000000 < k ∧ Powerful k ∧ (¬ ∃ p e : ℕ, p.Prime ∧ k = p ^ e) ∧ A010846 k = n ∧
  (k.primeFactors.card = 2 → 2 ^ 68 < k ∧ 3 * n ≤ (Nat.log 2 k + 3) ^ 2) ∧
  (k.primeFactors.card = 3 → 955514880 ≤ k ∧ 18 * n ≤ (Nat.log 2 k + 4) ^ 3) ∧
  (k.primeFactors.card = 4 → 180 * n ≤ (Nat.log 2 k + 6) ^ 4) ∧
  (6 ≤ k.primeFactors.card → 901800900 ≤ k) ∧
  (∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → ∀ f : ℕ → ℕ,
    (∀ p ∈ k.primeFactors, f p ∈ P) → Set.InjOn f k.primeFactors →
    (∀ p ∈ k.primeFactors, f p ≤ p) →
    ((∃ p ∈ k.primeFactors, f p < p) ∨ ∃ q ∈ P, (∀ p ∈ k.primeFactors, f p ≠ q) ∧ q < k) →
    smoothObstruct' P n)

private theorem rad_sq_dvd {k : ℕ} (hp : Powerful k) :
    (∏ p ∈ k.primeFactors, p) ^ 2 ∣ k := by
  rw [← Finset.prod_pow]
  have haux : ∀ s : Finset ℕ, s ⊆ k.primeFactors → (∏ p ∈ s, p ^ 2) ∣ k := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hsub
      have ham : a ∈ k.primeFactors := hsub (Finset.mem_insert_self a s)
      have hss : s ⊆ k.primeFactors := (Finset.subset_insert a s).trans hsub
      have pa : a.Prime := (Nat.mem_primeFactors.mp ham).1
      have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ s, p ^ 2) := by
        apply Nat.Coprime.prod_right
        intro q hqs
        have pq : q.Prime := (Nat.mem_primeFactors.mp (hss hqs)).1
        exact ((Nat.coprime_primes pa pq).mpr (fun he => ha (he ▸ hqs))).pow 2 2
      rw [Finset.prod_insert ha]
      exact hcop.mul_dvd_of_dvd_of_dvd (hp.2 a pa (Nat.mem_primeFactors.mp ham).2.1) (ih hss)
  exact haux k.primeFactors (Finset.Subset.refl _)

private theorem prod_primes_ge_nth : ∀ (s : Finset ℕ),
    (∀ p ∈ s, p.Prime) →
    ∏ i ∈ Finset.range s.card, Nat.nth Nat.Prime i ≤ ∏ p ∈ s, p := by
  intro s
  induction hcard : s.card generalizing s with
  | zero => intro _; rw [Finset.card_eq_zero.mp hcard]; simp
  | succ c ih =>
    intro hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.max' hne
    have hm_mem : m ∈ s := Finset.max'_mem s hne
    have hm_prime : m.Prime := hs m hm_mem
    let t := s.erase m
    have ht_card : t.card = c := by
      change (s.erase m).card = c; rw [Finset.card_erase_of_mem hm_mem, hcard]; rfl
    have ht_prime : ∀ p ∈ t, p.Prime := fun p hp => hs p (Finset.mem_of_mem_erase hp)
    have ht_lt : ∀ p ∈ t, p < m := fun p hp =>
      lt_of_le_of_ne (Finset.le_max' s p (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp)
    have hih : ∏ i ∈ Finset.range c, Nat.nth Nat.Prime i ≤ ∏ p ∈ t, p := ih t ht_card ht_prime
    have hcount_ge : c ≤ Nat.count Nat.Prime m := by
      rw [Nat.count_eq_card_filter_range]
      have hsub : t ⊆ (Finset.range m).filter Nat.Prime := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ht_lt p hp), ht_prime p hp⟩
      calc c = t.card := ht_card.symm
        _ ≤ ((Finset.range m).filter Nat.Prime).card := Finset.card_le_card hsub
    have hm_ge : Nat.nth Nat.Prime c ≤ m :=
      (Nat.nth_monotone Nat.infinite_setOfPred_prime hcount_ge).trans_eq (Nat.nth_count hm_prime)
    rw [Finset.prod_range_succ, ← Finset.mul_prod_erase s (fun x => x) hm_mem, Nat.mul_comm m]
    exact Nat.mul_le_mul hih hm_ge

private theorem nth_prime_eq (i q : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q = i) :
    Nat.nth Nat.Prime i = q := by rw [← hc]; exact Nat.nth_count hq

private theorem primorial_16 : ∏ i ∈ Finset.range 16, Nat.nth Nat.Prime i = 32589158477190044730 := by
  have h0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_eq 0 2 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_eq 1 3 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_eq 2 5 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_eq 3 7 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_eq 4 11 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_eq 5 13 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h6 : Nat.nth Nat.Prime 6 = 17 := nth_prime_eq 6 17 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h7 : Nat.nth Nat.Prime 7 = 19 := nth_prime_eq 7 19 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h8 : Nat.nth Nat.Prime 8 = 23 := nth_prime_eq 8 23 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h9 : Nat.nth Nat.Prime 9 = 29 := nth_prime_eq 9 29 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h10 : Nat.nth Nat.Prime 10 = 31 := nth_prime_eq 10 31 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h11 : Nat.nth Nat.Prime 11 = 37 := nth_prime_eq 11 37 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h12 : Nat.nth Nat.Prime 12 = 41 := nth_prime_eq 12 41 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h13 : Nat.nth Nat.Prime 13 = 43 := nth_prime_eq 13 43 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h14 : Nat.nth Nat.Prime 14 = 47 := nth_prime_eq 14 47 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h15 : Nat.nth Nat.Prime 15 = 53 := nth_prime_eq 15 53 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]; norm_num

private theorem primorial_17 : ∏ i ∈ Finset.range 17, Nat.nth Nat.Prime i = 1922760350154212639070 := by
  have h16 : Nat.nth Nat.Prime 16 = 59 := nth_prime_eq 16 59 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  rw [Finset.prod_range_succ, primorial_16, h16]; norm_num

private theorem primorial_18 : ∏ i ∈ Finset.range 18, Nat.nth Nat.Prime i = 117288381359406970983270 := by
  have h17 : Nat.nth Nat.Prime 17 = 61 := nth_prime_eq 17 61 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  rw [Finset.prod_range_succ, primorial_17, h17]; norm_num

private theorem primorial_19 : ∏ i ∈ Finset.range 19, Nat.nth Nat.Prime i = 7858321551080267055879090 := by
  have h18 : Nat.nth Nat.Prime 18 = 67 := nth_prime_eq 18 67 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  rw [Finset.prod_range_succ, primorial_18, h18]; norm_num

private theorem primorial_20 : ∏ i ∈ Finset.range 20, Nat.nth Nat.Prime i = 557940830126698960967415390 := by
  have h19 : Nat.nth Nat.Prime 19 = 71 := nth_prime_eq 19 71 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  rw [Finset.prod_range_succ, primorial_19, h19]; norm_num

private theorem card_ge_primorial_sq {k r P : ℕ} (hp : Powerful k) (hr : r ≤ k.primeFactors.card)
    (hP : ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i = P) : P ^ 2 ≤ k := by
  have hrad := prod_primes_ge_nth k.primeFactors (fun p h => (Nat.mem_primeFactors.mp h).1)
  have hle : P ≤ ∏ p ∈ k.primeFactors, p := by
    calc P = ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i := hP.symm
      _ ≤ ∏ i ∈ Finset.range k.primeFactors.card, Nat.nth Nat.Prime i :=
          Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hr)
            (fun i _ _ => (Nat.prime_nth_prime i).pos)
      _ ≤ ∏ p ∈ k.primeFactors, p := hrad
  exact (Nat.pow_le_pow_left hle 2).trans (Nat.le_of_dvd hp.1 (rad_sq_dvd hp))

/-- k has 10 prime factors (≥ 41856930490307832900), l has at least 4. -/
def H1 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors.card = 10 → 4 ≤ l.primeFactors.card → 41856930490307832900 ≤ k →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- k has 11 prime factors (≥ 40224510201185827416900), l has at least 4. -/
def H2 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors.card = 11 → 4 ≤ l.primeFactors.card → 40224510201185827416900 ≤ k →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- k has at least 12 prime factors (carrying r = 12..20 bounds up to 3.11e53), l has at least 4. -/
def H3 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  12 ≤ k.primeFactors.card → 4 ≤ l.primeFactors.card →
  55067354465423397733736100 ≤ k →
  (13 ≤ k.primeFactors.card → 92568222856376731590410384100 ≤ k) →
  (14 ≤ k.primeFactors.card → 171158644061440576710668800200900 ≤ k) →
  (15 ≤ k.primeFactors.card → 378089444731722233953867379643788100 ≤ k) →
  (16 ≤ k.primeFactors.card → 1062053250251407755176413469419400772900 ≤ k) →
  (17 ≤ k.primeFactors.card → 3697007364125150395769095287048934090464900 ≤ k) →
  (18 ≤ k.primeFactors.card → 13756564401909684622656803563109083750619892900 ≤ k) →
  (19 ≤ k.primeFactors.card → 61753217600172574271106391194796676956532699228100 ≤ k) →
  (20 ≤ k.primeFactors.card → 311297969922469946900647318012970048537881336808852100 ≤ k) →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a384004_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 n k m l hek hel hne hkc hlc hk10 hk11 hk12 hk13 hk14 hk15 hk16
  by_cases c10 : k.primeFactors.card = 10
  · exact h1 n k m l hek hel hne c10 hlc hk10
  · by_cases c11 : k.primeFactors.card = 11
    · exact h2 n k m l hek hel hne c11 hlc (hk11 (by omega))
    · have h12 : 12 ≤ k.primeFactors.card := by omega
      exact h3 n k m l hek hel hne h12 hlc (hk12 h12) hk13 hk14 hk15 hk16
        (fun hr => (by norm_num : 3697007364125150395769095287048934090464900 ≤ 1922760350154212639070 ^ 2).trans (card_ge_primorial_sq hek.2.2.1 hr primorial_17))
        (fun hr => (by norm_num : 13756564401909684622656803563109083750619892900 ≤ 117288381359406970983270 ^ 2).trans (card_ge_primorial_sq hek.2.2.1 hr primorial_18))
        (fun hr => (by norm_num : 61753217600172574271106391194796676956532699228100 ≤ 7858321551080267055879090 ^ 2).trans (card_ge_primorial_sq hek.2.2.1 hr primorial_19))
        (fun hr => (by norm_num : 311297969922469946900647318012970048537881336808852100 ≤ 557940830126698960967415390 ^ 2).trans (card_ge_primorial_sq hek.2.2.1 hr primorial_20))

end OMA.R_oeis_a384004_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
