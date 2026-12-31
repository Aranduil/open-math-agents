import OMAReductions.R_oeis_a384004_R1_H2_R1_H3_R1
import Mathlib

/-!
Reduce OMA.R_oeis_a384004_R1_H2_R1_H3_R1.H3 (k has 3 prime factors outside {{2, 3, 5}, {2, 3, 7}},
smoothObstruct' {2, 3, 5} n, l has at least 3 prime factors) by:
1. Proving the primorial-square lower bounds for l at r = 8, 9, 10 (up to 41856930490307832900).
2. Splitting on l.primeFactors.card into four disjoint cases:
   - H1: l.primeFactors.card = 3;
   - H2: l.primeFactors.card = 4;
   - H3: l.primeFactors.card = 5;
   - H4: 6 ≤ l.primeFactors.card (carrying r = 7..10 primorial-square bounds).
-/

namespace OMA.R_oeis_a384004_R1_H2_R1_H3_R1_H3_R1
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
  | zero =>
    intro _
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ c ih =>
    intro hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.max' hne
    have hm_mem : m ∈ s := Finset.max'_mem s hne
    have hm_prime : m.Prime := hs m hm_mem
    let t := s.erase m
    have ht_card : t.card = c := by
      change (s.erase m).card = c
      rw [Finset.card_erase_of_mem hm_mem, hcard]
      rfl
    have ht_prime : ∀ p ∈ t, p.Prime := fun p hp => hs p (Finset.mem_of_mem_erase hp)
    have ht_lt : ∀ p ∈ t, p < m := fun p hp =>
      lt_of_le_of_ne (Finset.le_max' s p (Finset.mem_of_mem_erase hp))
        (Finset.ne_of_mem_erase hp)
    have hih : ∏ i ∈ Finset.range c, Nat.nth Nat.Prime i ≤ ∏ p ∈ t, p := ih t ht_card ht_prime
    have hcount_ge : c ≤ Nat.count Nat.Prime m := by
      rw [Nat.count_eq_card_filter_range]
      have hsub : t ⊆ (Finset.range m).filter Nat.Prime := by
        intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ht_lt p hp), ht_prime p hp⟩
      calc
        c = t.card := ht_card.symm
        _ ≤ ((Finset.range m).filter Nat.Prime).card := Finset.card_le_card hsub
    have hm_ge : Nat.nth Nat.Prime c ≤ m := by
      calc
        Nat.nth Nat.Prime c ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime m) :=
            Nat.nth_monotone Nat.infinite_setOfPred_prime hcount_ge
        _ = m := Nat.nth_count hm_prime
    rw [Finset.prod_range_succ, ← Finset.mul_prod_erase s (fun x => x) hm_mem, Nat.mul_comm m]
    exact Nat.mul_le_mul hih hm_ge

private theorem nth_prime_eq (i q : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← hc]
  exact Nat.nth_count hq

private theorem primorial_7 : ∏ i ∈ Finset.range 7, Nat.nth Nat.Prime i = 510510 := by
  have h0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_eq 0 2 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_eq 1 3 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_eq 2 5 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_eq 3 7 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_eq 4 11 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_eq 5 13 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h6 : Nat.nth Nat.Prime 6 = 17 := nth_prime_eq 6 17 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, h0, h1, h2, h3, h4, h5, h6]
  norm_num

private theorem primorial_8 : ∏ i ∈ Finset.range 8, Nat.nth Nat.Prime i = 9699690 := by
  have h7 : Nat.nth Nat.Prime 7 = 19 := nth_prime_eq 7 19 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  rw [Finset.prod_range_succ, primorial_7, h7]; norm_num

private theorem primorial_9 : ∏ i ∈ Finset.range 9, Nat.nth Nat.Prime i = 223092870 := by
  have h8 : Nat.nth Nat.Prime 8 = 23 := nth_prime_eq 8 23 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  rw [Finset.prod_range_succ, primorial_8, h8]; norm_num

private theorem primorial_10 : ∏ i ∈ Finset.range 10, Nat.nth Nat.Prime i = 6469693230 := by
  have h9 : Nat.nth Nat.Prime 9 = 29 := nth_prime_eq 9 29 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  rw [Finset.prod_range_succ, primorial_9, h9]; norm_num

private theorem card_ge_primorial_sq {k r P : ℕ} (hp : Powerful k) (hr : r ≤ k.primeFactors.card)
    (hP : ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i = P) : P ^ 2 ≤ k := by
  have hrad := prod_primes_ge_nth k.primeFactors (fun p h => (Nat.mem_primeFactors.mp h).1)
  have hle : P ≤ ∏ p ∈ k.primeFactors, p := by
    calc
      P = ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i := hP.symm
      _ ≤ ∏ i ∈ Finset.range k.primeFactors.card, Nat.nth Nat.Prime i :=
          Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hr)
            (fun i _ _ => (Nat.prime_nth_prime i).pos)
      _ ≤ ∏ p ∈ k.primeFactors, p := hrad
  exact (Nat.pow_le_pow_left hle 2).trans (Nat.le_of_dvd hp.1 (rad_sq_dvd hp))

/-- Eligible k with 3 prime factors outside {{2, 3, 5}, {2, 3, 7}} paired with l having 3 prime factors. -/
def H1 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors.card = 3 → k.primeFactors ≠ {2, 3, 5} → k.primeFactors ≠ {2, 3, 7} →
  smoothObstruct' {2, 3, 5} n → l.primeFactors.card = 3 →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- Eligible k with 3 prime factors outside {{2, 3, 5}, {2, 3, 7}} paired with l having 4 prime factors. -/
def H2 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors.card = 3 → k.primeFactors ≠ {2, 3, 5} → k.primeFactors ≠ {2, 3, 7} →
  smoothObstruct' {2, 3, 5} n → l.primeFactors.card = 4 →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- Eligible k with 3 prime factors outside {{2, 3, 5}, {2, 3, 7}} paired with l having 5 prime factors. -/
def H3 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors.card = 3 → k.primeFactors ≠ {2, 3, 5} → k.primeFactors ≠ {2, 3, 7} →
  smoothObstruct' {2, 3, 5} n → l.primeFactors.card = 5 →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- Eligible k with 3 prime factors outside {{2, 3, 5}, {2, 3, 7}} paired with l having at least 6 prime factors (r = 7..10 bounds). -/
def H4 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors.card = 3 → k.primeFactors ≠ {2, 3, 5} → k.primeFactors ≠ {2, 3, 7} →
  smoothObstruct' {2, 3, 5} n → 6 ≤ l.primeFactors.card →
  (7 ≤ l.primeFactors.card → 260620460100 ≤ l) →
  (8 ≤ l.primeFactors.card → 94083986096100 ≤ l) →
  (9 ≤ l.primeFactors.card → 49770428644836900 ≤ l) →
  (10 ≤ l.primeFactors.card → 41856930490307832900 ≤ l) →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a384004_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 n k m l hek hel hne hc3 h235 h237 hobs hl3 hl7
  by_cases c3 : l.primeFactors.card = 3
  · exact h1 n k m l hek hel hne hc3 h235 h237 hobs c3
  · by_cases c4 : l.primeFactors.card = 4
    · exact h2 n k m l hek hel hne hc3 h235 h237 hobs c4
    · by_cases c5 : l.primeFactors.card = 5
      · exact h3 n k m l hek hel hne hc3 h235 h237 hobs c5
      · exact h4 n k m l hek hel hne hc3 h235 h237 hobs (by omega) hl7
          (fun hr => (by norm_num : 94083986096100 ≤ 9699690 ^ 2).trans (card_ge_primorial_sq hel.2.2.1 hr primorial_8))
          (fun hr => (by norm_num : 49770428644836900 ≤ 223092870 ^ 2).trans (card_ge_primorial_sq hel.2.2.1 hr primorial_9))
          (fun hr => (by norm_num : 41856930490307832900 ≤ 6469693230 ^ 2).trans (card_ge_primorial_sq hel.2.2.1 hr primorial_10))

end OMA.R_oeis_a384004_R1_H2_R1_H3_R1_H3_R1
