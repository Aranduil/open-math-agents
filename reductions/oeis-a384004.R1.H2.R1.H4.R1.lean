import OMAReductions.R_oeis_a384004_R1_H2_R1
import Mathlib

/-!
Reduce OMA.R_oeis_a384004_R1_H2_R1.H4 by:
1. Proving the general primorial-square lower bound for powerful numbers:
   if k is powerful and r ≤ k.primeFactors.card, then (∏ i ∈ range r, Nat.nth Nat.Prime i)^2 ≤ k.
2. Instantiating it for r = 7 and r = 8:
   - 7 ≤ k.primeFactors.card → 260620460100 ≤ k (510510^2, a 289x jump over 901800900);
   - 8 ≤ k.primeFactors.card → 94083986096100 ≤ k (9699690^2, a 104329x jump over 901800900).
3. Symmetric three-way split of the eligible pairs with 4 ≤ card(pf k) and 4 ≤ card(pf l):
   - H1: (4, 4);
   - H2: (5, ≥ 4);
   - H3: (≥ 6, ≥ 4) carrying the sharpened r = 7 and r = 8 lower bounds.
-/

namespace OMA.R_oeis_a384004_R1_H2_R1_H4_R1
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
            Nat.nth_monotone (Nat.infinite_setOfPred_prime) hcount_ge
        _ = m := Nat.nth_count hm_prime
    rw [Finset.prod_range_succ, ← Finset.mul_prod_erase s (fun x => x) hm_mem, Nat.mul_comm m]
    exact Nat.mul_le_mul hih hm_ge

private theorem nth_prime_le_check (i q : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← hc]
  exact Nat.nth_count hq

private theorem primorial_7 : ∏ i ∈ Finset.range 7, Nat.nth Nat.Prime i = 510510 := by
  have h0 : Nat.nth Nat.Prime 0 = 2 := by
    exact nth_prime_le_check 0 2 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h1 : Nat.nth Nat.Prime 1 = 3 := by
    exact nth_prime_le_check 1 3 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h2 : Nat.nth Nat.Prime 2 = 5 := by
    exact nth_prime_le_check 2 5 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h3 : Nat.nth Nat.Prime 3 = 7 := by
    exact nth_prime_le_check 3 7 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h4 : Nat.nth Nat.Prime 4 = 11 := by
    exact nth_prime_le_check 4 11 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h5 : Nat.nth Nat.Prime 5 = 13 := by
    exact nth_prime_le_check 5 13 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h6 : Nat.nth Nat.Prime 6 = 17 := by
    exact nth_prime_le_check 6 17 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, h0, h1, h2, h3, h4, h5, h6]
  norm_num

private theorem primorial_8 : ∏ i ∈ Finset.range 8, Nat.nth Nat.Prime i = 9699690 := by
  have h7 : Nat.nth Nat.Prime 7 = 19 := by
    exact nth_prime_le_check 7 19 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  rw [Finset.prod_range_succ, primorial_7, h7]
  norm_num

private theorem card_seven_ge {k : ℕ} (hp : Powerful k) (hr : 7 ≤ k.primeFactors.card) :
    260620460100 ≤ k := by
  have hrad := prod_primes_ge_nth k.primeFactors (fun p h => (Nat.mem_primeFactors.mp h).1)
  have hle : 510510 ≤ ∏ p ∈ k.primeFactors, p := by
    calc
      510510 = ∏ i ∈ Finset.range 7, Nat.nth Nat.Prime i := primorial_7.symm
      _ ≤ ∏ i ∈ Finset.range k.primeFactors.card, Nat.nth Nat.Prime i :=
          Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hr)
            (fun i _ _ => (Nat.prime_nth_prime i).pos)
      _ ≤ ∏ p ∈ k.primeFactors, p := hrad
  have hsq : 260620460100 ≤ (∏ p ∈ k.primeFactors, p) ^ 2 := by nlinarith
  exact hsq.trans (Nat.le_of_dvd hp.1 (rad_sq_dvd hp))

private theorem card_eight_ge {k : ℕ} (hp : Powerful k) (hr : 8 ≤ k.primeFactors.card) :
    94083986096100 ≤ k := by
  have hrad := prod_primes_ge_nth k.primeFactors (fun p h => (Nat.mem_primeFactors.mp h).1)
  have hle : 9699690 ≤ ∏ p ∈ k.primeFactors, p := by
    calc
      9699690 = ∏ i ∈ Finset.range 8, Nat.nth Nat.Prime i := primorial_8.symm
      _ ≤ ∏ i ∈ Finset.range k.primeFactors.card, Nat.nth Nat.Prime i :=
          Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hr)
            (fun i _ _ => (Nat.prime_nth_prime i).pos)
      _ ≤ ∏ p ∈ k.primeFactors, p := hrad
  have hsq : 94083986096100 ≤ (∏ p ∈ k.primeFactors, p) ^ 2 := by nlinarith
  exact hsq.trans (Nat.le_of_dvd hp.1 (rad_sq_dvd hp))

/-- Both eligible powerful numbers have exactly 4 distinct prime factors. -/
def H1 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors.card = 4 → l.primeFactors.card = 4 →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- One eligible powerful number has exactly 5 distinct prime factors, the other at least 4. -/
def H2 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors.card = 5 → 4 ≤ l.primeFactors.card →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- One eligible powerful number has at least 6 distinct prime factors (with sharpened r = 7, 8 lower bounds), the other at least 4. -/
def H3 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  6 ≤ k.primeFactors.card → 4 ≤ l.primeFactors.card →
  (7 ≤ k.primeFactors.card → 260620460100 ≤ k) →
  (8 ≤ k.primeFactors.card → 94083986096100 ≤ k) →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a384004_R1_H2_R1.H4 := by
  intro h1 h2 h3 n k m l hek hel hne hkc hlc
  by_cases hk4 : k.primeFactors.card = 4
  · by_cases hl4 : l.primeFactors.card = 4
    · exact h1 n k m l hek hel hne hk4 hl4
    · by_cases hl5 : l.primeFactors.card = 5
      · exact (h2 m l n k hel hek hne.symm hl5 hkc).symm
      · exact (h3 m l n k hel hek hne.symm (by omega) hkc
          (card_seven_ge hel.2.2.1) (card_eight_ge hel.2.2.1)).symm
  · by_cases hk5 : k.primeFactors.card = 5
    · exact h2 n k m l hek hel hne hk5 hlc
    · exact h3 n k m l hek hel hne (by omega) hlc
        (card_seven_ge hek.2.2.1) (card_eight_ge hek.2.2.1)

end OMA.R_oeis_a384004_R1_H2_R1_H4_R1
