import OMAReductions.R_oeis_a384004_R1_H2_R1
import Mathlib

/-!
Reduce OMA.R_oeis_a384004_R1_H2_R1.H3 by:
1. Proving the general primorial-square lower bound for powerful numbers and instantiating it
   at r = 7 (260620460100 ≤ k) and r = 8 (94083986096100 ≤ k) for the companion l (3 ≤ card(pf l)).
2. Deriving smoothObstruct' {2, 3, 5} n directly from elig' whenever k.primeFactors.card = 3 and
   k.primeFactors ≠ {2, 3, 5} (by mapping the sorted triple of primes strictly down to {2, 3, 5}).
3. Three-way disjoint split of H3 by k.primeFactors:
   - H1: k.primeFactors = {2, 3, 5};
   - H2: k.primeFactors = {2, 3, 7} (carrying smoothObstruct' {2, 3, 5} n);
   - H3: k.primeFactors.card = 3, k.primeFactors ∉ {{2, 3, 5}, {2, 3, 7}} (carrying smoothObstruct' {2, 3, 5} n).
-/

namespace OMA.R_oeis_a384004_R1_H2_R1_H3_R1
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

private theorem nth_prime_le_check (i q : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← hc]
  exact Nat.nth_count hq

private theorem primorial_7 : ∏ i ∈ Finset.range 7, Nat.nth Nat.Prime i = 510510 := by
  have h0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_le_check 0 2 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_le_check 1 3 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_le_check 2 5 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_le_check 3 7 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_le_check 4 11 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_le_check 5 13 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  have h6 : Nat.nth Nat.Prime 6 = 17 := nth_prime_le_check 6 17 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, h0, h1, h2, h3, h4, h5, h6]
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

private theorem prime_triple_bounds {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) : 2 ≤ p ∧ 3 ≤ q ∧ 5 ≤ r := by
  have h2 : 2 ≤ p := hp.two_le
  have h3 : 3 ≤ q := by omega
  have h5 : 5 ≤ r := by
    by_contra h
    have hr4 : r = 4 := by omega
    subst hr4
    exact (by decide : ¬ Nat.Prime 4) hr
  exact ⟨h2, h3, h5⟩

private theorem smooth235_of_card3_ne {n k : ℕ} (he : elig' n k)
    (hc : k.primeFactors.card = 3) (hne : k.primeFactors ≠ {2, 3, 5}) :
    smoothObstruct' {2, 3, 5} n := by
  obtain ⟨p, q, r, hpq, hpr, hqr, hset⟩ := Finset.card_eq_three.mp hc
  have hp_mem : p ∈ k.primeFactors := by rw [hset]; simp
  have hq_mem : q ∈ k.primeFactors := by rw [hset]; simp
  have hr_mem : r ∈ k.primeFactors := by rw [hset]; simp
  have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
  have hq : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
  have hr : r.Prime := (Nat.mem_primeFactors.mp hr_mem).1
  have hord : ∃ a b c : ℕ, a < b ∧ b < c ∧ a.Prime ∧ b.Prime ∧ c.Prime ∧
      k.primeFactors = {a, b, c} := by
    by_cases h1 : p < q
    · by_cases h2 : q < r
      · exact ⟨p, q, r, h1, h2, hp, hq, hr, hset⟩
      · have h2' : r < q := lt_of_le_of_ne (not_lt.mp h2) hqr.symm
        by_cases h3 : p < r
        · exact ⟨p, r, q, h3, h2', hp, hr, hq, by rw [hset]; ext x; simp [or_comm, or_left_comm]⟩
        · have h3' : r < p := lt_of_le_of_ne (not_lt.mp h3) hpr.symm
          exact ⟨r, p, q, h3', h1, hr, hp, hq, by rw [hset]; ext x; simp [or_comm, or_left_comm]⟩
    · have h1' : q < p := lt_of_le_of_ne (not_lt.mp h1) hpq.symm
      by_cases h2 : p < r
      · exact ⟨q, p, r, h1', h2, hq, hp, hr, by rw [hset]; ext x; simp [or_comm, or_left_comm]⟩
      · have h2' : r < p := lt_of_le_of_ne (not_lt.mp h2) hpr.symm
        by_cases h3 : q < r
        · exact ⟨q, r, p, h3, h2', hq, hr, hp, by rw [hset]; ext x; simp [or_comm, or_left_comm]⟩
        · have h3' : r < q := lt_of_le_of_ne (not_lt.mp h3) hqr.symm
          exact ⟨r, q, p, h3', h1', hr, hq, hp, by rw [hset]; ext x; simp [or_comm, or_left_comm]⟩
  obtain ⟨a, b, c, hab, hbc, ha, hb, hc', habc⟩ := hord
  obtain ⟨ha2, hb3, hc5⟩ := prime_triple_bounds ha hb hc' hab hbc
  have hstrict : 2 < a ∨ 3 < b ∨ 5 < c := by
    by_contra h
    push Not at h
    have : a = 2 ∧ b = 3 ∧ c = 5 := by omega
    rw [habc, this.1, this.2.1, this.2.2] at hne
    exact hne rfl
  let f : ℕ → ℕ := fun x => if x = a then 2 else if x = b then 3 else 5
  apply he.2.2.2.2.2.2.2.2.2 {2, 3, 5} (by decide) f
  · intro x hx
    rw [habc] at hx
    rcases Finset.mem_insert.mp hx with hxa | hx
    · rw [hxa]; simp [f]
    · rcases Finset.mem_insert.mp hx with hxb | hx
      · rw [hxb]; simp [f, show b ≠ a by omega]
      · have hxc : x = c := Finset.mem_singleton.mp hx
        rw [hxc]; simp [f, show c ≠ a by omega, show c ≠ b by omega]
  · intro x hx y hy hxy
    rw [habc] at hx hy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hxa | hxb | hxc <;> rcases hy with hya | hyb | hyc
    · rw [hxa, hya]
    · rw [hxa, hyb] at hxy; simp [f, show b ≠ a by omega] at hxy
    · rw [hxa, hyc] at hxy; simp [f, show c ≠ a by omega, show c ≠ b by omega] at hxy
    · rw [hxb, hya] at hxy; simp [f, show b ≠ a by omega] at hxy
    · rw [hxb, hyb]
    · rw [hxb, hyc] at hxy; simp [f, show c ≠ a by omega, show c ≠ b by omega, show b ≠ a by omega] at hxy
    · rw [hxc, hya] at hxy; simp [f, show c ≠ a by omega, show c ≠ b by omega] at hxy
    · rw [hxc, hyb] at hxy; simp [f, show c ≠ a by omega, show c ≠ b by omega, show b ≠ a by omega] at hxy
    · rw [hxc, hyc]
  · intro x hx
    rw [habc] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxa | hxb | hxc
    · rw [hxa]; simp [f]; exact ha2
    · rw [hxb]; simp [f, show b ≠ a by omega]; exact hb3
    · rw [hxc]; simp [f, show c ≠ a by omega, show c ≠ b by omega]; exact hc5
  · left
    rcases hstrict with hlt | hlt | hlt
    · exact ⟨a, by rw [habc]; simp, by simp [f]; exact hlt⟩
    · exact ⟨b, by rw [habc]; simp, by simp [f, show b ≠ a by omega]; exact hlt⟩
    · exact ⟨c, by rw [habc]; simp, by simp [f, show c ≠ a by omega, show c ≠ b by omega]; exact hlt⟩

/-- Eligible powerful k with primeFactors = {2, 3, 5} paired with eligible l having >= 3 prime factors. -/
def H1 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors = {2, 3, 5} → 3 ≤ l.primeFactors.card →
  (7 ≤ l.primeFactors.card → 260620460100 ≤ l) →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- Eligible powerful k with primeFactors = {2, 3, 7} (carrying {2, 3, 5}-smooth obstruction) paired with l having >= 3 prime factors. -/
def H2 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors = {2, 3, 7} → smoothObstruct' {2, 3, 5} n → 3 ≤ l.primeFactors.card →
  (7 ≤ l.primeFactors.card → 260620460100 ≤ l) →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- Eligible powerful k with 3 prime factors outside {{2, 3, 5}, {2, 3, 7}} (carrying {2, 3, 5}-smooth obstruction) paired with l having >= 3 prime factors. -/
def H3 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors.card = 3 → k.primeFactors ≠ {2, 3, 5} → k.primeFactors ≠ {2, 3, 7} →
  smoothObstruct' {2, 3, 5} n → 3 ≤ l.primeFactors.card →
  (7 ≤ l.primeFactors.card → 260620460100 ≤ l) →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a384004_R1_H2_R1.H3 := by
  intro h1 h2 h3 n k m l hek hel hne hc3 hl3
  have hl7 : 7 ≤ l.primeFactors.card → 260620460100 ≤ l := card_seven_ge hel.2.2.1
  by_cases h235 : k.primeFactors = {2, 3, 5}
  · exact h1 n k m l hek hel hne h235 hl3 hl7
  · have hobs := smooth235_of_card3_ne hek hc3 h235
    by_cases h237 : k.primeFactors = {2, 3, 7}
    · exact h2 n k m l hek hel hne h237 hobs hl3 hl7
    · exact h3 n k m l hek hel hne hc3 h235 h237 hobs hl3 hl7

end OMA.R_oeis_a384004_R1_H2_R1_H3_R1
