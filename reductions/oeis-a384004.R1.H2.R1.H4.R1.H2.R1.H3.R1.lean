import OMAReductions.R_oeis_a384004_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-!
Reduce OMA.R_oeis_a384004_R1_H2_R1_H4_R1_H2_R1.H3 (k has 5 distinct prime factors, l has at least 6) by:
1. Proving smooth235711_of_card5_ne: whenever k.primeFactors.card = 5 and k.primeFactors ≠ {2, 3, 5, 7, 11},
   smoothObstruct' {2, 3, 5, 7, 11} n holds (via strict dominance of the sorted 5-tuple).
2. Proving primorial-square lower bounds for l at r = 11, 12 (up to 55067354465423397733736100).
3. Two-way split:
   - H1: k.primeFactors = {2, 3, 5, 7, 11};
   - H2: k.primeFactors ≠ {2, 3, 5, 7, 11} (carrying smoothObstruct' {2, 3, 5, 7, 11} n).
-/

namespace OMA.R_oeis_a384004_R1_H2_R1_H4_R1_H2_R1_H3_R1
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

private theorem primorial_11 : ∏ i ∈ Finset.range 11, Nat.nth Nat.Prime i = 200560490130 := by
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
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  norm_num

private theorem primorial_12 : ∏ i ∈ Finset.range 12, Nat.nth Nat.Prime i = 7420738134810 := by
  have h11 : Nat.nth Nat.Prime 11 = 37 := nth_prime_eq 11 37 (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
  rw [Finset.prod_range_succ, primorial_11, h11]; norm_num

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

private theorem smooth235711_of_card5_ne {n k : ℕ} (he : elig' n k)
    (hc : k.primeFactors.card = 5) (hne : k.primeFactors ≠ {2, 3, 5, 7, 11}) :
    smoothObstruct' {2, 3, 5, 7, 11} n := by
  let L := k.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 5 := by rw [Finset.length_sort, hc]
  have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort k.primeFactors (· ≤ ·)
  have hnodup : L.Nodup := Finset.sort_nodup k.primeFactors (· ≤ ·)
  have hmem : ∀ x, x ∈ L ↔ x ∈ k.primeFactors := fun x => Finset.mem_sort (· ≤ ·)
  obtain ⟨a, b, c, d, e, hL⟩ : ∃ a b c d e, L = [a, b, c, d, e] := by
    match L, hlen with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  rw [hL] at hsorted hnodup hmem
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hsorted
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  have hab : a < b := lt_of_le_of_ne hsorted.1.1 hnodup.1.1
  have hbc : b < c := lt_of_le_of_ne hsorted.2.1.1 hnodup.2.1.1
  have hcd : c < d := lt_of_le_of_ne hsorted.2.2.1.1 hnodup.2.2.1.1
  have hde : d < e := lt_of_le_of_ne hsorted.2.2.2.1 hnodup.2.2.2.1
  have hset : k.primeFactors = {a, b, c, d, e} := by
    ext x
    rw [← hmem x]
    simp
  have ha : a.Prime := (Nat.mem_primeFactors.mp (by rw [hset]; simp)).1
  have hc' : c.Prime := (Nat.mem_primeFactors.mp (by rw [hset]; simp)).1
  have hd : d.Prime := (Nat.mem_primeFactors.mp (by rw [hset]; simp)).1
  have he' : e.Prime := (Nat.mem_primeFactors.mp (by rw [hset]; simp)).1
  have ha2 : 2 ≤ a := ha.two_le
  have hb3 : 3 ≤ b := by omega
  have hc5 : 5 ≤ c := by
    by_contra h
    have : c = 4 := by omega
    subst this
    exact (by decide : ¬ Nat.Prime 4) hc'
  have hd7 : 7 ≤ d := by
    by_contra h
    have : d = 6 := by omega
    subst this
    exact (by decide : ¬ Nat.Prime 6) hd
  have he11 : 11 ≤ e := by
    by_contra h
    have : e = 8 ∨ e = 9 ∨ e = 10 := by omega
    rcases this with h8 | h9 | h10
    · subst h8; exact (by decide : ¬ Nat.Prime 8) he'
    · subst h9; exact (by decide : ¬ Nat.Prime 9) he'
    · subst h10; exact (by decide : ¬ Nat.Prime 10) he'
  have hstrict : 2 < a ∨ 3 < b ∨ 5 < c ∨ 7 < d ∨ 11 < e := by
    by_contra h
    push Not at h
    have heq : a = 2 ∧ b = 3 ∧ c = 5 ∧ d = 7 ∧ e = 11 := by omega
    rw [hset, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2] at hne
    exact hne rfl
  let f : ℕ → ℕ := fun x =>
    if x = a then 2 else if x = b then 3 else if x = c then 5 else if x = d then 7 else 11
  have hfa : f a = 2 := by simp [f]
  have hfb : f b = 3 := by simp [f, show b ≠ a by omega]
  have hfc : f c = 5 := by simp [f, show c ≠ a by omega, show c ≠ b by omega]
  have hfd : f d = 7 := by simp [f, show d ≠ a by omega, show d ≠ b by omega, show d ≠ c by omega]
  have hfe : f e = 11 := by
    simp [f, show e ≠ a by omega, show e ≠ b by omega, show e ≠ c by omega, show e ≠ d by omega]
  apply he.2.2.2.2.2.2.2.2.2 {2, 3, 5, 7, 11} (by decide) f
  · intro x hx
    rw [hset] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxa | hxb | hxc | hxd | hxe
    · rw [hxa, hfa]; simp
    · rw [hxb, hfb]; simp
    · rw [hxc, hfc]; simp
    · rw [hxd, hfd]; simp
    · rw [hxe, hfe]; simp
  · intro x hx y hy hxy
    rw [hset] at hx hy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hxa | hxb | hxc | hxd | hxe <;> rcases hy with hya | hyb | hyc | hyd | hye <;>
      simp_all
  · intro x hx
    rw [hset] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxa | hxb | hxc | hxd | hxe
    · rw [hxa, hfa]; exact ha2
    · rw [hxb, hfb]; exact hb3
    · rw [hxc, hfc]; exact hc5
    · rw [hxd, hfd]; exact hd7
    · rw [hxe, hfe]; exact he11
  · left
    rcases hstrict with hlt | hlt | hlt | hlt | hlt
    · exact ⟨a, by rw [hset]; simp, by rw [hfa]; exact hlt⟩
    · exact ⟨b, by rw [hset]; simp, by rw [hfb]; exact hlt⟩
    · exact ⟨c, by rw [hset]; simp, by rw [hfc]; exact hlt⟩
    · exact ⟨d, by rw [hset]; simp, by rw [hfd]; exact hlt⟩
    · exact ⟨e, by rw [hset]; simp, by rw [hfe]; exact hlt⟩

/-- Eligible k with primeFactors = {2, 3, 5, 7, 11} paired with l having at least 6 prime factors (r = 7..12 bounds). -/
def H1 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors = {2, 3, 5, 7, 11} → 6 ≤ l.primeFactors.card →
  (7 ≤ l.primeFactors.card → 260620460100 ≤ l) →
  (8 ≤ l.primeFactors.card → 94083986096100 ≤ l) →
  (9 ≤ l.primeFactors.card → 49770428644836900 ≤ l) →
  (10 ≤ l.primeFactors.card → 41856930490307832900 ≤ l) →
  (11 ≤ l.primeFactors.card → 40224510201185827416900 ≤ l) →
  (12 ≤ l.primeFactors.card → 55067354465423397733736100 ≤ l) →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- Eligible k with 5 prime factors ≠ {2, 3, 5, 7, 11} (carrying {2, 3, 5, 7, 11}-smooth obstruction) paired with l having at least 6 (r = 7..12 bounds). -/
def H2 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors.card = 5 → k.primeFactors ≠ {2, 3, 5, 7, 11} →
  smoothObstruct' {2, 3, 5, 7, 11} n → 6 ≤ l.primeFactors.card →
  (7 ≤ l.primeFactors.card → 260620460100 ≤ l) →
  (8 ≤ l.primeFactors.card → 94083986096100 ≤ l) →
  (9 ≤ l.primeFactors.card → 49770428644836900 ≤ l) →
  (10 ≤ l.primeFactors.card → 41856930490307832900 ≤ l) →
  (11 ≤ l.primeFactors.card → 40224510201185827416900 ≤ l) →
  (12 ≤ l.primeFactors.card → 55067354465423397733736100 ≤ l) →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

theorem main : H1 → H2 → OMA.R_oeis_a384004_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 n k m l hek hel hne hkc hl6 hl7 hl8 hl9 hl10
  have hl11 : 11 ≤ l.primeFactors.card → 40224510201185827416900 ≤ l :=
    fun hr => (by norm_num : 40224510201185827416900 ≤ 200560490130 ^ 2).trans
      (card_ge_primorial_sq hel.2.2.1 hr primorial_11)
  have hl12 : 12 ≤ l.primeFactors.card → 55067354465423397733736100 ≤ l :=
    fun hr => (by norm_num : 55067354465423397733736100 ≤ 7420738134810 ^ 2).trans
      (card_ge_primorial_sq hel.2.2.1 hr primorial_12)
  by_cases hpf : k.primeFactors = {2, 3, 5, 7, 11}
  · exact h1 n k m l hek hel hne hpf hl6 hl7 hl8 hl9 hl10 hl11 hl12
  · exact h2 n k m l hek hel hne hkc hpf (smooth235711_of_card5_ne hek hkc hpf)
      hl6 hl7 hl8 hl9 hl10 hl11 hl12

end OMA.R_oeis_a384004_R1_H2_R1_H4_R1_H2_R1_H3_R1
