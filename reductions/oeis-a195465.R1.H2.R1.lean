import OMAReductions.R_oeis_a195465_R1

/-!
For scales 2 through 5 the least gap primes are respectively 59, 71, 29 and 59.
The finite certificates below verify both minimality and primality of the twin.
For larger scales the exceptional starting prime 2, consecutive primes four
apart, and consecutive primes at least six apart give three separate questions.
-/

namespace OMA.R_oeis_a195465_R1_H2_R1

open OMA.S_oeis_a195465

private lemma gap_of_twin_interval {n a : ℕ} (ha : a.Prime) (ht : (a + 2).Prime)
    (h : ∀ r : ℕ, n * a < r → r < n * (a + 2) → ¬r.Prime) : NGap n a := by
  refine ⟨ha, ?_⟩
  intro q _ haq hnext r hr hrq
  have hq : q ≤ a + 2 := by
    by_contra! hlt
    exact hnext (a + 2) (by omega) hlt ht
  exact h r hr (hrq.trans_le (Nat.mul_le_mul_left n hq))

/-- Check a least gap prime using finite intervals. Every earlier prime has
a consecutive successor and a prime strictly between their scaled values. -/
private lemma certify_least (n a : ℕ) (ha : a.Prime) (ht : (a + 2).Prime)
    (hg : ∀ r : Fin (n * (a + 2)), n * a < r.val → ¬r.val.Prime)
    (hs : ∀ p : Fin a, p.val.Prime →
      ∃ q : Fin (a + 1), q.val.Prime ∧ p.val < q.val ∧
        (∀ d : Fin q.val, p.val < d.val → ¬d.val.Prime) ∧
        ∃ r : Fin (n * q.val), n * p.val < r.val ∧ r.val.Prime) :
    IsLeast {p | NGap n p} a ∧ (a + 2).Prime := by
  refine ⟨⟨gap_of_twin_interval ha ht (fun r lo hi => hg ⟨r, hi⟩ lo), ?_⟩, ht⟩
  intro p hp
  change NGap n p at hp
  by_contra! hpa
  obtain ⟨q, hq, hpq, hnext, r, hr, hprime⟩ := hs ⟨p, hpa⟩ hp.1
  exact hp.2 q hq hpq (fun d lo hi => hnext ⟨d, hi⟩ lo) r hr r.isLt hprime

private lemma small_scales (n : ℕ) (hn : 2 ≤ n) (hmax : n ≤ 5) :
    ∃ a : ℕ, IsLeast {p | NGap n p} a ∧ (a + 2).Prime := by
  interval_cases n
  · refine ⟨59, certify_least 2 59 ?_ ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨71, certify_least 3 71 ?_ ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨29, certify_least 4 29 ?_ ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨59, certify_least 5 59 ?_ ?_ ?_ ?_⟩ <;> decide +kernel

/-- A prime strictly between 2n and 3n excludes 2 as an n-gap prime. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → ∃ r : ℕ, r.Prime ∧ n * 2 < r ∧ r < n * 3

/-- For a consecutive prime pair four apart, find an earlier twin pair
whose scaled open interval contains no primes. -/
def H2 : Prop := ∀ n p : ℕ, 6 ≤ n → 3 ≤ p → p.Prime → ¬(p + 2).Prime →
    (p + 4).Prime → (∀ r : ℕ, n * p < r → r < n * (p + 4) → ¬r.Prime) →
    ∃ a : ℕ, a < p ∧ a.Prime ∧ (a + 2).Prime ∧
      ∀ r : ℕ, n * a < r → r < n * (a + 2) → ¬r.Prime

/-- For wider consecutive prime pairs the full scaled interval matters.
At n = 17 and p = 1847 the first 4n-wide interval is empty of primes,
but 31469 lies below 17 times the next prime, 1861. -/
def H3 : Prop := ∀ n p q : ℕ, 6 ≤ n → 3 ≤ p → p.Prime → q.Prime → p + 6 ≤ q →
    (∀ d : ℕ, p < d → d < q → ¬d.Prime) →
    (∀ r : ℕ, n * p < r → r < n * q → ¬r.Prime) →
    ∃ a : ℕ, a < p ∧ a.Prime ∧ (a + 2).Prime ∧
      ∀ r : ℕ, n * a < r → r < n * (a + 2) → ¬r.Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a195465_R1.H2 := by
  intro hexception hfour hwide n p hn hp hnt
  by_cases hs : n ≤ 5
  · obtain ⟨a, hleast, ht⟩ := small_scales n hn hs
    exact ⟨a, lt_of_le_of_ne (hleast.2 hp) (fun heq => hnt (heq ▸ ht)), hleast.1, ht⟩
  have hn6 : 6 ≤ n := by omega
  by_cases hp2 : p = 2
  · subst p
    obtain ⟨r, hprime, hlo, hhi⟩ := hexception n hn6
    exact (hp.2 3 (by decide) (by decide) (by intro d h1 h2; omega) r hlo hhi hprime).elim
  have hp3 : 3 ≤ p := by have := hp.1.two_le; omega
  have exists_next : ∃ q : ℕ, p < q ∧ q.Prime := by
    obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (p + 1)
    exact ⟨q, by omega, hprime⟩
  let q := Nat.find exists_next
  obtain ⟨hpq, hq⟩ : p < q ∧ q.Prime := Nat.find_spec exists_next
  have hnext (d : ℕ) (lo : p < d) (hi : d < q) : ¬d.Prime := fun hd =>
    (Nat.find_min exists_next hi) ⟨lo, hd⟩
  have hscaled := hp.2 q hq hpq hnext
  obtain ⟨a, hap, ha, hat, hg⟩ : ∃ a : ℕ, a < p ∧ a.Prime ∧ (a + 2).Prime ∧
      ∀ r : ℕ, n * a < r → r < n * (a + 2) → ¬r.Prime := by
    by_cases h4 : q = p + 4
    · exact hfour n p hn6 hp3 hp.1 hnt (h4 ▸ hq) (h4 ▸ hscaled)
    · have h2 : q ≠ p + 2 := fun h => hnt (h ▸ hq)
      obtain ⟨k, hk⟩ := hp.1.odd_of_ne_two hp2
      obtain ⟨l, hl⟩ := hq.odd_of_ne_two (by omega)
      exact hwide n p q hn6 hp3 hp.1 hq (by omega) hnext hscaled
  exact ⟨a, hap, gap_of_twin_interval ha hat hg, hat⟩

end OMA.R_oeis_a195465_R1_H2_R1
