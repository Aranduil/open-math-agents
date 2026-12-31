import OMAStatements.S_oeis_a237615_c2
import Mathlib

-- Reduction oeis-a237615-c2.R2
-- Credit: @thatoneguy006
-- Zhi-Wei Sun, OEIS A237615(i), arXiv:1402.6641, Conjecture 2.1(ii), δ=0.
-- Corrected formalization by @azmiozgen. Thanks to @svengeboers (PR 403578)
-- for the witness formulation excluding k=1.

namespace OMA.R_oeis_a237615_c2_R2

open OMA.S_oeis_a237615_c2
open scoped Classical

/-- Lower bound after sieving u = π(kn) for small factors. The survivors
    may still be composite. The proposed bound is a new conjecture. -/
def H1 : Prop :=
  ∀ n : ℕ, 1024 ≤ n →
    let Q := (Finset.Ico 2 n).filter fun k => (k^2 + k - 1).Prime
    Q.card < 2 * Nat.log 2 n * (Q.filter fun k =>
      let u := Nat.primeCounting (k*n)
      u^3 < u.minFac^7).card

/-- A conjectural upper bound for hits in windows indexed by products of
    two primes of comparable size. Count each k only once. -/
def H2 : Prop :=
  ∀ n : ℕ, 1024 ≤ n →
    let Q := (Finset.Ico 2 n).filter fun k => (k^2 + k - 1).Prime
    2 * Nat.log 2 n * (Q.filter fun k =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q^3 < p^4 ∧
        Nat.nth Nat.Prime (p*q - 1) ≤ k*n ∧ k*n < Nat.nth Nat.Prime (p*q)).card ≤ Q.card

/-- A finite search, using only the first 128 possible indices. -/
def H3 : Prop :=
  ∀ n : Fin 1024, 5 < n.val → ∃ k : Fin 128, 2 ≤ k.val ∧ k.val < n.val ∧
    (k.val^2 + k.val - 1).Prime ∧ (Nat.primeCounting (k.val*n.val)).Prime

lemma composite_survivor {u : ℕ} (hu : 2 ≤ u) (hs : u^3 < u.minFac^7)
    (hn : ¬ u.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q^3 < p^4 ∧ u = p*q := by
  let p := u.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have lt : p < u := (Nat.not_prime_iff_minFac_lt hu).mp hn
  obtain ⟨q, hq⟩ : ∃ q, u = p*q := Nat.minFac_dvd u
  have ge : 2 ≤ q := by
    by_contra h
    rcases show q = 0 ∨ q = 1 by omega with h0 | h1
    · rw [h0, Nat.mul_zero] at hq
      omega
    · rw [h1, Nat.mul_one] at hq
      omega
  have dv : q ∣ u := ⟨p, by rw [hq, Nat.mul_comm]⟩
  have bal : q^3 < p^4 := by
    have hmul : p^3 * q^3 < p^3 * p^4 := by
      rw [← mul_pow, ← pow_add, ← hq]
      exact hs
    exact Nat.lt_of_mul_lt_mul_left hmul
  refine ⟨p, q, hp, ?_, Nat.minFac_le_of_dvd ge dv, bal, hq⟩
  by_contra nq
  have hmin : p ≤ q.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q ≠ 1)).two_le ((Nat.minFac_dvd q).trans dv)
  have sq : p^2 ≤ q := (Nat.pow_le_pow_left hmin 2).trans
    (Nat.minFac_sq_le_self (by omega) nq)
  apply not_le_of_gt bal
  calc
    p^4 ≤ p^6 := Nat.pow_le_pow_right hp.pos (by decide)
    _ = (p^2)^3 := by ring
    _ ≤ q^3 := Nat.pow_le_pow_left sq 3

/-- Nat.nth uses zero-based indices and π counts the right endpoint. -/
lemma prime_window {v d : ℕ} (hd : 0 < d) :
    Nat.primeCounting v = d ↔
      Nat.nth Nat.Prime (d - 1) ≤ v ∧ v < Nat.nth Nat.Prime d := by
  change Nat.count Nat.Prime (v+1) = d ↔ _
  have low : Nat.nth Nat.Prime (d-1) ≤ v ↔ d-1 < Nat.count Nat.Prime (v+1) :=
    Nat.lt_succ_iff.symm.trans (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).symm
  have high : v < Nat.nth Nat.Prime d ↔ Nat.count Nat.Prime (v+1) ≤ d :=
    Nat.succ_le_iff.symm.trans (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).symm
  rw [low, high]
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a237615_c2.main := by
  intro lower upper initial n hn
  unfold a
  apply Finset.card_pos.mpr
  by_cases big : 1024 ≤ n
  · have many := lower n big
    have few := upper n big
    by_contra empty
    apply not_le_of_gt many
    refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) few
    intro k hk
    obtain ⟨mem, hs⟩ := Finset.mem_filter.mp hk
    obtain ⟨bounds, prime⟩ := Finset.mem_filter.mp mem
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp bounds
    have comp : ¬ (Nat.primeCounting (k*n)).Prime := by
      intro hprime
      exact empty ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_Ioo.mpr ⟨by omega, hi⟩, prime, hprime⟩⟩
    have ge : 2 ≤ Nat.primeCounting (k*n) := by
      have kn : 3 ≤ k*n := le_trans (by omega : 3 ≤ n)
        (by simpa using Nat.mul_le_mul_right n (show 1 ≤ k by omega))
      exact (by decide : 2 ≤ Nat.primeCounting 3).trans (Nat.monotone_primeCounting kn)
    obtain ⟨p, q, hp, hq, le, bal, eq⟩ := composite_survivor ge hs comp
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨bounds, prime⟩,
      p, q, hp, hq, le, bal, ?_⟩
    exact (prime_window (Nat.mul_pos hp.pos hq.pos)).mp eq
  · obtain ⟨k, lo, hi, hp, hq⟩ := initial ⟨n, by omega⟩ hn
    exact ⟨k.val, Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by omega, hi⟩, hp, hq⟩⟩

end OMA.R_oeis_a237615_c2_R2
