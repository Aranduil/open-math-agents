import OMAStatements.S_oeis_a256834

/-!
A dyadic sieve reduction for OEIS A256834 (https://oeis.org/A256834).
Credit: @atx-xxb

For n in [2^k, 2^(k+1)), write m = n^2 + 1296. The first estimate is
a lower bound along arbitrarily large blocks after removing small prime
divisors. The second is an eventual upper bound for the indices giving
p*(p+d) with p and p+d prime. The gap bound d² > 3n follows from
(2p+d)² = 4n²+5184+d² and 2p+d ≥ 2n+1. Both estimates remain open.
This adapts the dyadic argument in PR #420263.
-/

namespace OMA.R_oeis_a256834_R2

open Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6cbc09a91c1d8a041f1c0e3def45376a44fd81d8/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

private lemma factor_gap {n p d : ℕ} (hn : 5184 ≤ n)
    (he : n ^ 2 + 1296 = p * (p + d)) : 3 * n < d ^ 2 := by
  have hs : 2 * n + 1 ≤ 2 * p + d := by
    by_contra! h
    have hu := Nat.pow_le_pow_left (show 2 * p + d ≤ 2 * n by omega) 2
    nlinarith only [hu, he, Nat.zero_le (d ^ 2)]
  have hl := Nat.pow_le_pow_left hs 2
  nlinarith only [hl, he, hn]

private lemma exceptional {n : ℕ} (hn : 5184 ≤ n)
    (hr : n ^ 2 + 1296 < (n ^ 2 + 1296).minFac ^ 3)
    (hc : ¬ (n ^ 2 + 1296).Prime) :
    ∃ p d : ℕ, p.Prime ∧ (p + d).Prime ∧ p ≤ n ∧ 3 * n < d ^ 2 ∧ p + d < p ^ 2 ∧
      n ^ 2 + 1296 = p * (p + d) := by
  obtain ⟨q, hq, hpq, he⟩ := semiprime_of_rough_composite (by omega) hc hr
  let p := (n ^ 2 + 1296).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ≤ n := by
    by_contra! h
    have hsq : (n + 1) ^ 2 ≤ p * q := by
      rw [sq]
      exact Nat.mul_le_mul h (Nat.le_trans h hpq)
    rw [← show n ^ 2 + 1296 = p * q from he] at hsq
    nlinarith
  have hqp : q < p ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [← pow_succ', ← show n ^ 2 + 1296 = p * q from he]
    exact hr
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show p ≤ q from hpq)
  have hmul : n ^ 2 + 1296 = p * (p + d) := by rw [← hd]; exact he
  exact ⟨p, d, hp, hd ▸ hq, hpn, factor_gap hn hmul, by rw [← hd]; exact hqp, hmul⟩

def H1 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
    2 ^ k ≤ k * ((Ico (2 ^ k) (2 ^ (k + 1))).filter fun n : ℕ =>
      n ^ 2 + 1296 < (n ^ 2 + 1296).minFac ^ 3).card

def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    k * ((Ico (2 ^ k) (2 ^ (k + 1))).filter fun n : ℕ =>
      ∃ p d : ℕ, p.Prime ∧ (p + d).Prime ∧ p ≤ n ∧ 3 * n < d ^ 2 ∧ p + d < p ^ 2 ∧
        n ^ 2 + 1296 = p * (p + d)).card < 2 ^ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256834.main := by
  rintro lower ⟨K, upper⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k, hk, hl⟩ := lower (max 5184 (max K B))
  have hu := upper k (by omega)
  obtain ⟨n, hn, hnot⟩ := exists_mem_notMem_of_card_lt_card
    (Nat.lt_of_mul_lt_mul_left (hu.trans_le hl))
  obtain ⟨hI, hr⟩ := mem_filter.mp hn
  have hkn := (show k < 2 ^ k from Nat.lt_pow_self (by decide)).trans_le (mem_Ico.mp hI).1
  have hprime : (n ^ 2 + 1296).Prime := by
    by_contra hc
    exact hnot (mem_filter.mpr ⟨hI, exceptional (by omega) hr hc⟩)
  refine ⟨n ^ 2 + 1296, ⟨hprime, n, rfl⟩, ?_⟩
  have : B < n := by omega
  nlinarith

end OMA.R_oeis_a256834_R2
