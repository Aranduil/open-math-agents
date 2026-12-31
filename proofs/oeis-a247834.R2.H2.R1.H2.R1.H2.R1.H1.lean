import OMAReductions.R_oeis_a247834_R2_H2_R1_H2_R1_H2_R1

/-!
# Four primes in short intervals between square roots of cubes

For every integer n from 601 through 1200, we certify at least four primes
strictly above sqrt(n^3) and at most sqrt((n+2)^3). Neither endpoint index
needs to be prime. The two-prime assertion for consecutive primes follows
by monotonicity.

Related computations for the distinct question of empty unit intervals
appear in OEIS A144140 and Chamberland and Straub, Weakening the Legendre
Conjecture, Example 4.1. The proof here uses no external prime data.
-/

namespace CubeWindows

/-- A number below 205 squared passes this sieve precisely when it is
prime and larger than 204. Only the forward direction is needed. -/
def hit (n : ℕ) : Bool :=
  decide (204 < n ∧ n < 205 ^ 2 ∧ Nat.gcd n (Nat.factorial 204) = 1)

theorem prime_of_hit {n : ℕ} (h : hit n = true) : n.Prime := by
  simp only [hit, decide_eq_true_eq] at h
  obtain ⟨lo, hi, hg⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro d hd hdn hdvd
  have hs : n.sqrt < 205 := Nat.sqrt_lt.mpr hi
  have hfac : d ∣ Nat.factorial 204 := Nat.dvd_factorial (by omega) (by omega)
  have h1 := Nat.dvd_gcd hdvd hfac
  rw [hg, Nat.dvd_one] at h1
  omega

/-- Count the survivors in (a, a+w]. -/
def score (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | w+1 => score a w + (hit (a + w + 1)).toNat

theorem score_le (a w : ℕ) :
    a.primeCounting + score a w ≤ (a + w).primeCounting := by
  induction w with
  | zero => simp [score]
  | succ w ih =>
    rw [score, ← Nat.add_assoc, Nat.add_succ]
    by_cases h : hit (a + w + 1) = true
    · rw [h, Bool.toNat_true]
      have hp := prime_of_hit h
      have hs : (a + w + 1).primeCounting = (a + w).primeCounting + 1 :=
        Nat.count_succ_eq_succ_count_iff.mpr hp
      exact (Nat.add_le_add_right ih 1).trans_eq hs.symm
    · simp only [Bool.not_eq_true] at h
      rw [h, Bool.toNat_false, Nat.add_zero]
      exact ih.trans (Nat.monotone_primeCounting (Nat.le_succ _))

def tally (n : ℕ) : ℕ :=
  let a := (n ^ 3).sqrt
  score a (((n + 2) ^ 3).sqrt - a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem certificate : ∀ i : Fin 600, 4 ≤ tally (601 + i.val) := by
  decide +kernel

theorem four {n : ℕ} (lo : 600 < n) (hi : n ≤ 1200) :
    (n ^ 3).sqrt.primeCounting + 4 ≤ ((n + 2) ^ 3).sqrt.primeCounting := by
  have h := certificate ⟨n - 601, by omega⟩
  change 4 ≤ tally (601 + (n - 601)) at h
  rw [show 601 + (n - 601) = n by omega] at h
  have le : (n ^ 3).sqrt ≤ ((n + 2) ^ 3).sqrt :=
    Nat.sqrt_le_sqrt (Nat.pow_le_pow_left (by omega) _)
  refine (Nat.add_le_add_left h _).trans ?_
  refine (score_le (n ^ 3).sqrt (((n + 2) ^ 3).sqrt - (n ^ 3).sqrt)).trans
    (Nat.monotone_primeCounting ?_)
  omega

end CubeWindows

theorem OMA.solution : OMA.R_oeis_a247834_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p q lo hi hp hq _ hpq _
  have gap : p + 2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have h := CubeWindows.four lo hi
  have h' := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt (Nat.pow_le_pow_left gap 3))
  omega
