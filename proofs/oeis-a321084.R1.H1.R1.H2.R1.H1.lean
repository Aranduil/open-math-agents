import OMAReductions.R_oeis_a321084_R1_H1_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
For the first ten prefixes the only repeated prime factor is 3 at index 10.
In particular the large-prime case cannot arise, independently of the
congruences in the hypothesis.
-/

namespace OMA.P_oeis_a321084_R1_H1_R1_H2_R1_H1

open OMA.S_oeis_a321084

private def pr (i : ℕ) : ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29].getD i 0

private theorem pr_eq (i : ℕ) (hi : i < 10) : Nat.nth Nat.Prime i = pr i := by
  have hp : (pr i).Prime := by interval_cases i <;> decide
  have hc : Nat.count Nat.Prime (pr i) = i := by interval_cases i <;> decide
  simpa only [hc] using Nat.nth_count hp

private def q : ℕ → ℕ
  | 0 => 1
  | i + 1 => q i + 2 ^ (pr i - 1)

private theorem prefix_eq (n : ℕ) (hn : n ≤ 10) : 1 + S n = q n := by
  induction n with
  | zero => simp [S, q]
  | succ n ih =>
    unfold S at *
    rw [Finset.sum_range_succ, ← add_assoc, ih (by omega), pr_eq n hn, q]

private theorem repeated (n p : ℕ) (hn : n ≤ 10) (hp : p.Prime)
    (hd : p ^ 2 ∣ 1 + S n) : n = 10 ∧ p = 3 := by
  rw [prefix_eq n hn, pow_two] at hd
  by_cases h : n < 10
  · have sf : Squarefree (q n) := by
      rw [Nat.squarefree_iff_minSqFac]
      interval_cases n <;> decide +kernel
    exact absurd hd (Nat.squarefree_iff_prime_squarefree.mp sf p hp)
  have hn' : n = 10 := by omega
  refine ⟨hn', ?_⟩
  subst n
  change p * p ∣ 9 * (1721 * 17623) at hd
  by_contra hne
  have cop : Nat.Coprime (p * p) 9 := by
    rw [← pow_two]
    exact Nat.coprime_pow_primes 2 2 hp Nat.prime_three hne
  have sf : Squarefree (1721 * 17623 : ℕ) := by
    rw [Nat.squarefree_mul (by decide)]
    constructor <;> rw [Nat.squarefree_iff_minSqFac] <;> decide +kernel
  exact Nat.squarefree_iff_prime_squarefree.mp sf p hp (cop.dvd_of_dvd_mul_left hd)

theorem main : OMA.R_oeis_a321084_R1_H1_R1_H2_R1.H1 := by
  intro n p _ hn hp hlarge qn a ha _ _ _
  have hd : p ^ 2 ∣ qn := (hp.pow_dvd_iff_le_factorization (by unfold qn; omega)).mpr ha
  exact absurd (repeated n p hn hp hd).2 (by omega)

end OMA.P_oeis_a321084_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a321084_R1_H1_R1_H2_R1.H1 :=
  OMA.P_oeis_a321084_R1_H1_R1_H2_R1_H1.main
