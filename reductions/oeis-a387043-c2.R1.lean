import OMAStatements.S_oeis_a387043_c2
import Mathlib

/-!
# Splitting A387043 (part 2) at n = 300

The conjecture asks that every even 2n ≥ 26 is p + prime k + prime (k+1) + prime (k+2).
For 12 < n ≤ 300 one of the first fourteen triples of consecutive primes always works; a kernel
table records which triple, and Nat.minFac certifies the remaining prime. This range is H1_holds.
The tail n > 300 is H2.
-/

namespace OMA.R_oeis_a387043_c2_R1

open OMA.S_oeis_a387043_c2

private theorem pk {k q : ℕ} (hq : q.Prime) (hc : Nat.count Nat.Prime q = k - 1) :
    prime k = q := by
  unfold prime
  rw [← hc]
  exact Nat.nth_count hq

private theorem p1 : prime 1 = 2 := pk (by norm_num) (by decide)
private theorem p2 : prime 2 = 3 := pk (by norm_num) (by decide)
private theorem p3 : prime 3 = 5 := pk (by norm_num) (by decide)
private theorem p4 : prime 4 = 7 := pk (by norm_num) (by decide)
private theorem p5 : prime 5 = 11 := pk (by norm_num) (by decide)
private theorem p6 : prime 6 = 13 := pk (by norm_num) (by decide)
private theorem p7 : prime 7 = 17 := pk (by norm_num) (by decide)
private theorem p8 : prime 8 = 19 := pk (by norm_num) (by decide)
private theorem p9 : prime 9 = 23 := pk (by norm_num) (by decide)
private theorem p10 : prime 10 = 29 := pk (by norm_num) (by decide)
private theorem p11 : prime 11 = 31 := pk (by norm_num) (by decide)
private theorem p12 : prime 12 = 37 := pk (by norm_num) (by decide)
private theorem p13 : prime 13 = 41 := pk (by norm_num) (by decide)
private theorem p14 : prime 14 = 43 := pk (by norm_num) (by decide)
private theorem p15 : prime 15 = 47 := pk (by norm_num) (by decide)
private theorem p16 : prime 16 = 53 := pk (by norm_num) (by decide)

/-- Sums of the first fourteen triples of consecutive primes. -/
private def S : List ℕ := [10, 15, 23, 31, 41, 49, 59, 71, 83, 97, 109, 121, 131, 143]

/-- Index of a working triple for n = 13, ..., 300. -/
private def W : List ℕ := [1, 1, 2, 1, 1, 2, 1, 2, 2, 1, 1, 3, 3, 1, 2, 1, 1, 2, 1, 2, 2, 1, 2, 3, 1, 1, 3, 5, 1, 2, 1, 1, 2, 3, 1, 2, 1, 4, 2, 1, 2, 4, 3, 1, 3, 1, 1, 2, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 1, 3, 1, 4, 2, 1, 1, 5, 3, 2, 2, 1, 1, 3, 3, 1, 2, 5, 1, 2, 1, 7, 2, 1, 2, 4, 1, 1, 3, 5, 2, 2, 1, 1, 3, 1, 1, 2, 10, 2, 2, 3, 1, 3, 3, 4, 2, 9, 1, 4, 1, 1, 2, 1, 2, 2, 1, 1, 3, 3, 2, 2, 1, 4, 3, 1, 2, 5, 1, 2, 3, 1, 1, 3, 5, 1, 2, 1, 1, 2, 3, 2, 2, 1, 4, 3, 3, 2, 4, 5, 1, 3, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 1, 3, 10, 1, 2, 5, 4, 2, 1, 1, 5, 1, 2, 2, 1, 2, 3, 3, 1, 3, 5, 1, 2, 10, 1, 2, 1, 4, 2, 1, 2, 4, 3, 1, 3, 1, 6, 2, 5, 1, 6, 3, 4, 2, 1, 1, 4, 3, 2, 2, 1, 1, 3, 3, 1, 2, 1, 4, 2, 1, 2, 5, 3, 1, 3, 1, 1, 2, 1, 2, 2, 3, 2, 3, 1, 13, 3, 11, 1, 4, 1, 4, 2, 5, 1, 5, 1, 4, 2, 1, 2, 4, 3, 2, 3, 1, 1, 3, 10, 2, 2, 5, 4, 3, 3, 1, 5, 9, 1, 2, 10, 6, 2, 1, 7, 9, 1, 2, 4, 1, 1, 3, 5, 1, 2, 5, 4, 2]

private def ok (n j : ℕ) : Bool :=
  j < 14 && S.getD j 0 + 2 ≤ 2 * n && (2 * n - S.getD j 0).minFac == 2 * n - S.getD j 0

set_option maxHeartbeats 4000000 in
private theorem table : ∀ m < 288, ok (m + 13) (W.getD m 0) = true := by
  set_option maxRecDepth 100000 in decide +kernel

private theorem triple : ∀ j < 14,
    prime (j + 1) + prime (j + 1 + 1) + prime (j + 1 + 2) = S.getD j 0 := by
  intro j hj
  interval_cases j <;> simp only [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14,
    p15, p16, Nat.reduceAdd] <;> rfl

/-- The finite range 12 < n ≤ 300. -/
def H1 : Prop :=
  ∀ n : ℕ, 12 < n → n ≤ 300 → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
    2 * n = p + prime k + prime (k + 1) + prime (k + 2)

/-- The tail n > 300. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
    2 * n = p + prime k + prime (k + 1) + prime (k + 2)

theorem H1_holds : H1 := by
  intro n h1 h2
  have t := table (n - 13) (by omega)
  rw [show n - 13 + 13 = n by omega] at t
  generalize W.getD (n - 13) 0 = j at t
  simp only [ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at t
  obtain ⟨⟨hj, hlt⟩, hp⟩ := t
  have e := triple j hj
  have h2s : 2 ≤ 2 * n - S.getD j 0 := by omega
  exact ⟨2 * n - S.getD j 0, j + 1, Nat.prime_def_minFac.mpr ⟨h2s, hp⟩, by omega, by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387043_c2.main := by
  intro h1 h2 n hn
  by_cases hb : n ≤ 300
  · exact h1 n hn hb
  · exact h2 n (by omega)

end OMA.R_oeis_a387043_c2_R1
