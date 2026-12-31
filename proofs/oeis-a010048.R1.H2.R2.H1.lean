import OMAReductions.R_oeis_a010048_R1_H2_R2

/-!
The alternating sum of an even Fibonomial row is nonzero.

Step `oeis-a010048.R1.H2.R2.H1`: for every even `n ≥ 4`,
`∑ k ≤ n, (-1)^k * C_F(n, k) ≠ 0`, i.e. the row polynomial of A010048 has no root at `-1`.

Proof, modulo 5 (where `x^2 - x - 1 = (x - 3)^2`):
* `F j = 2 * j * 3^j` in `ZMod 5`;
* the triangle `U a k = C_F(a + k, k)` satisfies
  `U (a+1) (k+1) = F (a+2) * U (a+1) k + F k * U a (k+1)` (from `Nat.fib_add`), which is proved
  division-free through `U a k * P a * P k = P (a + k)` with `P` the Fibonacci factorial;
* hence `C_F(a + k, k) = C(a + k, k) * 3^(a * k)` in `ZMod 5` (the classical mod-five Fibonomial
  congruence; see J. M. Holte, A Lucas-type theorem for Fibonomial-coefficient residues, 1994, and
  J. Southwick, arXiv:1604.04775);
* for `n = 2 m` the weight `3^(a * k)` is `1` for even `k` and `2 * (-1)^m` for odd `k`, so the
  alternating sum is `3 * 2^n * (1 - 2 * (-1)^m)` in `ZMod 5`, which is never zero.
-/

namespace OMAFibAlt

open Finset OMA.S_oeis_a010048

/-- Fibonacci factorial `F 1 * F 2 * ... * F n`. -/
def ff (n : ℕ) : ℕ := ∏ i ∈ range n, Nat.fib (i + 1)

lemma ff0 : ff 0 = 1 := by
  simp [ff]

lemma ffS (n : ℕ) : ff (n + 1) = ff n * Nat.fib (n + 1) := by
  simp [ff, prod_range_succ]

lemma ffP (n : ℕ) : 0 < ff n :=
  prod_pos λ _ _ ↦ Nat.fib_pos.mpr (by omega)

/-- The Fibonomial triangle in the coordinates `(a, k) = (n - k, k)`, defined by its recurrence. -/
def U : ℕ → ℕ → ℕ
  | 0, _ => 1
  | (_ + 1), 0 => 1
  | (a + 1), (k + 1) => Nat.fib (a + 2) * U (a + 1) k + Nat.fib k * U a (k + 1)

lemma U_mul (a : ℕ) : ∀ k : ℕ, U a k * ff a * ff k = ff (a + k) := by
  induction a with
  | zero =>
    intro k
    simp [U, ff0]
  | succ a iha =>
    intro k
    induction k with
    | zero => simp [U, ff0]
    | succ k ihk =>
      have h1 := iha (k + 1)
      have hfib := Nat.fib_add (a + 1) k
      have e1 : a + 1 + (k + 1) = (a + 1 + k) + 1 := by ring
      have e2 : a + (k + 1) = a + 1 + k := by ring
      rw [e2] at h1
      rw [e1, ffS (a + 1 + k), U, hfib]
      rw [add_mul, add_mul, mul_add, add_comm]
      congr 1
      · rw [ffS a, ← h1]
        ring
      · rw [ffS k, ← ihk]
        ring

lemma prodFF (a : ℕ) :
    ∀ k : ℕ, (∏ i ∈ range k, Nat.fib (a + k - i)) * ff a = ff (a + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ']
    have e : ∀ i ∈ range k, Nat.fib (a + (k + 1) - (i + 1)) = Nat.fib (a + k - i) := by
      intro i _
      congr 1
      omega
    rw [prod_congr rfl e]
    have e1 : a + (k + 1) = (a + k) + 1 := by ring
    rw [e1, ffS (a + k), ← ih]
    simp
    ring

lemma fibU (a k : ℕ) : fibonomial (a + k) k = U a k := by
  unfold fibonomial
  have h1 := prodFF a k
  have h2 := U_mul a k
  have h3 : (∏ i ∈ range k, Nat.fib (a + k - i)) = U a k * ff k := by
    have hpos := ffP a
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [h1, ← h2]
    ring
  rw [h3]
  exact Nat.mul_div_cancel _ (ffP k)

private abbrev F₅ := ZMod 5

lemma five0 : (5 : F₅) = 0 := by decide

lemma fib5 (j : ℕ) : (Nat.fib j : F₅) = 2 * (j : F₅) * 3 ^ j := by
  have key : ∀ j : ℕ, (Nat.fib j : F₅) = 2 * (j : F₅) * 3 ^ j ∧
      (Nat.fib (j + 1) : F₅) = 2 * ((j + 1 : ℕ) : F₅) * 3 ^ (j + 1) := by
    intro j
    induction j with
    | zero => constructor <;> decide
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [Nat.fib_add_two, Nat.cast_add, ih.1, ih.2]
      push_cast
      linear_combination (-(2 * (j : F₅) + 6) * 3 ^ j) * five0
  exact (key j).1

lemma U5 (a : ℕ) :
    ∀ k : ℕ, (U a k : F₅) = ((a + k).choose k : F₅) * 3 ^ (a * k) := by
  induction a with
  | zero =>
    intro k
    simp [U]
  | succ a iha =>
    intro k
    induction k with
    | zero => simp [U]
    | succ k ihk =>
      have h1 := iha (k + 1)
      have e2 : a + (k + 1) = a + 1 + k := by ring
      rw [e2] at h1
      have hC : ((a + 1 + k).choose (k + 1) : F₅) * ((k : F₅) + 1) =
          ((a + 1 + k).choose k : F₅) * ((a : F₅) + 1) := by
        have := Nat.choose_succ_right_eq (a + 1 + k) k
        have e3 : a + 1 + k - k = a + 1 := by omega
        rw [e3] at this
        simpa using congrArg (Nat.cast : ℕ → F₅) this
      have e1 : a + 1 + (k + 1) = (a + 1 + k) + 1 := by ring
      rw [U, e1, Nat.choose_succ_succ]
      push_cast
      rw [ihk, h1, fib5, fib5]
      push_cast
      linear_combination
        (2 * 3 ^ (a * (k + 1) + k)) * hC +
        (3 ^ (a * (k + 1) + k) * ((4 * (a : F₅) + 7) * ((a + 1 + k).choose k : F₅)
          - ((a + 1 + k).choose (k + 1) : F₅))) * five0

lemma pow4 (x : ℕ) : (3 : F₅) ^ (4 * x) = 1 := by
  rw [pow_mul, show (3 : F₅) ^ 4 = 1 by decide, one_pow]

lemma pow2 (x : ℕ) : (3 : F₅) ^ (2 * x) = (-1) ^ x := by
  rw [pow_mul, show (3 : F₅) ^ 2 = -1 by decide]

lemma negPow2 (x : ℕ) : (-1 : F₅) ^ (2 * x) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]

/-- The sign pattern of `3 ^ (a * k)` on an even antidiagonal `a + k = m + m`. -/
lemma signTerm (a k m : ℕ) (h : a + k = m + m) :
    (-1 : F₅) ^ k * 3 ^ (a * k) =
      3 * ((-1) ^ k + 1) + 3 * ((-1) ^ k - 1) * (2 * (-1) ^ m) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · obtain ⟨i, rfl⟩ : ∃ i, a = 2 * i := ⟨m - j, by omega⟩
    have e : 2 * i * (2 * j) = 4 * (i * j) := by ring
    rw [e, pow4, negPow2]
    linear_combination (-1 : F₅) * five0
  · obtain ⟨i, rfl⟩ : ∃ i, a = 2 * i + 1 := ⟨m - j - 1, by omega⟩
    obtain rfl : m = i + j + 1 := by omega
    have e : (2 * i + 1) * (2 * j + 1) = 4 * (i * j) + 2 * (i + j) + 1 := by ring
    rw [e, pow_succ (3 : F₅), pow_add (3 : F₅), pow4, pow2,
      pow_succ (-1 : F₅) (2 * j), negPow2, pow_succ (-1 : F₅) (i + j)]
    linear_combination (-3 * (-1 : F₅) ^ (i + j)) * five0

lemma sum5 (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : F₅) = 2 ^ n := by
  simpa using congrArg (Nat.cast : ℕ → F₅) (Nat.sum_range_choose n)

lemma alt5 (n : ℕ) (hn : n ≠ 0) :
    ∑ k ∈ range (n + 1), (-1 : F₅) ^ k * (n.choose k : F₅) = 0 := by
  simpa using congrArg (Int.cast : ℤ → F₅) (Int.alternating_sum_range_choose_of_ne hn)

lemma altFib5 (m : ℕ) (hm : m ≠ 0) :
    ∑ k ∈ range (m + m + 1), (-1 : F₅) ^ k * (fibonomial (m + m) k : F₅) =
      3 * 2 ^ (m + m) * (1 - 2 * (-1) ^ m) := by
  have hterm : ∀ k ∈ range (m + m + 1),
      (-1 : F₅) ^ k * (fibonomial (m + m) k : F₅) =
        (3 + 6 * (-1) ^ m) * ((-1 : F₅) ^ k * ((m + m).choose k : F₅)) +
        (3 - 6 * (-1) ^ m) * ((m + m).choose k : F₅) := by
    intro k hk
    have hk' : k ≤ m + m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    obtain ⟨a, ha⟩ : ∃ a, a + k = m + m := ⟨m + m - k, by omega⟩
    have hU := U5 a k
    rw [← fibU, ha] at hU
    rw [hU]
    have ht := signTerm a k m ha
    linear_combination ((m + m).choose k : F₅) * ht
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum5, alt5 (m + m) (by omega)]
  ring

lemma altNE (m : ℕ) : (3 * 2 ^ (m + m) * (1 - 2 * (-1) ^ m) : F₅) ≠ 0 := by
  have h : (1 - 2 * (-1) ^ m : F₅) ≠ 0 := by
    rcases neg_one_pow_eq_or F₅ m with e | e <;> rw [e] <;> decide
  have h2 : (2 : F₅) ≠ 0 := by decide
  have hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ h2)) h

end OMAFibAlt

theorem OMA.solution : OMA.R_oeis_a010048_R1_H2_R2.H1 := by
  intro n hn h4 h0
  obtain ⟨m, rfl⟩ := hn
  have hz := congrArg (Int.cast : ℤ → ZMod 5) h0
  push_cast at hz
  rw [OMAFibAlt.altFib5 m (by omega)] at hz
  exact OMAFibAlt.altNE m hz
