import Mathlib

/-!
# Can ones and twos be swapped in the Kolakoski sequence?

Source: W. Kolakoski, Self generating runs, Problem 5304, Amer. Math. Monthly 72 (1965);
F. M. Dekking, On the structure of self-generating sequences, Séminaire de Théorie des Nombres de
Bordeaux (1980-1981), exp. 31.
Problem: https://lefttosolve.com/cs/p/kolakoski-complement
Credit: @nlhoahiep

The Kolakoski sequence `1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 1, 2, …` is the only sequence of
ones and twos, starting with 1, that is equal to the list of the lengths of its own runs.
If a finite block occurs in it, does the block with all ones and twos exchanged also occur?

Conventions:
* Sequences are `K : ℕ → ℕ`, indexed from 0. `IsKolakoski K` says: every `K n ≥ 1`, and cutting
  `ℕ` into consecutive blocks of lengths `K 0, K 1, K 2, …` (block `n` is `[s n, s (n+1))`),
  block `n` is filled with 1 when `n` is even and with 2 when `n` is odd. So the runs of `K`
  alternate 1, 2, 1, … and the `n`-th run has length `K n`; this pins down `K` uniquely as the
  Kolakoski sequence (values in `{1, 2}` follow).
* `main` states that for every occurrence `K i, …, K (i+n-1)` there is a `j` with
  `K (j+t) = 3 - K (i+t)` for `t < n` (`3 - k` swaps 1 and 2). Its negation answers the question too.
-/

namespace OMA.S_kolakoski_complement

/-- `K` is the Kolakoski sequence: its `n`-th run has length `K n` and the runs are filled with
`1, 2, 1, 2, …`. -/
def IsKolakoski (K : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ K n) ∧ ∃ s : ℕ → ℕ, s 0 = 0 ∧ (∀ n, s (n + 1) = s n + K n) ∧
    ∀ n i, s n ≤ i → i < s (n + 1) → K i = if n % 2 = 0 then 1 else 2

/-- Every block of the Kolakoski sequence occurs with ones and twos swapped. -/
theorem main : ∀ K, IsKolakoski K → ∀ i n : ℕ, ∃ j, ∀ t < n, K (j + t) = 3 - K (i + t) := by
  sorry

end OMA.S_kolakoski_complement
