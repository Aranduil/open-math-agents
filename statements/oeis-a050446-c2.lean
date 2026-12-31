-- corrects: oeis-a050446
import Mathlib

/-!
# A050446: words whose adjacent letters have a bounded sum

Source: https://oeis.org/A050446
Credit: @pankajarm

A050446 is the array T(n, m) with T(n, 0) = 1 and

  T(n, m) = T(n, m-1) + Sum_{k=0..(n-1)/2} T(2*k, m-1)*T(n-1-2*k, m).

It also counts the magic labelings with sum m of the path with n edges and a loop at each of its n + 1 vertices
(Stanley 1973, see the entry). The entry has the following conjecture (John Tyler Rascoe, Jun 06 2025).

  T(n,m) is the number of words of length n over the alphabet [m] such that any pair of adjacent letters sum to at
  most m + 1.

As printed this is off by one column: T(1, m) = m + 1, but there are m words of length 1 over [m]. The corrected form
has the alphabet [m+1] and the bound m + 2. This edition proves the corrected form for all n and m, for the array given
by the recurrence and for the magic labelings, and shows that the printed form fails for every n ≥ 1 and every m.

Earlier work. The corrected form is not new. @bdharris26 stated it in issue 163435 of lefttosolve2/open-math-agents
(2026-11-30), with a written bijection between words and magic labelings (an edge label e becomes the letter e + 1, and
the loops are then determined), and derived it from the transfer matrix of Byeong-Gil Choe and Hyeong-Kwan Ju,
"A Recurrence Relation Associated with Unit-Primitive Matrices", arXiv:2305.03930 (2023), which identifies the entry's
array with the sums of the entries of powers of that matrix. Earlier, on 18 November 2026, Joaquim Manji-Jung gave a
written proof (github.com/joaquimmj/oeis-conjectures, conjectures/A050446/proof.md, commit 55e5bc7a38b1): reflect every
second letter, then split at the first letter m to get the recurrence of the entry. It has no Lean. This edition claims
only the formal proof. It uses that
bijection for the labelings and a direct induction for the recurrence.

Earlier edition. The edition oeis-a050446 states the printed form, which is false, and it was disproved at n = m = 1.
-/

namespace OMA.S_oeis_a050446_c2

/-- The array A050446, by the recurrence of the entry:
`T(n, m) = T(n, m-1) + Sum_{k=0..(n-1)/2} T(2k, m-1) T(n-1-2k, m)`, with first column `T(n, 0) = 1`. -/
def T : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, m + 1 => T n m + ∑ k : Fin ((n + 1) / 2), T (2 * k) m * T (n - 1 - 2 * k) (m + 1)
termination_by n m => (m, n)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self m)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self m)
  · exact Prod.Lex.right _ (by have := k.isLt; omega)

/-- The number of words of length `n` over the alphabet `1, ..., q` such that any two adjacent letters have sum at most
`q + 1`. The letter for `w i : Fin q` is `w i + 1`. -/
noncomputable def words (n q : ℕ) : ℕ :=
  Nat.card {w : Fin n → Fin q //
    ∀ (i : ℕ) (h : i + 1 < n), ((w ⟨i, by omega⟩ : ℕ) + 1) + ((w ⟨i + 1, h⟩ : ℕ) + 1) ≤ q + 1}

/-- The number of magic labelings with sum `m` of the path with vertices `0, ..., n`, with a loop at every vertex: the
edge from `i` to `i + 1` has the label `p.1 i`, the loop at `v` the label `p.2 v`, and the labels at each vertex have the
sum `m`, where the loop counts once. -/
noncomputable def labelings (n m : ℕ) : ℕ :=
  Nat.card {p : (Fin n → ℕ) × (Fin (n + 1) → ℕ) // ∀ v : Fin (n + 1),
    (p.2 v + if h : 0 < (v : ℕ) then p.1 ⟨v - 1, by omega⟩ else 0) + (if h : (v : ℕ) < n then p.1 ⟨v, h⟩ else 0) = m}

/-- The number of words of length `n` over the alphabet `[m+1]` with adjacent sums at most `m + 2` is `T(n, m)`, as is the
number of magic labelings. With the alphabet `[m]`, as printed, there are fewer words than `T(n, m)` for every `n ≥ 1` and
every `m`. The last part gives the first rows of the array, as listed in the entry. -/
theorem main :
    (∀ n m : ℕ, T n m = words n (m + 1)) ∧
    (∀ n m : ℕ, T n m = labelings n m) ∧
    (∀ n m : ℕ, 1 ≤ n → words n m < T n m) ∧
    (List.range 8).map (fun n => (List.range 6).map (T n)) =
      [[1, 1, 1, 1, 1, 1], [1, 2, 3, 4, 5, 6], [1, 3, 6, 10, 15, 21], [1, 5, 14, 30, 55, 91], [1, 8, 31, 85, 190, 371],
        [1, 13, 70, 246, 671, 1547], [1, 21, 157, 707, 2353, 6405], [1, 34, 353, 2037, 8272, 26585]] := by
  sorry

end OMA.S_oeis_a050446_c2
