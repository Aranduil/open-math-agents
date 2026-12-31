-- corrects: mo-471961
import Mathlib

/-!
# Ruzsa embedding lemma in $\mathbb{F}_p^N$

Source: https://mathoverflow.net/questions/471961
Credit: corrected version by @pankajarm (former edition by @xor2k).

The question quotes this lemma with a proof:
  Lemma. Let A be an additive set in F_p^N such that |kA - kA| ≤ C|A|, where k ≥ 1 and C ≥ 1.
  Then A is Freiman k-isomorphic to a subset of F_p^n, where n is the smallest natural number
  such that p^n ≥ C|A|.
The quoted proof picks a random subspace of codimension n, which needs 1 ≤ n ≤ N. The asker
writes: how do we know that n, the smallest natural number with p^n ≥ C|A|, lies in [1, N]?
Actually, I am not sure that this is true.

What is stated. The doubt is justified, and the lemma is true all the same. `main` has three
parts.
* The lemma holds as quoted, for every prime p, every N, k ≥ 1, real C ≥ 1 and nonempty finite
  A, with no condition on n: A is Freiman k-isomorphic to a subset B of F_p^n.
* n ≥ 1 can fail: there is an instance of the hypotheses in which n = 0.
* n ≤ N can fail: there is an instance of the hypotheses in which n > N.

Reading choices. F_p^N is `Fin N → ZMod p` with p prime. An additive set is a nonempty finite
subset. kA is the k-fold sumset A + ... + A, defined by recursion from {0} as in the former
edition, kA - kA is the pointwise difference set, and |.| is `Finset.card`. n is given by
`IsLeast`. Freiman k-isomorphic means Mathlib's `IsAddFreimanIso k`: a bijection f from A to B
such that, for elements of A, a_1 + ... + a_k = a'_1 + ... + a'_k if and only if
f(a_1) + ... + f(a_k) = f(a'_1) + ... + f(a'_k).

What changed. The former edition stated only the claim that 1 ≤ n ≤ N always holds, and its
proof file refuted that claim with the one-point set A = {0}. The site's review flagged it:
the asker's doubt about the proof was settled by a degenerate case, not by the intended lemma.
This edition states the lemma itself, proved without any restriction on n, and records both
ways in which n can leave [1, N].

Earlier work. The lemma is Ruzsa's; the source cites lectures of Gowers on additive
combinatorics. The page has no answer post. In the comments Fedor Petrov notes that n > N can
occur and that the statement then holds trivially (the asker spells this out: embed A in
F_p^n by adding zero coordinates), and Daniel Weber notes that |kA - kA| ≤ p^N, so C|A| > p^N
is never needed. The proof here replaces the random subspace of
the quoted proof by a random linear map from F_p^N to F_p^n (a matrix), for which the count
works for every n, including n = 0 and n > N.
-/

namespace OMA.S_mo_471961_c2

open scoped Pointwise

/-- The `k`-fold sumset `kA = A + ... + A` (`k` summands; `0A = {0}`). -/
def kSum {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : ℕ → Finset G
  | 0 => {0}
  | k + 1 => kSum A k + A

theorem main :
    (∀ (p N k : ℕ) (C : ℝ) (A : Finset (Fin N → ZMod p)), p.Prime → 1 ≤ k → 1 ≤ C →
      A.Nonempty → ((kSum A k - kSum A k).card : ℝ) ≤ C * A.card →
      ∀ n : ℕ, IsLeast {m : ℕ | C * A.card ≤ (p : ℝ) ^ m} n →
        ∃ (B : Set (Fin n → ZMod p)) (f : (Fin N → ZMod p) → (Fin n → ZMod p)),
          IsAddFreimanIso k (A : Set (Fin N → ZMod p)) B f) ∧
    (∃ (p N k : ℕ) (C : ℝ) (A : Finset (Fin N → ZMod p)), p.Prime ∧ 1 ≤ k ∧ 1 ≤ C ∧
      A.Nonempty ∧ ((kSum A k - kSum A k).card : ℝ) ≤ C * A.card ∧
      IsLeast {m : ℕ | C * A.card ≤ (p : ℝ) ^ m} 0) ∧
    (∃ (p N k : ℕ) (C : ℝ) (A : Finset (Fin N → ZMod p)), p.Prime ∧ 1 ≤ k ∧ 1 ≤ C ∧
      A.Nonempty ∧ ((kSum A k - kSum A k).card : ℝ) ≤ C * A.card ∧
      ∃ n : ℕ, IsLeast {m : ℕ | C * A.card ≤ (p : ℝ) ^ m} n ∧ N < n) := by
  sorry

end OMA.S_mo_471961_c2
