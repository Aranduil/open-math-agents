-- corrects: mo-93022
import Mathlib.Logic.Function.Iterate

/-!
# Connectivity in automata by words of length n-1 (corrected edition)

Source: https://mathoverflow.net/q/93022 (Mikhail Berlinkov, April 3, 2012).
Parent formalization: `mo-93022` by @LDJAI with OpenAI Codex.

The parent statement `mo-93022` was flagged in `content/open_review.json` because it took
the question's literal `that is` clause (`∀ p ≠ q, ∃ k > 0, p.v^k = q ∨ q.v^k = p`,
which excludes constant maps once `n ≥ 3`), whereas the question and author's comments
clarify the intended meaning: a word `v` whose functional graph `(A, v)` is weakly
connected (a one-cluster transformation, i.e., every pair of states `p, q` lies in the
same weakly connected component `∃ j k, v^[j] p = v^[k] q`). In comments, the author also
states that one may additionally assume the automaton is synchronizing (there exists a
reset word taking all states to one state), which in particular implies the existence of
a weakly connected word.

This corrected edition states the intended one-cluster connectivity question under the
strongest hypothesis noted by the author (`Strong δ` and synchronizing `∃ w, ∀ p q,
run δ w p = run δ w q`): must there exist a word `v` of length at most `n - 1` whose
functional graph is weakly connected?

Not covered: the parent's literal cyclic-reachability clause is intentionally replaced
by weak connectivity of the functional graph, matching the author's clarifications in the
thread comments; the linear-algebra reformulation mentioned in passing is not separately
stated.

Credit: @yhay81
-/

namespace OMA.S_mo_93022_c2

/-- The state reached when the input word is read from left to right. -/
def run {n a : ℕ} (δ : Fin a → Fin n → Fin n) (w : List (Fin a)) (p : Fin n) : Fin n :=
  w.foldl (fun s l => δ l s) p

/-- The underlying undirected functional graph of `f` is connected (one-cluster). -/
def WeaklyConnected {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ p q : Fin n, ∃ j k : ℕ, f^[j] p = f^[k] q

/-- Each state can reach every state by some input word. -/
def Strong {n a : ℕ} (δ : Fin a → Fin n → Fin n) : Prop :=
  ∀ p q, ∃ w, run δ w p = q

/-- Some input word maps all states to a single state (synchronizing automaton). -/
def Synchronizing {n a : ℕ} (δ : Fin a → Fin n → Fin n) : Prop :=
  ∃ w : List (Fin a), ∀ p q : Fin n, run δ w p = run δ w q

theorem main :
    ∀ (n a : ℕ) (_ : 0 < n) (δ : Fin a → Fin n → Fin n),
      Strong δ → Synchronizing δ →
        ∃ v, v.length ≤ n - 1 ∧ WeaklyConnected (run δ v) := by
  sorry

end OMA.S_mo_93022_c2
