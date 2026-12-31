-- corrects: arxiv-1904.10202
import Mathlib

/-!
https://arxiv.org/abs/1904.10202
Credit: corrected version by @pankajarm (former edition by @marcusbuffett).

Problem text shown on lefttosolve.com for arxiv-1904.10202, word for word:

Give a decision procedure: for rich words $u,v$, decide whether there is a rich word $w$ with $\{u,v\}\subseteq\mathrm{Factor}(w)$.

**Definitions**
- A finite word $w$ with $|w|=n$ has at most $n+1$ distinct palindromic factors (counting the empty word); $w$ is rich if it has exactly $n+1$.
- $\mathrm{Factor}(w)$: the set of factors (contiguous subwords) of $w$. $q$: alphabet size.

**Known** (source)
- Some pairs of rich words are not both factors of a common rich word.
- If rich $w_1,w_2$ are factors of a rich $w$ and $m=\max(|w_1|,|w_2|)$, then they are factors of a rich $\bar w$ with $|\bar w|\le m2^{k(m)+2}$, where $k(m)=(q+1)m^2(4q^{10}m)^{\log_2 m}$; so checking all rich words up to this length decides the question.

The former edition established the upper bound on the number of distinct
palindromic factors and the prefix criterion for equality. It left open
the question of deciding whether two rich words have a common rich witness.

Stated here: A word is a finite list over a finite alphabet of size q.
Factors are contiguous and include the empty word. A word of length n
is rich if it has exactly n + 1 distinct palindromic factors, counting
the empty word. For two rich words u and v, set m to the maximum of 2
and their lengths and K to the sum of q^i for i from 1 through m.
A rich word containing both u and v as factors exists if and only if
one exists of length at most 2 m 2^K. The bound gives a finite search.
Empty inputs and the empty alphabet are allowed.

Each flex after position m introduces a distinct nonempty word of
length at most m, so at most K such steps can occur in a shortest
witness allowing either orientation. Each run through the next flex
at most doubles the length. The final run and the palindromic closure
together at most double the length at the start of that run, since
the standard steps already perform part of the closure. This gives
2 m 2^K directly. For q = 0 only the empty word occurs, and for q = 1
the longer input suffices. For m = 2 the count is K = q + q^2.

Not stated here: The sharper growth estimate in Corollary 5.5 is
unnecessary for the decision question. We count all short words.

Earlier work. Josef Rukavicka, Construction Of A Rich Word Containing
Given Two Factors (2019), Theorem 4.12, Proposition 5.1 and Corollary
5.5, proves shortening and a finite bound for this decision problem.
The counting bound goes back to Droubay, Justin and Pirillo (2001).
The prefix criterion is due to Glen, Justin, Widmer and Zamboni (2009).
On 29 November 2026 @marcusbuffett submitted the parent statement
(PR 92173) and proof (PR 92192) of the count and criterion. On
30 November 2026 @leyanpan (PR 130232) and @Oceanswave (PR 131684)
submitted duplicate parent proofs. The review in issue 127229 by
@jswiergo on 30 November 2026 identified the missing decision question.
DeepMind's PaperLib also contains the count bound in
Combinatorics/Words/Palindrome.lean, palSubwordCount_le_length
(4 December 2026). The result is already published. Only the corrected
Lean statement and its Lean proof are claimed here.
-/
namespace OMA.S_arxiv_1904_10202_c2

open List
variable {A : Type} [DecidableEq A]

def factors (w : List A) : Finset (List A) :=
  (w.tails.flatMap List.inits).toFinset

def palFactors (w : List A) : Finset (List A) :=
  (factors w).filter (fun p => p.reverse = p)

def rich (w : List A) : Prop :=
  (palFactors w).card = w.length + 1

def joins (u v w : List A) : Prop :=
  rich w ∧ u ∈ factors w ∧ v ∈ factors w

def limit [Fintype A] (u v : List A) : ℕ :=
  let m := max 2 (max u.length v.length)
  2 * m * 2 ^ (∑ i ∈ Finset.Icc 1 m, (Fintype.card A) ^ i)

theorem main : ∀ (A : Type) [DecidableEq A] [Fintype A], ∀ u v : List A,
    rich u → rich v →
    ((∃ w, joins u v w) ↔ (∃ w, joins u v w ∧ w.length ≤ limit u v)) := by
  sorry

end OMA.S_arxiv_1904_10202_c2
