-- corrects: mo-415671
import Mathlib

/-!
# Coprime matchings of divisors

Source: https://mathoverflow.net/questions/415671
Credit: corrected version by @pankajarm (former edition by @Genbox).

The former edition proves that 36 fails and 54 succeeds. It leaves open the comparison
of the two populations and the characterization of all positive integers.

Stated here: for each positive n, write N for the number of its positive divisors.
Matchability means a bijection from these divisors to 1 through N with coprime partners.
It is equivalent to each of three tests. For every prime p dividing n, floor(N/p)
must be at most N divided by one plus the exponent of p, an exact quotient.
For every squarefree divisor k greater than one, the divisor count of n/k must be
at most N minus floor(N/k), the ceiling of (k-1)N/k. Finally, either no p-th power
of a prime p divides n, or exactly one such prime p occurs and, writing e for its
exponent, the divisor count of n/p^e times (e+1-p) is strictly less than p.
Every integer in the first class is matchable, and every divisor of a matchable
integer is matchable. In every initial interval 1 through x with x positive,
matchable integers outnumber the others. Their proportion tends to the product
over all primes p of (1 - 1/p^p), which exceeds one half. The two examples follow.

Not stated here: the question and its divisor tests are covered in full. The
papers also study general arithmetic progressions and finer asymptotics, beyond
the initial intervals and density asked for here.

Earlier work. Bernardo Recamán Santos asked the question on 8 February 2022.
Joachim König asked about inheritance by divisors and proposed the radical
construction on 10 February 2022. Max A. Alekseyev proposed the squarefree
test on 12 February 2022. Gerry Myerson observed on 12 July 2023 that primes
suffice. Alekseyev gave the answer in MathOverflow 516494 on 28 October 2026.
Max A. Alekseyev and Basile Beyer de Ryke, Coprime matchings of divisor sets,
arXiv 2610.37512v2 (2026), Lemma 2.1, Theorem 1.3 and Corollary 1.4 prove the
matching criteria and inheritance. Nathan McNew and Carl Pomerance, Matchable
numbers, arXiv 2604.05304v2 (2026), Corollary 4 proves the density.
On 29 November 2026 @Genbox supplied the parent in PR 80463 and proved its
examples in PR 107575. @zarnab222-dev supplied the merged example proof in
PR 82048. @caa1982 (82209), @AaronAugust2 (111029) and @MarkClaf (110388)
also submitted proofs of the examples that day. The 30 November audit flagged
the missing characterization.
The public rainwangphy/aftd-platform files in AFTD/Kb/NumberTheory include
IsMatchable, IsStronglyMatchable, IsMNumber, IsMNumberOfDvd and
IsMNumberOfStronglyMatchable, covering definitions, inheritance of the M
condition and necessity for strong matching. CoprimeMatchingBase, Coeff and
RowValue give the matrix ingredients. The results above are published.
Only this Lean statement and its Lean proof are claimed here.
-/

namespace OMA.S_mo_415671_c2

/-- `n` is matchable: its divisors can be bijectively and coprimely matched with `1..d(n)`. -/
def Matchable (n : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Set.BijOn f (n.divisors : Set ℕ) (Finset.Icc 1 n.divisors.card : Set ℕ) ∧
    ∀ d ∈ n.divisors, Nat.Coprime d (f d)

/-- Excluding prime powers of the form p^p still allows every squarefree positive integer. -/
def MNumber (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬ p ^ p ∣ n

/-- The number of multiples of each prime in the target cannot exceed the available partners. -/
def PrimeBound (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n →
    n.divisors.card / p ≤ n.divisors.card / (n.factorization p + 1)

/-- The right side is the ceiling of (k-1) times the divisor count divided by k. -/
def DivisorBound (n : ℕ) : Prop :=
  ∀ k : ℕ, 1 < k → Squarefree k → k ∣ n →
    (n / k).divisors.card ≤ n.divisors.card - n.divisors.card / k

/-- The exceptional case has exactly one prime p whose p-th power divides n. -/
def Exceptional (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ^ p ∣ n ∧
    (∀ q : ℕ, q.Prime → q ^ q ∣ n → q = p) ∧
    (n.factorization p + 1 - p) * (n / p ^ n.factorization p).divisors.card < p

/-- Count positive integers through x satisfying P, including x. -/
noncomputable def tally (P : ℕ → Prop) (x : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 x).filter P).card

/-- The limiting proportion is indexed by all primes, starting at 2. -/
noncomputable def primeProduct : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (p.val : ℝ) ^ p.val)

theorem main :
    (∀ n : ℕ, 0 < n →
      (Matchable n ↔ PrimeBound n) ∧
      (Matchable n ↔ DivisorBound n) ∧
      (Matchable n ↔ MNumber n ∨ Exceptional n) ∧
      (MNumber n → Matchable n) ∧
      (Matchable n → ∀ d : ℕ, d ∣ n → Matchable d)) ∧
    (∀ x : ℕ, 0 < x → tally (fun n => ¬ Matchable n) x < tally Matchable x) ∧
    Filter.Tendsto (fun x : ℕ => (tally Matchable x : ℝ) / x)
      Filter.atTop (nhds primeProduct) ∧
    1 / 2 < primeProduct ∧
    ¬ Matchable 36 ∧ Matchable 54 := by sorry

end OMA.S_mo_415671_c2
