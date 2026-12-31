-- corrects: oeis-a140103
import Mathlib

/-!
https://oeis.org/A140103

Problem text shown on lefttosolve.com for oeis-a140103, word for word:

**Definitions**
- The tribonacci word $abacabaabacab\cdots$ is the infinite word fixed by the substitution $a\to ab$, $b\to ac$, $c\to a$. A003144, A003145 and A003146 list the positions ($1,2,3,\dots$) of the letters $a$, $b$ and $c$ in it.
- $X(n)=\mathrm{A140100}(n)$ and $Y(n)=\mathrm{A140101}(n)$, $n\ge1$, are the complementary sequences of the Greedy Queens problem: $X=1,3,4,6,7,9,\dots$ and $Y=2,5,8,11,13,16,\dots$ By a theorem of Dekking et al., $X(n)=\mathrm{A003145}(n)-\mathrm{A003144}(n)$ and $Y(n)=\mathrm{A003146}(n)-\mathrm{A003145}(n)$.
- $D(n)=\mathrm{A140102}(n)=Y(n)-X(n)$ and $S(n)=\mathrm{A140103}(n)=Y(n)+X(n)$. The sequences $D$ and $S$ are also complementary.
- $t=1.839286755\ldots$ is the tribonacci constant, the real root of $t^3=1+t+t^2$.

**Question.** Is it true that
$$\lim_{n\to\infty}\frac{S(n)}{D(n)}=t^2=3.38297576\ldots\,?$$

**Known**
- By the same theorems, $S(n)=\mathrm{A003146}(n)-\mathrm{A003144}(n)=\mathrm{A003145}(n)+n$.
- If $Y(n)/X(n)\to t$, then $S(n)/D(n)\to(t+1)/(t-1)$, and this number equals $t^2$.

**What counts as an answer:** a proof that the limit exists and equals $t^2$, or a disproof.

The parent statement is a table of the first terms with the claim a(1) = 3; it states neither
the greedy pairs nor the limit (upstream review issue 111264 by Alexander39t51, 2026-11-29).

Stated here, with the greedy pairs defined directly by the rule of A140100 and A140101: the
pair exists and is unique, and for every real t > 1 with t^3 = t^2 + t + 1 (such a t exists)
both Y(n)/X(n) and S(n)/D(n) = (Y(n) + X(n))/(Y(n) - X(n)) tend to t and t^2. Least is
lexicographic: X(n) is the least positive integer not used before step n, then Y(n) is the
least admissible value above X(n). Index 0 is a dummy pair (0, 0), outside the rule.

Not stated here: the identity S(n) = A003145(n) + n, which the site lists under Known and
which the entry itself calls proved (All these conjectures are now theorems - see the
Dekking et al. paper. - N. J. A. Sloane, Jul 22 2019). It is already proved in Lean in the
upstream repository in difference form, (X+Y)(n+2) - (X+Y)(n+1) = 5 - trib(n), as
oeis-a305394 (statement pull request 100862 by CydeWeys, with its merged proof file); so it is
left out of the theorem below.

Earlier work. F. M. Dekking, J. Shallit and N. J. A. Sloane, Queens in exile: non-attacking
queens on infinite chess boards, Electron. J. Combin. 27(1) (2020) P1.52 (arXiv 1907.09120,
2019-07-22), describe X and Y through the tribonacci word, and the A140102 entry records the
limit as a theorem; the proof here follows their complement substitutions. In Lean, the
upstream repository proves the exact increments of X, Y and X + Y and the zero counts for the greedy pair
(oeis-a305392, oeis-a305374, oeis-a305394, oeis-a276796, all CydeWeys, 2026-11-29 to
2026-12-01), but no limit: the merged proofs of oeis-a140100 (X(n) within 1 of the Beatty
value) and oeis-a276404 are disproofs. PaperLib (google-deepmind/formal-papers, commit
829bf655c573) has exact letter counts of the tribonacci iterates and the tribonacci
constant (PaperLib/Combinatorics/Words/TribonacciWord.lean,
PaperLib/NumberTheory/Diophantine/KBonacci/TribonacciRatio.lean) but no letter frequency of
the infinite word. The DeepMind formalization of M. Andrieu, arXiv 2102.02497
(google-deepmind/formal-papers-2021, arxiv/2102.02497/Papers/arxiv_2102_02497/Frequencies.lean,
5 December 2026) proves that every ternary Arnoux-Rauzy word and every standard episturmian word
has letter frequencies (IsArnouxRauzyWord.admitsLetterFrequencies,
IsStandardEpisturmianWord.admitsLetterFrequencies), and Substitutions.lean in the same folder
gives the cyclic directive sequence that generates the tribonacci-type word for d = 3. So the
existence of the letter frequencies of the tribonacci word follows from that work; their values
and the limits of Y(n)/X(n) and S(n)/D(n) stated here are not there. Only the Lean statement and
its Lean proof are claimed here.
-/

namespace OMA.S_oeis_a140103_c2

open Filter
open scoped Topology

/-- `z` is one of the values chosen at the steps `1, ..., n - 1`. -/
def Used (x y : ℕ → ℕ) (n z : ℕ) : Prop :=
  ∃ i, 0 < i ∧ i < n ∧ (x i = z ∨ y i = z)

/-- `z` is one of the differences or sums of the pairs chosen at the steps `1, ..., n - 1`. -/
def Blocked (x y : ℕ → ℕ) (n z : ℕ) : Prop :=
  ∃ i, 0 < i ∧ i < n ∧ (y i - x i = z ∨ y i + x i = z)

/-- The greedy rule of A140100 and A140101, with a dummy pair at index 0. -/
def Greedy (x y : ℕ → ℕ) : Prop :=
  x 0 = 0 ∧ y 0 = 0 ∧ ∀ n, 0 < n →
    IsLeast {z | 0 < z ∧ ¬ Used x y n z} (x n) ∧
    IsLeast {z | x n < z ∧ ¬ Used x y n z ∧ ¬ Blocked x y n (z - x n)} (y n)

/-- `Y(n)/X(n)` tends to `t` and `S(n)/D(n)` tends to `t^2`, indices from 1. -/
def Ratios (x y : ℕ → ℕ) (t : ℝ) : Prop :=
  Tendsto (fun n => (y (n+1) : ℝ) / x (n+1)) atTop (𝓝 t) ∧
  Tendsto (fun n => ((y (n+1) : ℝ) + x (n+1)) / ((y (n+1) : ℝ) - x (n+1))) atTop (𝓝 (t^2))

theorem main :
    (∃ t : ℝ, 1 < t ∧ t^3 = t^2 + t + 1) ∧
    (∃! p : (ℕ → ℕ) × (ℕ → ℕ), Greedy p.1 p.2) ∧
    ∀ x y, Greedy x y → ∀ t : ℝ, 1 < t → t^3 = t^2 + t + 1 → Ratios x y t := by
  sorry

end OMA.S_oeis_a140103_c2
