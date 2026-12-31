-- corrects: oeis-a069932
import Mathlib

/-!
# A069932, corrected edition: the asymptotic with its constant identified

Source: https://oeis.org/A069932
Credit: @pankajarm

The entry (offset 1) is named: Number of k, 1<=k<=n, such that phi(k) divides n. Its formula
section has the line

  Asymptotically (still conjectured): Sum_{k=1..n} a(k) = C*n*log(n) + o(n*log(n))
  with C = 1.5...

What the earlier edition did: it asked only for some positive constant C with
(Sum_{k=1..n} a(k)) / (n log n) -> C, so it is weaker than the entry, which names the value
of C. The site's review notes that the limit in the merged proof is Landau's constant
1.9436..., so that the printed C = 1.5... is wrong, and asks that this be recorded.

This edition states the asymptotic with the constant identified:
* the limit of (Sum_{k=1..n} a(k)) / (n log n) exists and equals the sum of 1/(d phi(d)) over
  the squarefree d ≥ 1 (the series is shown to converge, so the value is not a default);
* this constant is greater than 1.9, so the printed value C = 1.5... is not the constant.
The asymptotic form itself (a constant times n log n, with error o(n log n)) is as in the
entry. The series equals the Euler product of 1 + 1/(p(p-1)) over the primes, which is
zeta(2) zeta(3) / zeta(6) = 1.9435964...; only the series form and the lower bound 1.9 are
stated and proved here.

The definition of a(n) is that of the earlier edition (@Dugongue).

Earlier work: the mean value of 1/phi(k) is due to E. Landau (1900); see O. Bordellès and
B. Cloitre, J. Integer Seq. 16 (2013), Article 13.6.3. The merged solution of the earlier
edition (@Aryan-Poonacha, upstream PR 34667) proves the limit with the constant written as
a sum over finite sets of primes; the proof of this edition uses that argument, credited in
the proof file, and adds the identification of the constant and the bound.
-/

namespace OMA.S_oeis_a069932_c2

/-- a(n): the number of k in 1..n such that phi(k) divides n. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => Nat.totient k ∣ n)).card

/-- The terms of the series for the constant: 1/(d phi(d)) for squarefree d, else 0. -/
noncomputable def term (d : ℕ) : ℝ :=
  if Squarefree d then 1 / ((d : ℝ) * (Nat.totient d : ℝ)) else 0

/-- The constant: the sum of 1/(d phi(d)) over the squarefree d. -/
noncomputable def landau : ℝ := ∑' d : ℕ, term d

theorem main :
    Summable term ∧
    (19 / 10 : ℝ) < landau ∧
    Filter.Tendsto
      (fun n : ℕ =>
        ((∑ k ∈ Finset.Icc 1 n, (a k : ℝ))) / ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds landau) := by
  sorry

end OMA.S_oeis_a069932_c2
