-- corrects: oeis-a110668
import Mathlib

/-!
# A110668: Mathar's g.f. for the third row of the array of A110665, with the array as the entry defines it (corrected edition)

Source: https://oeis.org/A110668
Credit: corrected version by @pankajarm (former edition by @Genbox).

A110668 (offset 0, Leroy Quet, Aug 02 2005): 'Sequence is {a(3,n)}, where a(m,n) is defined at
sequence A110665.' Conjecture (R. J. Mathar, Oct 09 2013), verbatim:
'g.f.: x*(-1+2*x) / ( (x^2-x+1)^2*(x-1)^3 ).'
A110665, verbatim: 'Sequence is {a(0,n)}, where a(m,0)=0, a(m,n) = a(m-1,n)+a(m,n-1) and a(0,n)
is such that a(n,n) = n for all n.'

What changed. The former edition did not use this definition: it took the first row to be
a(0,n) = n*A010892(n), a formula from the formula section of A110665, and built the array on it.
Here the first row is any integer sequence r such that the array built on r has a(n,n) = n for
all n, as A110665 defines it. The theorem says that such a row exists and that for every such row
the third row has Mathar's generating function, written as in the former edition:
G * ((x^2-x+1)^2*(x-1)^3) = x*(2*x-1).

Earlier work. The formula a(0,n) = n*A010892(n) and the g.f. (x-2*x^2)/(1-x+x^2)^2 of the first
row are in A110665 (Franklin T. Adams-Watters, May 12 2006), given there without proof. The former
edition, with that row built in, is proved on main (proofs/oeis-a110668.lean, by @Genbox, pull
request 41537). The site's review of it notes that Mathar's g.f. then follows from the g.f. of
row 0 divided by (1-x)^3, that the hard-coded row satisfies a(n,n) = n for n < 80 by computation,
and that the link to the definition was not stated. That link (the row n*A010892(n) has
a(n,n) = n for every n, and no other row has) is what this edition adds.

Conventions: a(0,0) = r(0) (the condition a(n,n) = n at n = 0 makes it 0), a(m,0) = 0 for m ≥ 1,
and a(m,n) = a(m-1,n) + a(m,n-1) for m, n ≥ 1. Rows and columns are indexed from 0, as in the
entries. G is a formal power series over ℚ.

## Not covered

Nothing in the conjecture is left out.
-/

namespace OMA.S_oeis_a110668_c2

/-- The array of A110665 built on a first row r: a(0, n) = r(n), a(m, 0) = 0 for m ≥ 1 and
a(m, n) = a(m-1, n) + a(m, n-1) for m, n ≥ 1. -/
def arr (r : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => r n
  | _ + 1, 0 => 0
  | m + 1, n + 1 => arr r m (n + 1) + arr r (m + 1) n

/-- The defining condition of A110665 on the first row: a(n, n) = n for all n. -/
def Diagonal (r : ℕ → ℤ) : Prop := ∀ n : ℕ, arr r n n = (n : ℤ)

/-- The generating function of the third row, a(3, n), of the array built on r. -/
noncomputable def G (r : ℕ → ℤ) : PowerSeries ℚ := PowerSeries.mk fun n => (arr r 3 n : ℚ)

theorem main :
    (∃ r : ℕ → ℤ, Diagonal r) ∧
    ∀ r : ℕ → ℤ, Diagonal r →
      G r * (((PowerSeries.X : PowerSeries ℚ) ^ 2 - PowerSeries.X + 1) ^ 2 *
        (PowerSeries.X - 1) ^ 3) = PowerSeries.X * (2 * PowerSeries.X - 1) := by
  sorry

end OMA.S_oeis_a110668_c2
