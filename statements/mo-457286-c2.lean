-- corrects: mo-457286
import Mathlib

/-!
Source: https://mathoverflow.net/questions/457286
Problem text on lefttosolve.com (mo-457286), word for word:

Give a direct combinatorial proof that $f(q)=g(q)$, where
$$f(q)=\sum_{k=1}^{\infty}\frac{(-1)^{k-1}(1+q^k)\,q^{\binom{k+1}{2}}}{(1-q^k)^2},\qquad
g(q)=\frac{1}{\prod_{j\ge1}(1-q^j)^3}\sum_{k=1}^{\infty}(-1)^{k-1}(1^2+2^2+\dots+k^2)\,q^{\binom{k+1}{2}}.$$

Both are (alternative) generating functions for the sum-of-divisors function $\sigma_1$.

**What counts as a solution:** a combinatorial proof of the identity (non-combinatorial proofs are already known to the poster).

**Known (from the source)**
- A consequence: with the convention $\sigma_1(0)=0$,
$$\sum_{k=0}^{n}(-1)^k(2k+1)\,\sigma_1\!\Big(\tbinom{n+1}{2}-\tbinom{k+1}{2}\Big)=(-1)^{n-1}(1^2+2^2+\dots+n^2).$$
- Also $\sum_{k=0}^{n}\big(\binom{n+1}{2}-\binom{k+1}{2}\big)=1^2+\dots+n^2$.

Credit: corrected version by @pankajarm (former edition by @zarnab222-dev).

The former edition checked two side identities through n = 30.
It left out the requested combinatorial proof of f(q) = g(q).

Stated here: the equality of the two series at every truncation.
For degree at most N, take q with q^(N+1) = 0 in any commutative ring.
In particular this includes the polynomial ring over the integers
modulo q^(N+1), so every formal coefficient is tested. All sums and
products over positive indices run from 1 to N. For k in this range
geom is the sum of q^(k r) for r = 0 through N, the exact inverse
of 1-q^k. The factor q^tri(k) uses tri(k) = k(k+1)/2, an exact natural
division. In the numerator of g, sq(k) sums the first k squares.
The signs use (-1)^(k-1), with k positive. The denominator of g
is cleared by multiplying f by the cube of the finite product.
Terms beyond N vanish or have factor one. The product den is one
minus a multiple of q, so it is a unit: denInv, the sum of
(1-den)^r for r = 0 through N, is its inverse, and g is defined as
denInv cubed times the numerator, exactly the g of the question
truncated at degree N. The last conjuncts of main are
den^3 f = num, den denInv = 1 and f = g.

What is claimed: a proof by sign-reversing involutions and
bijections of the identity after clearing the denominator,
den^3 f = num; f = g then follows by cancelling den, a power series
with constant term 1. It is not a direct bijection between objects
counted by f and objects counted by g.

The seven involutions below act on objects of total exponent at most N.
Each subset uses indices 0 through N-1, with i representing i+1.
The marks are zero-based ranks in increasing order. To count the
square of the excess of |T| over |S| (natural subtraction), use two
ordered marks on T or, with reversed sign, one each on S and T.
Rank cancellation leaves the excess square. Value cancellation
leaves a single marked part in T alone. The two counters for this
part are the two geometric factors. The grid cancellation gives
the signed multiplicity 2m-k for odd k at exponent km. The point
and back maps identify these grid entries with the triangular terms.
The counters and the cells are joined by one more cancellation,
on pairs of signed subsets with a cell. The k negative copies at
(k,m) meet the first k of the 2k positive copies at (m,k), so the
upper m positive copies at each (k,m) survive. Each survivor a in
[m,2m) splits m-1 into the two counters a-m and 2m-1-a of the
mandatory part k, which matches the counters one to one.

Three steps are still read off generating functions, not maps,
and each is a proved conjunct of main:
the closed form of each term of f, (1+x)/(1-x)^2 as the sum of
(2r+1)x^r, which counts the cells at a grid point; the expansion of
den, the product of 1-q^j, as a signed sum over subsets, which gives
the signed subsets S and T; and the final multiplication by den,
which turns the identity for den^3 f into the one for f and g. Every
other link in the chain is a bijection or a sign-reversing
involution.

For the numerator add a third signed subset U. For excess d,
take staircase indices k=d and k=d-1 with opposite tags.
For each k take every size j from 1 through k and two ordered
marks below j. At fixed j, changing k cancels the two tags if
j<d, leaving the d squared marks at j=d. The other cancellation
keeps k and moves a suffix of occupied positions against a part
of U. The survivors have S and U empty, T the staircase of length
k, and all sizes j from 1 through k. This gives the sum of the
first k squares at triangular exponent tri(k).

Not stated here: the two side identities as separate results, or
analytic convergence. The question asks for the combinatorial
identity, which is formal in q.

Earlier work. T. Amdeberhan states the equality on 2023-10-27.
E. M. Wright, An enumerative proof of an identity of Jacobi
(1965), and C. Sudler Jr, Two enumerative proofs of an identity
of Jacobi (1966), give combinatorial proofs of the triple product.
The generalized Durfee rectangle in Sudler's second proof motivates
the shifted array of occupied positions used here. Fedor Petrov (2024-01-21) notes the convention at zero
in the first side identity. Genbox supplied the finite statement
in PR 86343 and attempted a finite proof in PR 92403.
zarnab222-dev supplied the finite proof in PR 86899 (all 2026-11-29).
jswiergo reported the missing main identity in issue 122097
(2026-11-29), confirmed by poyih (2026-12-03).
Google DeepMind, formal-papers (December 2026), PaperLib's
TripleProductExt and JordanKronecker, gives analytic Jacobi and
Lambert series identities. Its formalization of Amdeberhan, Andrews
and Tauraso, Further study on MacMahon-type sums of divisors,
arXiv:2409.20400 (formal-papers-2024, arxiv/2409.20400,
CombinedSetup.lean, Apache-2.0), already has the g side in Lean:
pentagonalSeries_cube_mul_macMahonPowerSeries_neg_two at t = 1 says,
as formal power series over the integers, that the cube of the
pentagonal series (Euler's product, by Mathlib's pentagonal number
theorem) times the sum of q^m/(1-q^m)^2
is the triangular series with coefficients (-1)^(k-1)(1^2+...+k^2),
so g(q) is the sum of m q^(km) over k, m at least 1;
macMahonSeries_neg_two is the analytic form. The f side, the equality
f = g and all the maps and cancellations here are not there.
The identity is already published. Only this Lean statement and
its Lean proof are claimed here.
-/

namespace OMA.S_mo_457286_c2
open Finset

-- The positive staircase of length k has k(k+1)/2 cells.
def tri (k : ℕ) := k*(k+1)/2
-- A size j contributes j squared ordered choices.
def sq (k : ℕ) := ∑ i ∈ range k, (i+1)^2

-- The counter of repeated parts k includes the empty choice.
def geom {R : Type} [CommRing R] (q : R) (N k : ℕ) :=
  ∑ r ∈ range (N+1), (q^k)^r

-- Each factor chooses a part once or skips it.
def den {R : Type} [CommRing R] (q : R) (N : ℕ) :=
  ∏ i ∈ range N, (1-q^(i+1))

-- The two shifts of each triangular term share two counters.
def f {R : Type} [CommRing R] (q : R) (N : ℕ) :=
  ∑ i ∈ range N, (-1 : R)^i * (1+q^(i+1)) * q^tri (i+1) * geom q N (i+1)^2

-- One staircase for each positive length, with marks.
def num {R : Type} [CommRing R] (q : R) (N : ℕ) :=
  ∑ i ∈ range N, (-1 : R)^i * (sq (i+1) : R) * q^tri (i+1)

-- den is 1 minus a multiple of q, so this geometric sum inverts it.
def denInv {R : Type} [CommRing R] (q : R) (N : ℕ) :=
  ∑ r ∈ range (N+1), (1 - den q N)^r

-- The series g of the question, num over the cube of the product.
def g {R : Type} [CommRing R] (q : R) (N : ℕ) := denInv q N ^ 3 * num q N

-- A subset has one minus sign per part.
def weight {R : Type} [CommRing R] (q : R) (s : Finset ℕ) :=
  (-1:R)^s.card * q^(∑ i ∈ s, (i+1))

-- The excess is positive for the empty set paired with a singleton.
def pairs {R : Type} [CommRing R] (q : R) (N : ℕ) :=
  ∑ s ∈ (range N).powerset, ∑ t ∈ (range N).powerset,
    weight q s * weight q t * ((t.card-s.card : ℕ) : R)^2

-- Even and odd indices occupy opposite sides of the diagonal.
def point (i r : ℕ) : ℕ × ℕ :=
  if i % 2 = 0 then (i/2,i/2+r) else (i/2+r+1,i/2)

-- The diagonal is in the even branch of the inverse.
def back (a b : ℕ) : ℕ × ℕ :=
  if a ≤ b then (2*a,b-a) else (2*b+1,a-b-1)

-- The two signs count 2(j+1) and 2i+1 copies respectively.
def grid {R : Type} [CommRing R] (q : R) (i j : ℕ) :=
  ((2*(j:R)+2)-(2*(i:R)+1)) * q^((2*i+1)*(j+1))

-- A cancelling map pairs all but the specified survivors, preserving degree.
def Cancels {X : Type} (D : Finset X) (e p : X → ℕ) (F : X → X)
    (keep : X → Prop) : Prop :=
  ∀ x ∈ D, F x ∈ D ∧ F (F x) = x ∧ e (F x) = e x ∧
    (F x = x ↔ keep x) ∧ (F x ≠ x → (p (F x) + p x) % 2 = 1)

-- The two parities give the two signs of each degree.
def countTerms {X R : Type} [CommRing R] (q : R) (D : Finset X) (e p : X → ℕ) :=
  ∑ x ∈ D, (-1:R)^p x * q^e x

-- The empty set has degree zero and the singleton i has degree i+1.
def degree (s : Finset ℕ) := ∑ i ∈ s, (i+1)

-- Minus one in the tag convention is encoded by tag 1.
structure Marks where
  s : Finset ℕ
  t : Finset ℕ
  a : ℕ
  b : ℕ
  tag : ℕ
  deriving DecidableEq

-- The first mark may come from either set.
def origin (x : Marks) := if x.tag = 0 then x.t else x.s

-- The second mark always comes from T, which can be a singleton.
def marked (N : ℕ) : Finset Marks :=
  (((range N).powerset ×ˢ (range N).powerset) ×ˢ
    (range N ×ˢ range N) ×ˢ range 2).image
    (fun z => ⟨z.1.1,z.1.2,z.2.1.1,z.2.1.2,z.2.2⟩) |>.filter
      (fun x => x.a < (origin x).card ∧ x.b < x.t.card ∧ degree x.s + degree x.t ≤ N)

-- The marks add no parts.
def markDegree (x : Marks) := degree x.s + degree x.t

-- A first mark in S reverses the sign of the two subset weights.
def markParity (x : Marks) := x.s.card + x.t.card + x.tag

-- Common ranks allow a tag flip, mixed ranks a swap with a tag flip.
def byRank (x : Marks) : Marks :=
  if x.a < min x.s.card x.t.card then {x with tag := 1-x.tag}
  else if x.tag = 1 ∨ x.b < x.s.card then
    ⟨x.t,x.s,x.a,x.b,1-x.tag⟩
  else x

-- Each valid rank selects a distinct part, in increasing order.
def part (s : Finset ℕ) (a : ℕ) :=
  if h : a < s.card then s.orderEmbOfFin rfl ⟨a,h⟩ else 0

-- A singleton has rank zero and preceding parts raise the rank.
def rankOf (s : Finset ℕ) (i : ℕ) := (s.filter (· < i)).card

-- An existing copy in the other set is used before moving a part.
def byValue (x : Marks) : Marks :=
  let i := part (origin x) x.a
  let j := part x.t x.b
  if x.tag = 0 then
    if i ∈ x.s then ⟨x.s,x.t,rankOf x.s i,x.b,1⟩
    else if i = j then x
    else ⟨insert i x.s,x.t.erase i,rankOf (insert i x.s) i,rankOf (x.t.erase i) j,1⟩
  else if i ∈ x.t then ⟨x.s,x.t,rankOf x.t i,x.b,0⟩
  else ⟨x.s.erase i,insert i x.t,rankOf (insert i x.t) i,rankOf (insert i x.t) j,0⟩

-- A surviving double mark is a single part of T absent from S.
def singleMark (x : Marks) :=
  x.tag = 0 ∧ x.a = x.b ∧ part x.t x.a ∉ x.s

-- The mandatory part has index i and the counters may both be zero.
structure Counters where
  s : Finset ℕ
  t : Finset ℕ
  i : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq

-- The mandatory part and both counters have size i+1.
def counterDegree (x : Counters) :=
  degree x.s + degree x.t + (x.i+1)*(x.a+x.b+1)

-- Only the two subsets contribute minus signs.
def counterParity (x : Counters) := x.s.card + x.t.card

-- For positive N, the empty subsets with i=0 and zero counters occur.
def counters (N : ℕ) : Finset Counters :=
  (((range N).powerset ×ˢ (range N).powerset) ×ˢ range N ×ˢ range N ×ˢ range N).image
    (fun z => ⟨z.1.1,z.1.2,z.2.1,z.2.2.1,z.2.2.2⟩) |>.filter
      (fun x => counterDegree x ≤ N)

-- Use the first available subset or counter, with the S side first.
def exchange (x : Counters) : Counters :=
  if x.i ∈ x.s then {x with s := x.s.erase x.i, a := x.a+1}
  else if 0 < x.a then {x with s := insert x.i x.s, a := x.a-1}
  else if x.i ∈ x.t then {x with t := x.t.erase x.i, b := x.b+1}
  else if 0 < x.b then {x with t := insert x.i x.t, b := x.b-1}
  else x

-- Putting the mandatory part back in T recovers its rank twice.
def restore (x : Counters) : Marks :=
  let t := insert x.i x.t
  ⟨x.s,t,rankOf t x.i,rankOf t x.i,0⟩

-- Removing the marked part supplies the mandatory part of the counters.
def removeMark (x : Marks) : Counters :=
  let i := part x.t x.a
  ⟨x.s,x.t.erase i,i,0,0⟩

-- At positive factors k,m there are 2m positive or k negative copies.
structure Cell where
  k : ℕ
  m : ℕ
  a : ℕ
  tag : ℕ
  deriving DecidableEq

-- Both signs have degree km.
def cellDegree (x : Cell) := x.k*x.m

-- At k=m=1 both tags occur.
def cells (N : ℕ) : Finset Cell :=
  ((Icc 1 N ×ˢ Icc 1 N) ×ˢ range (2*N) ×ˢ range 2).image
    (fun z => ⟨z.1.1,z.1.2,z.2.1,z.2.2⟩) |>.filter
      (fun x => x.a < (if x.tag = 0 then 2*x.m else x.k) ∧ cellDegree x ≤ N)

-- Even first factors exchange their half with the second factor.
def reflectCell (x : Cell) : Cell :=
  if x.k % 2 = 0 then ⟨2*x.m,x.k/2,x.a,1-x.tag⟩
  else if x.a < min x.k (2*x.m) then {x with tag := 1-x.tag}
  else x

-- An odd first factor retains the excess copies of the larger side.
def cellKeep (x : Cell) := x.k % 2 = 1 ∧ min x.k (2*x.m) ≤ x.a

-- Each cell is paired with two signed subsets of the same kind as in the counters.
structure CellPair where
  s : Finset ℕ
  t : Finset ℕ
  c : Cell
  deriving DecidableEq

-- The subsets and the cell together have degree at most N.
def cellPairs (N : ℕ) : Finset CellPair :=
  (((range N).powerset ×ˢ (range N).powerset) ×ˢ cells N).image
    (fun z => ⟨z.1.1,z.1.2,z.2⟩) |>.filter
      (fun x => degree x.s + degree x.t + cellDegree x.c ≤ N)

-- The degree adds the two subsets to the cell.
def cellPairDegree (x : CellPair) := degree x.s + degree x.t + cellDegree x.c

-- The subsets give one sign per part and the tag gives the sign of the cell.
def cellPairParity (x : CellPair) := x.s.card + x.t.card + x.c.tag

-- The k negative copies at (k,m) meet the first k of the 2k positive
-- copies at (m,k), and the positive copies below m at (k,m) meet the
-- negative copies at (m,k).
def transpose (x : CellPair) : CellPair :=
  if x.c.tag = 1 then ⟨x.s,x.t,⟨x.c.m,x.c.k,x.c.a,0⟩⟩
  else if x.c.a < x.c.m then ⟨x.s,x.t,⟨x.c.m,x.c.k,x.c.a,1⟩⟩
  else x

-- The upper m of the 2m positive copies survive.
def transposeKeep (x : CellPair) := x.c.tag = 0 ∧ x.c.m ≤ x.c.a

-- A surviving copy a in [m,2m) splits m-1 into two counters.
def toCounters (x : CellPair) : Counters :=
  ⟨x.s,x.t,x.c.k-1,x.c.a-x.c.m,2*x.c.m-1-x.c.a⟩

-- Two counters with sum m-1 give the copy m+a among the 2m positive ones.
def fromCounters (x : Counters) : CellPair :=
  ⟨x.s,x.t,⟨x.i+1,x.a+x.b+1,x.a+(x.a+x.b+1),0⟩⟩

-- The ordered marks are below j, and k is the staircase index.
structure Layer where
  s : Finset ℕ
  t : Finset ℕ
  u : Finset ℕ
  k : ℕ
  j : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq

-- A singleton T with both other sets empty has degree one.
def layerDegree (x : Layer) := degree x.s + degree x.t + degree x.u

-- The negative of the triple weight has an extra tag flip when d=k+1.
def layerParity (x : Layer) := x.k+1+x.u.card

-- At d=1 there is a single layer with k=j=1.
def layers (N : ℕ) : Finset Layer :=
  (((range N).powerset ×ˢ (range N).powerset ×ˢ (range N).powerset) ×ˢ
    (Icc 1 N ×ˢ Icc 1 N) ×ˢ range N ×ˢ range N).image
    (fun z => ⟨z.1.1,z.1.2.1,z.1.2.2,z.2.1.1,z.2.1.2,z.2.2.1,z.2.2.2⟩) |>.filter
      (fun x => x.a < x.j ∧ x.b < x.j ∧ x.j ≤ x.k ∧
        (x.t.card = x.s.card + x.k ∨ x.t.card = x.s.card + x.k + 1) ∧
        layerDegree x ≤ N)

-- When j<d the two choices d and d-1 can be interchanged.
def byLayer (x : Layer) : Layer :=
  if x.t.card = x.s.card + x.j then x
  else if x.t.card = x.s.card + x.k then {x with k := x.k-1}
  else {x with k := x.k+1}

-- The left half has holes at N-1-i for i in S, the right half
-- has occupied positions N+1+i for i in T. The centre supplies one
-- more position at d=k, so either choice has N+k+1 positions.
def occupied (N : ℕ) (x : Layer) :=
  (((range N \ x.s).image (fun i => N-1-i)) ∪
    (x.t.image (fun i => N+1+i))) ∪
    (if x.t.card = x.s.card + x.k then {N} else ∅)

-- Reading below and above the centre recovers the original subsets.
def readLeft (N : ℕ) (B : Finset ℕ) :=
  (range N).filter (fun i => N-1-i ∉ B)

-- Every position above N contributes a part.
def readRight (N : ℕ) (B : Finset ℕ) :=
  (B.filter (N < ·)).image (fun i => i-(N+1))

-- The first hole below n competes with the largest part of U.
-- The sentinel n is reached for an unbroken array and empty U.
def pivot (n : ℕ) (B u : Finset ℕ) :=
  (insert n ((range n \ B) ∪ u.image (fun i => n-(i+1)))).min' (by simp)

-- A gap at i allows the entire suffix to move left one step.
def shiftPositions (B : Finset ℕ) (i : ℕ) (right : Bool) :=
  B.image (fun p => if p < i then p else if right then p+1 else p-1)

-- A part of size n-i is exchanged for one step of the n-i positions.
def slide (N : ℕ) (x : Layer) : Layer :=
  let B := occupied N x
  let n := N+x.k+1
  let i := pivot n B x.u
  let r := n-i-1
  if i = n then x
  else
    let C := shiftPositions B i (decide (r ∈ x.u))
    ⟨readLeft N C,readRight N C,
      if r ∈ x.u then x.u.erase r else insert r x.u,x.k,x.j,x.a,x.b⟩

-- A full initial segment means a staircase and no remaining parts.
def staircase (x : Layer) := x.s = ∅ ∧ x.t = range x.k ∧ x.u = ∅

theorem main : ∀ (R : Type) [CommRing R] (N : ℕ) (q : R), q^(N+1) = 0 →
    (∀ i r, back (point i r).1 (point i r).2 = (i,r) ∧
      (-1:R)^i * (2*(r:R)+1) * q^(tri (i+1)+(i+1)*r) =
        grid q (point i r).1 (point i r).2) ∧
    (∀ i j, point (back i j).1 (back i j).2 = (i,j)) ∧
    (∀ k, 0 < k → (1+q^k) * geom q N k ^ 2 =
      ∑ r ∈ range (N+1), (2*(r:R)+1) * q^(k*r)) ∧
    den q N = ∑ s ∈ (range N).powerset, weight q s ∧
    f q N = ∑ i ∈ range N, ∑ j ∈ range N, grid q i j ∧
    Cancels (marked N) markDegree markParity byRank
      (fun x => x.tag = 0 ∧ x.s.card ≤ x.a ∧ x.s.card ≤ x.b) ∧
    Cancels (marked N) markDegree markParity byValue singleMark ∧
    Cancels (counters N) counterDegree counterParity exchange
      (fun x => x.i ∉ x.s ∧ x.i ∉ x.t ∧ x.a = 0 ∧ x.b = 0) ∧
    (∀ x ∈ marked N, singleMark x → removeMark x ∈ counters N ∧
      exchange (removeMark x) = removeMark x ∧ restore (removeMark x) = x ∧
      counterDegree (removeMark x) = markDegree x ∧
      (counterParity (removeMark x) + markParity x) % 2 = 1) ∧
    (∀ x ∈ counters N, exchange x = x → restore x ∈ marked N ∧
      singleMark (restore x) ∧ removeMark (restore x) = x) ∧
    Cancels (cells N) cellDegree Cell.tag reflectCell cellKeep ∧
    Cancels (cellPairs N) cellPairDegree cellPairParity transpose transposeKeep ∧
    (∀ x ∈ cellPairs N, transposeKeep x → toCounters x ∈ counters N ∧
      fromCounters (toCounters x) = x ∧
      counterDegree (toCounters x) = cellPairDegree x ∧
      counterParity (toCounters x) = cellPairParity x) ∧
    (∀ y ∈ counters N, fromCounters y ∈ cellPairs N ∧
      transposeKeep (fromCounters y) ∧ toCounters (fromCounters y) = y) ∧
    Cancels (layers N) layerDegree layerParity byLayer
      (fun x => x.t.card = x.s.card + x.j) ∧
    Cancels (layers N) layerDegree layerParity (slide N) staircase ∧
    pairs q N = countTerms q (marked N) markDegree markParity ∧
    -countTerms q (marked N) markDegree markParity =
      countTerms q (counters N) counterDegree counterParity ∧
    den q N ^ 2 * countTerms q (cells N) cellDegree Cell.tag =
      countTerms q (cellPairs N) cellPairDegree cellPairParity ∧
    countTerms q (cellPairs N) cellPairDegree cellPairParity =
      countTerms q (counters N) counterDegree counterParity ∧
    countTerms q (counters N) counterDegree counterParity =
      den q N ^ 2 * countTerms q (cells N) cellDegree Cell.tag ∧
    countTerms q (cells N) cellDegree Cell.tag = f q N ∧
    -den q N * pairs q N = countTerms q (layers N) layerDegree layerParity ∧
    countTerms q (layers N) layerDegree layerParity = num q N ∧
    -pairs q N = den q N ^ 2 * f q N ∧
    -den q N * pairs q N = num q N ∧
    den q N ^ 3 * f q N = num q N ∧
    den q N * denInv q N = 1 ∧
    f q N = g q N := by
  sorry

end OMA.S_mo_457286_c2
