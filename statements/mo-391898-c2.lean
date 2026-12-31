-- corrects: mo-391898
import Mathlib

/-!
# A point of the circumcircle and points of two sides with a prescribed ratio

Source: https://mathoverflow.net/questions/391898 (Đào Thanh Oai, 4 May 2021)

The site's problem text, quoted (field statement of lefttosolve.com/api/problems/mo-391898):

> Let $ABC$ be a triangle and $k>0$ a real number (given as $k=E'F'/E'D'$ for three collinear points $E',F',D'$). Construct points $D$ on the circumcircle of $ABC$, $E$ on $AB$, and $F$ on $AC$ such that $D,E,F$ are collinear and
> $$\frac{EF}{ED}=k.$$
>
> **What counts as a solution:** an explicit construction (e.g. ruler-and-compass, in the spirit of the Cramer–Castillon problem), or a description of when/how such points can be constructed.
>
> **Known (from the source): a special case.** Let $D_0E_0F_0$ be the tangential triangle of $ABC$; let $CF_0$ meet $AB$ at $G$, $BE_0$ meet $AC$ at $H$, and $GH$ meet the circumcircle at $I$. The line through $I$ parallel to $E_0F_0$ meets $AB,AC$ at $J,K$, and then $JK/JI=(\sqrt5+1)/2$ (see MO 392338, "Golden ratio as a property of conic section").
>
> **Notes:** the problem is posed as a relative of the Cramer–Castillon problem (inscribe in a circle a triangle whose sides pass through three given points).

The merged statement `mo-391898` takes an arbitrary point `D` written in affine coordinates
`u, v` with respect to `A, B, C`, puts `E` and `F` on the lines `AB` and `AC` and proves the
vector identity `F - E = -k (D - E)`; it does not put `D` on the circumcircle, so it neither
constructs the configuration nor says when it exists (community review issue 185964).

## What is stated

Points are in `ℝ × ℝ`; `B - A` and `C - A` are independent (`det2 ≠ 0`, a true triangle) and
`k > 0`. A solution (`IsSol`) is `D` on the circumcircle of `ABC`, `E` on the closed segment
`AB`, `F` on the closed segment `AC`, `D, E, F` pairwise distinct and collinear, and
`EF = k · ED` (equivalent to `EF/ED = k`, since `ED > 0`).

* For every `k > 0`, the explicit points `D1, E1, F1` (rational functions of the coordinates,
  so constructible with ruler and compass) form a solution with `E, F` inside the open sides
  and `E` between `D` and `F`.
* For every `0 < k < 1`, the explicit points `D2, E2, F2` form a solution with `E, F` inside
  the open sides and `F` between `E` and `D`.
* Every solution is of one of these two kinds: `E` is between `D` and `F`, or `F` is between
  `E` and `D` and then `k < 1`. `D` is never between `E` and `F`, since the segment `EF` lies
  in the closed disc and its interior points are inside the circle. So for the order with `F`
  between `E` and `D`, solutions exist exactly when `k < 1`.

The construction: with `b = B - A`, `c = C - A`, take the direction `b - e c` from `A` for a
small explicit `e > 0`; `D1` is the second point where that line meets the circle, and `E1, F1`
are read off on `AB, AC` (and symmetrically with `b, c` exchanged for `D2`). The centre used is
the circumcentre `A + center b c`.

## Credit and earlier work

* burlington's answer 391912 (4 May 2021) treats the same construction in coordinates: with
  `E` and `F` on the sides and `D = (1 - t) E + t F`, the circle gives a quadratic, so choosing
  one of `E, F` arbitrarily leaves a quadratic condition for the other, with "either two
  solutions ... or none". That count is for one of `E, F` fixed in advance (and `t` allowed to
  be negative). Here neither is fixed: the theorem says when a solution exists at all, in each
  order of the three points, and gives one explicitly.
* The affine identity `F - E = -k (D - E)` for `E = A + (ku/(1+k))(B - A)`,
  `F = A - kv (C - A)` is the parent's: statements by Genbox (pull request 87093) and caa1982
  (pull request 95364), proofs by caa1982 (pull request 87312) and Genbox (pull request
  91080). The first construction uses the same kind of scaling.
* Review issue 185964 (geoffreybyers, 3 December 2026; confirmed by sassmama27 and jswiergo)
  records that the merged statement leaves out the circle.
* The choice of the direction `b - e c`, the bounds that keep `E` and `F` inside the sides, the
  mirrored construction for `k < 1` and the classification of the orders are written for this
  edition.
-/

namespace OMA.S_mo_391898_c2

/-- Points of the plane. -/
abbrev Pt := ℝ × ℝ

/-- Squared length. -/
def nsq (p : Pt) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- Distance. -/
noncomputable def len (p q : Pt) : ℝ := Real.sqrt (nsq (p - q))

/-- Determinant of two vectors. -/
def det2 (b c : Pt) : ℝ := b.1 * c.2 - b.2 * c.1

/-- `D` lies on the circle through `A, B, C`. -/
def OnCircum (A B C D : Pt) : Prop :=
  ∃ O : Pt, nsq (A - O) = nsq (B - O) ∧ nsq (A - O) = nsq (C - O) ∧ nsq (D - O) = nsq (A - O)

/-- `Z` lies on the closed segment `XY`. -/
def InSeg (X Y Z : Pt) : Prop := ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Z = X + t • (Y - X)

/-- `Z` lies on the open segment `XY`. -/
def InOpenSeg (X Y Z : Pt) : Prop := ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Z = X + t • (Y - X)

/-- `D` on the circumcircle, `E` on `AB`, `F` on `AC`, distinct, collinear, `EF = k ED`. -/
def IsSol (A B C : Pt) (k : ℝ) (D E F : Pt) : Prop :=
  OnCircum A B C D ∧ InSeg A B E ∧ InSeg A C F ∧ D ≠ E ∧ D ≠ F ∧ E ≠ F ∧
    det2 (E - D) (F - D) = 0 ∧ len E F = k * len E D

/-- The circumcentre of `0, b, c`. -/
noncomputable def center (b c : Pt) : Pt :=
  ((nsq b * c.2 - nsq c * b.2) / (2 * det2 b c), (b.1 * nsq c - c.1 * nsq b) / (2 * det2 b c))

/-- Slope parameter of the first construction. -/
noncomputable def e1 (b c : Pt) (k : ℝ) : ℝ := nsq b / (4 * (1 + k) * (nsq b + nsq c))

/-- Chord length parameter of the first construction. -/
noncomputable def r1 (b c : Pt) (k : ℝ) : ℝ :=
  (nsq b - e1 b c k * nsq c) / nsq (b - e1 b c k • c)

noncomputable def D1 (A B C : Pt) (k : ℝ) : Pt :=
  A + r1 (B - A) (C - A) k • ((B - A) - e1 (B - A) (C - A) k • (C - A))

noncomputable def E1 (A B C : Pt) (k : ℝ) : Pt :=
  A + (k * r1 (B - A) (C - A) k / (1 + k)) • (B - A)

noncomputable def F1 (A B C : Pt) (k : ℝ) : Pt :=
  A + (k * r1 (B - A) (C - A) k * e1 (B - A) (C - A) k) • (C - A)

/-- Slope parameter of the second construction (`k < 1`). -/
noncomputable def e2 (b c : Pt) (k : ℝ) : ℝ := (1 - k) * nsq c / (4 * (nsq b + nsq c))

/-- Chord length parameter of the second construction. -/
noncomputable def r2 (b c : Pt) (k : ℝ) : ℝ :=
  (nsq c - e2 b c k * nsq b) / nsq (c - e2 b c k • b)

noncomputable def D2 (A B C : Pt) (k : ℝ) : Pt :=
  A + r2 (B - A) (C - A) k • ((C - A) - e2 (B - A) (C - A) k • (B - A))

noncomputable def E2 (A B C : Pt) (k : ℝ) : Pt :=
  A + (k * r2 (B - A) (C - A) k * e2 (B - A) (C - A) k / (1 - k)) • (B - A)

noncomputable def F2 (A B C : Pt) (k : ℝ) : Pt :=
  A + (k * r2 (B - A) (C - A) k) • (C - A)

theorem main : ∀ (A B C : Pt) (k : ℝ), det2 (B - A) (C - A) ≠ 0 → 0 < k →
    (IsSol A B C k (D1 A B C k) (E1 A B C k) (F1 A B C k) ∧
      InOpenSeg A B (E1 A B C k) ∧ InOpenSeg A C (F1 A B C k) ∧
      F1 A B C k - E1 A B C k = (-k) • (D1 A B C k - E1 A B C k)) ∧
    (k < 1 →
      IsSol A B C k (D2 A B C k) (E2 A B C k) (F2 A B C k) ∧
      InOpenSeg A B (E2 A B C k) ∧ InOpenSeg A C (F2 A B C k) ∧
      F2 A B C k - E2 A B C k = k • (D2 A B C k - E2 A B C k)) ∧
    (∀ D E F : Pt, IsSol A B C k D E F →
      F - E = (-k) • (D - E) ∨ (k < 1 ∧ F - E = k • (D - E))) := by
  sorry

end OMA.S_mo_391898_c2
