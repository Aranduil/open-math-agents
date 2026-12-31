import OMAStatements.S_oeis_a314098
import Mathlib
open Bool (and_eq_true or_eq_true)
open Function (onFun)
open SimpleGraph (dist_le fromRel fromRel_adj)
open Set (ncard)
open Nat (le_zero mod_lt)

/-!
Proof of the conjectured generating function and recurrence for A314098.

Method: an explicit distance certificate for the periodic graph G of the statement. Every vertex
outside the origin cell lies on one of the rays through the vertices of the growth polygon or in
one of the cones between them (split into a finite corner, two boundary strips and an interior),
and is written as base + k T + j U with a base from a finite list. The certificate gives the
distance of each code as v + lT k + lU j. A Boolean checker, evaluated by the kernel, verifies that
every neighbour of a coded vertex has a code of value at most one more, that every coded vertex
other than the base vertex has a neighbour of value exactly one less, and that codes are
injective. So the ball of radius n is the image of the codes of value at most n, and the number
of vertices at distance n is a sum of explicit quasi-linear counts, which satisfies both
conjectures. The bridge to SimpleGraph.dist: walks in G are exactly walks along the listed
neighbour offsets (both orientations of the edge list E), and G is connected because explicit
paths join the base vertex to its two lattice translates and to a vertex of every class.
The certificate data was produced by a script.
-/

namespace GalCert

/-- A target code given by affine forms in two free variables `k1 j1`. -/
structure Tgt where
  r : ℕ
  b : ℕ
  ka : ℕ
  kb : ℕ
  kc : ℕ
  ja : ℕ
  jb : ℕ
  jc : ℕ
  e : ℕ

def Tgt.dflt : Tgt := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- A rule: `s b e` is a target in the same region at base `b` (offsets derived by the checker),
`f t` an explicit target. -/
inductive Rule where
  | s (b e : ℕ)
  | f (t : Tgt)

structure Base (m : ℕ) where
  x : ℤ
  y : ℤ
  i : Fin m
  v : ℕ
  out : List (List Rule)
  pred : List Rule

structure Region (m : ℕ) where
  kind : ℕ
  Tx : ℤ
  Ty : ℤ
  Ux : ℤ
  Uy : ℤ
  tests : List (ℤ × ℤ × ℤ)
  px : ℤ
  py : ℤ
  pc : ℤ
  pM : ℤ
  qx : ℤ
  qy : ℤ
  qc : ℤ
  qM : ℤ
  lT : ℕ
  lU : ℕ
  al : ℕ
  be : ℕ
  bases : List (Base m)

structure Cfg (m : ℕ) where
  adj : Fin m → List (ℤ × ℤ × Fin m)
  x0 : ℤ × ℤ × Fin m
  L : ℕ
  regs : List (Region m)
  certs : List (List (List (Bool × ℕ × ℕ)))
  r0 : ℕ
  b0 : ℕ

variable {m : ℕ} [NeZero m]

def Base.dflt : Base m := ⟨0, 0, 0, 0, [], []⟩
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
def edflt : ℤ × ℤ × Fin m := (0, 0, 0)

def nbrs (adj : Fin m → List (ℤ × ℤ × Fin m)) (v : ℤ × ℤ × Fin m) : Finset (ℤ × ℤ × Fin m) :=
  ((adj v.2.2).map (fun d => (v.1 + d.1, v.2.1 + d.2.1, d.2.2))).toFinset

def ball (adj : Fin m → List (ℤ × ℤ × Fin m)) (x0 : ℤ × ℤ × Fin m) : ℕ → Finset (ℤ × ℤ × Fin m)
  | 0 => {x0}
  | n + 1 => ball adj x0 n ∪ (ball adj x0 n).biUnion (nbrs adj)

def sh (p d : ℤ × ℤ × Fin m) : ℤ × ℤ × Fin m := (p.1 + d.1, p.2.1 + d.2.1, d.2.2)

namespace Cfg
variable (C : Cfg m)

def reg (r : ℕ) : Region m := C.regs.getD r Region.dflt
def bas (r b : ℕ) : Base m := (C.reg r).bases.getD b Base.dflt

def dec (r b k j : ℕ) : ℤ × ℤ × Fin m :=
  ((C.bas r b).x + (k : ℤ) * (C.reg r).Tx + (j : ℤ) * (C.reg r).Ux,
   (C.bas r b).y + (k : ℤ) * (C.reg r).Ty + (j : ℤ) * (C.reg r).Uy, (C.bas r b).i)

def val (r b k j : ℕ) : ℕ := (C.bas r b).v + (C.reg r).lT * k + (C.reg r).lU * j

def Valid (r b k j : ℕ) : Prop :=
  r < C.regs.length ∧ b < (C.reg r).bases.length ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
    (2 ≤ (C.reg r).kind ∨ j = 0)

def ncases (kind : ℕ) : ℕ := if kind = 0 then 1 else if kind = 1 then 2 else 4

/-- Closure/Lipschitz rule check for source base `B` in region `R`, edge `d`, case `(kk, jj)`. -/
def okOut (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux = B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy = B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (B'.i = d.2.2) &&
  decide (R'.lT * t.ka + R'.lU * t.ja ≤ R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb ≤ R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc ≤ B.v + R.lT * kk + R.lU * jj + 1)

/-- Descending rule check: the target code is a neighbour one step closer. -/
def okPred (R : Region m) (B : Base m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  let d := (C.adj B'.i).getD t.e edflt
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  decide (t.e < (C.adj B'.i).length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux + d.1 = B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy + d.2.1 = B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (d.2.2 = B.i) &&
  decide (R'.lT * t.ka + R'.lU * t.ja = R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb = R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc + 1 = B.v + R.lT * kk + R.lU * jj)

def tst (f : ℤ × ℤ × ℤ) (x y : ℤ) : Prop := f.2.2 ≤ f.1 * x + f.2.1 * y

/-- Zone membership of a base, and invariance of the zone under the region's translations. -/
def okZone (R : Region m) (B : Base m) : Bool :=
  R.tests.all (fun f => decide (f.2.2 ≤ f.1 * B.x + f.2.1 * B.y) &&
    (decide (R.kind = 0) || decide (0 ≤ f.1 * R.Tx + f.2.1 * R.Ty)) &&
    (decide (R.kind ≤ 1) || decide (0 ≤ f.1 * R.Ux + f.2.1 * R.Uy)))

def okCoord (R : Region m) (B : Base m) : Bool :=
  (decide (R.kind = 0) ||
    (decide (R.pc ≤ R.px * B.x + R.py * B.y) && decide (R.px * B.x + R.py * B.y < R.pc + R.pM))) &&
  (decide (R.kind ≤ 1) ||
    (decide (R.qc ≤ R.qx * B.x + R.qy * B.y) && decide (R.qx * B.x + R.qy * B.y < R.qc + R.qM)))

def okRegCoord (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.pM) && decide (R.px * R.Tx + R.py * R.Ty = R.pM))) &&
  (decide (R.kind ≤ 1) || (decide (R.px * R.Ux + R.py * R.Uy = 0) && decide (0 < R.qM) &&
    decide (R.qx * R.Ux + R.qy * R.Uy = R.qM) && decide (R.qx * R.Tx + R.qy * R.Ty = 0)))

/-- Step costs: a `T` step costs `lT`, a `U` step costs `lU`; `al` `T` steps and `be` `U` steps both cost
`al * lT`, which divides the global period `L`. -/
def okCost (L : ℕ) (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.lT) && decide (L % R.lT = 0))) &&
  (decide (R.kind ≤ 1) || (decide (0 < R.lU) && decide (0 < R.al) && decide (0 < R.be) &&
    decide (R.al * R.lT = R.be * R.lU) && decide (L % (R.al * R.lT) = 0)))

/-- Strict lexicographic order on base coordinates `(x, y, i)`. -/
def blt (a b : Base m) : Bool :=
  decide (a.x < b.x) || (decide (a.x = b.x) && (decide (a.y < b.y) ||
    (decide (a.y = b.y) && decide (a.i.val < b.i.val))))

/-- The bases of a region are listed in strictly increasing order, hence are distinct. -/
def sortedB : List (Base m) → Bool
  | a :: b :: l => blt a b && sortedB (b :: l)
  | _ => true

/-- Offsets `(kc, jc)` with `kc T + jc U = (dx, dy)` in region `R`, read off by the coordinate functionals. -/
def offs (R : Region m) (dx dy : ℤ) : ℕ × ℕ :=
  (if R.kind = 0 then 0 else ((R.px * dx + R.py * dy) / R.pM).toNat,
   if R.kind ≤ 1 then 0 else ((R.qx * dx + R.qy * dy) / R.qM).toNat)

def expOut (r : ℕ) (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .s b e =>
    let B' := R.bases.getD b Base.dflt
    let o := offs R (B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x)
      (B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def expPred (r : ℕ) (R : Region m) (B : Base m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .s b e =>
    let B' := R.bases.getD b Base.dflt
    let d := (C.adj B'.i).getD e edflt
    let o := offs R (B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x - d.1)
      (B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y - d.2.1)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def okBase (r b : ℕ) : Bool :=
  let R := C.reg r
  let B := C.bas r b
  okZone R B && okCoord R B && decide (R.kind ≤ 2) &&
  (!decide (B.v = 0) || decide (C.dec r b 0 0 = C.x0)) &&
  (List.range (C.adj B.i).length).all (fun e => (List.range (ncases R.kind)).all (fun c =>
    C.okOut R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c)
      (expOut r R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c) ((B.out.getD e []).getD c (.f Tgt.dflt))))) &&
  (List.range (ncases R.kind)).all (fun c =>
    (decide (kkOf c = 0 ∧ jjOf c = 0 ∧ B.v = 0)) ||
      C.okPred R B (kkOf c) (jjOf c) (C.expPred r R B (kkOf c) (jjOf c) (B.pred.getD c (.f Tgt.dflt))))

def testOf (r : ℕ) (s : Bool) (r2 idx : ℕ) : ℤ × ℤ × ℤ :=
  (C.reg (if s then r2 else r)).tests.getD idx (0, 0, 0)

def okCert (r1 r2 : ℕ) (l : List (Bool × ℕ × ℕ)) : Bool :=
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).1)).sum = 0) &&
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.1)).sum = 0) &&
  decide (0 < (l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.2)).sum)

def hasCert (r1 r2 : ℕ) : Bool :=
  C.okCert r1 r2 ((C.certs.getD r1 []).getD r2 [])

def check : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0) &&
  (List.range C.regs.length).all (fun r => okRegCoord (C.reg r) && okCost C.L (C.reg r) && sortedB (C.reg r).bases &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)) &&
  (List.range C.regs.length).all (fun r1 => (List.range C.regs.length).all (fun r2 =>
    decide (r1 ≤ r2) || C.hasCert r1 r2))

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

theorem all_range {p : ℕ → Bool} {n : ℕ} (h : (List.range n).all p = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.2 hi)

theorem kk_ci (k j : ℕ) : kkOf (ci k j) = if k = 0 then 0 else 1 := by
  unfold kkOf ci; split_ifs <;> simp_all

theorem jj_ci (k j : ℕ) : jjOf (ci k j) = if j = 0 then 0 else 1 := by
  unfold jjOf ci; split_ifs <;> simp_all

theorem ci_lt {K k j : ℕ} (hK : K ≤ 2) (h1 : 1 ≤ K ∨ k = 0) (h2 : 2 ≤ K ∨ j = 0) :
    ci k j < ncases K := by
  unfold ci ncases; split_ifs <;> omega

theorem kk_eq (k : ℕ) : ((k : ℤ)) = ((if k = 0 then 0 else 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) +
    ((if k = 0 then 0 else 1 : ℕ) : ℤ) := by
  split_ifs with h
  · simp [h]
  · have : 1 ≤ k := Nat.one_le_iff_ne_zero.2 h
    push_cast [Nat.cast_sub this]; ring

theorem kk_eqN (k : ℕ) : k = (if k = 0 then 0 else 1) * (k - 1) + (if k = 0 then 0 else 1) := by
  split_ifs with h <;> omega

theorem aff_le {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja ≤ a * kk)
    (h2 : a' * kb + b' * jb ≤ b * jj) (h3 : vB' + a' * kc + b' * jc ≤ vB + a * kk + b * jj + 1) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) ≤
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) =
      (vB' + a' * kc + b' * jc) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 =
      (vB + a * kk + b * jj + 1) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)

theorem aff_eq {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja = a * kk)
    (h2 : a' * kb + b' * jb = b * jj) (h3 : vB' + a' * kc + b' * jc + 1 = vB + a * kk + b * jj) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      (vB' + a' * kc + b' * jc + 1) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) =
      (vB + a * kk + b * jj) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2, h1, h2, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.regs.length
  b0 : C.b0 < (C.reg C.r0).bases.length
  v0 : (C.bas C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  reg : ∀ r < C.regs.length, okRegCoord (C.reg r) = true
  cost : ∀ r < C.regs.length, okCost C.L (C.reg r) = true
  sorted : ∀ r < C.regs.length, sortedB (C.reg r).bases = true
  base : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.okBase r b = true
  cert : ∀ r1 < C.regs.length, ∀ r2 < C.regs.length, ¬ r1 ≤ r2 → C.hasCert r1 r2 = true

theorem facts (hc : C.check = true) : Facts C := by
  unfold check at hc
  simp only [and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have := all_range h6 hr
    simp only [and_eq_true] at this
    exact this.1.1.1
  · intro r hr
    have := all_range h6 hr
    simp only [and_eq_true] at this
    exact this.1.1.2
  · intro r hr
    have := all_range h6 hr
    simp only [and_eq_true] at this
    exact this.1.2
  · intro r hr b hb
    have := all_range h6 hr
    simp only [and_eq_true] at this
    exact all_range this.2 hb
  · intro r1 h1' r2 h2' hne
    have := all_range (all_range h7 h1') h2'
    simp only [or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left hne

section
variable {C}

theorem okBase_parts {r b : ℕ} (h : C.okBase r b = true) :
    okZone (C.reg r) (C.bas r b) = true ∧ okCoord (C.reg r) (C.bas r b) = true ∧ (C.reg r).kind ≤ 2 ∧
    ((C.bas r b).v = 0 → C.dec r b 0 0 = C.x0) ∧
    (∀ e < (C.adj (C.bas r b).i).length, ∀ c < ncases (C.reg r).kind,
      C.okOut (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
        (expOut r (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
          (((C.bas r b).out.getD e []).getD c (.f Tgt.dflt))) = true) ∧
    (∀ c < ncases (C.reg r).kind, (kkOf c = 0 ∧ jjOf c = 0 ∧ (C.bas r b).v = 0) ∨
      C.okPred (C.reg r) (C.bas r b) (kkOf c) (jjOf c)
        (C.expPred r (C.reg r) (C.bas r b) (kkOf c) (jjOf c) ((C.bas r b).pred.getD c (.f Tgt.dflt))) = true) ∧
    True := by
  unfold okBase at h
  simp only [and_eq_true, or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hz, hco⟩, hk⟩, h0⟩, ho⟩, hp⟩ := h
  refine ⟨hz, hco, hk, ?_, ?_, ?_, ?_⟩
  · intro hv; rcases h0 with h0 | h0
    · exact absurd hv h0
    · exact h0
  · intro e he c hc
    exact all_range (all_range ho he) hc
  · intro c hc
    have := all_range hp hc
    simp only [or_eq_true, decide_eq_true_eq] at this
    exact this
  · trivial

theorem blt_trans {a b c : Base m} (h1 : blt a b = true) (h2 : blt b c = true) : blt a c = true := by
  unfold blt at *
  simp only [or_eq_true, and_eq_true, decide_eq_true_eq] at *
  omega

theorem blt_ne {a b : Base m} (h : blt a b = true) (hx : a.x = b.x) (hy : a.y = b.y) (hi : a.i = b.i) :
    False := by
  have hv : a.i.val = b.i.val := by rw [hi]
  unfold blt at h
  simp only [or_eq_true, and_eq_true, decide_eq_true_eq] at h
  omega

theorem sortedB_pairwise : ∀ l : List (Base m), sortedB l = true → l.Pairwise (fun a b => blt a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    have h' : blt a b = true ∧ sortedB (b :: l) = true := by simpa [sortedB] using h
    have ih := sortedB_pairwise (b :: l) h'.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h'.1
    · exact blt_trans h'.1 (List.rel_of_pairwise_cons ih hc)

theorem out_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) {e : ℕ}
    (he : e < (C.adj (C.bas r b).i).length) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧
      C.dec r' b' k' j' = sh (C.dec r b k j) ((C.adj (C.bas r b).i).getD e edflt) ∧
      C.val r' b' k' j' ≤ C.val r b k j + 1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, ho, -, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := ho e he (ci k j) hci
  set t := expOut r (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf (ci k j))
    (jjOf (ci k j)) (((C.bas r b).out.getD e []).getD (ci k j) (.f Tgt.dflt))
  set d := (C.adj (C.bas r b).i).getD e edflt
  rw [kk_ci, jj_ci] at h
  unfold okOut at h
  simp only [and_eq_true, or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eq k
    have ej := kk_eq j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold dec sh
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
    · exact hi
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_le (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this

theorem pred_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (hpos : 0 < C.val r b k j) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧ C.val r' b' k' j' + 1 = C.val r b k j ∧
      C.dec r b k j ∈ nbrs C.adj (C.dec r' b' k' j') := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, -, hp, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := hp (ci k j) hci
  set t := C.expPred r (C.reg r) (C.bas r b) (kkOf (ci k j)) (jjOf (ci k j))
    ((C.bas r b).pred.getD (ci k j) (.f Tgt.dflt))
  rw [kk_ci, jj_ci] at h
  rcases h with ⟨h1, h2, h3⟩ | h
  · exfalso
    unfold val at hpos
    split_ifs at h1 h2 with hk0 hj0 <;> simp_all
  unfold okPred at h
  simp only [and_eq_true, or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, he⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_eq (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this
  · unfold nbrs
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(C.adj (C.bas t.r t.b).i).getD t.e edflt, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he
    · have ek := kk_eq k
      have ej := kk_eq j
      set kk := (if k = 0 then 0 else 1 : ℕ)
      set jj := (if j = 0 then 0 else 1 : ℕ)
      unfold dec
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
      · exact hi

end
end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem zone_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) :
    ∀ f ∈ (C.reg r).tests, f.2.2 ≤ f.1 * (C.dec r b k j).1 + f.2.1 * (C.dec r b k j).2.1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨hz, -, -, -, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  intro f hf
  unfold okZone at hz
  rw [List.all_eq_true] at hz
  have h := hz f hf
  simp only [and_eq_true, or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have t1 : 0 ≤ (k : ℤ) * (f.1 * (C.reg r).Tx + f.2.1 * (C.reg r).Ty) := by
    rcases h1 with h1 | h1
    · rcases hk1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h1
  have t2 : 0 ≤ (j : ℤ) * (f.1 * (C.reg r).Ux + f.2.1 * (C.reg r).Uy) := by
    rcases h2 with h2 | h2
    · rcases hj1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h2
  unfold dec
  linarith

theorem cert_sum (x y : ℤ) (l : List (Bool × ℕ × ℕ)) (tf : Bool → ℕ → ℤ × ℤ × ℤ)
    (h : ∀ t ∈ l, (tf t.1 t.2.1).2.2 ≤ (tf t.1 t.2.1).1 * x + (tf t.1 t.2.1).2.1 * y) :
    (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.2)).sum ≤
      x * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).1)).sum +
      y * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have : (a.2.2 : ℤ) * (tf a.1 a.2.1).2.2 ≤ (a.2.2 : ℤ) * ((tf a.1 a.2.1).1 * x + (tf a.1 a.2.1).2.1 * y) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    nlinarith [this, hl]

theorem getD_test {l : List (ℤ × ℤ × ℤ)} {x y : ℤ}
    (h : ∀ f ∈ l, f.2.2 ≤ f.1 * x + f.2.1 * y) (i : ℕ) :
    (l.getD i (0, 0, 0)).2.2 ≤ (l.getD i (0, 0, 0)).1 * x + (l.getD i (0, 0, 0)).2.1 * y := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; simp

theorem zones_lt (hc : C.check = true) {r1 r2 : ℕ} (h1 : r1 < C.regs.length)
    (h2 : r2 < C.regs.length) (hne : ¬ r1 ≤ r2) (x y : ℤ)
    (z1 : ∀ f ∈ (C.reg r1).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.reg r2).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  have F := facts C hc
  have hh := F.cert r1 h1 r2 h2 hne
  unfold hasCert okCert at hh
  simp only [and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨s1, s2⟩, s3⟩ := hh
  set c2 := (C.certs.getD r1 []).getD r2 []
  have := cert_sum x y c2 (fun s i => C.testOf r1 s r2 i) (by
    intro t _
    unfold testOf
    split_ifs
    · exact getD_test z2 _
    · exact getD_test z1 _)
  beta_reduce at this
  rw [s1, s2] at this
  linarith

theorem no_two_zones (hc : C.check = true) {r1 r2 : ℕ} (h1 : r1 < C.regs.length)
    (h2 : r2 < C.regs.length) (hne : r1 ≠ r2) (x y : ℤ)
    (z1 : ∀ f ∈ (C.reg r1).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.reg r2).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact zones_lt (C := C) hc h2 h1 (not_le.2 h) x y z2 z1
  · exact zones_lt (C := C) hc h1 h2 (not_le.2 h) x y z1 z2

theorem coord_unique {a a' c M : ℤ} {k k' : ℕ} (hM : 0 < M) (ha : c ≤ a) (ha' : a < c + M)
    (hb : c ≤ a') (hb' : a' < c + M) (h : a + k * M = a' + k' * M) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (k : ℤ) + 1 ≤ k' := by exact_mod_cast hl
    nlinarith
  · have : (k' : ℤ) + 1 ≤ k := by exact_mod_cast hl
    nlinarith

theorem distinct_idx (hc : C.check = true) {r b b2 : ℕ} (hr : r < C.regs.length)
    (hb : b < (C.reg r).bases.length) (hb2 : b2 < (C.reg r).bases.length)
    (hx : (C.bas r b2).x = (C.bas r b).x) (hy : (C.bas r b2).y = (C.bas r b).y)
    (hi : (C.bas r b2).i = (C.bas r b).i) : b2 = b := by
  have hp := sortedB_pairwise _ ((facts C hc).sorted r hr)
  rw [List.pairwise_iff_getElem] at hp
  unfold bas at hx hy hi
  rw [List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ hb2] at hx hy hi
  rcases Nat.lt_trichotomy b2 b with h | h | h
  exacts [(blt_ne (hp b2 b hb2 hb h) hx hy hi).elim, h, (blt_ne (hp b b2 hb hb2 h) hx.symm hy.symm hi.symm).elim]

theorem dec_inj (hc : C.check = true) {r b k j r' b' k' j' : ℕ} (hv : C.Valid r b k j)
    (hv' : C.Valid r' b' k' j') (h : C.dec r b k j = C.dec r' b' k' j') :
    r = r' ∧ b = b' ∧ k = k' ∧ j = j' := by
  have F := facts C hc
  by_cases hr : r = r'
  · subst hr
    refine ⟨rfl, ?_⟩
    obtain ⟨hr, hb, hk1, hj1⟩ := hv
    obtain ⟨-, hb', hk1', hj1'⟩ := hv'
    obtain ⟨-, hco, hK, -, -, -, -⟩ := okBase_parts (F.base r hr b hb)
    obtain ⟨-, hco', -, -, -, -, -⟩ := okBase_parts (F.base r hr b' hb')
    have hrc := F.reg r hr
    unfold okRegCoord at hrc
    unfold okCoord at hco hco'
    simp only [and_eq_true, or_eq_true, decide_eq_true_eq] at hrc hco hco'
    unfold dec at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, hy, hi⟩ := h
    have hkk : k = k' := by
      rcases hrc.1 with h0 | ⟨hM, hT⟩
      · rcases hk1 with h | h
        · omega
        · rcases hk1' with h' | h'
          · omega
          · omega
      · rcases hco.1 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.1 with h0 | ⟨q1, q2⟩
        · omega
        have hU : (j : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) =
            (j' : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) := by
          rcases hrc.2 with h2 | ⟨⟨⟨hU0, -⟩, -⟩, -⟩
          · rcases hj1 with h | h
            · omega
            rcases hj1' with h' | h'
            · omega
            simp [h, h']
          · rw [hU0]; simp
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hT]
        have := congrArg (fun z => (C.reg r).px * z) hx
        have h2 := congrArg (fun z => (C.reg r).py * z) hy
        linear_combination this + h2 - hU
    subst hkk
    have hjj : j = j' := by
      rcases hrc.2 with h0 | ⟨⟨⟨hU0, hM⟩, hQ⟩, hT0⟩
      · rcases hj1 with h | h
        · omega
        · rcases hj1' with h' | h'
          · omega
          · omega
      · rcases hco.2 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.2 with h0 | ⟨q1, q2⟩
        · omega
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hQ]
        have := congrArg (fun z => (C.reg r).qx * z) hx
        have h2 := congrArg (fun z => (C.reg r).qy * z) hy
        linear_combination this + h2 - (k : ℤ) * hT0 + (k : ℤ) * hT0
    subst hjj
    refine ⟨?_, rfl, rfl⟩
    exact (distinct_idx hc hr hb hb' (by linarith) (by linarith) hi.symm).symm
  · exfalso
    have z1 := zone_sound hc hv
    have z2 := zone_sound hc hv'
    rw [← h] at z2
    exact no_two_zones hc hv.1 hv'.1 hr _ _ z1 z2

theorem cost_parts {L : ℕ} {R : Region m} (h : okCost L R = true) :
    (R.kind = 0 ∨ (0 < R.lT ∧ L % R.lT = 0)) ∧
    (R.kind ≤ 1 ∨ (0 < R.lU ∧ 0 < R.al ∧ 0 < R.be ∧ R.al * R.lT = R.be * R.lU ∧
      L % (R.al * R.lT) = 0)) := by
  unfold okCost at h
  simp only [and_eq_true, or_eq_true, decide_eq_true_eq] at h
  tauto

theorem cost_of (hc : C.check = true) (r : ℕ) : okCost C.L (C.reg r) = true := by
  rcases Nat.lt_or_ge r C.regs.length with h | h
  · exact (facts C hc).cost r h
  · have e : C.reg r = Region.dflt := by unfold reg; exact List.getD_eq_default _ _ h
    rw [e]
    simp [okCost, Region.dflt]

theorem val_zero (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  unfold val at h0
  have hv0 : (C.bas r b).v = 0 := by omega
  have hk : k = 0 := by
    rcases hk1 with h | h
    · rcases c1 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lT * k = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  have hj : j = 0 := by
    rcases hj1 with h | h
    · rcases c2 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lU * j = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  subst hk hj
  exact hz hv0

theorem mem_nbrs {adj : Fin m → List (ℤ × ℤ × Fin m)} {x y : ℤ × ℤ × Fin m} :
    y ∈ nbrs adj x ↔ ∃ e < (adj x.2.2).length, y = sh x ((adj x.2.2).getD e edflt) := by
  unfold nbrs sh
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hd
    exact ⟨e, he, by rw [List.getD_eq_getElem _ _ he]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he, rfl⟩

theorem ball_iff (hc : C.check = true) (n : ℕ) (x : ℤ × ℤ × Fin m) :
    x ∈ ball C.adj C.x0 n ↔ ∃ r b k j, C.Valid r b k j ∧ C.val r b k j ≤ n ∧ C.dec r b k j = x := by
  have F := facts C hc
  induction n generalizing x with
  | zero =>
    simp only [ball, Finset.mem_singleton, le_zero]
    constructor
    · rintro rfl
      refine ⟨C.r0, C.b0, 0, 0, ⟨F.r0, F.b0, Or.inr rfl, Or.inr rfl⟩, ?_, F.d0⟩
      unfold val; rw [F.v0]; simp
    · rintro ⟨r, b, k, j, hv, h0, rfl⟩
      exact val_zero hc hv h0
  | succ n ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨z, hz, hxz⟩)
      · obtain ⟨r, b, k, j, hv, hle, hd⟩ := (ih x).1 h
        exact ⟨r, b, k, j, hv, by omega, hd⟩
      · obtain ⟨r, b, k, j, hv, hle, rfl⟩ := (ih z).1 hz
        obtain ⟨e, he, rfl⟩ := mem_nbrs.1 hxz
        have he' : e < (C.adj (C.bas r b).i).length := he
        obtain ⟨r', b', k', j', hv', hd', hval⟩ := out_sound hc hv he'
        exact ⟨r', b', k', j', hv', by omega, hd'⟩
    · rintro ⟨r, b, k, j, hv, hle, rfl⟩
      rcases Nat.lt_or_ge n (C.val r b k j) with hlt | hge
      · right
        obtain ⟨r', b', k', j', hv', hval, hmem⟩ := pred_sound hc hv (by omega)
        exact ⟨C.dec r' b' k' j', (ih _).2 ⟨r', b', k', j', hv', by omega, rfl⟩, hmem⟩
      · left
        exact (ih _).2 ⟨r, b, k, j, hv, hge, rfl⟩

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m]

/-- The number of `(k, j)` with `w + M * (k + j) = n`. -/
def gcnt (M w n : ℕ) : ℕ := if w ≤ n ∧ M ∣ (n - w) then (n - w) / M + 1 else 0

/-- The number of codes of value `n` with base `B` in region `R`. -/
def pcB (R : Region m) (B : Base m) (n : ℕ) : ℕ :=
  if R.kind = 0 then (if B.v = n then 1 else 0)
  else if R.kind = 1 then
    (if B.v ≤ n ∧ R.lT ∣ (n - B.v) then 1 else 0)
  else ((List.range R.al).map (fun ρ => ((List.range R.be).map (fun σ =>
    gcnt (R.al * R.lT) (B.v + R.lT * ρ + R.lU * σ) n)).sum)).sum

def pcard (C : Cfg m) (r b n : ℕ) : ℕ := pcB (C.reg r) (C.bas r b) n

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((List.range C.regs.length).map (fun r =>
    ((List.range (C.reg r).bases.length).map (fun b => C.pcard r b n)).sum)).sum

/-- The same count, by a single pass over the data. -/
def Af (C : Cfg m) (n : ℕ) : ℕ :=
  (C.regs.map (fun R => (R.bases.map (fun B => pcB R B n)).sum)).sum

theorem map_range_getD {α β : Type} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun i => f (l.getD i d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h3 : i < l.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ h3]

theorem Af_eq (C : Cfg m) (n : ℕ) : C.Af n = C.A n := by
  unfold Af A pcard bas reg
  rw [← map_range_getD C.regs Region.dflt]
  congr 1
  apply List.map_congr_left
  intro r _
  try dsimp only
  rw [← map_range_getD (C.regs.getD r Region.dflt).bases Base.dflt]

/-- Codes `(r, b, al * p + ρ, be * q + σ)` of value `n`, for one residue pair `(ρ, σ)`. -/
def sub (C : Cfg m) (r b n ρ σ : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ ≤ n ∧
      (C.reg r).al * (C.reg r).lT ∣ (n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) then
    (Finset.HasAntidiagonal.antidiagonal ((n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) /
      ((C.reg r).al * (C.reg r).lT)) : Finset (ℕ × ℕ)).image
      (fun p => (r, b, (C.reg r).al * p.1 + ρ, (C.reg r).be * p.2 + σ))
  else ∅

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.reg r).kind = 1 then
    (if (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v) then
      {(r, b, (n - (C.bas r b).v) / (C.reg r).lT, 0)} else ∅)
  else (Finset.range (C.reg r).al).biUnion fun ρ => (Finset.range (C.reg r).be).biUnion fun σ =>
    C.sub r b n ρ σ

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range C.regs.length).biUnion fun r =>
    (Finset.range (C.reg r).bases.length).biUnion fun b => C.piece r b n

/-- The largest value `v + lT ρ + lU σ` of a residue class start. -/
def vtop (C : Cfg m) (r b : ℕ) : ℕ :=
  if (C.reg r).kind ≤ 1 then (C.bas r b).v
  else (C.bas r b).v + (C.reg r).lT * ((C.reg r).al - 1) + (C.reg r).lU * ((C.reg r).be - 1)

variable {C : Cfg m}

theorem val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨h1, h2, rfl⟩
    rw [Nat.mul_div_cancel' h2]; omega

theorem split_val {lT lU al be v k j : ℕ} (hM : al * lT = be * lU) :
    v + lT * k + lU * j = (v + lT * (k % al) + lU * (j % be)) + al * lT * (k / al + j / be) := by
  have e1 : lT * k = lT * (k % al) + al * lT * (k / al) := by
    conv_lhs => rw [← Nat.mod_add_div k al]
    ring
  have e2 : lU * j = lU * (j % be) + al * lT * (j / be) := by
    conv_lhs => rw [← Nat.mod_add_div j be]
    rw [hM]; ring
  rw [e1, e2]; ring

theorem arith_fwd {v lT lU al be ρ σ p1 p2 n : ℕ} (hM : al * lT = be * lU) (hMp : 0 < al * lT)
    (hw : v + lT * ρ + lU * σ ≤ n ∧ al * lT ∣ n - (v + lT * ρ + lU * σ))
    (hp : p1 + p2 = (n - (v + lT * ρ + lU * σ)) / (al * lT)) :
    v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) = n := by
  have h2 : lU * (be * p2) = al * lT * p2 := by rw [hM]; ring
  have e : v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) =
      (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by
    calc v + lT * (al * p1 + ρ) + lU * (be * p2 + σ)
        = (v + lT * ρ + lU * σ) + al * lT * p1 + lU * (be * p2) := by ring
      _ = (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by rw [h2]; ring
  rw [e]
  exact (val_iff hMp).2 ⟨hw.1, hw.2, hp⟩

theorem kind2_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) (h1 : ¬ (C.reg r).kind = 1) :
    0 < (C.reg r).lT ∧ 0 < (C.reg r).al ∧ 0 < (C.reg r).be ∧
      (C.reg r).al * (C.reg r).lT = (C.reg r).be * (C.reg r).lU ∧ C.L % ((C.reg r).al * (C.reg r).lT) = 0 := by
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | ⟨hT, -⟩
  · exact absurd h h0
  rcases c2 with h | ⟨-, ha, hb, hM, hL⟩
  · omega
  exact ⟨hT, ha, hb, hM, hL⟩

theorem kind1_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) :
    0 < (C.reg r).lT ∧ C.L % (C.reg r).lT = 0 := by
  obtain ⟨c1, -⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | h
  · exact absurd h h0
  · exact h

theorem mem_piece (hc : C.check = true) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
      (2 ≤ (C.reg r).kind ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0]
    by_cases h1 : (C.bas r b).v = n
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, by simp [h1]⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        exact ⟨rfl, rfl, hk', hj'⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, hk, hj, hv⟩
      have hk' : k = 0 := by omega
      have hj' : j = 0 := by omega
      subst hk' hj'
      simp at hv
      exact h1 hv
  rw [if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · obtain ⟨hT, -⟩ := kind1_facts hc h0
    rw [if_pos h2]
    by_cases h1 : (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v)
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
        rw [mul_zero, add_zero]
        exact (val_iff hT).2 ⟨h1.1, h1.2, rfl⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hj' : j = 0 := by omega
        subst hj'
        rw [mul_zero, add_zero] at hv
        exact ⟨rfl, rfl, ((val_iff hT).1 hv).2.2, rfl⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, -, hj, hv⟩
      have hj' : j = 0 := by omega
      subst hj'
      rw [mul_zero, add_zero] at hv
      have := (val_iff hT).1 hv
      exact h1 ⟨this.1, this.2.1⟩
  rw [if_neg h2]
  obtain ⟨hT, hal, hbe, hM, -⟩ := kind2_facts hc h0 h2
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨ρ, hρ, σ, hσ, hmem⟩
    unfold sub at hmem
    split_ifs at hmem with hw
    · rw [Finset.mem_image] at hmem
      obtain ⟨⟨p1, p2⟩, hp, he⟩ := hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), arith_fwd hM hMp hw hp⟩
    · simp at hmem
  · rintro ⟨h1, h2, -, -, hv⟩
    rw [h1, h2]
    refine ⟨k % (C.reg r).al, mod_lt _ hal, j % (C.reg r).be, mod_lt _ hbe, ?_⟩
    rw [split_val hM] at hv
    have hb := (val_iff hMp).1 hv
    unfold sub
    rw [if_pos (And.intro hb.1 hb.2.1), Finset.mem_image]
    refine ⟨(k / (C.reg r).al, j / (C.reg r).be), Finset.HasAntidiagonal.mem_antidiagonal.2 hb.2.2, ?_⟩
    simp only [Nat.div_add_mod]

theorem mem_Sph (hc : C.check = true) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.Valid r b k j ∧ C.val r b k j = n := by
  unfold Sph Valid
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', b', hb', h⟩
    obtain ⟨rfl, rfl, hk, hj, hv⟩ := (mem_piece hc).1 h
    exact ⟨⟨hr', hb', hk, hj⟩, hv⟩
  · rintro ⟨⟨hr, hb, hk, hj⟩, hv⟩
    exact ⟨r, hr, b, hb, (mem_piece hc).2 ⟨rfl, rfl, hk, hj, hv⟩⟩

theorem piece_fst (hc : C.check = true) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hc).1 h
  exact ⟨this.1, this.2.1⟩

theorem mem_sub {r b n ρ σ : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (hρ : ρ < (C.reg r).al) (hσ : σ < (C.reg r).be)
    (h : c ∈ C.sub r b n ρ σ) : c.2.2.1 % (C.reg r).al = ρ ∧ c.2.2.2 % (C.reg r).be = σ := by
  unfold sub at h
  split_ifs at h
  · rw [Finset.mem_image] at h
    obtain ⟨p, -, rfl⟩ := h
    simp only
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hσ]
  · simp at h

theorem card_sub {r b n ρ σ : ℕ} (hal : 0 < (C.reg r).al) (hbe : 0 < (C.reg r).be) :
    (C.sub r b n ρ σ).card = gcnt ((C.reg r).al * (C.reg r).lT)
      ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ) n := by
  unfold sub gcnt
  split_ifs with hw
  · rw [Finset.card_image_of_injective]
    · simp
    · intro p q h
      have h1 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) h
      have h2 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) h
      simp only at h1 h2
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hal (Nat.add_right_cancel h1))
        (Nat.eq_of_mul_eq_mul_left hbe (Nat.add_right_cancel h2))
  · rfl

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem card_piece (hc : C.check = true) (r b n : ℕ) : (C.piece r b n).card = C.pcard r b n := by
  unfold piece pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0]
    split_ifs <;> simp
  rw [if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2]
    split_ifs <;> simp
  rw [if_neg h2, if_neg h2]
  obtain ⟨-, hal, hbe, -, -⟩ := kind2_facts hc h0 h2
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Finset.mem_range] at hρ
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro σ _
      exact card_sub hal hbe
    · intro s1 hs1 s2 hs2 hne
      rw [onFun, Finset.disjoint_left]
      intro c h1 h2
      have hs1' : s1 < (C.reg r).be := by simpa using hs1
      have hs2' : s2 < (C.reg r).be := by simpa using hs2
      exact hne ((mem_sub hρ hs1' h1).2.symm.trans (mem_sub hρ hs2' h2).2)
  · intro r1 hr1 r2 hr2 hne
    rw [onFun, Finset.disjoint_left]
    intro c h1 h2
    have hr1' : r1 < (C.reg r).al := by simpa using hr1
    have hr2' : r2 < (C.reg r).al := by simpa using hr2
    simp only [Finset.mem_biUnion, Finset.mem_range] at h1 h2
    obtain ⟨s1, hs1, h1⟩ := h1
    obtain ⟨s2, hs2, h2⟩ := h2
    exact hne ((mem_sub hr1' hs1 h1).1.symm.trans (mem_sub hr2' hs2 h2).1)

theorem card_Sph (hc : C.check = true) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro b _
      exact card_piece hc r b n
    · intro b1 _ b2 _ hne
      rw [onFun, Finset.disjoint_left]
      intro c h1 h2
      exact hne ((piece_fst hc h1).2.symm.trans (piece_fst hc h2).2)
  · intro r1 _ r2 _ hne
    rw [onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion] at h1 h2
    obtain ⟨b1, -, h1⟩ := h1
    obtain ⟨b2, -, h2⟩ := h2
    exact hne ((piece_fst hc h1).1.symm.trans (piece_fst hc h2).1)

theorem ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, Finset.mem_union]
  exact Or.inl hx

theorem sphere_eq (hc : C.check = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (fun c => C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  ext x
  rw [Finset.mem_sdiff, Finset.mem_image, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, hv, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph hc).2 ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, hv, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨hv, hval⟩ := (mem_Sph hc).1 hc'
    refine ⟨⟨r, b, k, j, hv, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', hv', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv' hv hd
    omega

theorem card_step (hc : C.check = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have h1 := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have h2 : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph hc]
    rintro ⟨r, b, k, j⟩ h1 ⟨r', b', k', j'⟩ h2 hd
    obtain ⟨hv, -⟩ := (mem_Sph hc).1 h1
    obtain ⟨hv', -⟩ := (mem_Sph hc).1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv hv' hd
    rfl
  omega

theorem gcnt_rec {M w L n : ℕ} (hM : 0 < M) (hML : M ∣ L) (hw : w ≤ n) :
    gcnt M w (n + 2 * L) + gcnt M w n = 2 * gcnt M w (n + L) := by
  obtain ⟨c, rfl⟩ := hML
  unfold gcnt
  have e2 : n + 2 * (M * c) - w = (n - w) + M * (2 * c) := by
    rw [show M * (2 * c) = 2 * (M * c) by ring]; omega
  have e1 : n + M * c - w = (n - w) + M * c := by omega
  rw [e2, e1]
  have d2 : M ∣ (n - w) + M * (2 * c) ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have d1 : M ∣ (n - w) + M * c ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have q2 : ((n - w) + M * (2 * c)) / M = (n - w) / M + 2 * c := Nat.add_mul_div_left _ _ hM
  have q1 : ((n - w) + M * c) / M = (n - w) / M + c := Nat.add_mul_div_left _ _ hM
  have t2 : w ≤ n + 2 * (M * c) := by omega
  have t1 : w ≤ n + M * c := by omega
  simp only [d2, d1, q2, q1, t2, t1, hw, true_and]
  split_ifs <;> omega

theorem v_le_vtop (r b : ℕ) : (C.bas r b).v ≤ C.vtop r b := by
  unfold vtop; split_ifs <;> omega

theorem pcard_rec (hc : C.check = true) {r b n : ℕ} (hv : C.vtop r b < n) :
    C.pcard r b (n + 2 * C.L) + C.pcard r b n = 2 * C.pcard r b (n + C.L) := by
  have hvn : (C.bas r b).v < n := lt_of_le_of_lt (v_le_vtop r b) hv
  unfold pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0, if_pos h0]
    split_ifs <;> omega
  rw [if_neg h0, if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2, if_pos h2]
    obtain ⟨hT, hL⟩ := kind1_facts hc h0
    have hd : (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
    have e2 : n + 2 * C.L - (C.bas r b).v = (n - (C.bas r b).v) + 2 * C.L := by omega
    have e1 : n + C.L - (C.bas r b).v = (n - (C.bas r b).v) + C.L := by omega
    rw [e2, e1]
    have d2 : (C.reg r).lT ∣ (n - (C.bas r b).v) + 2 * C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left (Dvd.dvd.mul_left hd 2)
    have d1 : (C.reg r).lT ∣ (n - (C.bas r b).v) + C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left hd
    have t2 : (C.bas r b).v ≤ n + 2 * C.L := by omega
    have t1 : (C.bas r b).v ≤ n + C.L := by omega
    have t0 : (C.bas r b).v ≤ n := by omega
    simp only [d2, d1, t2, t1, t0, true_and]
    split_ifs <;> omega
  rw [if_neg h2, if_neg h2, if_neg h2]
  obtain ⟨hT, hal, hbe, -, hL⟩ := kind2_facts hc h0 h2
  have hd : (C.reg r).al * (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  have hk1 : ¬ (C.reg r).kind ≤ 1 := by omega
  unfold vtop at hv
  rw [if_neg hk1] at hv
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro ρ hρ
  rw [List.mem_range] at hρ
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro σ hσ
  rw [List.mem_range] at hσ
  apply gcnt_rec hMp hd
  have a1 : (C.reg r).lT * ρ ≤ (C.reg r).lT * ((C.reg r).al - 1) := Nat.mul_le_mul_left _ (by omega)
  have a2 : (C.reg r).lU * σ ≤ (C.reg r).lU * ((C.reg r).be - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem A_rec (hc : C.check = true) {V : ℕ}
    (hV : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  unfold A
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro b hb
  rw [List.mem_range] at hb
  exact pcard_rec hc (lt_of_le_of_lt (hV r hr b hb) hn)

end Cfg

theorem zero_of_window {g : ℕ → ℤ} {L N : ℕ} (hL0 : 0 < L) (hrec : ∀ n, N ≤ n → g (n + 2 * L) + g n = 2 * g (n + L))
    (hw : ∀ n, N ≤ n → n < N + 2 * L → g n = 0) : ∀ n, N ≤ n → g n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n (N + 2 * L) with h | h
    · exact hw n hn h
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 * L := ⟨n - 2 * L, by omega⟩
      have h1 := hrec n' (by omega)
      rw [ih n' (by omega) (by omega), ih (n' + L) (by omega) (by omega)] at h1
      linarith

open PowerSeries in
noncomputable def polyOf : List ℤ → PowerSeries ℤ
  | [] => 0
  | c :: l => PowerSeries.C c + PowerSeries.X * polyOf l

def conv (a : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: l, 0 => c * a 0
  | c :: l, n + 1 => c * a (n + 1) + conv a l n

open PowerSeries in
theorem coeff_mul_polyOf (a : ℕ → ℤ) (l : List ℤ) (n : ℕ) :
    coeff n (mk a * polyOf l) = conv a l n := by
  induction l generalizing n with
  | nil => simp [polyOf, conv]
  | cons c l ih =>
    rw [polyOf, mul_add, mul_comm (mk a) (C c), mul_left_comm, map_add, coeff_C_mul, coeff_mk]
    cases n with
    | zero => simp [conv]
    | succ n => rw [coeff_succ_X_mul, ih]; simp [conv]

open PowerSeries in
theorem coeff_polyOf (l : List ℤ) (n : ℕ) : coeff n (polyOf l) = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [polyOf]
  | cons c l ih =>
    cases n with
    | zero => simp [polyOf]
    | succ n => rw [polyOf, map_add, coeff_C, coeff_succ_X_mul, ih]; simp

open PowerSeries in
theorem gf_of_conv (a : ℕ → ℤ) (dl pl : List ℤ) (h : ∀ n, conv a dl n = pl.getD n 0) :
    mk a * polyOf dl = polyOf pl := by
  ext n
  rw [coeff_mul_polyOf, coeff_polyOf, h]

end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

def vbound (C : Cfg m) (V : ℕ) : Bool :=
  (List.range C.regs.length).all (fun r =>
    (List.range (C.reg r).bases.length).all (fun b => decide (C.vtop r b ≤ V)))

theorem vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V := by
  intro r hr b hb
  have := all_range (all_range h hr) hb
  simpa using this

theorem lin_rec (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2) (n : ℕ) (hn : V ≤ n) :
    (cs.map fun p => p.1 * (C.A (n + 2 * C.L + p.2) : ℤ)).sum +
      (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum =
      2 * (cs.map fun p => p.1 * (C.A (n + C.L + p.2) : ℤ)).sum := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    have hp := hs p (List.mem_cons_self ..)
    have h2 := A_rec hc (vbound_spec hV) (n := n + p.2) (by omega)
    rw [show n + p.2 + 2 * C.L = n + 2 * C.L + p.2 by omega,
      show n + p.2 + C.L = n + C.L + p.2 by omega] at h2
    have h3 : (C.A (n + 2 * C.L + p.2) : ℤ) + C.A (n + p.2) = 2 * C.A (n + C.L + p.2) := by
      exact_mod_cast h2
    linear_combination h1 + p.1 * h3

theorem lin_zero (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2)
    (hw : ∀ n < V + 2 * C.L, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0) :
    ∀ n, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  have F := facts C hc
  intro n
  rcases Nat.lt_or_ge n (V + 2 * C.L) with h | h
  · exact hw n h
  · refine zero_of_window (g := fun n => (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum)
      (L := C.L) (N := V) F.Lpos (fun n hn => lin_rec hc hV cs hs n hn) (fun n _ h2 => hw n h2) n
      (by omega)

end Cfg
end GalCert

namespace GalCert

theorem conv_cs (a : ℕ → ℤ) (l : List ℤ) (k : ℕ) :
    conv a l (k + l.length) = ((List.range l.length).map fun i => l.getD i 0 * a (k + l.length - i)).sum := by
  induction l generalizing k with
  | nil => simp [conv]
  | cons c l ih =>
    rw [List.length_cons, show k + (l.length + 1) = (k + l.length) + 1 by omega, conv, ih,
      List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.getD_cons_zero, Nat.sub_zero, Function.comp_def, List.getD_cons_succ]
    congr 2
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    congr 2
    omega

def csOf (l : List ℤ) (M : ℕ) : List (ℤ × ℕ) := (List.range l.length).map fun i => (l.getD i 0, M - i)

theorem csOf_pos (l : List ℤ) (M : ℕ) (hM : l.length ≤ M) : ∀ p ∈ csOf l M, 1 ≤ p.2 := by
  intro p hp
  unfold csOf at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  simp only
  omega

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem gf_from (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → a n = C.A n) (dl pl : List ℤ) (M : ℕ) (hM : dl.length ≤ M)
    (hP : pl.length ≤ M)
    (hw : ∀ n < V + 2 * C.L, ((csOf dl M).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + M := ⟨n - M, by omega⟩
    rw [List.getD_eq_default _ _ (by omega),
      show k + M = (k + (M - dl.length)) + dl.length by omega, conv_cs]
    have hz := lin_zero hc hV (csOf dl M) (csOf_pos dl M hM) hw k
    unfold csOf at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + (M - dl.length) + dl.length - i = k + (M - i) by omega]

end Cfg
end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem A_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) {n : ℕ} (hn : n < N) :
    C.A n = Av.getD n 0 := by
  have h3 : n < ((List.range N).map C.Af).length := by simpa using hn
  rw [← hAv, ← Af_eq, List.getD_eq_getElem _ _ h3]
  simp

theorem window_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) (cs : List (ℤ × ℕ))
    (W : ℕ) (hN : ∀ p ∈ cs, W + p.2 ≤ N)
    (hw : ∀ n < W, (cs.map fun p => p.1 * (Av.getD (n + p.2) 0 : ℤ)).sum = 0) :
    ∀ n < W, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  intro n hn
  refine Eq.trans ?_ (hw n hn)
  congr 1
  apply List.map_congr_left
  intro p hp
  have hlt : n + p.2 < N := by have := hN p hp; omega
  rw [A_of_list hAv hlt]

end Cfg
end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

/-- The global part of `check`. -/
def head : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0)

/-- The part of `check` for one region. -/
def regOk (r : ℕ) : Bool :=
  okRegCoord (C.reg r) && okCost C.L (C.reg r) && sortedB (C.reg r).bases &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)

/-- The zone certificates for one source region. -/
def certRow (r1 : ℕ) : Bool :=
  (List.range C.regs.length).all (fun r2 => decide (r1 ≤ r2) || C.hasCert r1 r2)

theorem check_eq : C.check =
    (C.head && (List.range C.regs.length).all C.regOk && (List.range C.regs.length).all C.certRow) := rfl

/-- `check` from its parts, so that the kernel can evaluate each part in its own declaration. -/
theorem check_of_parts (hh : C.head = true) (hr : ∀ r < C.regs.length, C.regOk r = true)
    (hc : ∀ r < C.regs.length, C.certRow r = true) : C.check = true := by
  rw [check_eq]
  simp only [and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨⟨hh, fun r h => hr r h⟩, fun r h => hc r h⟩

/-- Two consecutive blocks of a mapped range, for evaluating `Af` table chunks in separate declarations. -/
theorem rmap_app (f : ℕ → ℕ) (a b c : ℕ) {l1 l2 : List ℕ} (h1 : (List.range' a b).map f = l1)
    (h2 : (List.range' (a + b) c).map f = l2) : (List.range' a (b + c)).map f = l1 ++ l2 := by
  subst h1 h2
  rw [← List.map_append, List.range'_append_1]

end Cfg
end GalCert


namespace SGBridge

variable {m : ℕ}

/-- The edge relation of a periodic graph given by one cell's directed edges. -/
def Rel (E : List (Fin m × Fin m × ℤ × ℤ)) (u v : ℤ × ℤ × Fin m) : Prop :=
  ∃ e ∈ E, u.2.2 = e.1 ∧ v.2.2 = e.2.1 ∧ v.1 = u.1 + e.2.2.1 ∧ v.2.1 = u.2.1 + e.2.2.2

/-- Both orientations of the edges leaving class `i`, as neighbour offsets. -/
def adjE (E : List (Fin m × Fin m × ℤ × ℤ)) (i : Fin m) : List (ℤ × ℤ × Fin m) :=
  (E.filter (fun e => decide (e.1 = i))).map (fun e => (e.2.2.1, e.2.2.2, e.2.1)) ++
    (E.filter (fun e => decide (e.2.1 = i))).map (fun e => (-e.2.2.1, -e.2.2.2, e.1))

/-- The literal table `adj` has the same entries as `adjE E`. -/
def adjOk (E : List (Fin m × Fin m × ℤ × ℤ)) (adj : Fin m → List (ℤ × ℤ × Fin m)) : Bool :=
  (List.finRange m).all fun i =>
    (adj i).all (fun d => decide (d ∈ adjE E i)) && (adjE E i).all (fun d => decide (d ∈ adj i))

theorem mem_adj {E : List (Fin m × Fin m × ℤ × ℤ)} {adj : Fin m → List (ℤ × ℤ × Fin m)}
    (h : adjOk E adj = true) (i : Fin m) (d : ℤ × ℤ × Fin m) : d ∈ adj i ↔ d ∈ adjE E i := by
  simp only [adjOk, List.all_eq_true, and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h i (List.mem_finRange i)
  exact ⟨h1 d, h2 d⟩

theorem rel_iff (E : List (Fin m × Fin m × ℤ × ℤ)) (u v : ℤ × ℤ × Fin m) :
    (Rel E u v ∨ Rel E v u) ↔ ∃ d ∈ adjE E u.2.2, v = (u.1 + d.1, u.2.1 + d.2.1, d.2.2) := by
  obtain ⟨ux, uy, ui⟩ := u
  obtain ⟨vx, vy, vi⟩ := v
  simp only [Rel, adjE, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨⟨a, b, dx, dy⟩, he, h1, h2, h3, h4⟩ | ⟨⟨a, b, dx, dy⟩, he, h1, h2, h3, h4⟩)
    · simp only at h1 h2 h3 h4
      subst h1 h2 h3 h4
      exact ⟨_, Or.inl ⟨_, ⟨he, rfl⟩, rfl⟩, rfl⟩
    · simp only at h1 h2 h3 h4
      subst h1 h2
      refine ⟨_, Or.inr ⟨_, ⟨he, rfl⟩, rfl⟩, ?_⟩
      simp only [Prod.mk.injEq, and_true]
      constructor <;> omega
  · rintro ⟨d, (⟨⟨a, b, dx, dy⟩, ⟨he, h1⟩, rfl⟩ | ⟨⟨a, b, dx, dy⟩, ⟨he, h1⟩, rfl⟩), hv⟩
    · simp only at h1
      simp only [Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      exact Or.inl ⟨_, he, h1.symm, rfl, rfl, rfl⟩
    · simp only at h1
      simp only [Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      refine Or.inr ⟨_, he, rfl, h1.symm, ?_, ?_⟩ <;> simp only <;> omega

variable [NeZero m] {E : List (Fin m × Fin m × ℤ × ℤ)} {adj : Fin m → List (ℤ × ℤ × Fin m)}

theorem adj_iff (h : adjOk E adj = true) (u v : ℤ × ℤ × Fin m) :
    (fromRel (Rel E)).Adj u v ↔ u ≠ v ∧ v ∈ GalCert.nbrs adj u := by
  rw [fromRel_adj, rel_iff]
  simp only [GalCert.nbrs, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hne, d, hd, rfl⟩
    exact ⟨hne, d, (mem_adj h _ d).2 hd, rfl⟩
  · rintro ⟨hne, d, hd, rfl⟩
    exact ⟨hne, d, (mem_adj h _ d).1 hd, rfl⟩

theorem mem_ball_zero (x0 : ℤ × ℤ × Fin m) : ∀ n, x0 ∈ GalCert.ball adj x0 n
  | 0 => by simp [GalCert.ball]
  | n + 1 => by
    simp only [GalCert.ball, Finset.mem_union]
    exact Or.inl (mem_ball_zero x0 n)

theorem mem_ball_iff (h : adjOk E adj = true) (x0 : ℤ × ℤ × Fin m) :
    ∀ (n : ℕ) (v : ℤ × ℤ × Fin m), v ∈ GalCert.ball adj x0 n ↔
      ∃ p : (fromRel (Rel E)).Walk v x0, p.length ≤ n
  | 0, v => by
    simp only [GalCert.ball, Finset.mem_singleton, le_zero]
    constructor
    · rintro rfl
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · rintro ⟨p, hp⟩
      exact SimpleGraph.Walk.eq_of_length_eq_zero hp
  | n + 1, v => by
    simp only [GalCert.ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (hv | ⟨u, hu, hv⟩)
      · obtain ⟨p, hp⟩ := (mem_ball_iff h x0 n v).1 hv
        exact ⟨p, by omega⟩
      · obtain ⟨p, hp⟩ := (mem_ball_iff h x0 n u).1 hu
        by_cases hvu : v = u
        · subst hvu
          exact ⟨p, by omega⟩
        · have hadj : (fromRel (Rel E)).Adj u v := (adj_iff h u v).2 ⟨Ne.symm hvu, hv⟩
          exact ⟨SimpleGraph.Walk.cons hadj.symm p, by simp [SimpleGraph.Walk.length_cons]; omega⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl (mem_ball_zero x0 n)
      | @cons _ w _ hadj q =>
        rw [SimpleGraph.Walk.length_cons] at hp
        have hw : w ∈ GalCert.ball adj x0 n := (mem_ball_iff h x0 n w).2 ⟨q, by omega⟩
        exact Or.inr ⟨w, hw, ((adj_iff h w v).1 hadj.symm).2⟩

theorem reach_of_ball (h : adjOk E adj = true) {x0 v : ℤ × ℤ × Fin m} {n : ℕ}
    (hv : v ∈ GalCert.ball adj x0 n) : (fromRel (Rel E)).Reachable x0 v := by
  obtain ⟨p, -⟩ := (mem_ball_iff h x0 n v).1 hv
  exact ⟨p.reverse⟩

/-- A path given as a list of vertices, each a listed neighbour of the previous one. -/
def pathOk (adj : Fin m → List (ℤ × ℤ × Fin m)) :
    ℤ × ℤ × Fin m → List (ℤ × ℤ × Fin m) → ℤ × ℤ × Fin m → Bool
  | u, [], v => decide (u = v)
  | u, w :: ws, v => decide (w ∈ (adj u.2.2).map (GalCert.sh u)) && pathOk adj w ws v

theorem reach_of_path (h : adjOk E adj = true) :
    ∀ (u : ℤ × ℤ × Fin m) (ws : List (ℤ × ℤ × Fin m)) (v : ℤ × ℤ × Fin m),
      pathOk adj u ws v = true → (fromRel (Rel E)).Reachable u v
  | u, [], v, hp => by
    simp only [pathOk, decide_eq_true_eq] at hp
    subst hp
    rfl
  | u, w :: ws, v, hp => by
    simp only [pathOk, and_eq_true, decide_eq_true_eq] at hp
    refine SimpleGraph.Reachable.trans ?_ (reach_of_path h w ws v hp.2)
    by_cases hw : u = w
    · subst hw
      rfl
    · refine SimpleGraph.Adj.reachable ((adj_iff h u w).2 ⟨hw, ?_⟩)
      simp only [GalCert.nbrs, List.mem_toFinset]
      exact hp.1

/-- Translation by a lattice vector is a graph homomorphism. -/
def transl (E : List (Fin m × Fin m × ℤ × ℤ)) (tx ty : ℤ) :
    fromRel (Rel E) →g fromRel (Rel E) where
  toFun v := (v.1 + tx, v.2.1 + ty, v.2.2)
  map_rel' := by
    rintro ⟨ux, uy, ui⟩ ⟨vx, vy, vi⟩ hadj
    rw [fromRel_adj] at hadj ⊢
    obtain ⟨hne, hr⟩ := hadj
    refine ⟨?_, ?_⟩
    · intro heq
      apply hne
      simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨by omega, by omega, heq.2.2⟩
    · rcases hr with ⟨e, he, h1, h2, h3, h4⟩ | ⟨e, he, h1, h2, h3, h4⟩
      · exact Or.inl ⟨e, he, h1, h2, by simp only at h3 ⊢; omega, by simp only at h4 ⊢; omega⟩
      · exact Or.inr ⟨e, he, h1, h2, by simp only at h3 ⊢; omega, by simp only at h4 ⊢; omega⟩

theorem reach_transl {u v : ℤ × ℤ × Fin m} (hr : (fromRel (Rel E)).Reachable u v)
    (tx ty : ℤ) :
    (fromRel (Rel E)).Reachable (u.1 + tx, u.2.1 + ty, u.2.2) (v.1 + tx, v.2.1 + ty, v.2.2) :=
  hr.map (transl E tx ty)

/-- Connectivity from three kinds of reachability facts at the base vertex. -/
theorem connected (i0 : Fin m)
    (hx : (fromRel (Rel E)).Reachable (0, 0, i0) (1, 0, i0))
    (hy : (fromRel (Rel E)).Reachable (0, 0, i0) (0, 1, i0))
    (hcls : ∀ i : Fin m, ∃ c : ℤ × ℤ, (fromRel (Rel E)).Reachable (0, 0, i0) (c.1, c.2, i))
    (v : ℤ × ℤ × Fin m) : (fromRel (Rel E)).Reachable (0, 0, i0) v := by
  have hX : ∀ x y : ℤ, (fromRel (Rel E)).Reachable (x, y, i0) (x + 1, y, i0) := by
    intro x y
    simpa [add_comm] using reach_transl hx x y
  have hY : ∀ x y : ℤ, (fromRel (Rel E)).Reachable (x, y, i0) (x, y + 1, i0) := by
    intro x y
    simpa [add_comm] using reach_transl hy x y
  have hrow : ∀ x : ℤ, (fromRel (Rel E)).Reachable (0, 0, i0) (x, 0, i0) := by
    intro x
    induction x using Int.induction_on with
    | zero => rfl
    | succ k ih => exact ih.trans (hX k 0)
    | pred k ih =>
      refine ih.trans ?_
      have := (hX (-(k : ℤ) - 1) 0).symm
      simpa using this
  have hall : ∀ x y : ℤ, (fromRel (Rel E)).Reachable (0, 0, i0) (x, y, i0) := by
    intro x y
    induction y using Int.induction_on with
    | zero => exact hrow x
    | succ k ih => exact ih.trans (hY x k)
    | pred k ih =>
      refine ih.trans ?_
      have := (hY x (-(k : ℤ) - 1)).symm
      simpa using this
  obtain ⟨x, y, i⟩ := v
  obtain ⟨c, hc⟩ := hcls i
  have h2 := reach_transl hc (x - c.1) (y - c.2)
  simp only [zero_add, add_sub_cancel] at h2
  exact (hall (x - c.1) (y - c.2)).trans h2

theorem dist_le_iff (h : adjOk E adj = true) {x0 : ℤ × ℤ × Fin m}
    (hconn : ∀ v, (fromRel (Rel E)).Reachable x0 v) (n : ℕ) (v : ℤ × ℤ × Fin m) :
    (fromRel (Rel E)).dist x0 v ≤ n ↔ v ∈ GalCert.ball adj x0 n := by
  rw [mem_ball_iff h x0 n v]
  constructor
  · intro hd
    obtain ⟨p, hp⟩ := (hconn v).exists_walk_length_eq_dist
    exact ⟨p.reverse, by rw [SimpleGraph.Walk.length_reverse]; omega⟩
  · rintro ⟨p, hp⟩
    have := dist_le p.reverse
    rw [SimpleGraph.Walk.length_reverse] at this
    omega

theorem ncard_zero (h : adjOk E adj = true) {x0 : ℤ × ℤ × Fin m}
    (hconn : ∀ v, (fromRel (Rel E)).Reachable x0 v) :
    ncard {v | (fromRel (Rel E)).dist x0 v = 0} = 1 := by
  have e : {v | (fromRel (Rel E)).dist x0 v = 0} = ↑(GalCert.ball adj x0 0) := by
    ext v
    simp only [Set.mem_setOf_eq, Finset.mem_coe, ← dist_le_iff h hconn 0 v, le_zero]
  rw [e, Set.ncard_coe_finset]
  simp [GalCert.ball]

theorem ncard_succ (h : adjOk E adj = true) {x0 : ℤ × ℤ × Fin m}
    (hconn : ∀ v, (fromRel (Rel E)).Reachable x0 v) (k : ℕ) :
    (ncard {v | (fromRel (Rel E)).dist x0 v = k + 1} : ℤ) =
      ((GalCert.ball adj x0 (k + 1)).card : ℤ) - (GalCert.ball adj x0 k).card := by
  have e : {v | (fromRel (Rel E)).dist x0 v = k + 1} =
      ↑(GalCert.ball adj x0 (k + 1) \ GalCert.ball adj x0 k) := by
    ext v
    simp only [Set.mem_setOf_eq, Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe,
      ← dist_le_iff h hconn]
    omega
  have hsub : GalCert.ball adj x0 k ⊆ GalCert.ball adj x0 (k + 1) := by
    intro x hx
    simp only [GalCert.ball, Finset.mem_union]
    exact Or.inl hx
  rw [e, Set.ncard_coe_finset]
  have := Finset.card_sdiff_add_card_eq_card hsub
  omega

end SGBridge


namespace P314098
open OMA.S_oeis_a314098

def adjL : Fin 12 → List (ℤ × ℤ × Fin 12) := ![
  [(-1, 0, 0), (1, 0, 0), (0, 0, 1), (-1, -1, 3), (0, -1, 3)],
  [(0, 0, 0), (-1, 0, 1), (1, 0, 1), (0, 0, 2)],
  [(0, 0, 1), (-1, 0, 2), (1, 0, 2), (-1, 0, 4), (0, 0, 4)],
  [(0, 1, 0), (1, 1, 0), (-1, 0, 3), (1, 0, 3), (0, 0, 5)],
  [(0, 0, 2), (1, 0, 2), (-1, 0, 4), (1, 0, 4), (0, 0, 6)],
  [(0, 0, 3), (-1, 0, 5), (1, 0, 5), (0, 0, 7)],
  [(0, 0, 4), (-1, 0, 6), (1, 0, 6), (0, 0, 8), (1, 0, 8)],
  [(0, 0, 5), (-1, 0, 7), (1, 0, 7), (0, 0, 9), (1, 0, 9)],
  [(-1, 0, 6), (0, 0, 6), (-1, 0, 8), (1, 0, 8), (-1, 0, 10), (0, 0, 10)],
  [(-1, 0, 7), (0, 0, 7), (-1, 0, 9), (1, 0, 9), (0, 0, 11)],
  [(0, 0, 8), (1, 0, 8), (-1, 0, 10), (1, 0, 10), (0, 0, 11), (1, 0, 11)],
  [(0, 0, 9), (-1, 0, 10), (0, 0, 10), (-1, 0, 11), (1, 0, 11)]]

theorem hadj : SGBridge.adjOk E adjL = true := by decide +kernel

/- Vertices with the same displacement use the same rule after translating
the target vertex index. These maps take the block offsets first and the index last. -/
def move0 (p0 i : ℕ) : List GalCert.Rule :=
  [.s (p0 + i) 0, .s (p0 + i) 0, .s (p0 + i) 0, .s (p0 + i) 0]

def move1 (p0 i : ℕ) : List GalCert.Rule :=
  [.s (p0 + i) 0, .s (p0 + i) 0]

def move2 (p0 p1 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨p0, p1 + i, 1, 0, 1, 0, 0, 0, 0⟩]

def move3 (p0 p1 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩]

def move4 (p0 p1 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨p0, p1 + i, 0, 0, 0, 1, 0, 1, 0⟩]

def move5 (p0 p1 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨p0, p1 + i, 1, 0, 2, 0, 0, 0, 0⟩]

def move6 (p0 i : ℕ) : List GalCert.Rule :=
  [.s (p0 + i) 0]

def move7 (p0 p1 p2 p3 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨p2, p3 + i, 1, 0, 0, 0, 0, 0, 0⟩]

def move8 (p0 p1 p2 p3 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨p2, p3 + i, 0, 0, 0, 1, 0, 0, 0⟩]

def move9 (p0 p1 p2 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨p0, p1 + i, 1, 0, 2, 0, 0, 0, 0⟩, .s (p2 + i) 0, .s (p2 + i) 0]

def move10 (p0 p1 p2 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨p0, p1 + i, 1, 0, 1, 0, 0, 0, 0⟩, .s (p2 + i) 0, .s (p2 + i) 0]

def move11 (p0 p1 p2 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .s (p2 + i) 0, .f ⟨p0, p1 + i, 0, 1, 1, 0, 0, 0, 0⟩, .s (p2 + i) 0]

def move12 (p0 p1 p2 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨p2, p1 + i, 1, 0, 0, 0, 0, 0, 0⟩]

def move13 (p0 p1 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .s (p1 + i) 0, .f ⟨p0, p1 + i, 0, 1, 1, 0, 0, 0, 0⟩, .s (p1 + i) 0]

def move14 (p0 p1 p2 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 1, 0, 0, 0, 0⟩, .s (p2 + i) 0, .f ⟨p0, p1 + i, 0, 1, 2, 0, 0, 0, 0⟩, .s (p2 + i) 0]

def move15 (p0 p1 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 1, 0⟩, .f ⟨p0, p1 + i, 0, 0, 0, 1, 0, 2, 0⟩]

def move16 (p0 p1 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 1, 0, 0, 0, 0⟩, .s (p1 + i) 0, .f ⟨p0, p1 + i, 0, 1, 2, 0, 0, 0, 0⟩, .s (p1 + i) 0]

def move17 (p0 p1 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨p0, p1 + i, 1, 0, 1, 0, 0, 0, 0⟩, .s (p1 + i) 0, .s (p1 + i) 0]

def move18 (p0 p1 p2 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .s (p2 + i) 0]

def move19 (p0 p1 p2 p3 p4 p5 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨p2, p1 + i, 1, 0, 0, 0, 0, 0, 0⟩, .f ⟨p3, p4 + i, 0, 1, 0, 0, 0, 0, 0⟩, .s (p5 + i) 0]

def move20 (p0 p1 p2 p3 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .s (p2 + i) 0, .f ⟨p3, p1 + i, 0, 1, 0, 0, 0, 0, 0⟩, .s (p2 + i) 0]

def move21 (p0 p1 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .s (p1 + i) 0]

def move22 (p0 p1 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨p0, p1 + i, 1, 0, 2, 0, 0, 0, 0⟩, .s (p1 + i) 0, .s (p1 + i) 0]

def move23 (p0 p1 p2 p3 p4 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨p2, p3 + i, 1, 0, 0, 0, 0, 0, 0⟩, .s (p4 + i) 0, .s (p4 + i) 0]

def move24 (p0 p1 p2 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨p2, p1 + i, 1, 0, 0, 0, 0, 0, 0⟩, .s (p1 + i) 0, .s (p1 + i) 0]

def move25 (p0 p1 p2 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨p2, p1 + i, 0, 0, 0, 1, 0, 0, 0⟩]

def move26 (p0 p1 p2 p3 p4 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .s (p2 + i) 0, .f ⟨p3, p4 + i, 0, 1, 0, 0, 0, 0, 0⟩, .s (p2 + i) 0]

def move27 (p0 p1 p2 p3 p4 p5 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨p2, p3 + i, 1, 0, 0, 0, 0, 0, 0⟩, .f ⟨p4, p3 + i, 0, 1, 0, 0, 0, 0, 0⟩, .s (p5 + i) 0]

def move28 (p0 p1 p2 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 1, 0⟩, .f ⟨p0, p1 + i, 0, 0, 0, 1, 0, 2, 0⟩, .s (p2 + i) 0, .s (p2 + i) 0]

def move29 (p0 p1 p2 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨p0, p1 + i, 0, 0, 0, 1, 0, 1, 0⟩, .s (p2 + i) 0, .s (p2 + i) 0]

def move30 (p0 p1 p2 p3 p4 i : ℕ) : List GalCert.Rule :=
  [.f ⟨p0, p1 + i, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨p2, p1 + i, 1, 0, 0, 0, 0, 0, 0⟩, .f ⟨p3, p1 + i, 0, 1, 0, 0, 0, 0, 0⟩, .s (p4 + i) 0]
def changeEdge (e : ℕ) : GalCert.Rule → GalCert.Rule
  | .s b _ => .s b e
  | .f t => .f { t with e := e }

/-- One translated copy of the 12 vertices. Each 12-bit entry gives the
distance in 6 bits, the outgoing edge leading back in 3 bits and its reverse
edge in 3 bits. Index 7 selects an explicit predecessor for a boundary case. -/
noncomputable def tileAt (x y : ℤ) (d0 d1 d2 d3 d4 d5 d6 : ℕ → List GalCert.Rule) (word : ℕ)
    (other : List (List GalCert.Rule) := []) : List (GalCert.Base 12) :=
  (List.finRange 12).map fun i =>
    let edges := (adjL i).map fun a =>
      let act :=
        if a.1 = -1 ∧ a.2.1 = -1 then d0 else
        if a.1 = -1 ∧ a.2.1 = 0 then d1 else
        if a.1 = 0 ∧ a.2.1 = -1 then d2 else
        if a.1 = 0 ∧ a.2.1 = 0 then d3 else
        if a.1 = 0 ∧ a.2.1 = 1 then d4 else
        if a.1 = 1 ∧ a.2.1 = 0 then d5 else
        d6
      act a.2.2.val
    let bits := word >>> (12 * i.val)
    let k := (bits >>> 6) % 8
    let e := (bits >>> 9) % 8
    let pred := if k = 7 then other.getD e [] else (edges.getD k []).map (changeEdge e)
    ⟨x, y, i, bits % 64, edges, pred⟩

set_option maxRecDepth 100000 in
noncomputable def regsData : List (GalCert.Region 12) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 0 0 (move3 14 0) (move3 10 36) (move3 14 12) (move6 0) (move3 26 120) (move3 4 0) (move3 26 168) 14306154013047768406305573464862366565675140 [[.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩]]⟩,
  ⟨1, -3, -1, 0, 0, [(1, -3, 0), (-1, 3, 0), (-3, -1, 10)], -3, -1, 10, 10, 0, 0, 0, 0, 12, 0, 0, 0,
    tileAt (-3) (-1) (move2 15 0) (move4 31 36) (move2 15 12) (move1 0) (move25 10 12 31) (move12 12 0 13) (move25 10 24 31) 11211893781166418291662238339424141836087440⟩,
  ⟨0, 0, 0, 0, 0, [(1, 3, 0), (-1, -3, 0), (3, -1, 1), (-3, 1, -10)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 3 (-1) (move3 14 48) (move3 14 60) (move3 14 72) (move6 0) (move3 4 24) (move3 16 0) (move3 4 36) 11207044902462014961021347620115874000466064⟩,
  ⟨1, 6, -2, 0, 0, [(1, 3, 0), (-1, -3, 0), (3, -1, 20)], 3, -1, 20, 20, 0, 0, 0, 0, 24, 0, 0, 0,
    tileAt 6 (-2) (move5 14 0) (move2 14 108) (move5 14 12) (move1 0) (move7 18 12 19 60) (move2 17 0) (move7 18 24 19 72) 11272395071541958179018521886116308759457948 ++
    tileAt 9 (-3) (move5 14 48) (move5 14 60) (move5 14 72) (move1 12) (move2 19 12) (move2 17 12) (move2 19 24) 11337745240621901397015696152116743518449832⟩,
  ⟨0, 0, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1), (-1, 0, -4)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 1 0 (move3 14 12) (move3 0 0) (move3 14 36) (move6 0) (move3 26 168) (move6 12) (move3 24 0) 14306154013083262626139001200221966538911876 ++
    tileAt 2 0 (move3 14 36) (move6 0) (move3 14 60) (move6 12) (move3 24 0) (move6 24) (move3 6 0) 14306155342311337639222110735130971448033797 ++
    tileAt 3 0 (move3 14 60) (move6 12) (move3 2 0) (move6 24) (move3 6 0) (move6 36) (move3 20 0) 14311601646656797219427975298027885468865030 ++
    tileAt 4 0 (move3 2 0) (move6 24) (move3 16 0) (move6 36) (move3 20 0) (move3 5 0) (move3 21 0) 14317047494080125820927739820194588365447687⟩,
  ⟨1, 4, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 5)], 1, 0, 5, 4, 0, 0, 0, 0, 4, 0, 0, 0,
    tileAt 5 0 (move7 16 0 18 36) (move21 4 36) (move2 18 0) (move1 0) (move2 21 0) (move1 12) (move2 21 12) 14322493341503454422427504342361291262030344 ++
    tileAt 6 0 (move2 18 0) (move1 0) (move2 18 12) (move1 12) (move2 21 12) (move1 24) (move2 21 24) 14327939188926783023927268864527994158613001 ++
    tileAt 7 0 (move2 18 12) (move1 12) (move2 18 24) (move1 24) (move2 21 24) (move1 36) (move2 21 36) 14333385036350111625427033386694697055195658 ++
    tileAt 8 0 (move2 18 24) (move1 24) (move2 18 36) (move1 36) (move2 21 36) (move1 0) (move5 21 0) 14338830883773440226926797908861399951778315⟩,
  ⟨0, 0, 0, 0, 0, [(-1, 3, 0), (1, -3, 0), (3, 1, 1), (-3, -1, -10)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 3 1 (move3 4 12) (move3 24 0) (move3 4 24) (move6 0) (move3 26 240) (move3 20 0) (move3 26 264) 14371504182163205848664925030536371079516872⟩,
  ⟨1, 6, 2, 0, 0, [(-1, 3, 0), (1, -3, 0), (3, 1, 20)], 3, 1, 20, 20, 0, 0, 0, 0, 24, 0, 0, 0,
    tileAt 6 2 (move8 21 0 23 48) (move2 24 12) (move8 21 12 23 60) (move1 0) (move5 26 120) (move2 22 0) (move5 26 168) 14436854351243149066662099296536805838508756 ++
    tileAt 9 3 (move4 23 0) (move5 24 0) (move4 23 12) (move1 12) (move5 26 240) (move2 22 12) (move5 26 264) 14502204520323092284659273562537240597500640⟩,
  ⟨0, 0, 0, 0, 0, [(-1, -3, 0), (1, 3, 0), (-3, 1, 1), (3, -1, -10)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-3) 1 (move3 10 0) (move3 27 0) (move3 10 12) (move6 0) (move3 26 24) (move3 25 12) (move3 26 48) 14371504182127711631858534481193673840173129⟩,
  ⟨1, -6, 2, 0, 0, [(-1, -3, 0), (1, 3, 0), (-3, 1, 20)], -3, 1, 20, 20, 0, 0, 0, 0, 24, 0, 0, 0,
    tileAt (-9) 3 (move2 30 60) (move2 28 0) (move2 30 72) (move1 0) (move15 26 24) (move5 25 12) (move15 26 48) 14502204520287598067852883013194543358156897 ++
    tileAt (-6) 2 (move12 29 12 30) (move2 28 12) (move12 29 24 30) (move1 12) (move15 26 120) (move2 25 0) (move15 26 168) 14436854351207654849855708747194108599165013⟩,
  ⟨0, 0, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1), (1, 0, -4)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-4) 0 (move3 31 24) (move3 11 36) (move3 31 36) (move6 0) (move3 27 0) (move6 12) (move3 8 0) 11882752366624245146269588874351348569108552 ++
    tileAt (-3) 0 (move3 31 36) (move6 0) (move3 1 0) (move6 12) (move3 8 0) (move6 24) (move3 25 12) 11877306519200916544769824352184645672525895 ++
    tileAt (-2) 0 (move3 1 0) (move6 12) (move3 12 0) (move6 24) (move3 25 12) (move6 36) (move3 26 72) 11871860671777580515629307608836258816086086 ++
    tileAt (-1) 0 (move3 12 0) (move6 24) (move3 14 0) (move6 36) (move3 26 72) (move3 0 0) (move3 26 120) 11866414512816449086962974639257340581789765⟩,
  ⟨1, -4, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 5)], -1, 0, 5, 4, 0, 0, 0, 0, 4, 0, 0, 0,
    tileAt (-8) 0 (move5 31 24) (move1 36) (move5 31 36) (move1 0) (move2 29 0) (move1 12) (move2 29 12) 11904535756317559552268646963018160155439180 ++
    tileAt (-7) 0 (move5 31 36) (move1 0) (move2 31 0) (move1 12) (move2 29 12) (move1 24) (move2 29 24) 11899089908894230950768882440851457258856523 ++
    tileAt (-6) 0 (move2 31 0) (move1 12) (move2 31 12) (move1 24) (move2 29 24) (move1 36) (move2 29 36) 11893644061470902349269117918684754362273866 ++
    tileAt (-5) 0 (move2 31 12) (move1 24) (move2 31 24) (move1 36) (move2 29 36) (move21 10 0) (move12 27 0 29) 11888198214047573747769353396518051465691209⟩,
  ⟨0, 0, 0, 0, 0, [(-2, -6, 1), (1, -3, 1), (2, 6, -10), (-1, 3, -1)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-2) (-1) (move3 15 12) (move3 1 0) (move3 15 36) (move6 0) (move3 10 24) (move3 14 0) (move3 10 36) 11205937510121719850974840459952429118320784⟩,
  ⟨1, -3, -1, 0, 0, [(-2, -6, 11), (1, -3, 1), (-1, 3, -1)], -2, -6, 11, 12, 0, 0, 0, 0, 12, 0, 0, 0,
    tileAt (-5) (-2) (move5 15 12) (move5 1 0) (move5 15 36) (move1 0) (move4 31 24) (move2 15 0) (move4 31 36) 11271287679201663068972014725952863877312668⟩,
  ⟨1, 6, -2, 0, 0, [(1, -3, 2), (-2, -6, 1), (2, 6, -10)], 1, -3, 2, 12, 0, 0, 0, 0, 24, 0, 0, 0,
    tileAt (-1) (-1) (move4 15 36) (move18 12 0 84) (move4 15 60) (move1 0) (move18 10 36 108) (move1 12) (move12 0 0 3) 11201088278412197780282531660200619962855568 [[.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 3⟩, .s 108 4], [.s 7 3, .s 91 4]] ++
    tileAt 0 (-1) (move4 15 60) (move1 0) (move4 15 84) (move1 12) (move12 0 0 3) (move1 36) (move12 4 0 17) 11201088631488384160650810400384321512599696 ++
    tileAt 1 (-2) (move4 15 72) (move4 15 84) (move4 15 108) (move1 24) (move1 36) (move1 48) (move1 60) 11266438800568327378647984666384756271591580 ++
    tileAt 1 (-1) (move4 15 84) (move1 12) (move1 24) (move1 36) (move12 4 0 17) (move1 60) (move7 4 12 19 0) 11201088631488384160650810400384321512599696 ++
    tileAt 2 (-2) (move4 15 108) (move1 24) (move4 15 120) (move1 48) (move1 60) (move1 72) (move7 2 0 3 12) 11266438800568327378647984666384756271591580 ++
    tileAt 2 (-1) (move1 24) (move1 36) (move1 48) (move1 60) (move7 4 12 19 0) (move7 2 0 3 12) (move7 4 24 19 12) 11201088631488384179993624667139961634222224 ++
    tileAt 3 (-2) (move4 15 120) (move1 48) (move4 15 132) (move1 72) (move7 2 0 3 12) (move1 96) (move7 16 0 17 12) 11266438800568327378647984666384756271591580 ++
    tileAt 4 (-3) (move15 15 12) (move4 15 132) (move15 15 36) (move1 84) (move1 96) (move1 0) (move1 108) 11331788969648270596645158932385191030583464 ++
    tileAt 4 (-2) (move4 15 132) (move1 72) (move1 84) (move1 96) (move7 16 0 17 12) (move1 108) (move7 18 0 19 36) 11266438800568327378647984666384756271591580 ++
    tileAt 5 (-2) (move1 84) (move1 96) (move1 0) (move1 108) (move7 18 0 19 36) (move2 3 0) (move7 18 12 19 60) 11266438800568327397990798933140396393214108⟩,
  ⟨2, -3, -1, 6, -2, [(-2, -6, 11), (1, -3, 2)], -2, -6, 11, 12, 1, -3, 2, 12, 12, 24, 2, 1,
    tileAt (-4) (-2) (move0 36) (move10 13 0 96) (move0 60) (move0 0) (move29 31 36 120) (move0 12) (move10 1 0 132) 11266438447492140998279705926201054721847452 [[.f ⟨1, 0, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨1, 0, 1, 0, 1, 0, 0, 0, 3⟩, .s 120 4, .s 120 4], [.s 7 3, .s 7 3, .s 103 4, .s 103 4]] ++
    tileAt (-3) (-2) (move0 60) (move0 0) (move0 84) (move0 12) (move10 1 0 132) (move0 36) (move19 12 0 13 14 84 96) 11266438800568327378647984666384756271591580 ++
    tileAt (-2) (-3) (move0 72) (move0 84) (move0 108) (move0 24) (move0 36) (move0 48) (move0 60) 11331788969648270596645158932385191030583464 ++
    tileAt (-2) (-2) (move0 84) (move0 12) (move0 24) (move0 36) (move19 12 0 13 14 84 96) (move0 60) (move13 14 0) 11266438800568327378647984666384756271591580 ++
    tileAt (-1) (-3) (move0 108) (move0 24) (move0 120) (move0 48) (move0 60) (move0 72) (move0 84) 11331788969648270596645158932385191030583464 ++
    tileAt (-1) (-2) (move0 24) (move0 36) (move0 48) (move0 60) (move13 14 0) (move0 84) (move13 14 12) 11266438800568327378647984666384756271591580 ++
    tileAt 0 (-3) (move0 120) (move0 48) (move0 132) (move0 72) (move0 84) (move0 108) (move13 14 24) 11331788969648270596645158932385191030583464 ++
    tileAt 0 (-2) (move0 48) (move0 60) (move0 72) (move0 84) (move13 14 12) (move13 14 24) (move13 14 36) 11266438800568327378647984666384756271591580 ++
    tileAt 1 (-4) (move0 12) (move0 132) (move0 36) (move0 96) (move0 108) (move0 0) (move0 120) 11397139138728213814642333198385625789575348 ++
    tileAt 1 (-3) (move0 132) (move0 72) (move0 96) (move0 108) (move13 14 24) (move0 120) (move13 14 48) 11331788969648270596645158932385191030583464 ++
    tileAt 2 (-3) (move0 96) (move0 108) (move0 0) (move0 120) (move13 14 48) (move0 132) (move13 14 72) 11331788969648270596645158932385191030583464 ++
    tileAt 3 (-3) (move0 0) (move0 120) (move0 12) (move0 132) (move13 14 72) (move11 14 84 96) (move11 14 96 108) 11331788969648270596645158932385191030583464⟩,
  ⟨0, 0, 0, 0, 0, [(0, -4, 1), (2, 6, 1), (0, 4, -4), (-2, -6, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 4 (-1) (move3 14 72) (move3 2 0) (move3 14 96) (move6 0) (move3 4 36) (move3 18 0) (move3 5 0) 11212490749956331997947282114505103230431376⟩,
  ⟨1, 6, -2, 0, 0, [(0, -4, 5), (2, 6, 1), (-2, -6, -2)], 0, -4, 5, 8, 0, 0, 0, 0, 24, 0, 0, 0,
    tileAt 7 (-2) (move5 14 12) (move2 3 0) (move5 14 36) (move1 0) (move7 18 24 19 72) (move2 19 0) (move7 18 36 19 84) 11277840919036275215944456380505537989423260 ++
    tileAt 10 (-3) (move5 14 72) (move2 3 12) (move5 14 96) (move1 12) (move2 19 24) (move2 19 36) (move2 19 48) 11343191088116218433941630646505972748415144⟩,
  ⟨1, 4, 0, 0, 0, [(2, 6, 3), (0, -4, 1), (0, 4, -4)], 2, 6, 3, 8, 0, 0, 0, 0, 4, 0, 0, 0,
    tileAt 5 (-1) (move8 14 96 19 0) (move18 16 0 36) (move8 14 108 19 12) (move1 0) (move2 5 0) (move1 12) (move2 5 12) 11217936597379660599447046636671812573135377 ++
    tileAt 6 (-1) (move8 14 108 19 12) (move1 0) (move8 3 0 19 24) (move1 12) (move2 5 12) (move1 24) (move2 5 24) 11223382444802989200946811158838515469718034 ++
    tileAt 7 (-1) (move8 3 0 19 24) (move1 12) (move8 17 0 19 48) (move1 24) (move2 5 24) (move1 36) (move2 5 36) 11228828292226317802446575681005218366300691 ++
    tileAt 8 (-1) (move8 17 0 19 48) (move1 24) (move4 19 0) (move1 36) (move2 5 36) (move1 0) (move5 5 0) 11234274139649646403946340203171921262883348⟩,
  ⟨2, 6, -2, 4, 0, [(0, -4, 5), (2, 6, 3)], 0, -4, 5, 8, 2, 6, 3, 8, 24, 4, 1, 6,
    tileAt 8 (-2) (move22 14 36) (move10 17 0 48) (move22 14 60) (move0 0) (move11 18 36 84) (move0 12) (move14 18 0 36) 11283286766459603817444220902672247332127261 ++
    tileAt 9 (-2) (move22 14 60) (move0 0) (move10 3 12 72) (move0 12) (move14 18 0 36) (move0 24) (move14 18 12 60) 11288732613882932418943985424838950228709918 ++
    tileAt 10 (-2) (move10 3 12 72) (move0 12) (move10 17 12 84) (move0 24) (move14 18 12 60) (move0 48) (move14 18 24 72) 11294178461306261020443749947005653125292575 ++
    tileAt 11 (-3) (move9 14 96 0) (move10 17 12 84) (move9 14 108 12) (move0 36) (move0 48) (move0 60) (move0 0) 11348636935539547035441395168672682091119145 ++
    tileAt 11 (-2) (move10 17 12 84) (move0 24) (move0 36) (move0 48) (move14 18 24 72) (move0 0) (move14 18 36 84) 11299624308729589621943514469172356021875232 ++
    tileAt 12 (-3) (move9 14 108 12) (move0 36) (move9 3 0 24) (move0 60) (move0 0) (move0 72) (move0 12) 11354082782962875636941159690839384987701802 ++
    tileAt 13 (-3) (move9 3 0 24) (move0 60) (move9 17 0 48) (move0 72) (move0 12) (move0 84) (move0 24) 11359528630386204238440924213006087884284459 ++
    tileAt 14 (-3) (move9 17 0 48) (move0 72) (move0 0) (move0 84) (move0 24) (move0 36) (move0 48) 11364974477809532839940688735172790780867116⟩,
  ⟨0, 0, 0, 0, 0, [(2, -6, 1), (0, 4, 1), (-2, 6, -2), (0, -4, -4)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 4 1 (move3 4 24) (move3 6 0) (move3 4 36) (move6 0) (move3 26 264) (move3 21 0) (move3 24 12) 14371504182163205848669647397300715718222345⟩,
  ⟨1, 4, 0, 0, 0, [(2, -6, 3), (0, 4, 1), (0, -4, -4)], 2, -6, 3, 8, 0, 0, 0, 0, 4, 0, 0, 0,
    tileAt 5 1 (move12 4 36 5) (move18 20 0 36) (move2 5 0) (move1 0) (move12 24 12 23) (move1 12) (move7 7 0 23 24) 14371506072159356438795497681795348724494858 [[.s 5 0, .s 39 3], [.s 7 0, .s 41 2], [.s 9 1, .s 43 2], [.s 11 0, .s 45 3]] ++
    tileAt 6 1 (move2 5 0) (move1 0) (move2 5 12) (move1 12) (move7 7 0 23 24) (move1 24) (move7 22 0 23 36) 14376951815736740441958621495106628202054155 ++
    tileAt 7 1 (move2 5 12) (move1 12) (move2 5 24) (move1 24) (move7 22 0 23 36) (move1 36) (move2 23 0) 14382397663160069043458386017273331098636812 ++
    tileAt 8 1 (move2 5 24) (move1 24) (move2 5 36) (move1 36) (move2 23 0) (move1 0) (move2 23 12) 14387843510583397644958150539440033995219469⟩,
  ⟨1, 6, 2, 0, 0, [(0, 4, 5), (2, -6, 1), (-2, 6, -2)], 0, 4, 5, 8, 0, 0, 0, 0, 24, 0, 0, 0,
    tileAt 7 2 (move8 21 12 23 60) (move2 7 0) (move8 21 24 23 72) (move1 0) (move5 26 168) (move4 23 0) (move5 24 0) 14436854351243149066666821663301150477214229 ++
    tileAt 10 3 (move4 23 12) (move2 7 12) (move4 23 24) (move1 12) (move5 26 264) (move4 23 48) (move5 24 12) 14502204520323092284663995929301585236206113⟩,
  ⟨2, 4, 0, 6, 2, [(2, -6, 3), (0, 4, 5)], 2, -6, 3, 8, 0, 4, 5, 8, 4, 24, 6, 1,
    tileAt 8 2 (move10 21 24 72) (move11 22 0 36) (move10 21 36 84) (move0 0) (move14 24 0 60) (move0 12) (move11 7 12 72) 14436856241239299656792671947795783483486742 [[.s 5 0, .s 39 3, .s 5 0, .s 39 3], [.s 7 0, .s 41 2, .s 7 0, .s 41 2], [.s 9 1, .s 43 2, .s 9 1, .s 43 2], [.s 11 0, .s 45 3, .s 11 0, .s 45 3]] ++
    tileAt 9 2 (move10 21 36 84) (move0 0) (move9 21 0 48) (move0 12) (move11 7 12 72) (move0 24) (move11 22 12 84) 14442301984816683659955795761107062961046039 ++
    tileAt 10 2 (move9 21 0 48) (move0 12) (move9 21 12 60) (move0 24) (move11 22 12 84) (move0 36) (move0 48) 14447747832240012261455560283273765857628696 ++
    tileAt 11 2 (move9 21 12 60) (move0 24) (move9 21 24 72) (move0 36) (move0 48) (move0 0) (move0 60) 14453193679663340862955324805440468754211353 ++
    tileAt 11 3 (move0 24) (move11 22 12 84) (move0 36) (move0 48) (move16 24 12) (move0 60) (move14 7 0 24) 14502206410319242874789846213796218242478626 [[.s 53 0, .s 87 3, .s 53 0, .s 87 3], [.s 55 0, .s 89 2, .s 55 0, .s 89 2], [.s 57 1, .s 91 2, .s 57 1, .s 91 2], [.s 59 0, .s 93 3, .s 59 0, .s 93 3]] ++
    tileAt 12 3 (move0 36) (move0 48) (move0 0) (move0 60) (move14 7 0 24) (move0 72) (move14 22 0 36) 14507652153896626877952970027107497720037923 ++
    tileAt 13 3 (move0 0) (move0 60) (move0 12) (move0 72) (move14 22 0 36) (move0 84) (move0 0) 14513098001319955479452734549274200616620580 ++
    tileAt 14 3 (move0 12) (move0 72) (move0 24) (move0 84) (move0 0) (move0 48) (move0 12) 14518543848743284080952499071440903513203237⟩,
  ⟨1, 6, 2, 0, 0, [(2, 6, 3), (-2, 6, 1), (2, -6, -2)], 2, 6, 3, 24, 0, 0, 0, 0, 24, 0, 0, 0,
    tileAt 2 1 (move12 4 0 22) (move2 26 168) (move8 4 12 23 0) (move1 0) (move2 26 216) (move7 6 0 7 12) (move2 26 240) 14371504182163205848664925030536371079516872 ++
    tileAt 5 2 (move7 20 0 22 12) (move2 26 264) (move8 21 0 23 48) (move1 12) (move5 26 72) (move2 7 0) (move5 26 120) 14436854351243149066662099296536805838508756⟩,
  ⟨1, -6, 2, 0, 0, [(-2, 6, 3), (2, 6, 1), (-2, -6, -2)], -2, 6, 3, 24, 0, 0, 0, 0, 24, 0, 0, 0,
    tileAt (-5) 2 (move12 29 24 30) (move2 9 12) (move7 29 36 30 48) (move1 0) (move15 26 168) (move4 26 0) (move4 26 12) 14436854351243149066662099296536805838508308 ++
    tileAt (-2) 1 (move7 10 12 30 72) (move12 8 0 9) (move7 10 24 30 84) (move1 12) (move4 26 48) (move4 26 72) (move4 26 84) 14371504182163205848664925030536371079516424⟩,
  ⟨2, 6, 2, -6, 2, [(2, 6, 3), (-2, 6, 3)], 2, 6, 3, 24, -2, 6, 3, 24, 24, 24, 1, 1,
    tileAt (-4) 2 (move26 29 36 192 30 48) (move11 25 0 204) (move20 27 0 228 28) (move0 0) (move0 12) (move0 24) (move0 36) 14436854351243149066662099296536805838508756 ++
    tileAt (-4) 3 (move11 25 0 204) (move0 168) (move0 0) (move0 12) (move0 216) (move0 36) (move0 240) 14502204520323092284659273562537240597500640 ++
    tileAt (-3) 2 (move20 27 0 228 28) (move0 0) (move20 8 0 252 9) (move0 24) (move0 36) (move0 48) (move0 60) 14436854351243149066662099296536805838508756 ++
    tileAt (-3) 3 (move0 0) (move0 12) (move0 24) (move0 36) (move0 240) (move0 60) (move0 264) 14502204520323092284659273562537240597500640 ++
    tileAt (-2) 2 (move20 8 0 252 9) (move0 24) (move11 25 12 276) (move0 48) (move0 60) (move0 84) (move0 96) 14436854351243149066662099296536805838508756 ++
    tileAt (-2) 3 (move0 24) (move0 36) (move0 48) (move0 60) (move0 264) (move0 96) (move0 108) 14502204520323092284659273562537240597500640 ++
    tileAt (-1) 1 (move26 10 24 264 30 84) (move11 25 12 276) (move27 10 36 24 12 28 108) (move0 72) (move0 84) (move0 120) (move0 132) 14371504182163205848664925030536371079516872 ++
    tileAt (-1) 2 (move11 25 12 276) (move0 48) (move0 72) (move0 84) (move0 96) (move0 132) (move0 144) 14436854351243149066662099296536805838508756 ++
    tileAt (-1) 3 (move0 48) (move0 60) (move0 84) (move0 96) (move0 108) (move0 144) (move0 156) 14502204520323092284659273562537240597500640 ++
    tileAt (-1) 4 (move0 60) (move0 264) (move0 96) (move0 108) (move0 72) (move0 156) (move0 120) 14567554689403035502656447828537675356492524 ++
    tileAt 0 1 (move27 10 36 24 12 28 108) (move0 72) (move19 0 0 7 9 12 156) (move0 120) (move0 132) (move0 168) (move0 180) 14371504182163205848664925030536371079516872 ++
    tileAt 0 2 (move0 72) (move0 84) (move0 120) (move0 132) (move0 144) (move0 180) (move0 192) 14436854351243149066662099296536805838508756 ++
    tileAt 0 3 (move0 84) (move0 96) (move0 132) (move0 144) (move0 156) (move0 192) (move0 204) 14502204520323092284659273562537240597500640 ++
    tileAt 0 4 (move0 96) (move0 108) (move0 144) (move0 156) (move0 120) (move0 204) (move0 168) 14567554689403035502656447828537675356492524 ++
    tileAt 1 1 (move19 0 0 7 9 12 156) (move0 120) (move30 4 0 22 25 204) (move0 168) (move0 180) (move10 24 0 12) (move0 216) 14371504182163205848664925030536371079516872 ++
    tileAt 1 2 (move0 120) (move0 132) (move0 168) (move0 180) (move0 192) (move0 216) (move0 228) 14436854351243149066662099296536805838508756 ++
    tileAt 1 3 (move0 132) (move0 144) (move0 180) (move0 192) (move0 204) (move0 228) (move0 0) 14502204520323092284659273562537240597500640 ++
    tileAt 1 4 (move0 144) (move0 156) (move0 192) (move0 204) (move0 168) (move0 0) (move0 12) 14567554689403035502656447828537675356492524 ++
    tileAt 2 2 (move0 168) (move0 180) (move10 24 0 12) (move0 216) (move0 228) (move0 240) (move0 252) 14436854351243149066662099296536805838508756 ++
    tileAt 2 3 (move0 180) (move0 192) (move0 216) (move0 228) (move0 0) (move0 252) (move0 24) 14502204520323092284659273562537240597500640 ++
    tileAt 3 2 (move10 24 0 12) (move0 216) (move23 6 0 7 12 36) (move0 240) (move0 252) (move0 264) (move0 276) 14436854351243149066662099296536805838508756 ++
    tileAt 3 3 (move0 216) (move0 228) (move0 240) (move0 252) (move0 24) (move0 276) (move0 48) 14502204520323092284659273562537240597500640 ++
    tileAt 4 2 (move23 6 0 7 12 36) (move0 240) (move23 20 0 22 12 60) (move0 264) (move0 276) (move10 24 12 108) (move0 72) 14436854351243149066662099296536805838508756 ++
    tileAt 4 3 (move0 240) (move0 252) (move0 264) (move0 276) (move0 48) (move0 72) (move0 84) 14502204520323092284659273562537240597500640⟩,
  ⟨0, 0, 0, 0, 0, [(0, 4, 1), (-2, -6, 1), (0, -4, -4), (2, 6, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-4) 1 (move3 11 36) (move3 29 36) (move3 10 0) (move6 0) (move3 26 0) (move3 8 0) (move3 26 24) 11931764681896392311609241020661691888742474⟩,
  ⟨1, -6, 2, 0, 0, [(0, 4, 5), (-2, -6, 1), (2, 6, -2)], 0, 4, 5, 8, 0, 0, 0, 0, 24, 0, 0, 0,
    tileAt (-10) 3 (move2 30 36) (move2 30 48) (move2 30 60) (move1 0) (move15 26 0) (move2 9 0) (move15 26 24) 12062465020056278747603589552662561406726242 ++
    tileAt (-7) 2 (move12 29 0 30) (move2 30 84) (move12 29 12 30) (move1 12) (move15 26 72) (move2 9 12) (move15 26 120) 11997114850976335529606415286662126647734358⟩,
  ⟨1, -4, 0, 0, 0, [(-2, -6, 3), (0, 4, 1), (0, -4, -4)], -2, -6, 3, 8, 0, 0, 0, 0, 4, 0, 0, 0,
    tileAt (-8) 1 (move5 11 36) (move1 36) (move2 11 0) (move1 0) (move4 30 84) (move1 12) (move8 28 12 30 36) 11953548383127516972415619777922402772643918 ++
    tileAt (-7) 1 (move2 11 0) (move1 0) (move2 11 12) (move1 12) (move8 28 12 30 36) (move1 24) (move8 9 12 30 60) 11948102535704188370915855255755699876061261 ++
    tileAt (-6) 1 (move2 11 12) (move1 12) (move2 11 24) (move1 24) (move8 9 12 30 60) (move1 36) (move8 25 0 30 72) 11942656688280859769416090733588996979478604 ++
    tileAt (-5) 1 (move2 11 24) (move1 24) (move2 11 36) (move1 36) (move8 25 0 30 72) (move21 27 0) (move8 26 0 30 84) 11937210840857547261137205856194565404409931 [[.s 41 0, .s 3 2], [.s 43 0, .s 5 1], [.f ⟨27, 9, 0, 0, 0, 0, 0, 0, 0⟩, .s 7 1]]⟩,
  ⟨2, -6, 2, -4, 0, [(0, 4, 5), (-2, -6, 3)], 0, 4, 5, 8, -2, -6, 3, 8, 24, 4, 1, 6,
    tileAt (-14) 3 (move0 36) (move0 48) (move0 60) (move0 0) (move0 84) (move0 12) (move9 28 12 36) 12084248721287403408409968309923272290627686 ++
    tileAt (-13) 3 (move0 60) (move0 0) (move0 72) (move0 12) (move9 28 12 36) (move0 24) (move9 9 12 60) 12078802873864074806910203787756569394045029 ++
    tileAt (-12) 3 (move0 72) (move0 12) (move0 84) (move0 24) (move9 9 12 60) (move0 48) (move9 25 0 72) 12073357026440746205410439265589866497462372 ++
    tileAt (-11) 2 (move16 29 0) (move0 84) (move16 29 12) (move0 36) (move0 48) (move0 60) (move17 28 0) 12018898552207460190412794043922837531635802 ++
    tileAt (-11) 3 (move0 84) (move0 24) (move0 36) (move0 48) (move9 25 0 72) (move17 28 0) (move28 26 0 84) 12067911179017433697131554388195434922393699 [[.s 53 0, .s 53 0, .s 3 2, .s 3 2], [.s 55 0, .s 55 0, .s 5 1, .s 5 1], [.f ⟨28, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 9, 1, 0, 1, 0, 0, 0, 0⟩, .s 7 1, .s 7 1]] ++
    tileAt (-10) 2 (move16 29 12) (move0 36) (move16 29 24) (move0 60) (move17 28 0) (move0 72) (move10 9 0 12) 12013452704784131588913029521756134635053145 ++
    tileAt (-9) 2 (move16 29 24) (move0 60) (move14 29 36 48) (move0 72) (move10 9 0 12) (move0 84) (move9 25 12 24) 12008006857360802987413264999589431738470488 ++
    tileAt (-8) 2 (move14 29 36 48) (move0 72) (move13 29 0) (move0 84) (move9 25 12 24) (move10 28 12 36) (move28 26 72 48) 12002561009937490479134380122195000163401815 [[.s 89 0, .s 89 0, .s 39 2, .s 39 2], [.s 91 0, .s 91 0, .s 41 1, .s 41 1], [.f ⟨28, 21, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 21, 1, 0, 1, 0, 0, 0, 0⟩, .s 43 1, .s 43 1]]⟩,
  ⟨2, -4, 0, -3, -1, [(-1, 3, 1), (0, -4, 1)], -1, 3, 1, 4, 0, -4, 1, 4, 4, 12, 3, 1,
    tileAt (-7) (-1) (move0 24) (move0 36) (move0 36) (move0 0) (move17 11 12) (move0 12) (move17 11 24) 11233677170859732699474685427728881270992980 ++
    tileAt (-6) (-1) (move0 36) (move0 0) (move16 1 0) (move0 12) (move17 11 24) (move0 24) (move17 11 36) 11228231323436404097974920905562178374410323 ++
    tileAt (-5) (-1) (move16 1 0) (move0 12) (move11 13 0 12) (move0 24) (move17 11 36) (move0 36) (move24 10 0 11) 11222785476013075496475156383395475477827666 ++
    tileAt (-4) (-1) (move11 13 0 12) (move0 24) (move11 15 0 24) (move0 36) (move24 10 0 11) (move13 1 0) (move24 10 12 11) 11217339628589746894975391861228772581245009⟩]

/- A separating combination takes one or two inequalities from the first region
and one from the second. The indices come first and missing weights are one. -/
def gap (i j : ℕ) (u : ℕ := 1) (v : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (true, j, v)]

def wedge (i j k : ℕ) (u : ℕ := 1) (v : ℕ := 1) (w : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (false, j, v), (true, k, w)]

/- Row i contains only the certificates separating i from regions j < i.
   For the reverse ordering, swap the hypotheses in no_two_zones. -/
set_option maxRecDepth 100000 in
noncomputable def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [],
  [wedge 0 2 2 3 1 10],
  [wedge 0 2 1 1 3 10,wedge 0 2 2 3 4 5],
  [wedge 0 2 1 1 3 10,wedge 0 2 2 3 4 5,gap 2 3],
  [gap 2 1,wedge 0 2 2 1 3,wedge 0 2 1 3,wedge 0 2 1 3],
  [gap 2 1,wedge 0 2 2 1 3,wedge 0 2 1 3,wedge 0 2 1 3,gap 2 3],
  [wedge 0 2 3 3 1 10,gap 2 2,wedge 0 2 1 4 3 5,wedge 0 2 1 4 3 5,wedge 0 2 1 3 1 10,wedge 0 2 1 3 1 10],
  [wedge 0 2 3 3 1 10,gap 2 2,wedge 0 2 1 4 3 5,wedge 0 2 1 4 3 5,wedge 0 2 1 3 1 10,wedge 0 2 1 3 1 10,gap 2 3],
  [wedge 0 2 0 1 3 10,wedge 1 2 0 4 3 5,gap 2 2,gap 2 2,wedge 0 2 2 1 3 10,wedge 0 2 2 1 3 10,wedge 0 2 2 3 4 5,wedge 0 2 2 3 4 5],
  [wedge 0 2 0 1 3 10,wedge 1 2 0 4 3 5,gap 2 2,gap 2 2,wedge 0 2 2 1 3 10,wedge 0 2 2 1 3 10,wedge 0 2 2 3 4 5,wedge 0 2 2 3 4 5,gap 2 3],
  [gap 2 0,wedge 1 2 0 3,wedge 0 2 0 3,wedge 0 2 0 3,gap 2 2,gap 2 2,wedge 0 2 2 1 3,wedge 0 2 2 1 3,wedge 0 2 1 3,wedge 0 2 1 3],
  [gap 2 0,wedge 1 2 0 3,wedge 0 2 0 3,wedge 0 2 0 3,gap 2 2,gap 2 2,wedge 0 2 2 1 3,wedge 0 2 2 1 3,wedge 0 2 1 3,wedge 0 2 1 3,gap 2 3],
  [wedge 0 1 2 1 2 12,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 1 2 12,wedge 0 1 0 1 2 12,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 1 2 12,wedge 0 1 1 1 2 12],
  [wedge 0 1 2 1 2 12,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 1 2 12,wedge 0 1 0 1 2 12,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 1 2 12,wedge 0 1 1 1 2 12,gap 0 2],
  [wedge 0 1 2 2 1 12,gap 0 1,gap 1 0 1 2,gap 1 0 1 2,wedge 0 1 0 2 1 12,wedge 0 1 0 2 1 12,gap 0 0,gap 0 0,gap 1 1 1 2,gap 1 1 1 2,wedge 0 1 1 2 1 12,wedge 0 1 1 2 1 12,gap 0 3,gap 0 2],
  [wedge 0 1 2 1 2 12,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 1 2 12,wedge 0 1 0 1 2 12,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 1 2 12,wedge 0 1 1 1 2 12,gap 0 2,gap 1 2,gap 0 2],
  [gap 0 2 1 4,wedge 0 1 1 3 1 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 0 1 4,gap 0 0 1 4,wedge 0 1 0 3 1 2,wedge 0 1 0 3 1 2,gap 1 0 1 2,gap 1 0 1 2,gap 0 1 1 4,gap 0 1 1 4,gap 1 0,gap 1 0,gap 1 1,gap 1 0],
  [gap 0 2 1 4,wedge 0 1 1 3 1 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 0 1 4,gap 0 0 1 4,wedge 0 1 0 3 1 2,wedge 0 1 0 3 1 2,gap 1 0 1 2,gap 1 0 1 2,gap 0 1 1 4,gap 0 1 1 4,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2],
  [gap 1 2 1 4,wedge 0 1 1 1 3 2,gap 0 1 1 2,gap 0 1 1 2,gap 1 0 1 4,gap 1 0 1 4,wedge 0 1 0 1 3 2,wedge 0 1 0 1 3 2,gap 0 0 1 2,gap 0 0 1 2,gap 1 1 1 4,gap 1 1 1 4,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2],
  [gap 0 2 1 4,wedge 0 1 1 3 1 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 0 1 4,gap 0 0 1 4,wedge 0 1 0 3 1 2,wedge 0 1 0 3 1 2,gap 1 0 1 2,gap 1 0 1 2,gap 0 1 1 4,gap 0 1 1 4,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2,gap 1 2,gap 0 2],
  [gap 1 3 1 4,gap 0 1 1 2,wedge 0 1 1 1 3 2,wedge 0 1 1 1 3 2,gap 1 1 1 4,gap 1 1 1 4,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 1 3 2,wedge 0 1 0 1 3 2,gap 1 0 1 4,gap 1 0 1 4,wedge 0 1 0 1 3,wedge 0 1 0 1 3,gap 2 0 1 2,gap 2 1 1 2,gap 1 0,gap 1 0,gap 1 1,gap 1 0],
  [gap 1 3 1 4,gap 0 1 1 2,wedge 0 1 1 1 3 2,wedge 0 1 1 1 3 2,gap 1 1 1 4,gap 1 1 1 4,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 1 3 2,wedge 0 1 0 1 3 2,gap 1 0 1 4,gap 1 0 1 4,gap 0 3 1 2,gap 0 2 1 2,wedge 0 1 1 1 3,wedge 0 1 0 1 3,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2],
  [gap 0 3 1 4,gap 1 1 1 2,wedge 0 1 1 3 1 2,wedge 0 1 1 3 1 2,gap 0 1 1 4,gap 0 1 1 4,gap 1 0 1 2,gap 1 0 1 2,wedge 0 1 0 3 1 2,wedge 0 1 0 3 1 2,gap 0 0 1 4,gap 0 0 1 4,wedge 0 1 0 3,wedge 0 1 0 3,gap 2 0 1 2,gap 2 1 1 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2],
  [gap 1 3 1 4,gap 0 1 1 2,wedge 0 1 1 1 3 2,wedge 0 1 1 1 3 2,gap 1 1 1 4,gap 1 1 1 4,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 1 3 2,wedge 0 1 0 1 3 2,gap 1 0 1 4,gap 1 0 1 4,gap 0 3 1 2,gap 0 2 1 2,wedge 0 1 1 1 3,wedge 0 1 0 1 3,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2,gap 1 2,gap 0 2],
  [wedge 0 1 3 1 1 12,gap 1 0 1 2,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 1 1 12,wedge 0 1 1 1 1 12,gap 1 1 1 2,gap 1 1 1 2,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 1 1 12,wedge 0 1 0 1 1 12,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2,wedge 0 1 1 1 1 3,wedge 0 1 0 1 1 3,gap 1 0,gap 1 0,gap 1 1,gap 1 0],
  [wedge 0 1 3 1 1 12,gap 0 0 1 2,gap 1 1 1 2,gap 1 1 1 2,wedge 0 1 1 1 1 12,wedge 0 1 1 1 1 12,gap 0 1 1 2,gap 0 1 1 2,gap 1 0 1 2,gap 1 0 1 2,wedge 0 1 0 1 1 12,wedge 0 1 0 1 1 12,gap 0 1 1 2,gap 0 1 1 2,gap 0 0 1 2,gap 0 1 1 2,wedge 0 1 0 1 1 3,wedge 0 1 0 1 1 3,gap 2 0,gap 2 1,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 2],
  [wedge 0 1 3 1 1 12,gap 1 0 1 2,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 1 1 12,wedge 0 1 1 1 1 12,gap 1 1 1 2,gap 1 1 1 2,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 1 1 12,wedge 0 1 0 1 1 12,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2,wedge 0 1 1 1 1 3,wedge 0 1 0 1 1 3,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 1 2,gap 0 2],
  [gap 0 3 1 4,wedge 0 1 0 3 1 2,gap 1 0 1 2,gap 1 0 1 2,gap 0 1 1 4,gap 0 1 1 4,wedge 0 1 1 3 1 2,wedge 0 1 1 3 1 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 0 1 4,gap 0 0 1 4,wedge 0 1 1 3 1 2,gap 3 0,wedge 0 1 0 3 1 2,gap 3 0,gap 0 0,gap 0 0,gap 0 1,gap 0 0,wedge 0 1 0 3,wedge 0 1 0 3,gap 2 0,gap 2 1,gap 1 0,gap 1 1,gap 1 0],
  [gap 0 3 1 4,wedge 0 1 0 3 1 2,gap 1 0 1 2,gap 1 0 1 2,gap 0 1 1 4,gap 0 1 1 4,wedge 0 1 1 3 1 2,wedge 0 1 1 3 1 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 0 1 4,gap 0 0 1 4,wedge 0 1 1 3 1 2,gap 2 0,wedge 0 1 0 3 1 2,gap 2 0,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2,wedge 0 1 1 3,wedge 0 1 0 3,gap 1 0,gap 1 1,gap 1 0,gap 0 2],
  [gap 1 3 1 4,wedge 0 1 0 1 3 2,gap 0 0 1 2,gap 0 0 1 2,gap 1 1 1 4,gap 1 1 1 4,wedge 0 1 1 1 3 2,wedge 0 1 1 1 3 2,gap 0 1 1 2,gap 0 1 1 2,gap 1 0 1 4,gap 1 0 1 4,wedge 0 1 1 1 3 2,wedge 0 1 1 1 3 2,wedge 0 1 0 1 3 2,wedge 0 1 1 1 3 2,gap 0 1,gap 0 1,gap 0 0,gap 0 1,wedge 0 1 0 1 3,wedge 0 1 0 1 3,gap 2 0,gap 2 1,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2],
  [gap 0 3 1 4,wedge 0 1 0 3 1 2,gap 1 0 1 2,gap 1 0 1 2,gap 0 1 1 4,gap 0 1 1 4,wedge 0 1 1 3 1 2,wedge 0 1 1 3 1 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 0 1 4,gap 0 0 1 4,wedge 0 1 1 3 1 2,wedge 0 1 1 3 1 2,wedge 0 1 0 3 1 2,wedge 0 1 1 3 1 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2,wedge 0 1 1 3,wedge 0 1 0 3,gap 1 0,gap 1 1,gap 1 0,gap 0 2,gap 1 2,gap 0 2],
  [gap 1 2 1 4,gap 0 0,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,gap 1 0 1 4,gap 1 0 1 4,gap 0 1,gap 0 1,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,gap 1 1 1 4,gap 1 1 1 4,gap 0 1,gap 0 1,gap 0 0,gap 0 1,wedge 0 1 1 2 3,wedge 0 1 1 2 3,wedge 0 1 0 2 3,wedge 0 1 1 2 3,gap 0 0 2,gap 0 0 2,gap 0 1 2,gap 0 0 2,wedge 0 1 0 2 3,wedge 0 1 1 2 3,wedge 0 1 0 2 3,gap 1 0,gap 1 0,gap 1 1,gap 1 0]]

noncomputable def cfg : GalCert.Cfg 12 := ⟨adjL, (0, 0, 6), 24, regsData, certsData, 0, 6⟩

set_option maxRecDepth 100000 in
theorem hh : cfg.head = true := by decide +kernel

/- Each region satisfies the local conditions and is separated from every other region. -/
theorem ckd1 (ν0 ν1 : _) (h : cfg.regOk ν0 = true ∧ cfg.certRow ν1 = true := by decide +kernel) :
    cfg.regOk ν0 = true ∧ cfg.certRow ν1 = true := h

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 4000000 in
section
def ok0 := ckd1 0 0

def ok1 := ckd1 1 1

def ok2 := ckd1 2 2

def ok3 := ckd1 3 3

def ok4 := ckd1 4 4

def ok5 := ckd1 5 5

def ok6 := ckd1 6 6

def ok7 := ckd1 7 7

def ok8 := ckd1 8 8

def ok9 := ckd1 9 9

def ok10 := ckd1 10 10

def ok11 := ckd1 11 11

def ok12 := ckd1 12 12

def ok13 := ckd1 13 13

def ok14 := ckd1 14 14

def ok15 := ckd1 15 15

def ok16 := ckd1 16 16

def ok17 := ckd1 17 17

def ok18 := ckd1 18 18

def ok19 := ckd1 19 19

def ok20 := ckd1 20 20

def ok21 := ckd1 21 21

def ok22 := ckd1 22 22

def ok23 := ckd1 23 23

def ok24 := ckd1 24 24

def ok25 := ckd1 25 25

def ok26 := ckd1 26 26

def ok27 := ckd1 27 27

def ok28 := ckd1 28 28

def ok29 := ckd1 29 29

def ok30 := ckd1 30 30

def ok31 := ckd1 31 31
end
end

theorem hc : cfg.check = true := by
  have e : cfg.regs.length = 32 := by decide +kernel
  refine GalCert.Cfg.check_of_parts cfg hh (fun r hr => ?_) (fun r hr => ?_) <;> rw [e] at hr <;> interval_cases r
  exacts [ok0.1, ok1.1, ok2.1, ok3.1, ok4.1, ok5.1, ok6.1, ok7.1, ok8.1, ok9.1, ok10.1, ok11.1, ok12.1, ok13.1, ok14.1, ok15.1, ok16.1, ok17.1, ok18.1, ok19.1, ok20.1, ok21.1, ok22.1, ok23.1, ok24.1, ok25.1, ok26.1, ok27.1, ok28.1, ok29.1, ok30.1, ok31.1, ok0.2, ok1.2, ok2.2, ok3.2, ok4.2, ok5.2, ok6.2, ok7.2, ok8.2, ok9.2, ok10.2, ok11.2, ok12.2, ok13.2, ok14.2, ok15.2, ok16.2, ok17.2, ok18.2, ok19.2, ok20.2, ok21.2, ok22.2, ok23.2, ok24.2, ok25.2, ok26.2, ok27.2, ok28.2, ok29.2, ok30.2, ok31.2]

set_option maxHeartbeats 0 in
theorem hV : cfg.vbound 66 = true := by decide +kernel

/-- The sphere sizes read off the balls of the frame. -/
def aZ : ℕ → ℤ
  | 0 => 1
  | n + 1 => ((GalCert.ball adjL (0, 0, 6) (n + 1)).card : ℤ) - (GalCert.ball adjL (0, 0, 6) n).card

theorem ha (n : ℕ) (hn : 1 ≤ n) : aZ n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,5,11,16,20,26,30,34,40,44,49,55,60,65,71,76,80,86,90,94,100,104,109,115,120,125,131,136,140,146,150,154,160,164,169,175,180,185,191,196,200,206,210,214,220,224,229,235,240,245,251,256,260,266,270,274,280,284,289,295,300,305,311,316,320,326,330,334,340,344,349,355,360,365,371,376,380,386,390,394,400,404,409,415,420,425,431,436,440,446,450,454,460,464,469,475,480,485,491,496,500,506,510,514,520,524,529,535,540,545,551,556,560,566,570,574,580,584,589,595,600,605,611,616]

theorem ckd2 (ν0 ν2 ν3 ν4 ν5 : _) (h : (List.range' ν0 4).map cfg.Af = [ν2,ν3,ν4,ν5] := by decide +kernel) :
    (List.range' ν0 4).map cfg.Af = [ν2,ν3,ν4,ν5] := h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA0 := ckd2 0 1 5 11 16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA1 := ckd2 4 20 26 30 34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA2 := ckd2 8 40 44 49 55

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA3 := ckd2 12 60 65 71 76

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA4 := ckd2 16 80 86 90 94

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA5 := ckd2 20 100 104 109 115

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA6 := ckd2 24 120 125 131 136

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA7 := ckd2 28 140 146 150 154

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA8 := ckd2 32 160 164 169 175

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA9 := ckd2 36 180 185 191 196

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA10 := ckd2 40 200 206 210 214

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA11 := ckd2 44 220 224 229 235

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA12 := ckd2 48 240 245 251 256

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA13 := ckd2 52 260 266 270 274

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA14 := ckd2 56 280 284 289 295

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA15 := ckd2 60 300 305 311 316

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA16 := ckd2 64 320 326 330 334

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA17 := ckd2 68 340 344 349 355

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA18 := ckd2 72 360 365 371 376

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA19 := ckd2 76 380 386 390 394

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA20 := ckd2 80 400 404 409 415

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA21 := ckd2 84 420 425 431 436

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA22 := ckd2 88 440 446 450 454

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA23 := ckd2 92 460 464 469 475

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA24 := ckd2 96 480 485 491 496

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA25 := ckd2 100 500 506 510 514

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA26 := ckd2 104 520 524 529 535

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA27 := ckd2 108 540 545 551 556

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA28 := ckd2 112 560 566 570 574

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA29 := ckd2 116 580 584 589 595

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hA30 := ckd2 120 600 605 611 616

set_option maxRecDepth 100000 in
theorem hAv : (List.range 124).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 4 120 hA0 (GalCert.Cfg.rmap_app cfg.Af 4 4 116 hA1 (GalCert.Cfg.rmap_app cfg.Af 8 4 112 hA2 (GalCert.Cfg.rmap_app cfg.Af 12 4 108 hA3 (GalCert.Cfg.rmap_app cfg.Af 16 4 104 hA4 (GalCert.Cfg.rmap_app cfg.Af 20 4 100 hA5 (GalCert.Cfg.rmap_app cfg.Af 24 4 96 hA6 (GalCert.Cfg.rmap_app cfg.Af 28 4 92 hA7 (GalCert.Cfg.rmap_app cfg.Af 32 4 88 hA8 (GalCert.Cfg.rmap_app cfg.Af 36 4 84 hA9 (GalCert.Cfg.rmap_app cfg.Af 40 4 80 hA10 (GalCert.Cfg.rmap_app cfg.Af 44 4 76 hA11 (GalCert.Cfg.rmap_app cfg.Af 48 4 72 hA12 (GalCert.Cfg.rmap_app cfg.Af 52 4 68 hA13 (GalCert.Cfg.rmap_app cfg.Af 56 4 64 hA14 (GalCert.Cfg.rmap_app cfg.Af 60 4 60 hA15 (GalCert.Cfg.rmap_app cfg.Af 64 4 56 hA16 (GalCert.Cfg.rmap_app cfg.Af 68 4 52 hA17 (GalCert.Cfg.rmap_app cfg.Af 72 4 48 hA18 (GalCert.Cfg.rmap_app cfg.Af 76 4 44 hA19 (GalCert.Cfg.rmap_app cfg.Af 80 4 40 hA20 (GalCert.Cfg.rmap_app cfg.Af 84 4 36 hA21 (GalCert.Cfg.rmap_app cfg.Af 88 4 32 hA22 (GalCert.Cfg.rmap_app cfg.Af 92 4 28 hA23 (GalCert.Cfg.rmap_app cfg.Af 96 4 24 hA24 (GalCert.Cfg.rmap_app cfg.Af 100 4 20 hA25 (GalCert.Cfg.rmap_app cfg.Af 104 4 16 hA26 (GalCert.Cfg.rmap_app cfg.Af 108 4 12 hA27 (GalCert.Cfg.rmap_app cfg.Af 112 4 8 hA28 (GalCert.Cfg.rmap_app cfg.Af 116 4 4 hA29 (hA30))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 9), (-1, 8), (-1, 7), (2, 5), (-1, 3), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 66 + 2 * cfg.L, ((GalCert.csOf [1, -1, -1, 0, 2, 0, -1, -1, 1] 9).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 9, GalCert.conv aZ [1, -1, -1, 0, 2, 0, -1, -1, 1] n = ([1, 4, 5, 0, -5, 0, 5, 4, 1] : List ℤ).getD n 0 := by
  have e : aZ = fun n => if n = 0 then 1 else if n < 124 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · have h0 : n ≠ 0 := by omega
      rw [if_neg h0]
      split_ifs with h2
      · rw [ha n h, GalCert.Cfg.A_of_list hAv h2]
      · exact ha n h
  rw [e]
  decide +kernel

theorem hrecZ : ∀ n : ℕ, 8 < n → aZ n = aZ (n - 1) + aZ (n - 2) - 2 * aZ (n - 4) + aZ (n - 6) + aZ (n - 7) - aZ (n - 8) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
  have h := hrec k
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [show k + 9 - 1 = k + 8 by omega,
    show k + 9 - 2 = k + 7 by omega,
    show k + 9 - 4 = k + 5 by omega,
    show k + 9 - 6 = k + 3 by omega,
    show k + 9 - 7 = k + 2 by omega,
    show k + 9 - 8 = k + 1 by omega,
    ha (k + 9) (by omega),
    ha (k + 8) (by omega),
    ha (k + 7) (by omega),
    ha (k + 5) (by omega),
    ha (k + 3) (by omega),
    ha (k + 2) (by omega),
    ha (k + 1) (by omega)]
  linarith

open PowerSeries in
theorem hgfZ : PowerSeries.mk aZ * (((X - 1) ^ 2 * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 2 + 1)) : PowerSeries ℤ) = (X ^ 8 + 4 * X ^ 7 + 5 * X ^ 6 - 5 * X ^ 4 + 5 * X ^ 2 + 4 * X + 1 : PowerSeries ℤ) := by
  have hD : (((X - 1) ^ 2 * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 2 + 1)) : PowerSeries ℤ) = GalCert.polyOf [1, -1, -1, 0, 2, 0, -1, -1, 1] := by
    simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
  have hP : (X ^ 8 + 4 * X ^ 7 + 5 * X ^ 6 - 5 * X ^ 4 + 5 * X ^ 2 + 4 * X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 4, 5, 0, -5, 0, 5, 4, 1] := by
    simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
  rw [hD, hP]
  exact GalCert.Cfg.gf_from hc hV aZ ha _ _ 9 (by decide) (by decide) hgfw hsmall

theorem hpx : SGBridge.pathOk adjL (0, 0, 6) [(1, 0, 6)] (1, 0, 6) = true := by decide +kernel

theorem hpy : SGBridge.pathOk adjL (0, 0, 6) [(0, 0, 8), (-1, 0, 10), (-1, 0, 11), (-1, 0, 9), (-1, 0, 7), (-1, 0, 5), (-1, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 4), (0, 1, 6)] (0, 1, 6) = true := by decide +kernel

def clsW : Fin 12 → (ℤ × ℤ) × List (ℤ × ℤ × Fin 12) := ![
  ((0, 0), [(0, 0, 4), (0, 0, 2), (0, 0, 1), (0, 0, 0)]),
  ((0, 0), [(0, 0, 4), (0, 0, 2), (0, 0, 1)]),
  ((0, 0), [(0, 0, 4), (0, 0, 2)]),
  ((-1, -1), [(0, 0, 4), (0, 0, 2), (0, 0, 1), (0, 0, 0), (-1, -1, 3)]),
  ((0, 0), [(0, 0, 4)]),
  ((-2, 0), [(0, 0, 8), (-1, 0, 10), (-1, 0, 11), (-1, 0, 9), (-2, 0, 7), (-2, 0, 5)]),
  ((0, 0), []),
  ((-2, 0), [(0, 0, 8), (-1, 0, 10), (-1, 0, 11), (-1, 0, 9), (-2, 0, 7)]),
  ((0, 0), [(0, 0, 8)]),
  ((-1, 0), [(0, 0, 8), (-1, 0, 10), (-1, 0, 11), (-1, 0, 9)]),
  ((-1, 0), [(0, 0, 8), (-1, 0, 10)]),
  ((-1, 0), [(0, 0, 8), (-1, 0, 10), (-1, 0, 11)])]

theorem hpc : ∀ i : Fin 12, SGBridge.pathOk adjL (0, 0, 6) (clsW i).2 ((clsW i).1.1, (clsW i).1.2, i) = true := by
  decide +kernel

theorem hconn : ∀ v, (fromRel (SGBridge.Rel E)).Reachable (0, 0, 6) v :=
  SGBridge.connected 6 (SGBridge.reach_of_path hadj _ _ _ hpx) (SGBridge.reach_of_path hadj _ _ _ hpy)
    (fun i => ⟨(clsW i).1, SGBridge.reach_of_path hadj _ _ _ (hpc i)⟩)

theorem hbr : ∀ n, (a n : ℤ) = aZ n
  | 0 => by
    have h := SGBridge.ncard_zero hadj hconn
    exact congrArg (fun k : ℕ => (k : ℤ)) h
  | k + 1 => SGBridge.ncard_succ hadj hconn k

end P314098

open PowerSeries OMA.S_oeis_a314098 in
theorem OMA.solution : type_of% @OMA.S_oeis_a314098.main := by
  refine ⟨?_, ?_⟩
  · have hm : PowerSeries.mk (fun n => (a n : ℚ)) = PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk P314098.aZ) := by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_mk, ← P314098.hbr n]
      simp
    have hD : (((X - 1) ^ 2 * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 2 + 1)) : PowerSeries ℚ) = PowerSeries.map (Int.castRingHom ℚ) (((X - 1) ^ 2 * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 2 + 1)) : PowerSeries ℤ) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_one, map_ofNat]
    have hN : (X ^ 8 + 4 * X ^ 7 + 5 * X ^ 6 - 5 * X ^ 4 + 5 * X ^ 2 + 4 * X + 1 : PowerSeries ℚ) = PowerSeries.map (Int.castRingHom ℚ) (X ^ 8 + 4 * X ^ 7 + 5 * X ^ 6 - 5 * X ^ 4 + 5 * X ^ 2 + 4 * X + 1 : PowerSeries ℤ) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, PowerSeries.map_X, map_one, map_ofNat]
    rw [hm, hD, hN, ← map_mul, P314098.hgfZ]
  · intro n hn
    rw [P314098.hbr n, P314098.hbr (n - 1), P314098.hbr (n - 2), P314098.hbr (n - 4), P314098.hbr (n - 6), P314098.hbr (n - 7), P314098.hbr (n - 8)]
    exact P314098.hrecZ n hn
