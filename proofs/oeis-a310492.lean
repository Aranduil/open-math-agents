import OMAStatements.S_oeis_a310492
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A310492.

Method: an explicit distance certificate. Every vertex outside the origin cell lies on one of the
rays through the vertices of the growth polygon or in one of the cones between them (split into a
finite corner, two boundary strips and an interior), and is written as base + k T + j U with a base
from a finite list. The certificate gives the distance of each code as v + L (k + j). A Boolean
checker, evaluated by the kernel, verifies that every neighbour of a coded vertex has a code of
value at most one more, that every coded vertex other than the base vertex has a neighbour of value
exactly one less, and that codes are injective. So the ball of radius n is the image of the codes
of value at most n, and the coordination sequence is a sum of explicit quasi-linear counts, which
satisfies both conjectures. The certificate data was produced by a script.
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
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, []⟩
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

def val (r b k j : ℕ) : ℕ := (C.bas r b).v + C.L * (k + j)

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
  decide (C.L * (t.ka + t.ja) ≤ C.L * kk) && decide (C.L * (t.kb + t.jb) ≤ C.L * jj) &&
  decide (B'.v + C.L * (t.kc + t.jc) ≤ B.v + C.L * (kk + jj) + 1)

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
  decide (C.L * (t.ka + t.ja) = C.L * kk) && decide (C.L * (t.kb + t.jb) = C.L * jj) &&
  decide (B'.v + C.L * (t.kc + t.jc) + 1 = B.v + C.L * (kk + jj))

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
      C.okPred R B (kkOf c) (jjOf c) (C.expPred r R B (kkOf c) (jjOf c) (B.pred.getD c (.f Tgt.dflt)))) &&
  (List.range R.bases.length).all (fun b2 =>
    decide (b2 = b) || !(decide ((C.bas r b2).x = B.x ∧ (C.bas r b2).y = B.y ∧ (C.bas r b2).i = B.i)))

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
  (List.range C.regs.length).all (fun r => okRegCoord (C.reg r) &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)) &&
  (List.range C.regs.length).all (fun r1 => (List.range C.regs.length).all (fun r2 =>
    decide (r1 = r2) || C.hasCert r1 r2))

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

theorem all_range {p : ℕ → Bool} {n : ℕ} (h : (List.range n).all p = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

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
  · have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h
    push_cast [Nat.cast_sub this]; ring

theorem kk_eqN (k : ℕ) : k = (if k = 0 then 0 else 1) * (k - 1) + (if k = 0 then 0 else 1) := by
  split_ifs with h <;> omega

theorem aff_le {vB vB' L ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : L * (ka + ja) ≤ L * kk)
    (h2 : L * (kb + jb) ≤ L * jj) (h3 : vB' + L * (kc + jc) ≤ vB + L * (kk + jj) + 1) :
    vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) ≤
      vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) + 1 := by
  have e1 : vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) =
      (vB' + L * (kc + jc)) + K1 * (L * (ka + ja)) + J1 * (L * (kb + jb)) := by ring
  have e2 : vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) + 1 =
      (vB + L * (kk + jj) + 1) + K1 * (L * kk) + J1 * (L * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)

theorem aff_eq {vB vB' L ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : L * (ka + ja) = L * kk)
    (h2 : L * (kb + jb) = L * jj) (h3 : vB' + L * (kc + jc) + 1 = vB + L * (kk + jj)) :
    vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) + 1 =
      vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) := by
  have e1 : vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) + 1 =
      (vB' + L * (kc + jc) + 1) + K1 * (L * (ka + ja)) + J1 * (L * (kb + jb)) := by ring
  have e2 : vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) =
      (vB + L * (kk + jj)) + K1 * (L * kk) + J1 * (L * jj) := by ring
  rw [e1, e2, h1, h2, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.regs.length
  b0 : C.b0 < (C.reg C.r0).bases.length
  v0 : (C.bas C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  reg : ∀ r < C.regs.length, okRegCoord (C.reg r) = true
  base : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.okBase r b = true
  cert : ∀ r1 < C.regs.length, ∀ r2 < C.regs.length, r1 ≠ r2 → C.hasCert r1 r2 = true

theorem facts (hc : C.check = true) : Facts C := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1
  · intro r hr b hb
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact all_range this.2 hb
  · intro r1 h1' r2 h2' hne
    have := all_range (all_range h7 h1') h2'
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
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
    (∀ b2 < (C.reg r).bases.length, (C.bas r b2).x = (C.bas r b).x → (C.bas r b2).y = (C.bas r b).y →
      (C.bas r b2).i = (C.bas r b).i → b2 = b) := by
  unfold okBase at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨hz, hco⟩, hk⟩, h0⟩, ho⟩, hp⟩, hd⟩ := h
  refine ⟨hz, hco, hk, ?_, ?_, ?_, ?_⟩
  · intro hv; rcases h0 with h0 | h0
    · exact absurd hv h0
    · exact h0
  · intro e he c hc
    exact all_range (all_range ho he) hc
  · intro c hc
    have := all_range hp hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this
  · intro b2 hb2 hx hy hi
    have := all_range hd hb2
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    rcases this with h | h
    · exact h
    · exact absurd ⟨hx, hy, hi⟩ h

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
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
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
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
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
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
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

theorem no_two_zones (hc : C.check = true) {r1 r2 : ℕ} (h1 : r1 < C.regs.length)
    (h2 : r2 < C.regs.length) (hne : r1 ≠ r2) (x y : ℤ)
    (z1 : ∀ f ∈ (C.reg r1).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.reg r2).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  have F := facts C hc
  have hh := F.cert r1 h1 r2 h2 hne
  unfold hasCert okCert at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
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

theorem coord_unique {a a' c M : ℤ} {k k' : ℕ} (hM : 0 < M) (ha : c ≤ a) (ha' : a < c + M)
    (hb : c ≤ a') (hb' : a' < c + M) (h : a + k * M = a' + k' * M) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (k : ℤ) + 1 ≤ k' := by exact_mod_cast hl
    nlinarith
  · have : (k' : ℤ) + 1 ≤ k := by exact_mod_cast hl
    nlinarith

theorem dec_inj (hc : C.check = true) {r b k j r' b' k' j' : ℕ} (hv : C.Valid r b k j)
    (hv' : C.Valid r' b' k' j') (h : C.dec r b k j = C.dec r' b' k' j') :
    r = r' ∧ b = b' ∧ k = k' ∧ j = j' := by
  have F := facts C hc
  by_cases hr : r = r'
  · subst hr
    refine ⟨rfl, ?_⟩
    obtain ⟨hr, hb, hk1, hj1⟩ := hv
    obtain ⟨-, hb', hk1', hj1'⟩ := hv'
    obtain ⟨-, hco, hK, -, -, -, hd⟩ := okBase_parts (F.base r hr b hb)
    obtain ⟨-, hco', -, -, -, -, -⟩ := okBase_parts (F.base r hr b' hb')
    have hrc := F.reg r hr
    unfold okRegCoord at hrc
    unfold okCoord at hco hco'
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrc hco hco'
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
    exact (hd b' hb' (by linarith) (by linarith) hi.symm).symm
  · exfalso
    have z1 := zone_sound hc hv
    have z2 := zone_sound hc hv'
    rw [← h] at z2
    exact no_two_zones hc hv.1 hv'.1 hr _ _ z1 z2

theorem val_zero (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨hr, hb, -, -⟩ := hv
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  unfold val at h0
  have hv0 : (C.bas r b).v = 0 := by omega
  have hkj : C.L * (k + j) = 0 := by omega
  rcases Nat.mul_eq_zero.mp hkj with h | h
  · exact absurd h (Nat.pos_iff_ne_zero.mp F.Lpos)
  · have hk : k = 0 := by omega
    have hj : j = 0 := by omega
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
    simp only [ball, Finset.mem_singleton, Nat.le_zero]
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
      · obtain ⟨r, b, k, j, hv, hle, hd⟩ := (ih x).mp h
        exact ⟨r, b, k, j, hv, by omega, hd⟩
      · obtain ⟨r, b, k, j, hv, hle, rfl⟩ := (ih z).mp hz
        obtain ⟨e, he, rfl⟩ := mem_nbrs.mp hxz
        have he' : e < (C.adj (C.bas r b).i).length := he
        obtain ⟨r', b', k', j', hv', hd', hval⟩ := out_sound hc hv he'
        exact ⟨r', b', k', j', hv', by omega, hd'⟩
    · rintro ⟨r, b, k, j, hv, hle, rfl⟩
      rcases Nat.lt_or_ge n (C.val r b k j) with hlt | hge
      · right
        obtain ⟨r', b', k', j', hv', hval, hmem⟩ := pred_sound hc hv (by omega)
        exact ⟨C.dec r' b' k' j', (ih _).mpr ⟨r', b', k', j', hv', by omega, rfl⟩, hmem⟩
      · left
        exact (ih _).mpr ⟨r, b, k, j, hv, hge, rfl⟩

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m]

def pcard (C : Cfg m) (r b n : ℕ) : ℕ :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then 1 else 0)
  else if (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v) then
    (if (C.reg r).kind = 1 then 1 else (n - (C.bas r b).v) / C.L + 1) else 0

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((List.range C.regs.length).map (fun r =>
    ((List.range (C.reg r).bases.length).map (fun b => C.pcard r b n)).sum)).sum

theorem emb_inj (r b : ℕ) : Function.Injective (fun p : ℕ × ℕ => (r, b, p.1, p.2)) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.2.2.1 h.2.2.2

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v) then
    (if (C.reg r).kind = 1 then {(r, b, (n - (C.bas r b).v) / C.L, 0)}
     else (Finset.HasAntidiagonal.antidiagonal ((n - (C.bas r b).v) / C.L) : Finset (ℕ × ℕ)).map ⟨_, emb_inj r b⟩)
  else ∅

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range C.regs.length).biUnion fun r =>
    (Finset.range (C.reg r).bases.length).biUnion fun b => C.piece r b n

variable {C : Cfg m}

theorem val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨h1, h2, rfl⟩
    rw [Nat.mul_div_cancel' h2]; omega

theorem mem_piece (hL : 0 < C.L) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
      (2 ≤ (C.reg r).kind ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.reg r).kind = 0
  · simp only [h0, if_true]
    by_cases h1 : (C.bas r b).v = n
    · simp only [h1, if_true, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, by simp⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        exact ⟨rfl, rfl, hk', hj'⟩
    · simp only [h1, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, hk, hj, hv⟩
      have hk' : k = 0 := by omega
      have hj' : j = 0 := by omega
      subst hk' hj'
      simp at hv
      exact h1 hv
  · simp only [h0, if_false]
    by_cases h1 : (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v)
    · simp only [h1, and_self, if_true]
      by_cases h2 : (C.reg r).kind = 1
      · simp only [h2, if_true, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
          rw [add_zero]
          exact (val_iff hL).mpr ⟨h1.1, h1.2, rfl⟩
        · rintro ⟨rfl, rfl, hk, hj, hv⟩
          have hj' : j = 0 := by omega
          subst hj'
          rw [add_zero] at hv
          exact ⟨rfl, rfl, ((val_iff hL).mp hv).2.2, rfl⟩
      · simp only [h2, if_false]
        rw [Finset.mem_map]
        constructor
        · rintro ⟨⟨p1, p2⟩, hp, he⟩
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          simp only [Function.Embedding.coeFn_mk, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl, rfl⟩ := he
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), ?_⟩
          exact (val_iff hL).mpr ⟨h1.1, h1.2, hp⟩
        · rintro ⟨rfl, rfl, -, -, hv⟩
          exact ⟨(k, j), Finset.HasAntidiagonal.mem_antidiagonal.mpr ((val_iff hL).mp hv).2.2, rfl⟩
    · simp only [h1, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, -, -, hv⟩
      have := (val_iff hL).mp hv
      exact h1 ⟨this.1, this.2.1⟩

theorem mem_Sph (hL : 0 < C.L) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.Valid r b k j ∧ C.val r b k j = n := by
  unfold Sph Valid
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', b', hb', h⟩
    obtain ⟨rfl, rfl, hk, hj, hv⟩ := (mem_piece hL).mp h
    exact ⟨⟨hr', hb', hk, hj⟩, hv⟩
  · rintro ⟨⟨hr, hb, hk, hj⟩, hv⟩
    exact ⟨r, hr, b, hb, (mem_piece hL).mpr ⟨rfl, rfl, hk, hj, hv⟩⟩

theorem piece_fst (hL : 0 < C.L) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hL).mp h
  exact ⟨this.1, this.2.1⟩

theorem card_piece (r b n : ℕ) : (C.piece r b n).card = C.pcard r b n := by
  unfold piece pcard
  split_ifs <;> simp

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem card_Sph (hL : 0 < C.L) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro b _
      exact card_piece r b n
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      exact hne ((piece_fst hL h1).2.symm.trans (piece_fst hL h2).2)
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion] at h1 h2
    obtain ⟨b1, -, h1⟩ := h1
    obtain ⟨b2, -, h2⟩ := h2
    exact hne ((piece_fst hL h1).1.symm.trans (piece_fst hL h2).1)

theorem ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, Finset.mem_union]
  exact Or.inl hx

theorem sphere_eq (hc : C.check = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (fun c => C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  have F := facts C hc
  ext x
  rw [Finset.mem_sdiff, Finset.mem_image, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, hv, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph F.Lpos).mpr ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, hv, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨hv, hval⟩ := (mem_Sph F.Lpos).mp hc'
    refine ⟨⟨r, b, k, j, hv, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', hv', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv' hv hd
    omega

theorem card_step (hc : C.check = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have F := facts C hc
  have h1 := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have h2 : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph F.Lpos]
    rintro ⟨r, b, k, j⟩ h1 ⟨r', b', k', j'⟩ h2 hd
    obtain ⟨hv, -⟩ := (mem_Sph F.Lpos).mp h1
    obtain ⟨hv', -⟩ := (mem_Sph F.Lpos).mp h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv hv' hd
    rfl
  omega

theorem pcard_rec (hL : 0 < C.L) {r b n : ℕ} (hv : (C.bas r b).v < n) :
    C.pcard r b (n + 2 * C.L) + C.pcard r b n = 2 * C.pcard r b (n + C.L) := by
  unfold pcard
  set v := (C.bas r b).v
  have e2 : n + 2 * C.L - v = (n - v) + C.L * 2 := by omega
  have e1 : n + C.L - v = (n - v) + C.L * 1 := by omega
  rw [e2, e1]
  have d2 : C.L ∣ (n - v) + C.L * 2 ↔ C.L ∣ (n - v) :=
    (Nat.dvd_add_left (Dvd.intro 2 rfl))
  have d1 : C.L ∣ (n - v) + C.L * 1 ↔ C.L ∣ (n - v) :=
    (Nat.dvd_add_left (Dvd.intro 1 rfl))
  have q2 : ((n - v) + C.L * 2) / C.L = (n - v) / C.L + 2 := by
    rw [Nat.add_mul_div_left _ _ hL]
  have q1 : ((n - v) + C.L * 1) / C.L = (n - v) / C.L + 1 := by
    rw [Nat.add_mul_div_left _ _ hL]
  simp only [d2, d1, q2, q1]
  split_ifs <;> omega

theorem A_rec (hc : C.check = true) {V : ℕ}
    (hV : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, (C.bas r b).v ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  have F := facts C hc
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
  exact pcard_rec F.Lpos (lt_of_le_of_lt (hV r hr b hb) hn)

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
    (List.range (C.reg r).bases.length).all (fun b => decide ((C.bas r b).v ≤ V)))

theorem vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, (C.bas r b).v ≤ V := by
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

def csOf (l : List ℤ) : List (ℤ × ℕ) := (List.range l.length).map fun i => (l.getD i 0, l.length - i)

theorem csOf_pos (l : List ℤ) : ∀ p ∈ csOf l, 1 ≤ p.2 := by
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
    (hw : ∀ n < V + 2 * C.L, ((csOf dl).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + dl.length := ⟨n - dl.length, by omega⟩
    rw [List.getD_eq_default _ _ (by omega), conv_cs]
    have hz := lin_zero hc hV (csOf dl) (csOf_pos dl) hw k
    unfold csOf at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + dl.length - i = k + (dl.length - i) by omega]

end Cfg
end GalCert


namespace P310492
open OMA.S_oeis_a310492

/-- The same rule in both boundary cases or in all four cone cases. -/
def pair (b : ℕ) (e : ℕ := 0) : List GalCert.Rule := [.s b e, .s b e]
def quad (b : ℕ) (e : ℕ := 0) : List GalCert.Rule := [.s b e, .s b e, .s b e, .s b e]

/-- The destination region, base and edge, followed by the two affine coordinate maps.
All omitted coefficients are zero. -/
def hop (r b : ℕ) (e : ℕ := 0) (ka : ℕ := 0) (kb : ℕ := 0) (kc : ℕ := 0)
    (ja : ℕ := 0) (jb : ℕ := 0) (jc : ℕ := 0) : GalCert.Rule :=
  .f ⟨r, b, ka, kb, kc, ja, jb, jc, e⟩

/- For a row of same-region edges, only the destination bases vary. -/
def ray (bs : List ℕ) : List (List GalCert.Rule) := bs.map fun b => pair b
def cone (bs : List ℕ) : List (List GalCert.Rule) := bs.map fun b => quad b

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 10) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, 0, 0, 5, [[hop 6 0], [hop 7 22], [.s 1 0], [hop 3 0]], [.s 1 1]⟩,
    ⟨0, 0, 1, 4, [[hop 6 1], [.s 0 0], [.s 3 0], [hop 3 1]], [.s 3 2]⟩,
    ⟨0, 0, 2, 4, [[hop 6 2], [.s 4 0], [hop 10 10], [hop 3 2]], [.s 4 2]⟩,
    ⟨0, 0, 3, 3, [[hop 6 3], [hop 6 5], [.s 1 0], [.s 5 0], [hop 3 3]], [hop 6 5 3]⟩,
    ⟨0, 0, 4, 3, [[hop 6 4], [hop 6 6], [.s 2 0], [.s 6 0], [hop 3 4]], [hop 6 6 3]⟩,
    ⟨0, 0, 5, 2, [[hop 6 5], [.s 3 0], [.s 7 0], [hop 3 3], [hop 3 5], [hop 3 7]], [.s 7 2]⟩,
    ⟨0, 0, 6, 2, [[hop 6 6], [.s 4 0], [.s 8 0], [hop 3 4], [hop 3 6], [hop 3 8]], [.s 8 2]⟩,
    ⟨0, 0, 7, 1, [[hop 6 5], [hop 6 7], [.s 5 0], [.s 9 0], [hop 3 7]], [.s 9 1]⟩,
    ⟨0, 0, 8, 1, [[hop 6 6], [hop 6 8], [.s 6 0], [.s 9 0], [hop 3 8]], [.s 9 2]⟩,
    ⟨0, 0, 9, 0, [[hop 6 9], [.s 7 0], [.s 8 0], [hop 3 9]], [hop 0 0]⟩]⟩,
  ⟨1, -2, -1, 0, 0, [(1, -2, 0), (-1, 2, 0), (-2, -1, 5)], -2, -1, 5, 5, 0, 0, 0, 0,
   [⟨-2, -1, 0, 15, [[hop 12 90, hop 12 90 0 0 0 0 1 0 1], [hop 7 22 0 0 0 1, hop 7 22 0 1 0 2], pair 1, [hop 7 0, hop 7 0 0 1 0 1]], pair 1 1⟩,
    ⟨-2, -1, 1, 14, [[hop 12 91, hop 12 91 0 0 0 0 1 0 1], pair 0, pair 3, [hop 7 1, hop 7 1 0 1 0 1]], pair 3 2⟩,
    ⟨-2, -1, 2, 7, [[hop 12 92, hop 12 92 0 0 0 0 1 0 1], pair 4, [hop 6 10, hop 12 80 0 0 0 0 1], [hop 7 2, hop 7 2 0 1 0 1]], [hop 6 10 1, hop 12 80 1 0 0 0 1]⟩,
    ⟨-2, -1, 3, 13, [[hop 12 93, hop 12 93 0 0 0 0 1 0 1], [hop 12 95, hop 12 95 0 0 0 0 1 0 1], pair 1, pair 5, [hop 7 3, hop 7 3 0 1 0 1]], [hop 12 95 3, hop 12 95 3 0 0 0 1 0 1]⟩,
    ⟨-2, -1, 4, 8, [[hop 12 94, hop 12 94 0 0 0 0 1 0 1], [hop 12 96, hop 12 96 0 0 0 0 1 0 1], pair 2, pair 6, [hop 7 4, hop 7 4 0 1 0 1]], pair 2 1⟩,
    ⟨-2, -1, 5, 12, [[hop 12 95, hop 12 95 0 0 0 0 1 0 1], pair 3, pair 7, [hop 7 3, hop 7 3 0 1 0 1], [hop 7 5, hop 7 5 0 1 0 1], [hop 7 7, hop 7 7 0 1 0 1]], pair 7 2⟩,
    ⟨-2, -1, 6, 8, [[hop 12 96, hop 12 96 0 0 0 0 1 0 1], pair 4, pair 8, [hop 7 4, hop 7 4 0 1 0 1], [hop 7 6, hop 7 6 0 1 0 1], [hop 7 8, hop 7 8 0 1 0 1]], [hop 7 4 1, hop 7 4 1 1 0 1]⟩,
    ⟨-2, -1, 7, 11, [[hop 12 95, hop 12 95 0 0 0 0 1 0 1], [hop 12 97, hop 12 97 0 0 0 0 1 0 1], pair 5, pair 9, [hop 7 7, hop 7 7 0 1 0 1]], pair 9 1⟩,
    ⟨-2, -1, 8, 9, [[hop 12 96, hop 12 96 0 0 0 0 1 0 1], [hop 12 98, hop 12 98 0 0 0 0 1 0 1], pair 6, pair 9, [hop 7 8, hop 7 8 0 1 0 1]], pair 6 2⟩,
    ⟨-2, -1, 9, 10, [[hop 12 99, hop 12 99 0 0 0 0 1 0 1], pair 7, pair 8, [hop 7 9, hop 7 9 0 1 0 1]], pair 8 3⟩]⟩,
  ⟨1, 2, -1, 0, 0, [(1, 2, 0), (-1, -2, 0), (2, -1, 5)], 2, -1, 5, 5, 0, 0, 0, 0,
   [⟨2, -1, 0, 15, [[hop 7 30, hop 7 30 0 0 0 0 1 0 1], [hop 7 22 0 0 0 0 0 0 1, hop 7 22 0 0 0 0 1 0 2], pair 1, [hop 8 0, hop 8 0 0 1 0 1]], pair 1 1⟩,
    ⟨2, -1, 1, 14, [[hop 7 31, hop 7 31 0 0 0 0 1 0 1], pair 0, pair 3, [hop 8 1, hop 8 1 0 1 0 1]], pair 3 2⟩,
    ⟨2, -1, 2, 7, [[hop 7 32, hop 7 32 0 0 0 0 1 0 1], pair 4, [hop 3 10, hop 8 10 0 1], [hop 8 2, hop 8 2 0 1 0 1]], [hop 7 32 3, hop 7 32 3 0 0 0 1 0 1]⟩,
    ⟨2, -1, 3, 13, [[hop 7 33, hop 7 33 0 0 0 0 1 0 1], [hop 7 35, hop 7 35 0 0 0 0 1 0 1], pair 1, pair 5, [hop 8 3, hop 8 3 0 1 0 1]], [hop 7 35 3, hop 7 35 3 0 0 0 1 0 1]⟩,
    ⟨2, -1, 4, 8, [[hop 7 34, hop 7 34 0 0 0 0 1 0 1], [hop 7 36, hop 7 36 0 0 0 0 1 0 1], pair 2, pair 6, [hop 8 4, hop 8 4 0 1 0 1]], [hop 7 34 4, hop 7 34 4 0 0 0 1 0 1]⟩,
    ⟨2, -1, 5, 12, [[hop 7 35, hop 7 35 0 0 0 0 1 0 1], pair 3, pair 7, [hop 8 3, hop 8 3 0 1 0 1], [hop 8 5, hop 8 5 0 1 0 1], [hop 8 7, hop 8 7 0 1 0 1]], pair 7 2⟩,
    ⟨2, -1, 6, 9, [[hop 7 36, hop 7 36 0 0 0 0 1 0 1], pair 4, pair 8, [hop 8 4, hop 8 4 0 1 0 1], [hop 8 6, hop 8 6 0 1 0 1], [hop 8 8, hop 8 8 0 1 0 1]], [hop 7 36 4, hop 7 36 4 0 0 0 1 0 1]⟩,
    ⟨2, -1, 7, 11, [[hop 7 35, hop 7 35 0 0 0 0 1 0 1], [hop 7 37, hop 7 37 0 0 0 0 1 0 1], pair 5, pair 9, [hop 8 7, hop 8 7 0 1 0 1]], pair 9 1⟩,
    ⟨2, -1, 8, 9, [[hop 7 36, hop 7 36 0 0 0 0 1 0 1], [hop 7 38, hop 7 38 0 0 0 0 1 0 1], pair 6, pair 9, [hop 8 8, hop 8 8 0 1 0 1]], [hop 7 36 5, hop 7 36 5 0 0 0 1 0 1]⟩,
    ⟨2, -1, 9, 10, [[hop 7 39, hop 7 39 0 0 0 0 1 0 1], pair 7, pair 8, [hop 8 9, hop 8 9 0 1 0 1]], pair 8 3⟩]⟩,
  ⟨1, 10, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1)], 1, 0, 1, 10, 0, 0, 0, 0,
   [⟨1, 0, 0, 5, [[hop 0 0, .s 90 0], [hop 7 32, hop 8 82 0 0 0 0 1], pair 1, pair 10], [.s 1 1, .s 90 3]⟩,
    ⟨1, 0, 1, 4, [[hop 0 1, .s 91 0], pair 0, pair 3, pair 11], [.s 3 2, .s 91 3]⟩,
    ⟨1, 0, 2, 4, [[hop 0 2, .s 92 0], pair 4, [hop 10 30, hop 9 80 0 1], pair 12], [.s 4 2, .s 92 3]⟩,
    ⟨1, 0, 3, 3, [[hop 0 3, .s 93 0], [hop 0 5, .s 95 0], pair 1, pair 5, pair 13], [hop 0 5 3, .s 93 4]⟩,
    ⟨1, 0, 4, 3, [[hop 0 4, .s 94 0], [hop 0 6, .s 96 0], pair 2, pair 6, pair 14], [hop 0 6 3, .s 94 4]⟩,
    ⟨1, 0, 5, 3, [[hop 0 5, .s 95 0], pair 3, pair 7, pair 13, pair 15, pair 17], [hop 0 5 4, .s 95 4]⟩,
    ⟨1, 0, 6, 3, [[hop 0 6, .s 96 0], pair 4, pair 8, pair 14, pair 16, pair 18], [hop 0 6 4, .s 96 4]⟩,
    ⟨1, 0, 7, 2, [[hop 0 5, .s 95 0], [hop 0 7, .s 97 0], pair 5, pair 9, pair 17], [hop 0 7 4, .s 97 4]⟩,
    ⟨1, 0, 8, 2, [[hop 0 6, .s 96 0], [hop 0 8, .s 98 0], pair 6, pair 9, pair 18], [hop 0 8 4, .s 98 4]⟩,
    ⟨1, 0, 9, 1, [[hop 0 9, .s 99 0], pair 7, pair 8, pair 19], [hop 0 9 3, .s 99 3]⟩,
    ⟨2, 0, 0, 6, [pair 0, [hop 2 2, hop 8 92 0 0 0 0 1], pair 11, pair 20], pair 0 3⟩,
    ⟨2, 0, 1, 5, ray [1, 10, 13, 21], pair 1 3⟩,
    ⟨2, 0, 2, 5, [pair 2, pair 14, [hop 4 0, hop 9 90 0 1], pair 22], pair 2 3⟩,
    ⟨2, 0, 3, 4, ray [3, 5, 11, 15, 23], pair 3 4⟩,
    ⟨2, 0, 4, 4, ray [4, 6, 12, 16, 24], pair 4 4⟩,
    ⟨2, 0, 5, 4, ray [5, 13, 17, 23, 25, 27], pair 5 4⟩,
    ⟨2, 0, 6, 4, ray [6, 14, 18, 24, 26, 28], pair 6 4⟩,
    ⟨2, 0, 7, 3, ray [5, 7, 15, 19, 27], pair 7 4⟩,
    ⟨2, 0, 8, 3, ray [6, 8, 16, 19, 28], pair 8 4⟩,
    ⟨2, 0, 9, 2, ray [9, 17, 18, 29], pair 9 3⟩,
    ⟨3, 0, 0, 7, [pair 10, [hop 8 2, hop 8 2 0 0 0 0 1 0 1], pair 21, pair 30], pair 10 3⟩,
    ⟨3, 0, 1, 6, ray [11, 20, 23, 31], pair 11 3⟩,
    ⟨3, 0, 2, 6, [pair 12, pair 24, [hop 9 0, hop 9 0 0 1 0 1], pair 32], pair 12 3⟩,
    ⟨3, 0, 3, 5, ray [13, 15, 21, 25, 33], pair 13 4⟩,
    ⟨3, 0, 4, 5, ray [14, 16, 22, 26, 34], pair 14 4⟩,
    ⟨3, 0, 5, 5, ray [15, 23, 27, 33, 35, 37], pair 15 4⟩,
    ⟨3, 0, 6, 5, ray [16, 24, 28, 34, 36, 38], pair 16 4⟩,
    ⟨3, 0, 7, 4, ray [15, 17, 25, 29, 37], pair 17 4⟩,
    ⟨3, 0, 8, 4, ray [16, 18, 26, 29, 38], pair 18 4⟩,
    ⟨3, 0, 9, 3, ray [19, 27, 28, 39], pair 19 3⟩,
    ⟨4, 0, 0, 8, [pair 20, [hop 8 12, hop 8 12 0 0 0 0 1 0 1], pair 31, pair 40], pair 20 3⟩,
    ⟨4, 0, 1, 7, ray [21, 30, 33, 41], pair 21 3⟩,
    ⟨4, 0, 2, 7, [pair 22, pair 34, [hop 9 10, hop 9 10 0 1 0 1], pair 42], pair 22 3⟩,
    ⟨4, 0, 3, 6, ray [23, 25, 31, 35, 43], pair 23 4⟩,
    ⟨4, 0, 4, 6, ray [24, 26, 32, 36, 44], pair 24 4⟩,
    ⟨4, 0, 5, 6, ray [25, 33, 37, 43, 45, 47], pair 25 4⟩,
    ⟨4, 0, 6, 6, ray [26, 34, 38, 44, 46, 48], pair 26 4⟩,
    ⟨4, 0, 7, 5, ray [25, 27, 35, 39, 47], pair 27 4⟩,
    ⟨4, 0, 8, 5, ray [26, 28, 36, 39, 48], pair 28 4⟩,
    ⟨4, 0, 9, 4, ray [29, 37, 38, 49], pair 29 3⟩,
    ⟨5, 0, 0, 9, [pair 30, [hop 8 22, hop 8 22 0 0 0 0 1 0 1], pair 41, pair 50], pair 30 3⟩,
    ⟨5, 0, 1, 8, ray [31, 40, 43, 51], pair 31 3⟩,
    ⟨5, 0, 2, 8, [pair 32, pair 44, [hop 9 20, hop 9 20 0 1 0 1], pair 52], pair 32 3⟩,
    ⟨5, 0, 3, 7, ray [33, 35, 41, 45, 53], pair 33 4⟩,
    ⟨5, 0, 4, 7, ray [34, 36, 42, 46, 54], pair 34 4⟩,
    ⟨5, 0, 5, 7, ray [35, 43, 47, 53, 55, 57], pair 35 4⟩,
    ⟨5, 0, 6, 7, ray [36, 44, 48, 54, 56, 58], pair 36 4⟩,
    ⟨5, 0, 7, 6, ray [35, 37, 45, 49, 57], pair 37 4⟩,
    ⟨5, 0, 8, 6, ray [36, 38, 46, 49, 58], pair 38 4⟩,
    ⟨5, 0, 9, 5, ray [39, 47, 48, 59], pair 39 3⟩,
    ⟨6, 0, 0, 10, [pair 40, [hop 8 32, hop 8 32 0 0 0 0 1 0 1], pair 51, pair 60], pair 40 3⟩,
    ⟨6, 0, 1, 9, ray [41, 50, 53, 61], pair 41 3⟩,
    ⟨6, 0, 2, 9, [pair 42, pair 54, [hop 9 30, hop 9 30 0 1 0 1], pair 62], pair 42 3⟩,
    ⟨6, 0, 3, 8, ray [43, 45, 51, 55, 63], pair 43 4⟩,
    ⟨6, 0, 4, 8, ray [44, 46, 52, 56, 64], pair 44 4⟩,
    ⟨6, 0, 5, 8, ray [45, 53, 57, 63, 65, 67], pair 45 4⟩,
    ⟨6, 0, 6, 8, ray [46, 54, 58, 64, 66, 68], pair 46 4⟩,
    ⟨6, 0, 7, 7, ray [45, 47, 55, 59, 67], pair 47 4⟩,
    ⟨6, 0, 8, 7, ray [46, 48, 56, 59, 68], pair 48 4⟩,
    ⟨6, 0, 9, 6, ray [49, 57, 58, 69], pair 49 3⟩,
    ⟨7, 0, 0, 11, [pair 50, [hop 8 42, hop 8 42 0 0 0 0 1 0 1], pair 61, pair 70], pair 50 3⟩,
    ⟨7, 0, 1, 10, ray [51, 60, 63, 71], pair 51 3⟩,
    ⟨7, 0, 2, 10, [pair 52, pair 64, [hop 9 40, hop 9 40 0 1 0 1], pair 72], pair 52 3⟩,
    ⟨7, 0, 3, 9, ray [53, 55, 61, 65, 73], pair 53 4⟩,
    ⟨7, 0, 4, 9, ray [54, 56, 62, 66, 74], pair 54 4⟩,
    ⟨7, 0, 5, 9, ray [55, 63, 67, 73, 75, 77], pair 55 4⟩,
    ⟨7, 0, 6, 9, ray [56, 64, 68, 74, 76, 78], pair 56 4⟩,
    ⟨7, 0, 7, 8, ray [55, 57, 65, 69, 77], pair 57 4⟩,
    ⟨7, 0, 8, 8, ray [56, 58, 66, 69, 78], pair 58 4⟩,
    ⟨7, 0, 9, 7, ray [59, 67, 68, 79], pair 59 3⟩,
    ⟨8, 0, 0, 12, [pair 60, [hop 8 52, hop 8 52 0 0 0 0 1 0 1], pair 71, pair 80], pair 60 3⟩,
    ⟨8, 0, 1, 11, ray [61, 70, 73, 81], pair 61 3⟩,
    ⟨8, 0, 2, 11, [pair 62, pair 74, [hop 9 50, hop 9 50 0 1 0 1], pair 82], pair 62 3⟩,
    ⟨8, 0, 3, 10, ray [63, 65, 71, 75, 83], pair 63 4⟩,
    ⟨8, 0, 4, 10, ray [64, 66, 72, 76, 84], pair 64 4⟩,
    ⟨8, 0, 5, 10, ray [65, 73, 77, 83, 85, 87], pair 65 4⟩,
    ⟨8, 0, 6, 10, ray [66, 74, 78, 84, 86, 88], pair 66 4⟩,
    ⟨8, 0, 7, 9, ray [65, 67, 75, 79, 87], pair 67 4⟩,
    ⟨8, 0, 8, 9, ray [66, 68, 76, 79, 88], pair 68 4⟩,
    ⟨8, 0, 9, 8, ray [69, 77, 78, 89], pair 69 3⟩,
    ⟨9, 0, 0, 13, [pair 70, [hop 8 62, hop 8 62 0 0 0 0 1 0 1], pair 81, pair 90], pair 70 3⟩,
    ⟨9, 0, 1, 12, ray [71, 80, 83, 91], pair 71 3⟩,
    ⟨9, 0, 2, 12, [pair 72, pair 84, [hop 9 60, hop 9 60 0 1 0 1], pair 92], pair 72 3⟩,
    ⟨9, 0, 3, 11, ray [73, 75, 81, 85, 93], pair 73 4⟩,
    ⟨9, 0, 4, 11, ray [74, 76, 82, 86, 94], pair 74 4⟩,
    ⟨9, 0, 5, 11, ray [75, 83, 87, 93, 95, 97], pair 75 4⟩,
    ⟨9, 0, 6, 11, ray [76, 84, 88, 94, 96, 98], pair 76 4⟩,
    ⟨9, 0, 7, 10, ray [75, 77, 85, 89, 97], pair 77 4⟩,
    ⟨9, 0, 8, 10, ray [76, 78, 86, 89, 98], pair 78 4⟩,
    ⟨9, 0, 9, 9, ray [79, 87, 88, 99], pair 79 3⟩,
    ⟨10, 0, 0, 14, [pair 80, [hop 8 72, hop 8 72 0 0 0 0 1 0 1], pair 91, pair 0], pair 80 3⟩,
    ⟨10, 0, 1, 13, ray [81, 90, 93, 1], pair 81 3⟩,
    ⟨10, 0, 2, 13, [pair 82, pair 94, [hop 9 70, hop 9 70 0 1 0 1], pair 2], pair 82 3⟩,
    ⟨10, 0, 3, 12, ray [83, 85, 91, 95, 3], pair 83 4⟩,
    ⟨10, 0, 4, 12, ray [84, 86, 92, 96, 4], pair 84 4⟩,
    ⟨10, 0, 5, 12, ray [85, 93, 97, 3, 5, 7], pair 85 4⟩,
    ⟨10, 0, 6, 12, ray [86, 94, 98, 4, 6, 8], pair 86 4⟩,
    ⟨10, 0, 7, 11, ray [85, 87, 95, 99, 7], pair 87 4⟩,
    ⟨10, 0, 8, 11, ray [86, 88, 96, 99, 8], pair 88 4⟩,
    ⟨10, 0, 9, 10, ray [89, 97, 98, 9], pair 89 3⟩]⟩,
  ⟨1, 2, 1, 0, 0, [(-1, 2, 0), (1, -2, 0), (2, 1, 5)], 2, 1, 5, 5, 0, 0, 0, 0,
   [⟨2, 1, 0, 6, [[hop 10 30, hop 10 30 0 1 0 1], [hop 3 12, hop 9 12 0 0 0 0 1], pair 1, [hop 9 0, hop 9 0 0 0 0 0 1 0 1]], [hop 10 30 3, hop 10 30 3 1 0 1]⟩,
    ⟨2, 1, 1, 7, [[hop 10 31, hop 10 31 0 1 0 1], pair 0, pair 3, [hop 9 1, hop 9 1 0 0 0 0 1 0 1]], [hop 10 31 3, hop 10 31 3 1 0 1]⟩,
    ⟨2, 1, 2, 14, [[hop 10 32, hop 10 32 0 1 0 1], pair 4, [hop 10 10 0 0 0 1, hop 10 10 0 1 0 2], [hop 9 2, hop 9 2 0 0 0 0 1 0 1]], pair 4 2⟩,
    ⟨2, 1, 3, 8, [[hop 10 33, hop 10 33 0 1 0 1], [hop 10 35, hop 10 35 0 1 0 1], pair 1, pair 5, [hop 9 3, hop 9 3 0 0 0 0 1 0 1]], [hop 10 33 4, hop 10 33 4 1 0 1]⟩,
    ⟨2, 1, 4, 13, [[hop 10 34, hop 10 34 0 1 0 1], [hop 10 36, hop 10 36 0 1 0 1], pair 2, pair 6, [hop 9 4, hop 9 4 0 0 0 0 1 0 1]], [hop 10 36 3, hop 10 36 3 1 0 1]⟩,
    ⟨2, 1, 5, 9, [[hop 10 35, hop 10 35 0 1 0 1], pair 3, pair 7, [hop 9 3, hop 9 3 0 0 0 0 1 0 1], [hop 9 5, hop 9 5 0 0 0 0 1 0 1], [hop 9 7, hop 9 7 0 0 0 0 1 0 1]], [hop 10 35 4, hop 10 35 4 1 0 1]⟩,
    ⟨2, 1, 6, 12, [[hop 10 36, hop 10 36 0 1 0 1], pair 4, pair 8, [hop 9 4, hop 9 4 0 0 0 0 1 0 1], [hop 9 6, hop 9 6 0 0 0 0 1 0 1], [hop 9 8, hop 9 8 0 0 0 0 1 0 1]], pair 8 2⟩,
    ⟨2, 1, 7, 9, [[hop 10 35, hop 10 35 0 1 0 1], [hop 10 37, hop 10 37 0 1 0 1], pair 5, pair 9, [hop 9 7, hop 9 7 0 0 0 0 1 0 1]], [hop 10 35 5, hop 10 35 5 1 0 1]⟩,
    ⟨2, 1, 8, 11, [[hop 10 36, hop 10 36 0 1 0 1], [hop 10 38, hop 10 38 0 1 0 1], pair 6, pair 9, [hop 9 8, hop 9 8 0 0 0 0 1 0 1]], pair 9 2⟩,
    ⟨2, 1, 9, 10, [[hop 10 39, hop 10 39 0 1 0 1], pair 7, pair 8, [hop 9 9, hop 9 9 0 0 0 0 1 0 1]], pair 7 3⟩]⟩,
  ⟨1, -2, 1, 0, 0, [(-1, -2, 0), (1, 2, 0), (-2, 1, 5)], -2, 1, 5, 5, 0, 0, 0, 0,
   [⟨-2, 1, 0, 6, [[hop 11 90, hop 11 90 0 1 0 1], [hop 6 12, hop 11 82 0 1], pair 1, [hop 10 0, hop 10 0 0 0 0 0 1 0 1]], [hop 6 12 2, hop 11 82 2 1]⟩,
    ⟨-2, 1, 1, 7, [[hop 11 91, hop 11 91 0 1 0 1], pair 0, pair 3, [hop 10 1, hop 10 1 0 0 0 0 1 0 1]], pair 0 2⟩,
    ⟨-2, 1, 2, 14, [[hop 11 92, hop 11 92 0 1 0 1], pair 4, [hop 10 10 0 0 0 0 0 0 1, hop 10 10 0 0 0 0 1 0 2], [hop 10 2, hop 10 2 0 0 0 0 1 0 1]], pair 4 2⟩,
    ⟨-2, 1, 3, 8, [[hop 11 93, hop 11 93 0 1 0 1], [hop 11 95, hop 11 95 0 1 0 1], pair 1, pair 5, [hop 10 3, hop 10 3 0 0 0 0 1 0 1]], pair 1 2⟩,
    ⟨-2, 1, 4, 13, [[hop 11 94, hop 11 94 0 1 0 1], [hop 11 96, hop 11 96 0 1 0 1], pair 2, pair 6, [hop 10 4, hop 10 4 0 0 0 0 1 0 1]], [hop 11 96 3, hop 11 96 3 1 0 1]⟩,
    ⟨-2, 1, 5, 8, [[hop 11 95, hop 11 95 0 1 0 1], pair 3, pair 7, [hop 10 3, hop 10 3 0 0 0 0 1 0 1], [hop 10 5, hop 10 5 0 0 0 0 1 0 1], [hop 10 7, hop 10 7 0 0 0 0 1 0 1]], [hop 10 3 1, hop 10 3 1 0 0 0 1 0 1]⟩,
    ⟨-2, 1, 6, 12, [[hop 11 96, hop 11 96 0 1 0 1], pair 4, pair 8, [hop 10 4, hop 10 4 0 0 0 0 1 0 1], [hop 10 6, hop 10 6 0 0 0 0 1 0 1], [hop 10 8, hop 10 8 0 0 0 0 1 0 1]], pair 8 2⟩,
    ⟨-2, 1, 7, 9, [[hop 11 95, hop 11 95 0 1 0 1], [hop 11 97, hop 11 97 0 1 0 1], pair 5, pair 9, [hop 10 7, hop 10 7 0 0 0 0 1 0 1]], pair 5 2⟩,
    ⟨-2, 1, 8, 11, [[hop 11 96, hop 11 96 0 1 0 1], [hop 11 98, hop 11 98 0 1 0 1], pair 6, pair 9, [hop 10 8, hop 10 8 0 0 0 0 1 0 1]], pair 9 2⟩,
    ⟨-2, 1, 9, 10, [[hop 11 99, hop 11 99 0 1 0 1], pair 7, pair 8, [hop 10 9, hop 10 9 0 0 0 0 1 0 1]], pair 7 3⟩]⟩,
  ⟨1, -10, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1)], -1, 0, 1, 10, 0, 0, 0, 0,
   [⟨-1, 0, 0, 5, [pair 10, [hop 7 2, hop 12 12 0 1], pair 1, [hop 0 0, .s 90 0]], pair 1 1⟩,
    ⟨-1, 0, 1, 4, [pair 11, pair 0, pair 3, [hop 0 1, .s 91 0]], pair 3 2⟩,
    ⟨-1, 0, 2, 4, [pair 12, pair 4, [hop 10 0, hop 11 10 0 0 0 0 1], [hop 0 2, .s 92 0]], pair 4 2⟩,
    ⟨-1, 0, 3, 3, [pair 13, pair 15, pair 1, pair 5, [hop 0 3, .s 93 0]], pair 5 1⟩,
    ⟨-1, 0, 4, 3, [pair 14, pair 16, pair 2, pair 6, [hop 0 4, .s 94 0]], pair 6 1⟩,
    ⟨-1, 0, 5, 2, [pair 15, pair 3, pair 7, [hop 0 3, .s 93 0], [hop 0 5, .s 95 0], [hop 0 7, .s 97 0]], [hop 0 7, .s 95 0]⟩,
    ⟨-1, 0, 6, 2, [pair 16, pair 4, pair 8, [hop 0 4, .s 94 0], [hop 0 6, .s 96 0], [hop 0 8, .s 98 0]], [hop 0 8, .s 96 0]⟩,
    ⟨-1, 0, 7, 2, [pair 15, pair 17, pair 5, pair 9, [hop 0 7, .s 97 0]], pair 9 1⟩,
    ⟨-1, 0, 8, 2, [pair 16, pair 18, pair 6, pair 9, [hop 0 8, .s 98 0]], pair 9 2⟩,
    ⟨-1, 0, 9, 1, [pair 19, pair 7, pair 8, [hop 0 9, .s 99 0]], [hop 0 9, .s 99 0]⟩,
    ⟨-2, 0, 0, 6, [pair 20, [hop 1 2, hop 12 2 0 1], pair 11, pair 0], pair 11 1⟩,
    ⟨-2, 0, 1, 5, ray [21, 10, 13, 1], pair 13 2⟩,
    ⟨-2, 0, 2, 5, [pair 22, pair 14, [hop 5 0, hop 11 0 0 0 0 0 1], pair 2], pair 14 2⟩,
    ⟨-2, 0, 3, 4, ray [23, 25, 11, 15, 3], pair 15 1⟩,
    ⟨-2, 0, 4, 4, ray [24, 26, 12, 16, 4], pair 16 1⟩,
    ⟨-2, 0, 5, 3, ray [25, 13, 17, 3, 5, 7], pair 5⟩,
    ⟨-2, 0, 6, 3, ray [26, 14, 18, 4, 6, 8], pair 6⟩,
    ⟨-2, 0, 7, 3, ray [25, 27, 15, 19, 7], pair 19 1⟩,
    ⟨-2, 0, 8, 3, ray [26, 28, 16, 19, 8], pair 19 2⟩,
    ⟨-2, 0, 9, 2, ray [29, 17, 18, 9], pair 9⟩,
    ⟨-3, 0, 0, 7, [pair 30, [hop 12 92, hop 12 92 0 1 0 1], pair 21, pair 10], pair 21 1⟩,
    ⟨-3, 0, 1, 6, ray [31, 20, 23, 11], pair 23 2⟩,
    ⟨-3, 0, 2, 6, [pair 32, pair 24, [hop 11 90, hop 11 90 0 0 0 0 1 0 1], pair 12], pair 24 2⟩,
    ⟨-3, 0, 3, 5, ray [33, 35, 21, 25, 13], pair 25 1⟩,
    ⟨-3, 0, 4, 5, ray [34, 36, 22, 26, 14], pair 26 1⟩,
    ⟨-3, 0, 5, 4, ray [35, 23, 27, 13, 15, 17], pair 15⟩,
    ⟨-3, 0, 6, 4, ray [36, 24, 28, 14, 16, 18], pair 16⟩,
    ⟨-3, 0, 7, 4, ray [35, 37, 25, 29, 17], pair 29 1⟩,
    ⟨-3, 0, 8, 4, ray [36, 38, 26, 29, 18], pair 29 2⟩,
    ⟨-3, 0, 9, 3, ray [39, 27, 28, 19], pair 19⟩,
    ⟨-4, 0, 0, 8, [pair 40, [hop 12 82, hop 12 82 0 1 0 1], pair 31, pair 20], pair 31 1⟩,
    ⟨-4, 0, 1, 7, ray [41, 30, 33, 21], pair 33 2⟩,
    ⟨-4, 0, 2, 7, [pair 42, pair 34, [hop 11 80, hop 11 80 0 0 0 0 1 0 1], pair 22], pair 34 2⟩,
    ⟨-4, 0, 3, 6, ray [43, 45, 31, 35, 23], pair 35 1⟩,
    ⟨-4, 0, 4, 6, ray [44, 46, 32, 36, 24], pair 36 1⟩,
    ⟨-4, 0, 5, 5, ray [45, 33, 37, 23, 25, 27], pair 25⟩,
    ⟨-4, 0, 6, 5, ray [46, 34, 38, 24, 26, 28], pair 26⟩,
    ⟨-4, 0, 7, 5, ray [45, 47, 35, 39, 27], pair 39 1⟩,
    ⟨-4, 0, 8, 5, ray [46, 48, 36, 39, 28], pair 39 2⟩,
    ⟨-4, 0, 9, 4, ray [49, 37, 38, 29], pair 29⟩,
    ⟨-5, 0, 0, 9, [pair 50, [hop 12 72, hop 12 72 0 1 0 1], pair 41, pair 30], pair 41 1⟩,
    ⟨-5, 0, 1, 8, ray [51, 40, 43, 31], pair 43 2⟩,
    ⟨-5, 0, 2, 8, [pair 52, pair 44, [hop 11 70, hop 11 70 0 0 0 0 1 0 1], pair 32], pair 44 2⟩,
    ⟨-5, 0, 3, 7, ray [53, 55, 41, 45, 33], pair 45 1⟩,
    ⟨-5, 0, 4, 7, ray [54, 56, 42, 46, 34], pair 46 1⟩,
    ⟨-5, 0, 5, 6, ray [55, 43, 47, 33, 35, 37], pair 35⟩,
    ⟨-5, 0, 6, 6, ray [56, 44, 48, 34, 36, 38], pair 36⟩,
    ⟨-5, 0, 7, 6, ray [55, 57, 45, 49, 37], pair 49 1⟩,
    ⟨-5, 0, 8, 6, ray [56, 58, 46, 49, 38], pair 49 2⟩,
    ⟨-5, 0, 9, 5, ray [59, 47, 48, 39], pair 39⟩,
    ⟨-6, 0, 0, 10, [pair 60, [hop 12 62, hop 12 62 0 1 0 1], pair 51, pair 40], pair 51 1⟩,
    ⟨-6, 0, 1, 9, ray [61, 50, 53, 41], pair 53 2⟩,
    ⟨-6, 0, 2, 9, [pair 62, pair 54, [hop 11 60, hop 11 60 0 0 0 0 1 0 1], pair 42], pair 54 2⟩,
    ⟨-6, 0, 3, 8, ray [63, 65, 51, 55, 43], pair 55 1⟩,
    ⟨-6, 0, 4, 8, ray [64, 66, 52, 56, 44], pair 56 1⟩,
    ⟨-6, 0, 5, 7, ray [65, 53, 57, 43, 45, 47], pair 45⟩,
    ⟨-6, 0, 6, 7, ray [66, 54, 58, 44, 46, 48], pair 46⟩,
    ⟨-6, 0, 7, 7, ray [65, 67, 55, 59, 47], pair 59 1⟩,
    ⟨-6, 0, 8, 7, ray [66, 68, 56, 59, 48], pair 59 2⟩,
    ⟨-6, 0, 9, 6, ray [69, 57, 58, 49], pair 49⟩,
    ⟨-7, 0, 0, 11, [pair 70, [hop 12 52, hop 12 52 0 1 0 1], pair 61, pair 50], pair 61 1⟩,
    ⟨-7, 0, 1, 10, ray [71, 60, 63, 51], pair 63 2⟩,
    ⟨-7, 0, 2, 10, [pair 72, pair 64, [hop 11 50, hop 11 50 0 0 0 0 1 0 1], pair 52], pair 64 2⟩,
    ⟨-7, 0, 3, 9, ray [73, 75, 61, 65, 53], pair 65 1⟩,
    ⟨-7, 0, 4, 9, ray [74, 76, 62, 66, 54], pair 66 1⟩,
    ⟨-7, 0, 5, 8, ray [75, 63, 67, 53, 55, 57], pair 55⟩,
    ⟨-7, 0, 6, 8, ray [76, 64, 68, 54, 56, 58], pair 56⟩,
    ⟨-7, 0, 7, 8, ray [75, 77, 65, 69, 57], pair 69 1⟩,
    ⟨-7, 0, 8, 8, ray [76, 78, 66, 69, 58], pair 69 2⟩,
    ⟨-7, 0, 9, 7, ray [79, 67, 68, 59], pair 59⟩,
    ⟨-8, 0, 0, 12, [pair 80, [hop 12 42, hop 12 42 0 1 0 1], pair 71, pair 60], pair 71 1⟩,
    ⟨-8, 0, 1, 11, ray [81, 70, 73, 61], pair 73 2⟩,
    ⟨-8, 0, 2, 11, [pair 82, pair 74, [hop 11 40, hop 11 40 0 0 0 0 1 0 1], pair 62], pair 74 2⟩,
    ⟨-8, 0, 3, 10, ray [83, 85, 71, 75, 63], pair 75 1⟩,
    ⟨-8, 0, 4, 10, ray [84, 86, 72, 76, 64], pair 76 1⟩,
    ⟨-8, 0, 5, 9, ray [85, 73, 77, 63, 65, 67], pair 65⟩,
    ⟨-8, 0, 6, 9, ray [86, 74, 78, 64, 66, 68], pair 66⟩,
    ⟨-8, 0, 7, 9, ray [85, 87, 75, 79, 67], pair 79 1⟩,
    ⟨-8, 0, 8, 9, ray [86, 88, 76, 79, 68], pair 79 2⟩,
    ⟨-8, 0, 9, 8, ray [89, 77, 78, 69], pair 69⟩,
    ⟨-9, 0, 0, 13, [pair 90, [hop 12 32, hop 12 32 0 1 0 1], pair 81, pair 70], pair 81 1⟩,
    ⟨-9, 0, 1, 12, ray [91, 80, 83, 71], pair 83 2⟩,
    ⟨-9, 0, 2, 12, [pair 92, pair 84, [hop 11 30, hop 11 30 0 0 0 0 1 0 1], pair 72], pair 84 2⟩,
    ⟨-9, 0, 3, 11, ray [93, 95, 81, 85, 73], pair 85 1⟩,
    ⟨-9, 0, 4, 11, ray [94, 96, 82, 86, 74], pair 86 1⟩,
    ⟨-9, 0, 5, 10, ray [95, 83, 87, 73, 75, 77], pair 75⟩,
    ⟨-9, 0, 6, 10, ray [96, 84, 88, 74, 76, 78], pair 76⟩,
    ⟨-9, 0, 7, 10, ray [95, 97, 85, 89, 77], pair 89 1⟩,
    ⟨-9, 0, 8, 10, ray [96, 98, 86, 89, 78], pair 89 2⟩,
    ⟨-9, 0, 9, 9, ray [99, 87, 88, 79], pair 79⟩,
    ⟨-10, 0, 0, 14, [pair 0, [hop 12 22, hop 12 22 0 1 0 1], pair 91, pair 80], pair 91 1⟩,
    ⟨-10, 0, 1, 13, ray [1, 90, 93, 81], pair 93 2⟩,
    ⟨-10, 0, 2, 13, [pair 2, pair 94, [hop 11 20, hop 11 20 0 0 0 0 1 0 1], pair 82], pair 94 2⟩,
    ⟨-10, 0, 3, 12, ray [3, 5, 91, 95, 83], pair 95 1⟩,
    ⟨-10, 0, 4, 12, ray [4, 6, 92, 96, 84], pair 96 1⟩,
    ⟨-10, 0, 5, 11, ray [5, 93, 97, 83, 85, 87], pair 85⟩,
    ⟨-10, 0, 6, 11, ray [6, 94, 98, 84, 86, 88], pair 86⟩,
    ⟨-10, 0, 7, 11, ray [5, 7, 95, 99, 87], pair 99 1⟩,
    ⟨-10, 0, 8, 11, ray [6, 8, 96, 99, 88], pair 99 2⟩,
    ⟨-10, 0, 9, 10, ray [9, 97, 98, 89], pair 89⟩]⟩,
  ⟨2, -2, -1, 2, -1, [(-1, -2, 1), (1, -2, 1)], -1, -2, 1, 4, 1, -2, 1, 4,
   [⟨-1, -1, 0, 15, [[hop 1 0, hop 1 0 0 1 0 1, .s 10 0, .s 10 0], quad 32, quad 1, quad 20], quad 1 1⟩,
    ⟨-1, -1, 1, 14, [[hop 1 1, hop 1 1 0 1 0 1, .s 11 0, .s 11 0], quad 0, quad 3, quad 21], quad 3 2⟩,
    ⟨-1, -1, 2, 6, [[hop 1 2, hop 1 2 0 1 0 1, .s 12 0, .s 12 0], quad 4, [hop 6 0, hop 12 90 0 0 0 0 1, .s 30 0, .s 30 0], quad 22], [hop 6 0 1, hop 12 90 1 0 0 0 1, .s 30 1, .s 30 1]⟩,
    ⟨-1, -1, 3, 13, [[hop 1 3, hop 1 3 0 1 0 1, .s 13 0, .s 13 0], [hop 1 5, hop 1 5 0 1 0 1, .s 15 0, .s 15 0], quad 1, quad 5, quad 23], [hop 1 5 3, hop 1 5 3 1 0 1, .s 15 3, .s 15 3]⟩,
    ⟨-1, -1, 4, 7, [[hop 1 4, hop 1 4 0 1 0 1, .s 14 0, .s 14 0], [hop 1 6, hop 1 6 0 1 0 1, .s 16 0, .s 16 0], quad 2, quad 6, quad 24], quad 2 1⟩,
    ⟨-1, -1, 5, 12, [[hop 1 5, hop 1 5 0 1 0 1, .s 15 0, .s 15 0], quad 3, quad 7, quad 23, quad 25, quad 27], quad 7 2⟩,
    ⟨-1, -1, 6, 8, [[hop 1 6, hop 1 6 0 1 0 1, .s 16 0, .s 16 0], quad 4, quad 8, quad 24, quad 26, quad 28], quad 4 3⟩,
    ⟨-1, -1, 7, 11, [[hop 1 5, hop 1 5 0 1 0 1, .s 15 0, .s 15 0], [hop 1 7, hop 1 7 0 1 0 1, .s 17 0, .s 17 0], quad 5, quad 9, quad 27], quad 9 1⟩,
    ⟨-1, -1, 8, 9, [[hop 1 6, hop 1 6 0 1 0 1, .s 16 0, .s 16 0], [hop 1 8, hop 1 8 0 1 0 1, .s 18 0, .s 18 0], quad 6, quad 9, quad 28], [hop 1 6 5, hop 1 6 5 1 0 1, .s 16 5, .s 16 5]⟩,
    ⟨-1, -1, 9, 10, [[hop 1 9, hop 1 9 0 1 0 1, .s 19 0, .s 19 0], quad 7, quad 8, quad 29], quad 8 3⟩,
    ⟨0, -2, 0, 25, cone [30, 22, 11, 0], quad 11 1⟩,
    ⟨0, -2, 1, 24, cone [31, 10, 13, 1], quad 13 2⟩,
    ⟨0, -2, 2, 16, cone [32, 14, 20, 2], quad 20 1⟩,
    ⟨0, -2, 3, 23, cone [33, 35, 11, 15, 3], quad 35 3⟩,
    ⟨0, -2, 4, 17, cone [34, 36, 12, 16, 4], quad 12 1⟩,
    ⟨0, -2, 5, 22, cone [35, 13, 17, 3, 5, 7], quad 17 2⟩,
    ⟨0, -2, 6, 18, cone [36, 14, 18, 4, 6, 8], quad 14 3⟩,
    ⟨0, -2, 7, 21, cone [35, 37, 15, 19, 7], quad 19 1⟩,
    ⟨0, -2, 8, 19, cone [36, 38, 16, 19, 8], quad 36 5⟩,
    ⟨0, -2, 9, 20, cone [39, 17, 18, 9], quad 18 3⟩,
    ⟨0, -1, 0, 15, cone [0, 12, 21, 30], quad 21 1⟩,
    ⟨0, -1, 1, 14, cone [1, 20, 23, 31], quad 23 2⟩,
    ⟨0, -1, 2, 6, [quad 2, quad 24, [hop 0 0, hop 1 0 0 1, hop 2 0 0 0 1, .s 10 0], quad 32], [hop 0 0 1, hop 1 0 1 1, hop 2 0 1 0 1, .s 10 1]⟩,
    ⟨0, -1, 3, 13, cone [3, 5, 21, 25, 33], quad 5 3⟩,
    ⟨0, -1, 4, 7, cone [4, 6, 22, 26, 34], quad 22 1⟩,
    ⟨0, -1, 5, 12, cone [5, 23, 27, 33, 35, 37], quad 27 2⟩,
    ⟨0, -1, 6, 8, cone [6, 24, 28, 34, 36, 38], quad 24 3⟩,
    ⟨0, -1, 7, 11, cone [5, 7, 25, 29, 37], quad 29 1⟩,
    ⟨0, -1, 8, 9, cone [6, 8, 26, 29, 38], quad 6 5⟩,
    ⟨0, -1, 9, 10, cone [9, 27, 28, 39], quad 28 3⟩,
    ⟨1, -1, 0, 15, [quad 20, quad 2, quad 31, [hop 2 0, .s 10 0, hop 2 0 0 0 1 1, .s 10 0]], quad 31 1⟩,
    ⟨1, -1, 1, 14, [quad 21, quad 30, quad 33, [hop 2 1, .s 11 0, hop 2 1 0 0 1 1, .s 11 0]], quad 33 2⟩,
    ⟨1, -1, 2, 6, [quad 22, quad 34, [hop 3 0, .s 0 0, hop 8 0 0 0 1, .s 0 0], [hop 2 2, .s 12 0, hop 2 2 0 0 1 1, .s 12 0]], [hop 3 0 1, .s 0 1, hop 8 0 1 0 1, .s 0 1]⟩,
    ⟨1, -1, 3, 13, [quad 23, quad 25, quad 31, quad 35, [hop 2 3, .s 13 0, hop 2 3 0 0 1 1, .s 13 0]], quad 25 3⟩,
    ⟨1, -1, 4, 7, [quad 24, quad 26, quad 32, quad 36, [hop 2 4, .s 14 0, hop 2 4 0 0 1 1, .s 14 0]], quad 32 1⟩,
    ⟨1, -1, 5, 12, [quad 25, quad 33, quad 37, [hop 2 3, .s 13 0, hop 2 3 0 0 1 1, .s 13 0], [hop 2 5, .s 15 0, hop 2 5 0 0 1 1, .s 15 0], [hop 2 7, .s 17 0, hop 2 7 0 0 1 1, .s 17 0]], quad 37 2⟩,
    ⟨1, -1, 6, 8, [quad 26, quad 34, quad 38, [hop 2 4, .s 14 0, hop 2 4 0 0 1 1, .s 14 0], [hop 2 6, .s 16 0, hop 2 6 0 0 1 1, .s 16 0], [hop 2 8, .s 18 0, hop 2 8 0 0 1 1, .s 18 0]], quad 34 3⟩,
    ⟨1, -1, 7, 11, [quad 25, quad 27, quad 35, quad 39, [hop 2 7, .s 17 0, hop 2 7 0 0 1 1, .s 17 0]], quad 39 1⟩,
    ⟨1, -1, 8, 9, [quad 26, quad 28, quad 36, quad 39, [hop 2 8, .s 18 0, hop 2 8 0 0 1 1, .s 18 0]], quad 26 5⟩,
    ⟨1, -1, 9, 10, [quad 29, quad 37, quad 38, [hop 2 9, .s 19 0, hop 2 9 0 0 1 1, .s 19 0]], quad 38 3⟩]⟩,
  ⟨2, 2, -1, 10, 0, [(0, -10, 1), (1, 2, 1)], 0, -10, 1, 10, 1, 2, 1, 10,
   [⟨3, -1, 0, 15, [[hop 2 0, hop 2 0 0 1 0 1, .s 90 0, .s 90 0], [hop 7 32 0 0 0 0 0 0 1, hop 7 32 0 0 0 0 1 0 2, .s 82 0, .s 82 0], quad 1, quad 10], [.s 1 1, .s 1 1, .s 90 3, .s 90 3]⟩,
    ⟨3, -1, 1, 14, [[hop 2 1, hop 2 1 0 1 0 1, .s 91 0, .s 91 0], quad 0, quad 3, quad 11], [.s 3 2, .s 3 2, .s 91 3, .s 91 3]⟩,
    ⟨3, -1, 2, 8, [[hop 2 2, hop 2 2 0 1 0 1, .s 92 0, .s 92 0], quad 4, [hop 3 20, .s 20 0, hop 3 20 0 0 1 1, .s 20 0], quad 12], [hop 2 2 3, hop 2 2 3 1 0 1, .s 92 3, .s 92 3]⟩,
    ⟨3, -1, 3, 13, [[hop 2 3, hop 2 3 0 1 0 1, .s 93 0, .s 93 0], [hop 2 5, hop 2 5 0 1 0 1, .s 95 0, .s 95 0], quad 1, quad 5, quad 13], [hop 2 5 3, hop 2 5 3 1 0 1, .s 93 4, .s 93 4]⟩,
    ⟨3, -1, 4, 9, [[hop 2 4, hop 2 4 0 1 0 1, .s 94 0, .s 94 0], [hop 2 6, hop 2 6 0 1 0 1, .s 96 0, .s 96 0], quad 2, quad 6, quad 14], [hop 2 4 4, hop 2 4 4 1 0 1, .s 94 4, .s 94 4]⟩,
    ⟨3, -1, 5, 13, [[hop 2 5, hop 2 5 0 1 0 1, .s 95 0, .s 95 0], quad 3, quad 7, quad 13, quad 15, quad 17], [hop 2 5 4, hop 2 5 4 1 0 1, .s 95 4, .s 95 4]⟩,
    ⟨3, -1, 6, 10, [[hop 2 6, hop 2 6 0 1 0 1, .s 96 0, .s 96 0], quad 4, quad 8, quad 14, quad 16, quad 18], [hop 2 6 4, hop 2 6 4 1 0 1, .s 96 4, .s 96 4]⟩,
    ⟨3, -1, 7, 12, [[hop 2 5, hop 2 5 0 1 0 1, .s 95 0, .s 95 0], [hop 2 7, hop 2 7 0 1 0 1, .s 97 0, .s 97 0], quad 5, quad 9, quad 17], [hop 2 7 4, hop 2 7 4 1 0 1, .s 97 4, .s 97 4]⟩,
    ⟨3, -1, 8, 10, [[hop 2 6, hop 2 6 0 1 0 1, .s 96 0, .s 96 0], [hop 2 8, hop 2 8 0 1 0 1, .s 98 0, .s 98 0], quad 6, quad 9, quad 18], [hop 2 6 5, hop 2 6 5 1 0 1, .s 96 5, .s 96 5]⟩,
    ⟨3, -1, 9, 11, [[hop 2 9, hop 2 9 0 1 0 1, .s 99 0, .s 99 0], quad 7, quad 8, quad 19], [hop 2 9 3, hop 2 9 3 1 0 1, .s 99 3, .s 99 3]⟩,
    ⟨4, -1, 0, 16, [quad 0, [hop 2 2 0 0 0 1, hop 2 2 0 1 0 2, .s 92 0, .s 92 0], quad 11, quad 20], quad 0 3⟩,
    ⟨4, -1, 1, 15, cone [1, 10, 13, 21], quad 1 3⟩,
    ⟨4, -1, 2, 9, [quad 2, quad 14, [hop 3 30, .s 30 0, hop 3 30 0 0 1 1, .s 30 0], quad 22], quad 2 3⟩,
    ⟨4, -1, 3, 14, cone [3, 5, 11, 15, 23], quad 3 4⟩,
    ⟨4, -1, 4, 10, cone [4, 6, 12, 16, 24], quad 4 4⟩,
    ⟨4, -1, 5, 14, cone [5, 13, 17, 23, 25, 27], quad 5 4⟩,
    ⟨4, -1, 6, 11, cone [6, 14, 18, 24, 26, 28], quad 6 4⟩,
    ⟨4, -1, 7, 13, cone [5, 7, 15, 19, 27], quad 7 4⟩,
    ⟨4, -1, 8, 11, cone [6, 8, 16, 19, 28], quad 6 5⟩,
    ⟨4, -1, 9, 12, cone [9, 17, 18, 29], quad 9 3⟩,
    ⟨5, -1, 0, 17, cone [10, 2, 21, 30], quad 10 3⟩,
    ⟨5, -1, 1, 16, cone [11, 20, 23, 31], quad 11 3⟩,
    ⟨5, -1, 2, 10, [quad 12, quad 24, [hop 3 40, .s 40 0, hop 3 40 0 0 1 1, .s 40 0], quad 32], quad 12 3⟩,
    ⟨5, -1, 3, 15, cone [13, 15, 21, 25, 33], quad 13 4⟩,
    ⟨5, -1, 4, 11, cone [14, 16, 22, 26, 34], quad 14 4⟩,
    ⟨5, -1, 5, 15, cone [15, 23, 27, 33, 35, 37], quad 15 4⟩,
    ⟨5, -1, 6, 12, cone [16, 24, 28, 34, 36, 38], quad 16 4⟩,
    ⟨5, -1, 7, 14, cone [15, 17, 25, 29, 37], quad 17 4⟩,
    ⟨5, -1, 8, 12, cone [16, 18, 26, 29, 38], quad 16 5⟩,
    ⟨5, -1, 9, 13, cone [19, 27, 28, 39], quad 19 3⟩,
    ⟨6, -1, 0, 18, cone [20, 12, 31, 40], quad 20 3⟩,
    ⟨6, -1, 1, 17, cone [21, 30, 33, 41], quad 21 3⟩,
    ⟨6, -1, 2, 11, [quad 22, quad 34, [hop 3 50, .s 50 0, hop 3 50 0 0 1 1, .s 50 0], quad 42], quad 22 3⟩,
    ⟨6, -1, 3, 16, cone [23, 25, 31, 35, 43], quad 23 4⟩,
    ⟨6, -1, 4, 12, cone [24, 26, 32, 36, 44], quad 24 4⟩,
    ⟨6, -1, 5, 16, cone [25, 33, 37, 43, 45, 47], quad 25 4⟩,
    ⟨6, -1, 6, 13, cone [26, 34, 38, 44, 46, 48], quad 26 4⟩,
    ⟨6, -1, 7, 15, cone [25, 27, 35, 39, 47], quad 27 4⟩,
    ⟨6, -1, 8, 13, cone [26, 28, 36, 39, 48], quad 26 5⟩,
    ⟨6, -1, 9, 14, cone [29, 37, 38, 49], quad 29 3⟩,
    ⟨7, -1, 0, 19, cone [30, 22, 41, 50], quad 30 3⟩,
    ⟨7, -1, 1, 18, cone [31, 40, 43, 51], quad 31 3⟩,
    ⟨7, -1, 2, 12, [quad 32, quad 44, [hop 3 60, .s 60 0, hop 3 60 0 0 1 1, .s 60 0], quad 52], quad 32 3⟩,
    ⟨7, -1, 3, 17, cone [33, 35, 41, 45, 53], quad 33 4⟩,
    ⟨7, -1, 4, 13, cone [34, 36, 42, 46, 54], quad 34 4⟩,
    ⟨7, -1, 5, 17, cone [35, 43, 47, 53, 55, 57], quad 35 4⟩,
    ⟨7, -1, 6, 14, cone [36, 44, 48, 54, 56, 58], quad 36 4⟩,
    ⟨7, -1, 7, 16, cone [35, 37, 45, 49, 57], quad 37 4⟩,
    ⟨7, -1, 8, 14, cone [36, 38, 46, 49, 58], quad 36 5⟩,
    ⟨7, -1, 9, 15, cone [39, 47, 48, 59], quad 39 3⟩,
    ⟨8, -1, 0, 20, cone [40, 32, 51, 60], quad 40 3⟩,
    ⟨8, -1, 1, 19, cone [41, 50, 53, 61], quad 41 3⟩,
    ⟨8, -1, 2, 13, [quad 42, quad 54, [hop 3 70, .s 70 0, hop 3 70 0 0 1 1, .s 70 0], quad 62], quad 42 3⟩,
    ⟨8, -1, 3, 18, cone [43, 45, 51, 55, 63], quad 43 4⟩,
    ⟨8, -1, 4, 14, cone [44, 46, 52, 56, 64], quad 44 4⟩,
    ⟨8, -1, 5, 18, cone [45, 53, 57, 63, 65, 67], quad 45 4⟩,
    ⟨8, -1, 6, 15, cone [46, 54, 58, 64, 66, 68], quad 46 4⟩,
    ⟨8, -1, 7, 17, cone [45, 47, 55, 59, 67], quad 47 4⟩,
    ⟨8, -1, 8, 15, cone [46, 48, 56, 59, 68], quad 46 5⟩,
    ⟨8, -1, 9, 16, cone [49, 57, 58, 69], quad 49 3⟩,
    ⟨9, -1, 0, 21, cone [50, 42, 61, 70], quad 50 3⟩,
    ⟨9, -1, 1, 20, cone [51, 60, 63, 71], quad 51 3⟩,
    ⟨9, -1, 2, 14, [quad 52, quad 64, [hop 3 80, .s 80 0, hop 3 80 0 0 1 1, .s 80 0], quad 72], quad 52 3⟩,
    ⟨9, -1, 3, 19, cone [53, 55, 61, 65, 73], quad 53 4⟩,
    ⟨9, -1, 4, 15, cone [54, 56, 62, 66, 74], quad 54 4⟩,
    ⟨9, -1, 5, 19, cone [55, 63, 67, 73, 75, 77], quad 55 4⟩,
    ⟨9, -1, 6, 16, cone [56, 64, 68, 74, 76, 78], quad 56 4⟩,
    ⟨9, -1, 7, 18, cone [55, 57, 65, 69, 77], quad 57 4⟩,
    ⟨9, -1, 8, 16, cone [56, 58, 66, 69, 78], quad 56 5⟩,
    ⟨9, -1, 9, 17, cone [59, 67, 68, 79], quad 59 3⟩,
    ⟨10, -1, 0, 22, cone [60, 52, 71, 80], quad 60 3⟩,
    ⟨10, -1, 1, 21, cone [61, 70, 73, 81], quad 61 3⟩,
    ⟨10, -1, 2, 15, [quad 62, quad 74, [hop 3 90, .s 90 0, hop 3 90 0 0 1 1, .s 90 0], quad 82], quad 62 3⟩,
    ⟨10, -1, 3, 20, cone [63, 65, 71, 75, 83], quad 63 4⟩,
    ⟨10, -1, 4, 16, cone [64, 66, 72, 76, 84], quad 64 4⟩,
    ⟨10, -1, 5, 20, cone [65, 73, 77, 83, 85, 87], quad 65 4⟩,
    ⟨10, -1, 6, 17, cone [66, 74, 78, 84, 86, 88], quad 66 4⟩,
    ⟨10, -1, 7, 19, cone [65, 67, 75, 79, 87], quad 67 4⟩,
    ⟨10, -1, 8, 17, cone [66, 68, 76, 79, 88], quad 66 5⟩,
    ⟨10, -1, 9, 18, cone [69, 77, 78, 89], quad 69 3⟩,
    ⟨11, -1, 0, 23, cone [70, 62, 81, 90], quad 70 3⟩,
    ⟨11, -1, 1, 22, cone [71, 80, 83, 91], quad 71 3⟩,
    ⟨11, -1, 2, 16, [quad 72, quad 84, [hop 3 0 0 0 0 1, .s 0 0, hop 3 0 0 0 1 2, .s 0 0], quad 92], quad 72 3⟩,
    ⟨11, -1, 3, 21, cone [73, 75, 81, 85, 93], quad 73 4⟩,
    ⟨11, -1, 4, 17, cone [74, 76, 82, 86, 94], quad 74 4⟩,
    ⟨11, -1, 5, 21, cone [75, 83, 87, 93, 95, 97], quad 75 4⟩,
    ⟨11, -1, 6, 18, cone [76, 84, 88, 94, 96, 98], quad 76 4⟩,
    ⟨11, -1, 7, 20, cone [75, 77, 85, 89, 97], quad 77 4⟩,
    ⟨11, -1, 8, 18, cone [76, 78, 86, 89, 98], quad 76 5⟩,
    ⟨11, -1, 9, 19, cone [79, 87, 88, 99], quad 79 3⟩,
    ⟨12, -1, 0, 24, cone [80, 72, 91, 0], quad 80 3⟩,
    ⟨12, -1, 1, 23, cone [81, 90, 93, 1], quad 81 3⟩,
    ⟨12, -1, 2, 17, [quad 82, quad 94, [hop 3 10 0 0 0 1, .s 10 0, hop 3 10 0 0 1 2, .s 10 0], quad 2], quad 82 3⟩,
    ⟨12, -1, 3, 22, cone [83, 85, 91, 95, 3], quad 83 4⟩,
    ⟨12, -1, 4, 18, cone [84, 86, 92, 96, 4], quad 84 4⟩,
    ⟨12, -1, 5, 22, cone [85, 93, 97, 3, 5, 7], quad 85 4⟩,
    ⟨12, -1, 6, 19, cone [86, 94, 98, 4, 6, 8], quad 86 4⟩,
    ⟨12, -1, 7, 21, cone [85, 87, 95, 99, 7], quad 87 4⟩,
    ⟨12, -1, 8, 19, cone [86, 88, 96, 99, 8], quad 86 5⟩,
    ⟨12, -1, 9, 20, cone [89, 97, 98, 9], quad 89 3⟩]⟩,
  ⟨2, 10, 0, 2, 1, [(1, -2, 1), (0, 10, 1)], 1, -2, 1, 10, 0, 10, 1, 10,
   [⟨3, 1, 0, 7, [[hop 4 0, .s 90 0, hop 4 0 0 0 1 1, .s 90 0], [hop 3 22, hop 3 22 0 1 0 1, .s 22 0, .s 22 0], quad 1, quad 10], [hop 4 0 3, .s 90 3, hop 4 0 3 0 1 1, .s 90 3]⟩,
    ⟨3, 1, 1, 8, [[hop 4 1, .s 91 0, hop 4 1 0 0 1 1, .s 91 0], quad 0, quad 3, quad 11], [hop 4 1 3, .s 91 3, hop 4 1 3 0 1 1, .s 91 3]⟩,
    ⟨3, 1, 2, 14, [[hop 4 2, .s 92 0, hop 4 2 0 0 1 1, .s 92 0], quad 4, [hop 10 30 0 0 0 1, .s 80 0, hop 10 30 0 0 1 2, .s 80 0], quad 12], [.s 4 2, .s 92 3, .s 4 2, .s 92 3]⟩,
    ⟨3, 1, 3, 9, [[hop 4 3, .s 93 0, hop 4 3 0 0 1 1, .s 93 0], [hop 4 5, .s 95 0, hop 4 5 0 0 1 1, .s 95 0], quad 1, quad 5, quad 13], [hop 4 3 4, .s 93 4, hop 4 3 4 0 1 1, .s 93 4]⟩,
    ⟨3, 1, 4, 13, [[hop 4 4, .s 94 0, hop 4 4 0 0 1 1, .s 94 0], [hop 4 6, .s 96 0, hop 4 6 0 0 1 1, .s 96 0], quad 2, quad 6, quad 14], [hop 4 6 3, .s 94 4, hop 4 6 3 0 1 1, .s 94 4]⟩,
    ⟨3, 1, 5, 10, [[hop 4 5, .s 95 0, hop 4 5 0 0 1 1, .s 95 0], quad 3, quad 7, quad 13, quad 15, quad 17], [hop 4 5 4, .s 95 4, hop 4 5 4 0 1 1, .s 95 4]⟩,
    ⟨3, 1, 6, 13, [[hop 4 6, .s 96 0, hop 4 6 0 0 1 1, .s 96 0], quad 4, quad 8, quad 14, quad 16, quad 18], [hop 4 6 4, .s 96 4, hop 4 6 4 0 1 1, .s 96 4]⟩,
    ⟨3, 1, 7, 10, [[hop 4 5, .s 95 0, hop 4 5 0 0 1 1, .s 95 0], [hop 4 7, .s 97 0, hop 4 7 0 0 1 1, .s 97 0], quad 5, quad 9, quad 17], [hop 4 5 5, .s 95 5, hop 4 5 5 0 1 1, .s 95 5]⟩,
    ⟨3, 1, 8, 12, [[hop 4 6, .s 96 0, hop 4 6 0 0 1 1, .s 96 0], [hop 4 8, .s 98 0, hop 4 8 0 0 1 1, .s 98 0], quad 6, quad 9, quad 18], [hop 4 8 4, .s 98 4, hop 4 8 4 0 1 1, .s 98 4]⟩,
    ⟨3, 1, 9, 11, [[hop 4 9, .s 99 0, hop 4 9 0 0 1 1, .s 99 0], quad 7, quad 8, quad 19], [hop 4 9 3, .s 99 3, hop 4 9 3 0 1 1, .s 99 3]⟩,
    ⟨4, 1, 0, 8, [quad 0, [hop 3 32, hop 3 32 0 1 0 1, .s 32 0, .s 32 0], quad 11, quad 20], quad 0 3⟩,
    ⟨4, 1, 1, 9, cone [1, 10, 13, 21], quad 1 3⟩,
    ⟨4, 1, 2, 15, [quad 2, quad 14, [hop 4 0 0 0 0 1, .s 90 0, hop 4 0 0 0 1 2, .s 90 0], quad 22], quad 2 3⟩,
    ⟨4, 1, 3, 10, cone [3, 5, 11, 15, 23], quad 3 4⟩,
    ⟨4, 1, 4, 14, cone [4, 6, 12, 16, 24], quad 4 4⟩,
    ⟨4, 1, 5, 11, cone [5, 13, 17, 23, 25, 27], quad 5 4⟩,
    ⟨4, 1, 6, 14, cone [6, 14, 18, 24, 26, 28], quad 6 4⟩,
    ⟨4, 1, 7, 11, cone [5, 7, 15, 19, 27], quad 5 5⟩,
    ⟨4, 1, 8, 13, cone [6, 8, 16, 19, 28], quad 8 4⟩,
    ⟨4, 1, 9, 12, cone [9, 17, 18, 29], quad 9 3⟩,
    ⟨5, 1, 0, 9, [quad 10, [hop 3 42, hop 3 42 0 1 0 1, .s 42 0, .s 42 0], quad 21, quad 30], quad 10 3⟩,
    ⟨5, 1, 1, 10, cone [11, 20, 23, 31], quad 11 3⟩,
    ⟨5, 1, 2, 16, cone [12, 24, 0, 32], quad 12 3⟩,
    ⟨5, 1, 3, 11, cone [13, 15, 21, 25, 33], quad 13 4⟩,
    ⟨5, 1, 4, 15, cone [14, 16, 22, 26, 34], quad 14 4⟩,
    ⟨5, 1, 5, 12, cone [15, 23, 27, 33, 35, 37], quad 15 4⟩,
    ⟨5, 1, 6, 15, cone [16, 24, 28, 34, 36, 38], quad 16 4⟩,
    ⟨5, 1, 7, 12, cone [15, 17, 25, 29, 37], quad 15 5⟩,
    ⟨5, 1, 8, 14, cone [16, 18, 26, 29, 38], quad 18 4⟩,
    ⟨5, 1, 9, 13, cone [19, 27, 28, 39], quad 19 3⟩,
    ⟨6, 1, 0, 10, [quad 20, [hop 3 52, hop 3 52 0 1 0 1, .s 52 0, .s 52 0], quad 31, quad 40], quad 20 3⟩,
    ⟨6, 1, 1, 11, cone [21, 30, 33, 41], quad 21 3⟩,
    ⟨6, 1, 2, 17, cone [22, 34, 10, 42], quad 22 3⟩,
    ⟨6, 1, 3, 12, cone [23, 25, 31, 35, 43], quad 23 4⟩,
    ⟨6, 1, 4, 16, cone [24, 26, 32, 36, 44], quad 24 4⟩,
    ⟨6, 1, 5, 13, cone [25, 33, 37, 43, 45, 47], quad 25 4⟩,
    ⟨6, 1, 6, 16, cone [26, 34, 38, 44, 46, 48], quad 26 4⟩,
    ⟨6, 1, 7, 13, cone [25, 27, 35, 39, 47], quad 25 5⟩,
    ⟨6, 1, 8, 15, cone [26, 28, 36, 39, 48], quad 28 4⟩,
    ⟨6, 1, 9, 14, cone [29, 37, 38, 49], quad 29 3⟩,
    ⟨7, 1, 0, 11, [quad 30, [hop 3 62, hop 3 62 0 1 0 1, .s 62 0, .s 62 0], quad 41, quad 50], quad 30 3⟩,
    ⟨7, 1, 1, 12, cone [31, 40, 43, 51], quad 31 3⟩,
    ⟨7, 1, 2, 18, cone [32, 44, 20, 52], quad 32 3⟩,
    ⟨7, 1, 3, 13, cone [33, 35, 41, 45, 53], quad 33 4⟩,
    ⟨7, 1, 4, 17, cone [34, 36, 42, 46, 54], quad 34 4⟩,
    ⟨7, 1, 5, 14, cone [35, 43, 47, 53, 55, 57], quad 35 4⟩,
    ⟨7, 1, 6, 17, cone [36, 44, 48, 54, 56, 58], quad 36 4⟩,
    ⟨7, 1, 7, 14, cone [35, 37, 45, 49, 57], quad 35 5⟩,
    ⟨7, 1, 8, 16, cone [36, 38, 46, 49, 58], quad 38 4⟩,
    ⟨7, 1, 9, 15, cone [39, 47, 48, 59], quad 39 3⟩,
    ⟨8, 1, 0, 12, [quad 40, [hop 3 72, hop 3 72 0 1 0 1, .s 72 0, .s 72 0], quad 51, quad 60], quad 40 3⟩,
    ⟨8, 1, 1, 13, cone [41, 50, 53, 61], quad 41 3⟩,
    ⟨8, 1, 2, 19, cone [42, 54, 30, 62], quad 42 3⟩,
    ⟨8, 1, 3, 14, cone [43, 45, 51, 55, 63], quad 43 4⟩,
    ⟨8, 1, 4, 18, cone [44, 46, 52, 56, 64], quad 44 4⟩,
    ⟨8, 1, 5, 15, cone [45, 53, 57, 63, 65, 67], quad 45 4⟩,
    ⟨8, 1, 6, 18, cone [46, 54, 58, 64, 66, 68], quad 46 4⟩,
    ⟨8, 1, 7, 15, cone [45, 47, 55, 59, 67], quad 45 5⟩,
    ⟨8, 1, 8, 17, cone [46, 48, 56, 59, 68], quad 48 4⟩,
    ⟨8, 1, 9, 16, cone [49, 57, 58, 69], quad 49 3⟩,
    ⟨9, 1, 0, 13, [quad 50, [hop 3 82, hop 3 82 0 1 0 1, .s 82 0, .s 82 0], quad 61, quad 70], quad 50 3⟩,
    ⟨9, 1, 1, 14, cone [51, 60, 63, 71], quad 51 3⟩,
    ⟨9, 1, 2, 20, cone [52, 64, 40, 72], quad 52 3⟩,
    ⟨9, 1, 3, 15, cone [53, 55, 61, 65, 73], quad 53 4⟩,
    ⟨9, 1, 4, 19, cone [54, 56, 62, 66, 74], quad 54 4⟩,
    ⟨9, 1, 5, 16, cone [55, 63, 67, 73, 75, 77], quad 55 4⟩,
    ⟨9, 1, 6, 19, cone [56, 64, 68, 74, 76, 78], quad 56 4⟩,
    ⟨9, 1, 7, 16, cone [55, 57, 65, 69, 77], quad 55 5⟩,
    ⟨9, 1, 8, 18, cone [56, 58, 66, 69, 78], quad 58 4⟩,
    ⟨9, 1, 9, 17, cone [59, 67, 68, 79], quad 59 3⟩,
    ⟨10, 1, 0, 14, [quad 60, [hop 3 92, hop 3 92 0 1 0 1, .s 92 0, .s 92 0], quad 71, quad 80], quad 60 3⟩,
    ⟨10, 1, 1, 15, cone [61, 70, 73, 81], quad 61 3⟩,
    ⟨10, 1, 2, 21, cone [62, 74, 50, 82], quad 62 3⟩,
    ⟨10, 1, 3, 16, cone [63, 65, 71, 75, 83], quad 63 4⟩,
    ⟨10, 1, 4, 20, cone [64, 66, 72, 76, 84], quad 64 4⟩,
    ⟨10, 1, 5, 17, cone [65, 73, 77, 83, 85, 87], quad 65 4⟩,
    ⟨10, 1, 6, 20, cone [66, 74, 78, 84, 86, 88], quad 66 4⟩,
    ⟨10, 1, 7, 17, cone [65, 67, 75, 79, 87], quad 65 5⟩,
    ⟨10, 1, 8, 19, cone [66, 68, 76, 79, 88], quad 68 4⟩,
    ⟨10, 1, 9, 18, cone [69, 77, 78, 89], quad 69 3⟩,
    ⟨11, 1, 0, 15, [quad 70, [hop 3 2 0 0 0 1, hop 3 2 0 1 0 2, .s 2 0, .s 2 0], quad 81, quad 90], quad 70 3⟩,
    ⟨11, 1, 1, 16, cone [71, 80, 83, 91], quad 71 3⟩,
    ⟨11, 1, 2, 22, cone [72, 84, 60, 92], quad 72 3⟩,
    ⟨11, 1, 3, 17, cone [73, 75, 81, 85, 93], quad 73 4⟩,
    ⟨11, 1, 4, 21, cone [74, 76, 82, 86, 94], quad 74 4⟩,
    ⟨11, 1, 5, 18, cone [75, 83, 87, 93, 95, 97], quad 75 4⟩,
    ⟨11, 1, 6, 21, cone [76, 84, 88, 94, 96, 98], quad 76 4⟩,
    ⟨11, 1, 7, 18, cone [75, 77, 85, 89, 97], quad 75 5⟩,
    ⟨11, 1, 8, 20, cone [76, 78, 86, 89, 98], quad 78 4⟩,
    ⟨11, 1, 9, 19, cone [79, 87, 88, 99], quad 79 3⟩,
    ⟨12, 1, 0, 16, [quad 80, [hop 3 12 0 0 0 1, hop 3 12 0 1 0 2, .s 12 0, .s 12 0], quad 91, quad 0], quad 80 3⟩,
    ⟨12, 1, 1, 17, cone [81, 90, 93, 1], quad 81 3⟩,
    ⟨12, 1, 2, 23, cone [82, 94, 70, 2], quad 82 3⟩,
    ⟨12, 1, 3, 18, cone [83, 85, 91, 95, 3], quad 83 4⟩,
    ⟨12, 1, 4, 22, cone [84, 86, 92, 96, 4], quad 84 4⟩,
    ⟨12, 1, 5, 19, cone [85, 93, 97, 3, 5, 7], quad 85 4⟩,
    ⟨12, 1, 6, 22, cone [86, 94, 98, 4, 6, 8], quad 86 4⟩,
    ⟨12, 1, 7, 19, cone [85, 87, 95, 99, 7], quad 85 5⟩,
    ⟨12, 1, 8, 21, cone [86, 88, 96, 99, 8], quad 88 4⟩,
    ⟨12, 1, 9, 20, cone [89, 97, 98, 9], quad 89 3⟩]⟩,
  ⟨2, 2, 1, -2, 1, [(1, 2, 1), (-1, 2, 1)], 1, 2, 1, 4, -1, 2, 1, 4,
   [⟨-1, 1, 0, 5, [[hop 5 0, .s 20 0, hop 5 0 0 0 1 1, .s 20 0], [hop 6 2, .s 32 0, hop 11 92 0 0 1, .s 32 0], quad 1, quad 10], [hop 6 2 2, .s 32 2, hop 11 92 2 0 1, .s 32 2]⟩,
    ⟨-1, 1, 1, 6, [[hop 5 1, .s 21 0, hop 5 1 0 0 1 1, .s 21 0], quad 0, quad 3, quad 11], quad 0 2⟩,
    ⟨-1, 1, 2, 14, [[hop 5 2, .s 22 0, hop 5 2 0 0 1 1, .s 22 0], quad 4, quad 30, quad 12], quad 4 2⟩,
    ⟨-1, 1, 3, 7, [[hop 5 3, .s 23 0, hop 5 3 0 0 1 1, .s 23 0], [hop 5 5, .s 25 0, hop 5 5 0 0 1 1, .s 25 0], quad 1, quad 5, quad 13], quad 1 2⟩,
    ⟨-1, 1, 4, 13, [[hop 5 4, .s 24 0, hop 5 4 0 0 1 1, .s 24 0], [hop 5 6, .s 26 0, hop 5 6 0 0 1 1, .s 26 0], quad 2, quad 6, quad 14], [hop 5 6 3, .s 26 3, hop 5 6 3 0 1 1, .s 26 3]⟩,
    ⟨-1, 1, 5, 8, [[hop 5 5, .s 25 0, hop 5 5 0 0 1 1, .s 25 0], quad 3, quad 7, quad 13, quad 15, quad 17], quad 3 3⟩,
    ⟨-1, 1, 6, 12, [[hop 5 6, .s 26 0, hop 5 6 0 0 1 1, .s 26 0], quad 4, quad 8, quad 14, quad 16, quad 18], quad 8 2⟩,
    ⟨-1, 1, 7, 9, [[hop 5 5, .s 25 0, hop 5 5 0 0 1 1, .s 25 0], [hop 5 7, .s 27 0, hop 5 7 0 0 1 1, .s 27 0], quad 5, quad 9, quad 17], [hop 5 5 5, .s 25 5, hop 5 5 5 0 1 1, .s 25 5]⟩,
    ⟨-1, 1, 8, 11, [[hop 5 6, .s 26 0, hop 5 6 0 0 1 1, .s 26 0], [hop 5 8, .s 28 0, hop 5 8 0 0 1 1, .s 28 0], quad 6, quad 9, quad 18], quad 9 2⟩,
    ⟨-1, 1, 9, 10, [[hop 5 9, .s 29 0, hop 5 9 0 0 1 1, .s 29 0], quad 7, quad 8, quad 19], quad 7 3⟩,
    ⟨0, 1, 0, 5, [quad 0, [hop 0 2, hop 4 2 0 1, hop 5 2 0 0 1, .s 22 0], quad 11, quad 30], [hop 0 2 2, hop 4 2 2 1, hop 5 2 2 0 1, .s 22 2]⟩,
    ⟨0, 1, 1, 6, cone [1, 10, 13, 31], quad 10 2⟩,
    ⟨0, 1, 2, 14, cone [2, 14, 20, 32], quad 14 2⟩,
    ⟨0, 1, 3, 7, cone [3, 5, 11, 15, 33], quad 11 2⟩,
    ⟨0, 1, 4, 13, cone [4, 6, 12, 16, 34], quad 6 3⟩,
    ⟨0, 1, 5, 8, cone [5, 13, 17, 33, 35, 37], quad 13 3⟩,
    ⟨0, 1, 6, 12, cone [6, 14, 18, 34, 36, 38], quad 18 2⟩,
    ⟨0, 1, 7, 9, cone [5, 7, 15, 19, 37], quad 5 5⟩,
    ⟨0, 1, 8, 11, cone [6, 8, 16, 19, 38], quad 19 2⟩,
    ⟨0, 1, 9, 10, cone [9, 17, 18, 39], quad 17 3⟩,
    ⟨0, 2, 0, 15, cone [30, 12, 21, 0], quad 12 2⟩,
    ⟨0, 2, 1, 16, cone [31, 20, 23, 1], quad 20 2⟩,
    ⟨0, 2, 2, 24, cone [32, 24, 10, 2], quad 24 2⟩,
    ⟨0, 2, 3, 17, cone [33, 35, 21, 25, 3], quad 21 2⟩,
    ⟨0, 2, 4, 23, cone [34, 36, 22, 26, 4], quad 36 3⟩,
    ⟨0, 2, 5, 18, cone [35, 23, 27, 3, 5, 7], quad 23 3⟩,
    ⟨0, 2, 6, 22, cone [36, 24, 28, 4, 6, 8], quad 28 2⟩,
    ⟨0, 2, 7, 19, cone [35, 37, 25, 29, 7], quad 35 5⟩,
    ⟨0, 2, 8, 21, cone [36, 38, 26, 29, 8], quad 29 2⟩,
    ⟨0, 2, 9, 20, cone [39, 27, 28, 9], quad 27 3⟩,
    ⟨1, 1, 0, 5, [quad 10, [hop 3 2, hop 9 2 0 0 0 0 1, .s 2 0, .s 2 0], quad 31, [hop 4 0, hop 4 0 0 1 0 1, .s 20 0, .s 20 0]], [hop 3 2 2, hop 9 2 2 0 0 0 1, .s 2 2, .s 2 2]⟩,
    ⟨1, 1, 1, 6, [quad 11, quad 30, quad 33, [hop 4 1, hop 4 1 0 1 0 1, .s 21 0, .s 21 0]], quad 30 2⟩,
    ⟨1, 1, 2, 14, [quad 12, quad 34, quad 0, [hop 4 2, hop 4 2 0 1 0 1, .s 22 0, .s 22 0]], quad 34 2⟩,
    ⟨1, 1, 3, 7, [quad 13, quad 15, quad 31, quad 35, [hop 4 3, hop 4 3 0 1 0 1, .s 23 0, .s 23 0]], quad 31 2⟩,
    ⟨1, 1, 4, 13, [quad 14, quad 16, quad 32, quad 36, [hop 4 4, hop 4 4 0 1 0 1, .s 24 0, .s 24 0]], quad 16 3⟩,
    ⟨1, 1, 5, 8, [quad 15, quad 33, quad 37, [hop 4 3, hop 4 3 0 1 0 1, .s 23 0, .s 23 0], [hop 4 5, hop 4 5 0 1 0 1, .s 25 0, .s 25 0], [hop 4 7, hop 4 7 0 1 0 1, .s 27 0, .s 27 0]], quad 33 3⟩,
    ⟨1, 1, 6, 12, [quad 16, quad 34, quad 38, [hop 4 4, hop 4 4 0 1 0 1, .s 24 0, .s 24 0], [hop 4 6, hop 4 6 0 1 0 1, .s 26 0, .s 26 0], [hop 4 8, hop 4 8 0 1 0 1, .s 28 0, .s 28 0]], quad 38 2⟩,
    ⟨1, 1, 7, 9, [quad 15, quad 17, quad 35, quad 39, [hop 4 7, hop 4 7 0 1 0 1, .s 27 0, .s 27 0]], quad 15 5⟩,
    ⟨1, 1, 8, 11, [quad 16, quad 18, quad 36, quad 39, [hop 4 8, hop 4 8 0 1 0 1, .s 28 0, .s 28 0]], quad 39 2⟩,
    ⟨1, 1, 9, 10, [quad 19, quad 37, quad 38, [hop 4 9, hop 4 9 0 1 0 1, .s 29 0, .s 29 0]], quad 37 3⟩]⟩,
  ⟨2, -2, 1, -10, 0, [(0, 10, 1), (-1, -2, 1)], 0, 10, 1, 10, -1, -2, 1, 10,
   [⟨-12, 1, 0, 16, [quad 90, [hop 6 12 0 0 0 1, .s 82 0, hop 6 12 0 0 1 2, .s 82 0], quad 1, quad 10], [hop 6 12 2 0 0 1, .s 82 2, hop 6 12 2 0 1 2, .s 82 2]⟩,
    ⟨-12, 1, 1, 17, cone [91, 0, 3, 11], quad 0 2⟩,
    ⟨-12, 1, 2, 23, cone [92, 4, 20, 12], quad 4 2⟩,
    ⟨-12, 1, 3, 18, cone [93, 95, 1, 5, 13], quad 1 2⟩,
    ⟨-12, 1, 4, 22, cone [94, 96, 2, 6, 14], quad 6 1⟩,
    ⟨-12, 1, 5, 18, cone [95, 3, 7, 13, 15, 17], quad 13 1⟩,
    ⟨-12, 1, 6, 21, cone [96, 4, 8, 14, 16, 18], quad 16⟩,
    ⟨-12, 1, 7, 19, cone [95, 97, 5, 9, 17], quad 5 2⟩,
    ⟨-12, 1, 8, 21, cone [96, 98, 6, 9, 18], quad 9 2⟩,
    ⟨-12, 1, 9, 20, cone [99, 7, 8, 19], quad 7 3⟩,
    ⟨-11, 1, 0, 15, [quad 0, [hop 6 2 0 0 0 1, .s 92 0, hop 6 2 0 0 1 2, .s 92 0], quad 11, quad 20], [hop 6 2 2 0 0 1, .s 92 2, hop 6 2 2 0 1 2, .s 92 2]⟩,
    ⟨-11, 1, 1, 16, cone [1, 10, 13, 21], quad 10 2⟩,
    ⟨-11, 1, 2, 22, cone [2, 14, 30, 22], quad 14 2⟩,
    ⟨-11, 1, 3, 17, cone [3, 5, 11, 15, 23], quad 11 2⟩,
    ⟨-11, 1, 4, 21, cone [4, 6, 12, 16, 24], quad 16 1⟩,
    ⟨-11, 1, 5, 17, cone [5, 13, 17, 23, 25, 27], quad 23 1⟩,
    ⟨-11, 1, 6, 20, cone [6, 14, 18, 24, 26, 28], quad 26⟩,
    ⟨-11, 1, 7, 18, cone [5, 7, 15, 19, 27], quad 15 2⟩,
    ⟨-11, 1, 8, 20, cone [6, 8, 16, 19, 28], quad 19 2⟩,
    ⟨-11, 1, 9, 19, cone [9, 17, 18, 29], quad 17 3⟩,
    ⟨-10, 1, 0, 14, [quad 10, [hop 6 92, .s 2 0, hop 6 92 0 0 1 1, .s 2 0], quad 21, quad 30], [hop 6 92 2, .s 2 2, hop 6 92 2 0 1 1, .s 2 2]⟩,
    ⟨-10, 1, 1, 15, cone [11, 20, 23, 31], quad 20 2⟩,
    ⟨-10, 1, 2, 21, cone [12, 24, 40, 32], quad 24 2⟩,
    ⟨-10, 1, 3, 16, cone [13, 15, 21, 25, 33], quad 21 2⟩,
    ⟨-10, 1, 4, 20, cone [14, 16, 22, 26, 34], quad 26 1⟩,
    ⟨-10, 1, 5, 16, cone [15, 23, 27, 33, 35, 37], quad 33 1⟩,
    ⟨-10, 1, 6, 19, cone [16, 24, 28, 34, 36, 38], quad 36⟩,
    ⟨-10, 1, 7, 17, cone [15, 17, 25, 29, 37], quad 25 2⟩,
    ⟨-10, 1, 8, 19, cone [16, 18, 26, 29, 38], quad 29 2⟩,
    ⟨-10, 1, 9, 18, cone [19, 27, 28, 39], quad 27 3⟩,
    ⟨-9, 1, 0, 13, [quad 20, [hop 6 82, .s 12 0, hop 6 82 0 0 1 1, .s 12 0], quad 31, quad 40], [hop 6 82 2, .s 12 2, hop 6 82 2 0 1 1, .s 12 2]⟩,
    ⟨-9, 1, 1, 14, cone [21, 30, 33, 41], quad 30 2⟩,
    ⟨-9, 1, 2, 20, cone [22, 34, 50, 42], quad 34 2⟩,
    ⟨-9, 1, 3, 15, cone [23, 25, 31, 35, 43], quad 31 2⟩,
    ⟨-9, 1, 4, 19, cone [24, 26, 32, 36, 44], quad 36 1⟩,
    ⟨-9, 1, 5, 15, cone [25, 33, 37, 43, 45, 47], quad 43 1⟩,
    ⟨-9, 1, 6, 18, cone [26, 34, 38, 44, 46, 48], quad 46⟩,
    ⟨-9, 1, 7, 16, cone [25, 27, 35, 39, 47], quad 35 2⟩,
    ⟨-9, 1, 8, 18, cone [26, 28, 36, 39, 48], quad 39 2⟩,
    ⟨-9, 1, 9, 17, cone [29, 37, 38, 49], quad 37 3⟩,
    ⟨-8, 1, 0, 12, [quad 30, [hop 6 72, .s 22 0, hop 6 72 0 0 1 1, .s 22 0], quad 41, quad 50], [hop 6 72 2, .s 22 2, hop 6 72 2 0 1 1, .s 22 2]⟩,
    ⟨-8, 1, 1, 13, cone [31, 40, 43, 51], quad 40 2⟩,
    ⟨-8, 1, 2, 19, cone [32, 44, 60, 52], quad 44 2⟩,
    ⟨-8, 1, 3, 14, cone [33, 35, 41, 45, 53], quad 41 2⟩,
    ⟨-8, 1, 4, 18, cone [34, 36, 42, 46, 54], quad 46 1⟩,
    ⟨-8, 1, 5, 14, cone [35, 43, 47, 53, 55, 57], quad 53 1⟩,
    ⟨-8, 1, 6, 17, cone [36, 44, 48, 54, 56, 58], quad 56⟩,
    ⟨-8, 1, 7, 15, cone [35, 37, 45, 49, 57], quad 45 2⟩,
    ⟨-8, 1, 8, 17, cone [36, 38, 46, 49, 58], quad 49 2⟩,
    ⟨-8, 1, 9, 16, cone [39, 47, 48, 59], quad 47 3⟩,
    ⟨-7, 1, 0, 11, [quad 40, [hop 6 62, .s 32 0, hop 6 62 0 0 1 1, .s 32 0], quad 51, quad 60], [hop 6 62 2, .s 32 2, hop 6 62 2 0 1 1, .s 32 2]⟩,
    ⟨-7, 1, 1, 12, cone [41, 50, 53, 61], quad 50 2⟩,
    ⟨-7, 1, 2, 18, cone [42, 54, 70, 62], quad 54 2⟩,
    ⟨-7, 1, 3, 13, cone [43, 45, 51, 55, 63], quad 51 2⟩,
    ⟨-7, 1, 4, 17, cone [44, 46, 52, 56, 64], quad 56 1⟩,
    ⟨-7, 1, 5, 13, cone [45, 53, 57, 63, 65, 67], quad 63 1⟩,
    ⟨-7, 1, 6, 16, cone [46, 54, 58, 64, 66, 68], quad 66⟩,
    ⟨-7, 1, 7, 14, cone [45, 47, 55, 59, 67], quad 55 2⟩,
    ⟨-7, 1, 8, 16, cone [46, 48, 56, 59, 68], quad 59 2⟩,
    ⟨-7, 1, 9, 15, cone [49, 57, 58, 69], quad 57 3⟩,
    ⟨-6, 1, 0, 10, [quad 50, [hop 6 52, .s 42 0, hop 6 52 0 0 1 1, .s 42 0], quad 61, quad 70], [hop 6 52 2, .s 42 2, hop 6 52 2 0 1 1, .s 42 2]⟩,
    ⟨-6, 1, 1, 11, cone [51, 60, 63, 71], quad 60 2⟩,
    ⟨-6, 1, 2, 17, cone [52, 64, 80, 72], quad 64 2⟩,
    ⟨-6, 1, 3, 12, cone [53, 55, 61, 65, 73], quad 61 2⟩,
    ⟨-6, 1, 4, 16, cone [54, 56, 62, 66, 74], quad 66 1⟩,
    ⟨-6, 1, 5, 12, cone [55, 63, 67, 73, 75, 77], quad 73 1⟩,
    ⟨-6, 1, 6, 15, cone [56, 64, 68, 74, 76, 78], quad 76⟩,
    ⟨-6, 1, 7, 13, cone [55, 57, 65, 69, 77], quad 65 2⟩,
    ⟨-6, 1, 8, 15, cone [56, 58, 66, 69, 78], quad 69 2⟩,
    ⟨-6, 1, 9, 14, cone [59, 67, 68, 79], quad 67 3⟩,
    ⟨-5, 1, 0, 9, [quad 60, [hop 6 42, .s 52 0, hop 6 42 0 0 1 1, .s 52 0], quad 71, quad 80], [hop 6 42 2, .s 52 2, hop 6 42 2 0 1 1, .s 52 2]⟩,
    ⟨-5, 1, 1, 10, cone [61, 70, 73, 81], quad 70 2⟩,
    ⟨-5, 1, 2, 16, cone [62, 74, 90, 82], quad 74 2⟩,
    ⟨-5, 1, 3, 11, cone [63, 65, 71, 75, 83], quad 71 2⟩,
    ⟨-5, 1, 4, 15, cone [64, 66, 72, 76, 84], quad 76 1⟩,
    ⟨-5, 1, 5, 11, cone [65, 73, 77, 83, 85, 87], quad 83 1⟩,
    ⟨-5, 1, 6, 14, cone [66, 74, 78, 84, 86, 88], quad 86⟩,
    ⟨-5, 1, 7, 12, cone [65, 67, 75, 79, 87], quad 75 2⟩,
    ⟨-5, 1, 8, 14, cone [66, 68, 76, 79, 88], quad 79 2⟩,
    ⟨-5, 1, 9, 13, cone [69, 77, 78, 89], quad 77 3⟩,
    ⟨-4, 1, 0, 8, [quad 70, [hop 6 32, .s 62 0, hop 6 32 0 0 1 1, .s 62 0], quad 81, quad 90], [hop 6 32 2, .s 62 2, hop 6 32 2 0 1 1, .s 62 2]⟩,
    ⟨-4, 1, 1, 9, cone [71, 80, 83, 91], quad 80 2⟩,
    ⟨-4, 1, 2, 15, [quad 72, quad 84, [hop 5 0 0 0 0 1, hop 5 0 0 1 0 2, .s 0 0, .s 0 0], quad 92], quad 84 2⟩,
    ⟨-4, 1, 3, 10, cone [73, 75, 81, 85, 93], quad 81 2⟩,
    ⟨-4, 1, 4, 14, cone [74, 76, 82, 86, 94], quad 86 1⟩,
    ⟨-4, 1, 5, 10, cone [75, 83, 87, 93, 95, 97], quad 93 1⟩,
    ⟨-4, 1, 6, 13, cone [76, 84, 88, 94, 96, 98], quad 96⟩,
    ⟨-4, 1, 7, 11, cone [75, 77, 85, 89, 97], quad 85 2⟩,
    ⟨-4, 1, 8, 13, cone [76, 78, 86, 89, 98], quad 89 2⟩,
    ⟨-4, 1, 9, 12, cone [79, 87, 88, 99], quad 87 3⟩,
    ⟨-3, 1, 0, 7, [quad 80, [hop 6 22, .s 72 0, hop 6 22 0 0 1 1, .s 72 0], quad 91, [hop 5 0, hop 5 0 0 1 0 1, .s 0 0, .s 0 0]], [hop 6 22 2, .s 72 2, hop 6 22 2 0 1 1, .s 72 2]⟩,
    ⟨-3, 1, 1, 8, [quad 81, quad 90, quad 93, [hop 5 1, hop 5 1 0 1 0 1, .s 1 0, .s 1 0]], quad 90 2⟩,
    ⟨-3, 1, 2, 14, [quad 82, quad 94, [hop 10 0 0 0 0 0 0 0 1, hop 10 0 0 0 0 0 1 0 2, .s 10 0, .s 10 0], [hop 5 2, hop 5 2 0 1 0 1, .s 2 0, .s 2 0]], quad 94 2⟩,
    ⟨-3, 1, 3, 9, [quad 83, quad 85, quad 91, quad 95, [hop 5 3, hop 5 3 0 1 0 1, .s 3 0, .s 3 0]], quad 91 2⟩,
    ⟨-3, 1, 4, 13, [quad 84, quad 86, quad 92, quad 96, [hop 5 4, hop 5 4 0 1 0 1, .s 4 0, .s 4 0]], quad 96 1⟩,
    ⟨-3, 1, 5, 9, [quad 85, quad 93, quad 97, [hop 5 3, hop 5 3 0 1 0 1, .s 3 0, .s 3 0], [hop 5 5, hop 5 5 0 1 0 1, .s 5 0, .s 5 0], [hop 5 7, hop 5 7 0 1 0 1, .s 7 0, .s 7 0]], [hop 5 3 1, hop 5 3 1 1 0 1, .s 3 1, .s 3 1]⟩,
    ⟨-3, 1, 6, 12, [quad 86, quad 94, quad 98, [hop 5 4, hop 5 4 0 1 0 1, .s 4 0, .s 4 0], [hop 5 6, hop 5 6 0 1 0 1, .s 6 0, .s 6 0], [hop 5 8, hop 5 8 0 1 0 1, .s 8 0, .s 8 0]], [hop 5 8, hop 5 8 0 1 0 1, .s 6 0, .s 6 0]⟩,
    ⟨-3, 1, 7, 10, [quad 85, quad 87, quad 95, quad 99, [hop 5 7, hop 5 7 0 1 0 1, .s 7 0, .s 7 0]], quad 95 2⟩,
    ⟨-3, 1, 8, 12, [quad 86, quad 88, quad 96, quad 99, [hop 5 8, hop 5 8 0 1 0 1, .s 8 0, .s 8 0]], quad 99 2⟩,
    ⟨-3, 1, 9, 11, [quad 89, quad 97, quad 98, [hop 5 9, hop 5 9 0 1 0 1, .s 9 0, .s 9 0]], quad 97 3⟩]⟩,
  ⟨2, -10, 0, -2, -1, [(-1, 2, 1), (0, -10, 1)], -1, 2, 1, 10, 0, -10, 1, 10,
   [⟨-12, -1, 0, 24, cone [90, 22, 1, 10], quad 1 1⟩,
    ⟨-12, -1, 1, 23, cone [91, 0, 3, 11], quad 3 2⟩,
    ⟨-12, -1, 2, 17, [quad 92, quad 4, [hop 6 10 0 0 0 1, hop 6 10 0 1 0 2, .s 80 0, .s 80 0], quad 12], [hop 6 10 1 0 0 1, hop 6 10 1 1 0 2, .s 80 1, .s 80 1]⟩,
    ⟨-12, -1, 3, 22, cone [93, 95, 1, 5, 13], quad 5 1⟩,
    ⟨-12, -1, 4, 18, cone [94, 96, 2, 6, 14], quad 2 1⟩,
    ⟨-12, -1, 5, 21, cone [95, 3, 7, 13, 15, 17], quad 15⟩,
    ⟨-12, -1, 6, 18, cone [96, 4, 8, 14, 16, 18], quad 14 1⟩,
    ⟨-12, -1, 7, 21, cone [95, 97, 5, 9, 17], quad 9 1⟩,
    ⟨-12, -1, 8, 19, cone [96, 98, 6, 9, 18], quad 6 2⟩,
    ⟨-12, -1, 9, 20, cone [99, 7, 8, 19], quad 8 3⟩,
    ⟨-11, -1, 0, 23, cone [0, 32, 11, 20], quad 11 1⟩,
    ⟨-11, -1, 1, 22, cone [1, 10, 13, 21], quad 13 2⟩,
    ⟨-11, -1, 2, 16, [quad 2, quad 14, [hop 6 0 0 0 0 1, hop 6 0 0 1 0 2, .s 90 0, .s 90 0], quad 22], [hop 6 0 1 0 0 1, hop 6 0 1 1 0 2, .s 90 1, .s 90 1]⟩,
    ⟨-11, -1, 3, 21, cone [3, 5, 11, 15, 23], quad 15 1⟩,
    ⟨-11, -1, 4, 17, cone [4, 6, 12, 16, 24], quad 12 1⟩,
    ⟨-11, -1, 5, 20, cone [5, 13, 17, 23, 25, 27], quad 25⟩,
    ⟨-11, -1, 6, 17, cone [6, 14, 18, 24, 26, 28], quad 24 1⟩,
    ⟨-11, -1, 7, 20, cone [5, 7, 15, 19, 27], quad 19 1⟩,
    ⟨-11, -1, 8, 18, cone [6, 8, 16, 19, 28], quad 16 2⟩,
    ⟨-11, -1, 9, 19, cone [9, 17, 18, 29], quad 18 3⟩,
    ⟨-10, -1, 0, 22, cone [10, 42, 21, 30], quad 21 1⟩,
    ⟨-10, -1, 1, 21, cone [11, 20, 23, 31], quad 23 2⟩,
    ⟨-10, -1, 2, 15, [quad 12, quad 24, [hop 6 90, hop 6 90 0 1 0 1, .s 0 0, .s 0 0], quad 32], [hop 6 90 1, hop 6 90 1 1 0 1, .s 0 1, .s 0 1]⟩,
    ⟨-10, -1, 3, 20, cone [13, 15, 21, 25, 33], quad 25 1⟩,
    ⟨-10, -1, 4, 16, cone [14, 16, 22, 26, 34], quad 22 1⟩,
    ⟨-10, -1, 5, 19, cone [15, 23, 27, 33, 35, 37], quad 35⟩,
    ⟨-10, -1, 6, 16, cone [16, 24, 28, 34, 36, 38], quad 34 1⟩,
    ⟨-10, -1, 7, 19, cone [15, 17, 25, 29, 37], quad 29 1⟩,
    ⟨-10, -1, 8, 17, cone [16, 18, 26, 29, 38], quad 26 2⟩,
    ⟨-10, -1, 9, 18, cone [19, 27, 28, 39], quad 28 3⟩,
    ⟨-9, -1, 0, 21, cone [20, 52, 31, 40], quad 31 1⟩,
    ⟨-9, -1, 1, 20, cone [21, 30, 33, 41], quad 33 2⟩,
    ⟨-9, -1, 2, 14, [quad 22, quad 34, [hop 6 80, hop 6 80 0 1 0 1, .s 10 0, .s 10 0], quad 42], [hop 6 80 1, hop 6 80 1 1 0 1, .s 10 1, .s 10 1]⟩,
    ⟨-9, -1, 3, 19, cone [23, 25, 31, 35, 43], quad 35 1⟩,
    ⟨-9, -1, 4, 15, cone [24, 26, 32, 36, 44], quad 32 1⟩,
    ⟨-9, -1, 5, 18, cone [25, 33, 37, 43, 45, 47], quad 45⟩,
    ⟨-9, -1, 6, 15, cone [26, 34, 38, 44, 46, 48], quad 44 1⟩,
    ⟨-9, -1, 7, 18, cone [25, 27, 35, 39, 47], quad 39 1⟩,
    ⟨-9, -1, 8, 16, cone [26, 28, 36, 39, 48], quad 36 2⟩,
    ⟨-9, -1, 9, 17, cone [29, 37, 38, 49], quad 38 3⟩,
    ⟨-8, -1, 0, 20, cone [30, 62, 41, 50], quad 41 1⟩,
    ⟨-8, -1, 1, 19, cone [31, 40, 43, 51], quad 43 2⟩,
    ⟨-8, -1, 2, 13, [quad 32, quad 44, [hop 6 70, hop 6 70 0 1 0 1, .s 20 0, .s 20 0], quad 52], [hop 6 70 1, hop 6 70 1 1 0 1, .s 20 1, .s 20 1]⟩,
    ⟨-8, -1, 3, 18, cone [33, 35, 41, 45, 53], quad 45 1⟩,
    ⟨-8, -1, 4, 14, cone [34, 36, 42, 46, 54], quad 42 1⟩,
    ⟨-8, -1, 5, 17, cone [35, 43, 47, 53, 55, 57], quad 55⟩,
    ⟨-8, -1, 6, 14, cone [36, 44, 48, 54, 56, 58], quad 54 1⟩,
    ⟨-8, -1, 7, 17, cone [35, 37, 45, 49, 57], quad 49 1⟩,
    ⟨-8, -1, 8, 15, cone [36, 38, 46, 49, 58], quad 46 2⟩,
    ⟨-8, -1, 9, 16, cone [39, 47, 48, 59], quad 48 3⟩,
    ⟨-7, -1, 0, 19, cone [40, 72, 51, 60], quad 51 1⟩,
    ⟨-7, -1, 1, 18, cone [41, 50, 53, 61], quad 53 2⟩,
    ⟨-7, -1, 2, 12, [quad 42, quad 54, [hop 6 60, hop 6 60 0 1 0 1, .s 30 0, .s 30 0], quad 62], [hop 6 60 1, hop 6 60 1 1 0 1, .s 30 1, .s 30 1]⟩,
    ⟨-7, -1, 3, 17, cone [43, 45, 51, 55, 63], quad 55 1⟩,
    ⟨-7, -1, 4, 13, cone [44, 46, 52, 56, 64], quad 52 1⟩,
    ⟨-7, -1, 5, 16, cone [45, 53, 57, 63, 65, 67], quad 65⟩,
    ⟨-7, -1, 6, 13, cone [46, 54, 58, 64, 66, 68], quad 64 1⟩,
    ⟨-7, -1, 7, 16, cone [45, 47, 55, 59, 67], quad 59 1⟩,
    ⟨-7, -1, 8, 14, cone [46, 48, 56, 59, 68], quad 56 2⟩,
    ⟨-7, -1, 9, 15, cone [49, 57, 58, 69], quad 58 3⟩,
    ⟨-6, -1, 0, 18, cone [50, 82, 61, 70], quad 61 1⟩,
    ⟨-6, -1, 1, 17, cone [51, 60, 63, 71], quad 63 2⟩,
    ⟨-6, -1, 2, 11, [quad 52, quad 64, [hop 6 50, hop 6 50 0 1 0 1, .s 40 0, .s 40 0], quad 72], [hop 6 50 1, hop 6 50 1 1 0 1, .s 40 1, .s 40 1]⟩,
    ⟨-6, -1, 3, 16, cone [53, 55, 61, 65, 73], quad 65 1⟩,
    ⟨-6, -1, 4, 12, cone [54, 56, 62, 66, 74], quad 62 1⟩,
    ⟨-6, -1, 5, 15, cone [55, 63, 67, 73, 75, 77], quad 75⟩,
    ⟨-6, -1, 6, 12, cone [56, 64, 68, 74, 76, 78], quad 74 1⟩,
    ⟨-6, -1, 7, 15, cone [55, 57, 65, 69, 77], quad 69 1⟩,
    ⟨-6, -1, 8, 13, cone [56, 58, 66, 69, 78], quad 66 2⟩,
    ⟨-6, -1, 9, 14, cone [59, 67, 68, 79], quad 68 3⟩,
    ⟨-5, -1, 0, 17, cone [60, 92, 71, 80], quad 71 1⟩,
    ⟨-5, -1, 1, 16, cone [61, 70, 73, 81], quad 73 2⟩,
    ⟨-5, -1, 2, 10, [quad 62, quad 74, [hop 6 40, hop 6 40 0 1 0 1, .s 50 0, .s 50 0], quad 82], [hop 6 40 1, hop 6 40 1 1 0 1, .s 50 1, .s 50 1]⟩,
    ⟨-5, -1, 3, 15, cone [63, 65, 71, 75, 83], quad 75 1⟩,
    ⟨-5, -1, 4, 11, cone [64, 66, 72, 76, 84], quad 72 1⟩,
    ⟨-5, -1, 5, 14, cone [65, 73, 77, 83, 85, 87], quad 85⟩,
    ⟨-5, -1, 6, 11, cone [66, 74, 78, 84, 86, 88], quad 84 1⟩,
    ⟨-5, -1, 7, 14, cone [65, 67, 75, 79, 87], quad 79 1⟩,
    ⟨-5, -1, 8, 12, cone [66, 68, 76, 79, 88], quad 76 2⟩,
    ⟨-5, -1, 9, 13, cone [69, 77, 78, 89], quad 78 3⟩,
    ⟨-4, -1, 0, 16, [quad 70, [hop 1 2 0 0 0 1, .s 2 0, hop 1 2 0 0 1 2, .s 2 0], quad 81, quad 90], quad 81 1⟩,
    ⟨-4, -1, 1, 15, cone [71, 80, 83, 91], quad 83 2⟩,
    ⟨-4, -1, 2, 9, [quad 72, quad 84, [hop 6 30, hop 6 30 0 1 0 1, .s 60 0, .s 60 0], quad 92], [hop 6 30 1, hop 6 30 1 1 0 1, .s 60 1, .s 60 1]⟩,
    ⟨-4, -1, 3, 14, cone [73, 75, 81, 85, 93], quad 85 1⟩,
    ⟨-4, -1, 4, 10, cone [74, 76, 82, 86, 94], quad 82 1⟩,
    ⟨-4, -1, 5, 13, cone [75, 83, 87, 93, 95, 97], quad 95⟩,
    ⟨-4, -1, 6, 10, cone [76, 84, 88, 94, 96, 98], quad 94 1⟩,
    ⟨-4, -1, 7, 13, cone [75, 77, 85, 89, 97], quad 89 1⟩,
    ⟨-4, -1, 8, 11, cone [76, 78, 86, 89, 98], quad 86 2⟩,
    ⟨-4, -1, 9, 12, cone [79, 87, 88, 99], quad 88 3⟩,
    ⟨-3, -1, 0, 15, [quad 80, [hop 7 2 0 0 0 1, .s 12 0, hop 7 2 0 0 1 2, .s 12 0], quad 91, [hop 1 0, .s 0 0, hop 1 0 0 0 1 1, .s 0 0]], quad 91 1⟩,
    ⟨-3, -1, 1, 14, [quad 81, quad 90, quad 93, [hop 1 1, .s 1 0, hop 1 1 0 0 1 1, .s 1 0]], quad 93 2⟩,
    ⟨-3, -1, 2, 8, [quad 82, quad 94, [hop 6 20, hop 6 20 0 1 0 1, .s 70 0, .s 70 0], [hop 1 2, .s 2 0, hop 1 2 0 0 1 1, .s 2 0]], [hop 6 20 1, hop 6 20 1 1 0 1, .s 70 1, .s 70 1]⟩,
    ⟨-3, -1, 3, 13, [quad 83, quad 85, quad 91, quad 95, [hop 1 3, .s 3 0, hop 1 3 0 0 1 1, .s 3 0]], quad 95 1⟩,
    ⟨-3, -1, 4, 9, [quad 84, quad 86, quad 92, quad 96, [hop 1 4, .s 4 0, hop 1 4 0 0 1 1, .s 4 0]], quad 92 1⟩,
    ⟨-3, -1, 5, 12, [quad 85, quad 93, quad 97, [hop 1 3, .s 3 0, hop 1 3 0 0 1 1, .s 3 0], [hop 1 5, .s 5 0, hop 1 5 0 0 1 1, .s 5 0], [hop 1 7, .s 7 0, hop 1 7 0 0 1 1, .s 7 0]], [hop 1 7, .s 5 0, hop 1 7 0 0 1 1, .s 5 0]⟩,
    ⟨-3, -1, 6, 9, [quad 86, quad 94, quad 98, [hop 1 4, .s 4 0, hop 1 4 0 0 1 1, .s 4 0], [hop 1 6, .s 6 0, hop 1 6 0 0 1 1, .s 6 0], [hop 1 8, .s 8 0, hop 1 8 0 0 1 1, .s 8 0]], [hop 1 4 1, .s 4 1, hop 1 4 1 0 1 1, .s 4 1]⟩,
    ⟨-3, -1, 7, 12, [quad 85, quad 87, quad 95, quad 99, [hop 1 7, .s 7 0, hop 1 7 0 0 1 1, .s 7 0]], quad 99 1⟩,
    ⟨-3, -1, 8, 10, [quad 86, quad 88, quad 96, quad 99, [hop 1 8, .s 8 0, hop 1 8 0 0 1 1, .s 8 0]], quad 96 2⟩,
    ⟨-3, -1, 9, 11, [quad 89, quad 97, quad 98, [hop 1 9, .s 9 0, hop 1 9 0 0 1 1, .s 9 0]], quad 98 3⟩]⟩]

set_option maxRecDepth 100000 in
def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [[], [(false, 0, 2), (false, 2, 1), (true, 2, 1)], [(false, 1, 2), (false, 2, 1), (true, 2, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 1, 2), (false, 3, 1), (true, 2, 1)], [(false, 0, 2), (false, 3, 1), (true, 2, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 2), (true, 0, 1)], [(false, 2, 10), (true, 0, 1)], [(false, 3, 10), (true, 1, 1)], [(false, 0, 1), (false, 3, 2), (true, 1, 1)], [(false, 3, 10), (true, 0, 1)], [(false, 2, 10), (true, 1, 1)]],
  [[(false, 0, 2), (false, 2, 1), (true, 2, 5)], [], [(false, 0, 3), (false, 2, 4), (true, 0, 5)], [(false, 0, 2), (false, 2, 1), (true, 0, 5)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 3), (false, 2, 4), (true, 1, 5)], [(false, 0, 2), (false, 2, 1), (true, 1, 5)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 3), (false, 2, 4), (true, 1, 5)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (false, 2, 2), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 2, 2), (true, 1, 5)], [(false, 0, 4), (false, 2, 3), (true, 2, 5)], [], [(false, 1, 2), (false, 2, 1), (true, 0, 5)], [(false, 1, 3), (false, 2, 4), (true, 0, 5)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 4), (false, 2, 2), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 5), (true, 0, 5), (true, 1, 2)]],
  [[(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 2), (true, 2, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [], [(false, 1, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 10), (true, 0, 1)], [(false, 1, 10), (true, 1, 1)], [(false, 1, 2), (false, 2, 1), (true, 1, 1)], [(false, 1, 10), (true, 0, 1)], [(false, 0, 10), (true, 1, 1)]],
  [[(false, 0, 2), (false, 2, 1), (true, 3, 5)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 3), (false, 2, 4), (true, 1, 5)], [(false, 0, 2), (false, 2, 1), (true, 1, 5)], [], [(false, 0, 3), (false, 2, 4), (true, 0, 5)], [(false, 0, 2), (false, 2, 1), (true, 0, 5)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (false, 2, 2), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 3), (false, 2, 4), (true, 1, 5)], [(false, 1, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 2, 2), (true, 0, 5)], [(false, 1, 3), (false, 2, 4), (true, 0, 5)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 4), (false, 2, 3), (true, 2, 5)], [], [(false, 1, 2), (false, 2, 1), (true, 0, 5)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 5), (true, 0, 5), (true, 1, 2)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 4), (false, 2, 2), (true, 1, 1)]],
  [[(false, 2, 1), (true, 0, 1)], [(false, 1, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 2), (true, 2, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [], [(false, 1, 2), (false, 2, 1), (true, 1, 1)], [(false, 1, 10), (true, 0, 1)], [(false, 0, 10), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 10), (true, 0, 1)], [(false, 1, 10), (true, 1, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 2, 4)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 4)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 4)], [], [(false, 0, 1), (true, 1, 1)], [(false, 0, 5), (false, 1, 5), (true, 1, 2)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 5), (false, 1, 5), (true, 0, 2)], [(false, 1, 1), (true, 0, 1)]],
  [[(false, 0, 1), (true, 2, 10)], [(false, 0, 2), (false, 1, 5), (true, 1, 5)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 10)], [(false, 0, 2), (false, 1, 5), (true, 0, 5)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 10)], [(false, 1, 1), (true, 0, 1)], [], [(false, 0, 1), (true, 1, 1)], [(false, 0, 2), (false, 1, 5), (true, 1, 5)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 2), (false, 1, 5), (true, 0, 5)]],
  [[(false, 1, 1), (true, 3, 10)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 5), (false, 1, 2), (true, 1, 5)], [(false, 1, 1), (true, 1, 10)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 5), (false, 1, 2), (true, 0, 5)], [(false, 1, 1), (true, 0, 10)], [(false, 0, 5), (false, 1, 2), (true, 0, 5)], [(false, 1, 1), (true, 0, 1)], [], [(false, 0, 1), (true, 1, 1)], [(false, 0, 5), (false, 1, 2), (true, 1, 5)], [(false, 0, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 3, 4)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 4)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 4)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 5), (false, 1, 5), (true, 0, 2)], [(false, 1, 1), (true, 0, 1)], [], [(false, 0, 1), (true, 1, 1)], [(false, 0, 5), (false, 1, 5), (true, 1, 2)]],
  [[(false, 0, 1), (true, 3, 10)], [(false, 0, 2), (false, 1, 5), (true, 0, 5)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 10)], [(false, 0, 2), (false, 1, 5), (true, 1, 5)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 10)], [(false, 0, 2), (false, 1, 5), (true, 1, 5)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 2), (false, 1, 5), (true, 0, 5)], [(false, 1, 1), (true, 0, 1)], [], [(false, 0, 1), (true, 1, 1)]],
  [[(false, 1, 1), (true, 2, 10)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 5), (false, 1, 2), (true, 0, 5)], [(false, 1, 1), (true, 0, 10)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 5), (false, 1, 2), (true, 1, 5)], [(false, 1, 1), (true, 1, 10)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 5), (false, 1, 2), (true, 1, 5)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 5), (false, 1, 2), (true, 0, 5)], [(false, 1, 1), (true, 0, 1)], []]]

def cfg : GalCert.Cfg 10 := ⟨adj, (0, 0, 9), 10, regsData, certsData, 0, 9⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hc : cfg.check = true := by
  rw [GalCert.Cfg.check, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  rw [List.all_eq_true]
  intro r hr
  rw [List.mem_range] at hr
  change r < 13 at hr
  interval_cases r <;> decide +kernel

theorem hV : cfg.vbound 25 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

/-- The first values of the sphere counts, checked in small blocks. -/
def tab : List ℕ := [1, 4, 10, 16, 20, 24, 28, 32, 38, 44, 48, 52, 58, 64, 68, 72, 76, 80, 86, 92, 96, 100, 106, 112, 116, 120, 124, 128, 134, 140, 144, 148, 154, 160, 164, 168, 172, 176, 182, 188, 192, 196, 202, 208, 212, 216, 220, 224, 230, 236, 240, 244, 250, 256, 260, 264]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab0 : (List.range' 0 6).map cfg.A = [1, 4, 10, 16, 20, 24] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab6 : (List.range' 6 6).map cfg.A = [28, 32, 38, 44, 48, 52] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab12 : (List.range' 12 6).map cfg.A = [58, 64, 68, 72, 76, 80] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab18 : (List.range' 18 6).map cfg.A = [86, 92, 96, 100, 106, 112] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab24 : (List.range' 24 6).map cfg.A = [116, 120, 124, 128, 134, 140] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab30 : (List.range' 30 6).map cfg.A = [144, 148, 154, 160, 164, 168] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab36 : (List.range' 36 6).map cfg.A = [172, 176, 182, 188, 192, 196] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab42 : (List.range' 42 6).map cfg.A = [202, 208, 212, 216, 220, 224] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab48 : (List.range' 48 6).map cfg.A = [230, 236, 240, 244, 250, 256] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab54 : (List.range' 54 2).map cfg.A = [260, 264] := by decide +kernel

set_option maxRecDepth 10000 in
theorem tab_eq {n : ℕ} (hn : n < 56) : cfg.A n = tab.getD n 0 := by
  have h : (List.range 56).map cfg.A = tab := by
    rw [show List.range 56 = List.range' 0 6 ++ List.range' 6 6 ++ List.range' 12 6 ++ List.range' 18 6 ++ List.range' 24 6 ++ List.range' 30 6 ++ List.range' 36 6 ++ List.range' 42 6 ++ List.range' 48 6 ++ List.range' 54 2 by decide +kernel]
    simp only [List.map_append, tab0, tab6, tab12, tab18, tab24, tab30, tab36, tab42, tab48, tab54]
    rfl
  have h' : n < ((List.range 56).map cfg.A).length := by simpa using hn
  rw [← h, List.getD_eq_getElem _ _ h']
  simp

set_option maxHeartbeats 4000000 in
theorem cert (cs : List (ℤ × ℕ)) (h : ∀ p ∈ cs, 45 + p.2 ≤ 56)
    (hw : ∀ n < 45, (cs.map fun p => p.1 * (tab.getD (n + p.2) 0 : ℤ)).sum = 0) :
    ∀ n < 45, (cs.map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  intro n hn
  refine Eq.trans (congrArg List.sum ?_) (hw n hn)
  apply List.map_congr_left
  intro p hp
  rw [tab_eq (n := n + p.2) (by have := h p hp; omega)]

set_option maxHeartbeats 4000000 in
theorem hrec : ∀ k, (([(1, 11), (-2, 10), (2, 9), (-2, 8), (2, 7), (-2, 6), (2, 5), (-2, 4), (2, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (cert _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 4000000 in
theorem hsmall : ∀ n < 11, GalCert.conv a [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] n = ([1, 2, 4, 2, 2, 2, 2, 2, 4, 2, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n < 56 then (tab.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [ha n h]
      split
      · rw [tab_eq (by assumption)]
      · rfl
  rw [e]
  decide +kernel

end P310492

open PowerSeries OMA.S_oeis_a310492 in
theorem OMA.solution : type_of% @OMA.S_oeis_a310492.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have h := P310492.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 11 - 1 = k + 10 by omega,
      show k + 11 - 2 = k + 9 by omega,
      show k + 11 - 3 = k + 8 by omega,
      show k + 11 - 4 = k + 7 by omega,
      show k + 11 - 5 = k + 6 by omega,
      show k + 11 - 6 = k + 5 by omega,
      show k + 11 - 7 = k + 4 by omega,
      show k + 11 - 8 = k + 3 by omega,
      show k + 11 - 9 = k + 2 by omega,
      show k + 11 - 10 = k + 1 by omega,
      P310492.ha (k + 11) (by omega),
      P310492.ha (k + 10) (by omega),
      P310492.ha (k + 9) (by omega),
      P310492.ha (k + 8) (by omega),
      P310492.ha (k + 7) (by omega),
      P310492.ha (k + 6) (by omega),
      P310492.ha (k + 5) (by omega),
      P310492.ha (k + 4) (by omega),
      P310492.ha (k + 3) (by omega),
      P310492.ha (k + 2) (by omega),
      P310492.ha (k + 1) (by omega)]
    linarith
  · have hD : ((X - 1)^2*(X^4 - X^3 + X^2 - X + 1)*(X^4 + X^3 + X^2 + X + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^10 + 2*X^9 + 4*X^8 + 2*X^7 + 2*X^6 + 2*X^5 + 2*X^4 + 2*X^3 + 4*X^2 + 2*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 2, 4, 2, 2, 2, 2, 2, 4, 2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P310492.hc P310492.hV a P310492.ha _ _ 11 (by decide) (by decide) (fun n _ => P310492.hrec n) P310492.hsmall
