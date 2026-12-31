import OMAStatements.S_oeis_a315306
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A315306.

Method: an explicit distance certificate. Every vertex outside the origin cell lies on one of the
rays through the vertices of the growth polygon or in one of the cones between them (split into a
finite corner, two boundary strips and an interior), and is written as base + k T + j U with a base
from a finite list. The certificate gives the distance of each code as v + L (k + j). A Boolean
checker, evaluated by the kernel, verifies that every neighbour of a coded vertex has a code of
value at most one more, that every coded vertex other than the base vertex has a neighbour of value
exactly one less, and that codes are injective. So the ball of radius n is the image of the codes
of value at most n, and the coordination sequence is a sum of explicit quasi-linear counts, which
satisfies both conjectures. The certificate data was produced by a script written with the help of
an AI agent (Claude Code).
-/

open Bool renaming and_eq_true → bAnd, or_eq_true → bOr
open List renaming range → lr, range' → lrs, getD_eq_getElem → getE, getD_eq_default → getD0, map_congr_left → lMap, mem_range → inR, sum_map_mul_left → sumML, mem_toFinset → inFS, all_eq_true → lAll, sum_map_add → lAdd, mem_map → inMap, map_cons → lCons, sum_cons → sumC, getElem_mem → elemIn
open Finset renaming mem_biUnion → inBU, disjoint_left → disjL, mem_union → inU, card_biUnion → cardBU, sum_congr → fsC, range → fr
open Nat renaming mul_le_mul_left → mulL, dvd_add_left → dvdL, lt_or_ge → ltGe
open Prod renaming ext → pExt
open Function renaming onFun → onF

alias decT := decide_eq_true_eq
alias pairEq := Prod.mk.injEq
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
  | s (b : ℕ) (e : ℕ := 0)
  | f (t : Tgt)
  | g (r b : ℕ)

structure Base (m : ℕ) where
  x : ℤ
  y : ℤ
  i : Fin m
  v : ℕ
  out : List (List Rule)
  pred : List Rule

structure Region (m : ℕ) where
  kd : ℕ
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
  bv : List (Base m)

structure Cfg (m : ℕ) where
  adj : Fin m → List (ℤ × ℤ × Fin m)
  x0 : ℤ × ℤ × Fin m
  L : ℕ
  rs : List (Region m)
  csL : List (List (List (Bool × ℕ × ℕ)))
  r0 : ℕ
  b0 : ℕ

variable {m : ℕ} [NeZero m]

def Base.dflt : Base m := ⟨0, 0, 0, 0, [], []⟩
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, []⟩
def edflt : ℤ × ℤ × Fin m := (0, 0, 0)

def nbrs (adj : Fin m → List (ℤ × ℤ × Fin m)) (v : ℤ × ℤ × Fin m) : Finset (ℤ × ℤ × Fin m) :=
  ((adj v.2.2).map (λ d ↦ (v.1 + d.1, v.2.1 + d.2.1, d.2.2))).toFinset

def ball (adj : Fin m → List (ℤ × ℤ × Fin m)) (x0 : ℤ × ℤ × Fin m) : ℕ → Finset (ℤ × ℤ × Fin m)
  | 0 => {x0}
  | n + 1 => ball adj x0 n ∪ (ball adj x0 n).biUnion (nbrs adj)

def sh (p d : ℤ × ℤ × Fin m) : ℤ × ℤ × Fin m := (p.1 + d.1, p.2.1 + d.2.1, d.2.2)

namespace Cfg
variable (C : Cfg m)

def rg (r : ℕ) : Region m := C.rs.getD r Region.dflt
def bs (r b : ℕ) : Base m := (C.rg r).bv.getD b Base.dflt

def dec (r b k j : ℕ) : ℤ × ℤ × Fin m :=
  ((C.bs r b).x + (k : ℤ) * (C.rg r).Tx + (j : ℤ) * (C.rg r).Ux,
   (C.bs r b).y + (k : ℤ) * (C.rg r).Ty + (j : ℤ) * (C.rg r).Uy, (C.bs r b).i)

def val (r b k j : ℕ) : ℕ := (C.bs r b).v + C.L * (k + j)

def OK (r b k j : ℕ) : Prop :=
  r < C.rs.length ∧ b < (C.rg r).bv.length ∧ (1 ≤ (C.rg r).kd ∨ k = 0) ∧
    (2 ≤ (C.rg r).kd ∨ j = 0)

def ncases (kd : ℕ) : ℕ := if kd = 0 then 1 else if kd = 1 then 2 else 4

/-- Closure/Lipschitz rule check for source base `B` in region `R`, edge `d`, case `(kk, jj)`. -/
def okOut (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.rg t.r
  let B' := C.bs t.r t.b
  decide (t.r < C.rs.length) && decide (t.b < R'.bv.length) &&
  (decide (1 ≤ R'.kd) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kd) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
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
  let R' := C.rg t.r
  let B' := C.bs t.r t.b
  let d := (C.adj B'.i).getD t.e edflt
  decide (t.r < C.rs.length) && decide (t.b < R'.bv.length) &&
  decide (t.e < (C.adj B'.i).length) &&
  (decide (1 ≤ R'.kd) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kd) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux + d.1 = B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy + d.2.1 = B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (d.2.2 = B.i) &&
  decide (C.L * (t.ka + t.ja) = C.L * kk) && decide (C.L * (t.kb + t.jb) = C.L * jj) &&
  decide (B'.v + C.L * (t.kc + t.jc) + 1 = B.v + C.L * (kk + jj))

/-- Zone membership of a base, and invariance of the zone under the region's translations. -/
def okZone (R : Region m) (B : Base m) : Bool :=
  R.tests.all (λ f ↦ decide (f.2.2 ≤ f.1 * B.x + f.2.1 * B.y) &&
    (decide (R.kd = 0) || decide (0 ≤ f.1 * R.Tx + f.2.1 * R.Ty)) &&
    (decide (R.kd ≤ 1) || decide (0 ≤ f.1 * R.Ux + f.2.1 * R.Uy)))

def okCoord (R : Region m) (B : Base m) : Bool :=
  (decide (R.kd = 0) ||
    (decide (R.pc ≤ R.px * B.x + R.py * B.y) && decide (R.px * B.x + R.py * B.y < R.pc + R.pM))) &&
  (decide (R.kd ≤ 1) ||
    (decide (R.qc ≤ R.qx * B.x + R.qy * B.y) && decide (R.qx * B.x + R.qy * B.y < R.qc + R.qM)))

def okRegCoord (R : Region m) : Bool :=
  (decide (R.kd = 0) || (decide (0 < R.pM) && decide (R.px * R.Tx + R.py * R.Ty = R.pM))) &&
  (decide (R.kd ≤ 1) || (decide (R.px * R.Ux + R.py * R.Uy = 0) && decide (0 < R.qM) &&
    decide (R.qx * R.Ux + R.qy * R.Uy = R.qM) && decide (R.qx * R.Tx + R.qy * R.Ty = 0)))

/-- Offsets `(kc, jc)` with `kc T + jc U = (dx, dy)` in region `R`, read off by the coordinate functionals. -/
def offs (R : Region m) (dx dy : ℤ) : ℕ × ℕ :=
  (if R.kd = 0 then 0 else ((R.px * dx + R.py * dy) / R.pM).toNat,
   if R.kd ≤ 1 then 0 else ((R.qx * dx + R.qy * dy) / R.qM).toNat)

def expOut (r : ℕ) (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .g r b => ⟨r, b, 0, 0, 0, 0, 0, 0, 0⟩
  | .s b e =>
    let B' := R.bv.getD b Base.dflt
    let o := offs R (B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x)
      (B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def expPred (r : ℕ) (R : Region m) (B : Base m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .g r b => ⟨r, b, 0, 0, 0, 0, 0, 0, 0⟩
  | .s b e =>
    let B' := R.bv.getD b Base.dflt
    let d := (C.adj B'.i).getD e edflt
    let o := offs R (B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x - d.1)
      (B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y - d.2.1)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def bOk (r b : ℕ) : Bool :=
  let R := C.rg r
  let B := C.bs r b
  okZone R B && okCoord R B && decide (R.kd ≤ 2) &&
  (!decide (B.v = 0) || decide (C.dec r b 0 0 = C.x0)) &&
  (lr (C.adj B.i).length).all (λ e ↦ (lr (ncases R.kd)).all (λ c ↦
    C.okOut R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c)
      (expOut r R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c) ((B.out.getD e []).getD c (.f Tgt.dflt))))) &&
  (lr (ncases R.kd)).all (λ c ↦
    (decide (kkOf c = 0 ∧ jjOf c = 0 ∧ B.v = 0)) ||
      C.okPred R B (kkOf c) (jjOf c) (C.expPred r R B (kkOf c) (jjOf c) (B.pred.getD c (.f Tgt.dflt)))) &&
  (lr R.bv.length).all (λ b2 ↦
    decide (b2 = b) || !(decide ((C.bs r b2).x = B.x ∧ (C.bs r b2).y = B.y ∧ (C.bs r b2).i = B.i)))

def toT (r : ℕ) (s : Bool) (ζ idx : ℕ) : ℤ × ℤ × ℤ :=
  (C.rg (if s then ζ else r)).tests.getD idx (0, 0, 0)

def okCert (ε ζ : ℕ) (l : List (Bool × ℕ × ℕ)) : Bool :=
  decide ((l.map (λ t ↦ (t.2.2 : ℤ) * (C.toT ε t.1 ζ t.2.1).1)).sum = 0) &&
  decide ((l.map (λ t ↦ (t.2.2 : ℤ) * (C.toT ε t.1 ζ t.2.1).2.1)).sum = 0) &&
  decide (0 < (l.map (λ t ↦ (t.2.2 : ℤ) * (C.toT ε t.1 ζ t.2.1).2.2)).sum)

def hasCert (ε ζ : ℕ) : Bool :=
  C.okCert ε ζ ((C.csL.getD ε []).getD ζ [])

def ck : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.rs.length) && decide (C.b0 < (C.rg C.r0).bv.length) &&
  decide ((C.bs C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0) &&
  (lr C.rs.length).all (λ r ↦ okRegCoord (C.rg r) &&
    (lr (C.rg r).bv.length).all (λ b ↦ C.bOk r b)) &&
  (lr C.rs.length).all (λ ε ↦ (lr C.rs.length).all (λ ζ ↦
    decide (ε ≤ ζ) || C.hasCert ε ζ))

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

lemma all_range {p : ℕ → Bool} {n : ℕ} (h : (lr n).all p = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  rw [lAll] at h
  exact h i (List.mem_range.mpr hi)

lemma kk_ci (k j : ℕ) : kkOf (ci k j) = if k = 0 then 0 else 1 := by
  unfold kkOf ci; split_ifs <;> simp_all

lemma jj_ci (k j : ℕ) : jjOf (ci k j) = if j = 0 then 0 else 1 := by
  unfold jjOf ci; split_ifs <;> simp_all

lemma ci_lt {K k j : ℕ} (hK : K ≤ 2) (γ : 1 ≤ K ∨ k = 0) (δ : 2 ≤ K ∨ j = 0) :
    ci k j < ncases K := by
  unfold ci ncases; split_ifs <;> omega

lemma kk_eq (k : ℕ) : ((k : ℤ)) = ((if k = 0 then 0 else 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) +
    ((if k = 0 then 0 else 1 : ℕ) : ℤ) := by
  split_ifs with h
  · simp [h]
  · have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h
    push_cast [Nat.cast_sub this]; ring

lemma kk_eqN (k : ℕ) : k = (if k = 0 then 0 else 1) * (k - 1) + (if k = 0 then 0 else 1) := by
  split_ifs with h <;> omega

lemma aff_le {vB vB' L ka kb kc ja jb jc kk jj K1 J1 : ℕ} (γ : L * (ka + ja) ≤ L * kk)
    (δ : L * (kb + jb) ≤ L * jj) (h3 : vB' + L * (kc + jc) ≤ vB + L * (kk + jj) + 1) :
    vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) ≤
      vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) + 1 := by
  have e1 : vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) =
      (vB' + L * (kc + jc)) + K1 * (L * (ka + ja)) + J1 * (L * (kb + jb)) := by ring
  have e2 : vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) + 1 =
      (vB + L * (kk + jj) + 1) + K1 * (L * kk) + J1 * (L * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (mulL _ γ)) (mulL _ δ)

lemma aff_eq {vB vB' L ka kb kc ja jb jc kk jj K1 J1 : ℕ} (γ : L * (ka + ja) = L * kk)
    (δ : L * (kb + jb) = L * jj) (h3 : vB' + L * (kc + jc) + 1 = vB + L * (kk + jj)) :
    vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) + 1 =
      vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) := by
  have e1 : vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) + 1 =
      (vB' + L * (kc + jc) + 1) + K1 * (L * (ka + ja)) + J1 * (L * (kb + jb)) := by ring
  have e2 : vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) =
      (vB + L * (kk + jj)) + K1 * (L * kk) + J1 * (L * jj) := by ring
  rw [e1, e2, γ, δ, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.rs.length
  b0 : C.b0 < (C.rg C.r0).bv.length
  v0 : (C.bs C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  rg : ∀ r < C.rs.length, okRegCoord (C.rg r) = true
  base : ∀ r < C.rs.length, ∀ b < (C.rg r).bv.length, C.bOk r b = true
  cert : ∀ ε < C.rs.length, ∀ ζ < C.rs.length, ¬ ε ≤ ζ → C.hasCert ε ζ = true

lemma facts (hc : C.ck = true) : Facts C := by
  unfold ck at hc
  simp only [bAnd, decT] at hc
  obtain ⟨⟨⟨⟨⟨⟨γ, δ⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨γ, δ, h3, h4, h5, ?_, ?_, ?_⟩
  · intro r ι
    have := all_range h6 ι
    simp only [bAnd] at this
    exact this.1
  · intro r ι b θ
    have := all_range h6 ι
    simp only [bAnd] at this
    exact all_range this.2 θ
  · intro ε γ' ζ δ' hne
    have := all_range (all_range h7 γ') δ'
    simp only [bOr, decT] at this
    exact this.resolve_left hne

section
variable {C}

lemma okBase_parts {r b : ℕ} (h : C.bOk r b = true) :
    okZone (C.rg r) (C.bs r b) = true ∧ okCoord (C.rg r) (C.bs r b) = true ∧ (C.rg r).kd ≤ 2 ∧
    ((C.bs r b).v = 0 → C.dec r b 0 0 = C.x0) ∧
    (∀ e < (C.adj (C.bs r b).i).length, ∀ c < ncases (C.rg r).kd,
      C.okOut (C.rg r) (C.bs r b) ((C.adj (C.bs r b).i).getD e edflt) (kkOf c) (jjOf c)
        (expOut r (C.rg r) (C.bs r b) ((C.adj (C.bs r b).i).getD e edflt) (kkOf c) (jjOf c)
          (((C.bs r b).out.getD e []).getD c (.f Tgt.dflt))) = true) ∧
    (∀ c < ncases (C.rg r).kd, (kkOf c = 0 ∧ jjOf c = 0 ∧ (C.bs r b).v = 0) ∨
      C.okPred (C.rg r) (C.bs r b) (kkOf c) (jjOf c)
        (C.expPred r (C.rg r) (C.bs r b) (kkOf c) (jjOf c) ((C.bs r b).pred.getD c (.f Tgt.dflt))) = true) ∧
    (∀ b2 < (C.rg r).bv.length, (C.bs r b2).x = (C.bs r b).x → (C.bs r b2).y = (C.bs r b).y →
      (C.bs r b2).i = (C.bs r b).i → b2 = b) := by
  unfold bOk at h
  simp only [bAnd, bOr, decT, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨hz, hco⟩, hk⟩, h0⟩, ho⟩, hp⟩, hd⟩ := h
  refine ⟨hz, hco, hk, ?_, ?_, ?_, ?_⟩
  · intro η; rcases h0 with h0 | h0
    · exact absurd η h0
    · exact h0
  · intro e he c hc
    exact all_range (all_range ho he) hc
  · intro c hc
    have := all_range hp hc
    simp only [bOr, decT] at this
    exact this
  · intro b2 hb2 hx hy hi
    have := all_range hd hb2
    simp only [bOr, decT, Bool.not_eq_true', decide_eq_false_iff_not] at this
    rcases this with h | h
    · exact h
    · exact absurd ⟨hx, hy, hi⟩ h

lemma out_sound (hc : C.ck = true) {r b k j : ℕ} (η : C.OK r b k j) {e : ℕ}
    (he : e < (C.adj (C.bs r b).i).length) :
    ∃ r' b' k' j', C.OK r' b' k' j' ∧
      C.dec r' b' k' j' = sh (C.dec r b k j) ((C.adj (C.bs r b).i).getD e edflt) ∧
      C.val r' b' k' j' ≤ C.val r b k j + 1 := by
  obtain ⟨ι, θ, κ, μ⟩ := η
  have F := facts C hc
  obtain ⟨-, -, hK, -, ho, -, -⟩ := okBase_parts (F.base r ι b θ)
  have hci := ci_lt hK κ μ
  have h := ho e he (ci k j) hci
  set t := expOut r (C.rg r) (C.bs r b) ((C.adj (C.bs r b).i).getD e edflt) (kkOf (ci k j))
    (jjOf (ci k j)) (((C.bs r b).out.getD e []).getD (ci k j) (.f Tgt.dflt))
  set d := (C.adj (C.bs r b).i).getD e edflt
  rw [kk_ci, jj_ci] at h
  unfold okOut at h
  simp only [bAnd, bOr, decT, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ι', θ'⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨ι', θ', ?_, ?_⟩, ?_, ?_⟩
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
    refine pExt ?_ (pExt ?_ ?_)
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

lemma pred_sound (hc : C.ck = true) {r b k j : ℕ} (η : C.OK r b k j)
    (hpos : 0 < C.val r b k j) :
    ∃ r' b' k' j', C.OK r' b' k' j' ∧ C.val r' b' k' j' + 1 = C.val r b k j ∧
      C.dec r b k j ∈ nbrs C.adj (C.dec r' b' k' j') := by
  obtain ⟨ι, θ, κ, μ⟩ := η
  have F := facts C hc
  obtain ⟨-, -, hK, -, -, hp, -⟩ := okBase_parts (F.base r ι b θ)
  have hci := ci_lt hK κ μ
  have h := hp (ci k j) hci
  set t := C.expPred r (C.rg r) (C.bs r b) (kkOf (ci k j)) (jjOf (ci k j))
    ((C.bs r b).pred.getD (ci k j) (.f Tgt.dflt))
  rw [kk_ci, jj_ci] at h
  rcases h with ⟨γ, δ, h3⟩ | h
  · exfalso
    unfold val at hpos
    split_ifs at γ δ with hk0 hj0 <;> simp_all
  unfold okPred at h
  simp only [bAnd, bOr, decT, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ι', θ'⟩, he⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨ι', θ', ?_, ?_⟩, ?_, ?_⟩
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
    rw [inFS, inMap]
    refine ⟨(C.adj (C.bs t.r t.b).i).getD t.e edflt, ?_, ?_⟩
    · rw [getE _ _ he]; exact elemIn he
    · have ek := kk_eq k
      have ej := kk_eq j
      set kk := (if k = 0 then 0 else 1 : ℕ)
      set jj := (if j = 0 then 0 else 1 : ℕ)
      unfold dec
      refine pExt ?_ (pExt ?_ ?_)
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

lemma zone_sound (hc : C.ck = true) {r b k j : ℕ} (η : C.OK r b k j) :
    ∀ f ∈ (C.rg r).tests, f.2.2 ≤ f.1 * (C.dec r b k j).1 + f.2.1 * (C.dec r b k j).2.1 := by
  obtain ⟨ι, θ, κ, μ⟩ := η
  have F := facts C hc
  obtain ⟨hz, -, -, -, -, -, -⟩ := okBase_parts (F.base r ι b θ)
  intro f hf
  unfold okZone at hz
  rw [lAll] at hz
  have h := hz f hf
  simp only [bAnd, bOr, decT] at h
  obtain ⟨⟨h0, γ⟩, δ⟩ := h
  have t1 : 0 ≤ (k : ℤ) * (f.1 * (C.rg r).Tx + f.2.1 * (C.rg r).Ty) := by
    rcases γ with γ | γ
    · rcases κ with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) γ
  have t2 : 0 ≤ (j : ℤ) * (f.1 * (C.rg r).Ux + f.2.1 * (C.rg r).Uy) := by
    rcases δ with δ | δ
    · rcases μ with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) δ
  unfold dec
  linarith

lemma cert_sum (x y : ℤ) (l : List (Bool × ℕ × ℕ)) (tf : Bool → ℕ → ℤ × ℤ × ℤ)
    (h : ∀ t ∈ l, (tf t.1 t.2.1).2.2 ≤ (tf t.1 t.2.1).1 * x + (tf t.1 t.2.1).2.1 * y) :
    (l.map (λ t ↦ (t.2.2 : ℤ) * (tf t.1 t.2.1).2.2)).sum ≤
      x * (l.map (λ t ↦ (t.2.2 : ℤ) * (tf t.1 t.2.1).1)).sum +
      y * (l.map (λ t ↦ (t.2.2 : ℤ) * (tf t.1 t.2.1).2.1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [lCons, sumC]
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (λ t ht ↦ h t (List.mem_cons_of_mem _ ht))
    have : (a.2.2 : ℤ) * (tf a.1 a.2.1).2.2 ≤ (a.2.2 : ℤ) * ((tf a.1 a.2.1).1 * x + (tf a.1 a.2.1).2.1 * y) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    nlinarith [this, hl]

lemma getD_test {l : List (ℤ × ℤ × ℤ)} {x y : ℤ}
    (h : ∀ f ∈ l, f.2.2 ≤ f.1 * x + f.2.1 * y) (i : ℕ) :
    (l.getD i (0, 0, 0)).2.2 ≤ (l.getD i (0, 0, 0)).1 * x + (l.getD i (0, 0, 0)).2.1 * y := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [getE _ _ hi]; exact h _ (elemIn hi)
  · rw [getD0 _ _ hi]; simp

lemma zones_lt (hc : C.ck = true) {ε ζ : ℕ} (γ : ε < C.rs.length)
    (δ : ζ < C.rs.length) (hne : ¬ ε ≤ ζ) (x y : ℤ)
    (z1 : ∀ f ∈ (C.rg ε).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.rg ζ).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  have F := facts C hc
  have hh := F.cert ε γ ζ δ hne
  unfold hasCert okCert at hh
  simp only [bAnd, decT] at hh
  obtain ⟨⟨s1, s2⟩, s3⟩ := hh
  set c2 := (C.csL.getD ε []).getD ζ []
  have := cert_sum x y c2 (λ s i ↦ C.toT ε s ζ i) (by
    intro t _
    unfold toT
    split_ifs
    · exact getD_test z2 _
    · exact getD_test z1 _)
  beta_reduce at this
  rw [s1, s2] at this
  linarith

lemma no_two_zones (hc : C.ck = true) {ε ζ : ℕ} (γ : ε < C.rs.length)
    (δ : ζ < C.rs.length) (hne : ε ≠ ζ) (x y : ℤ)
    (z1 : ∀ f ∈ (C.rg ε).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.rg ζ).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact zones_lt (C := C) hc δ γ (not_le.mpr h) x y z2 z1
  · exact zones_lt (C := C) hc γ δ (not_le.mpr h) x y z1 z2

lemma coord_unique {a a' c M : ℤ} {k k' : ℕ} (hM : 0 < M) (ha : c ≤ a) (ha' : a < c + M)
    (θ : c ≤ a') (θ' : a' < c + M) (h : a + k * M = a' + k' * M) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (k : ℤ) + 1 ≤ k' := by exact_mod_cast hl
    nlinarith
  · have : (k' : ℤ) + 1 ≤ k := by exact_mod_cast hl
    nlinarith

lemma dec_inj (hc : C.ck = true) {r b k j r' b' k' j' : ℕ} (η : C.OK r b k j)
    (η' : C.OK r' b' k' j') (h : C.dec r b k j = C.dec r' b' k' j') :
    r = r' ∧ b = b' ∧ k = k' ∧ j = j' := by
  have F := facts C hc
  by_cases ι : r = r'
  · subst ι
    refine ⟨rfl, ?_⟩
    obtain ⟨ι, θ, κ, μ⟩ := η
    obtain ⟨-, θ', κ', μ'⟩ := η'
    obtain ⟨-, hco, hK, -, -, -, hd⟩ := okBase_parts (F.base r ι b θ)
    obtain ⟨-, hco', -, -, -, -, -⟩ := okBase_parts (F.base r ι b' θ')
    have hrc := F.rg r ι
    unfold okRegCoord at hrc
    unfold okCoord at hco hco'
    simp only [bAnd, bOr, decT] at hrc hco hco'
    unfold dec at h
    simp only [pairEq] at h
    obtain ⟨hx, hy, hi⟩ := h
    have hkk : k = k' := by
      rcases hrc.1 with h0 | ⟨hM, hT⟩
      · rcases κ with h | h
        · omega
        · rcases κ' with h' | h'
          · omega
          · omega
      · rcases hco.1 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.1 with h0 | ⟨q1, q2⟩
        · omega
        have hU : (j : ℤ) * ((C.rg r).px * (C.rg r).Ux + (C.rg r).py * (C.rg r).Uy) =
            (j' : ℤ) * ((C.rg r).px * (C.rg r).Ux + (C.rg r).py * (C.rg r).Uy) := by
          rcases hrc.2 with δ | ⟨⟨⟨hU0, -⟩, -⟩, -⟩
          · rcases μ with h | h
            · omega
            rcases μ' with h' | h'
            · omega
            simp [h, h']
          · rw [hU0]; simp
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hT]
        have := congrArg (λ z ↦ (C.rg r).px * z) hx
        have δ := congrArg (λ z ↦ (C.rg r).py * z) hy
        linear_combination this + δ - hU
    subst hkk
    have hjj : j = j' := by
      rcases hrc.2 with h0 | ⟨⟨⟨hU0, hM⟩, hQ⟩, hT0⟩
      · rcases μ with h | h
        · omega
        · rcases μ' with h' | h'
          · omega
          · omega
      · rcases hco.2 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.2 with h0 | ⟨q1, q2⟩
        · omega
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hQ]
        have := congrArg (λ z ↦ (C.rg r).qx * z) hx
        have δ := congrArg (λ z ↦ (C.rg r).qy * z) hy
        linear_combination this + δ - (k : ℤ) * hT0 + (k : ℤ) * hT0
    subst hjj
    refine ⟨?_, rfl, rfl⟩
    exact (hd b' θ' (by linarith) (by linarith) hi.symm).symm
  · exfalso
    have z1 := zone_sound hc η
    have z2 := zone_sound hc η'
    rw [← h] at z2
    exact no_two_zones hc η.1 η'.1 ι _ _ z1 z2

lemma val_zero (hc : C.ck = true) {r b k j : ℕ} (η : C.OK r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨ι, θ, -, -⟩ := η
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r ι b θ)
  unfold val at h0
  have hv0 : (C.bs r b).v = 0 := by omega
  have hkj : C.L * (k + j) = 0 := by omega
  rcases Nat.mul_eq_zero.mp hkj with h | h
  · exact absurd h (Nat.pos_iff_ne_zero.mp F.Lpos)
  · have hk : k = 0 := by omega
    have hj : j = 0 := by omega
    subst hk hj
    exact hz hv0

lemma mem_nbrs {adj : Fin m → List (ℤ × ℤ × Fin m)} {x y : ℤ × ℤ × Fin m} :
    y ∈ nbrs adj x ↔ ∃ e < (adj x.2.2).length, y = sh x ((adj x.2.2).getD e edflt) := by
  unfold nbrs sh
  rw [inFS, inMap]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hd
    exact ⟨e, he, by rw [getE _ _ he]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, by rw [getE _ _ he]; exact elemIn he, rfl⟩

lemma ball_iff (hc : C.ck = true) (n : ℕ) (x : ℤ × ℤ × Fin m) :
    x ∈ ball C.adj C.x0 n ↔ ∃ r b k j, C.OK r b k j ∧ C.val r b k j ≤ n ∧ C.dec r b k j = x := by
  have F := facts C hc
  induction n generalizing x with
  | zero =>
    simp only [ball, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      refine ⟨C.r0, C.b0, 0, 0, ⟨F.r0, F.b0, Or.inr rfl, Or.inr rfl⟩, ?_, F.d0⟩
      unfold val; rw [F.v0]; simp
    · rintro ⟨r, b, k, j, η, h0, rfl⟩
      exact val_zero hc η h0
  | succ n ih =>
    simp only [ball, inU, inBU]
    constructor
    · rintro (h | ⟨z, hz, hxz⟩)
      · obtain ⟨r, b, k, j, η, hle, hd⟩ := (ih x).mp h
        exact ⟨r, b, k, j, η, by omega, hd⟩
      · obtain ⟨r, b, k, j, η, hle, rfl⟩ := (ih z).mp hz
        obtain ⟨e, he, rfl⟩ := mem_nbrs.mp hxz
        have he' : e < (C.adj (C.bs r b).i).length := he
        obtain ⟨r', b', k', j', η', hd', hval⟩ := out_sound hc η he'
        exact ⟨r', b', k', j', η', by omega, hd'⟩
    · rintro ⟨r, b, k, j, η, hle, rfl⟩
      rcases ltGe n (C.val r b k j) with hlt | hge
      · right
        obtain ⟨r', b', k', j', η', hval, hmem⟩ := pred_sound hc η (by omega)
        exact ⟨C.dec r' b' k' j', (ih _).mpr ⟨r', b', k', j', η', by omega, rfl⟩, hmem⟩
      · left
        exact (ih _).mpr ⟨r, b, k, j, η, hge, rfl⟩

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m]

def pCd (C : Cfg m) (r b n : ℕ) : ℕ :=
  if (C.rg r).kd = 0 then (if (C.bs r b).v = n then 1 else 0)
  else if (C.bs r b).v ≤ n ∧ C.L ∣ (n - (C.bs r b).v) then
    (if (C.rg r).kd = 1 then 1 else (n - (C.bs r b).v) / C.L + 1) else 0

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((lr C.rs.length).map (λ r ↦
    ((lr (C.rg r).bv.length).map (λ b ↦ C.pCd r b n)).sum)).sum

lemma emb_inj (r b : ℕ) : Function.Injective (λ p : ℕ × ℕ => (r, b, p.1, p.2)) := by
  intro p q h
  simp only [pairEq] at h
  exact pExt h.2.2.1 h.2.2.2

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.rg r).kd = 0 then (if (C.bs r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.bs r b).v ≤ n ∧ C.L ∣ (n - (C.bs r b).v) then
    (if (C.rg r).kd = 1 then {(r, b, (n - (C.bs r b).v) / C.L, 0)}
     else (Finset.HasAntidiagonal.antidiagonal ((n - (C.bs r b).v) / C.L) : Finset (ℕ × ℕ)).map ⟨_, emb_inj r b⟩)
  else ∅

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (fr C.rs.length).biUnion λ r ↦
    (fr (C.rg r).bv.length).biUnion λ b ↦ C.piece r b n

variable {C : Cfg m}

lemma val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨γ, δ, rfl⟩
    rw [Nat.mul_div_cancel' δ]; omega

lemma mem_piece (hL : 0 < C.L) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.rg r).kd ∨ k = 0) ∧
      (2 ≤ (C.rg r).kd ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.rg r).kd = 0
  · simp only [h0, if_true]
    by_cases γ : (C.bs r b).v = n
    · simp only [γ, if_true, Finset.mem_singleton, pairEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, by simp⟩
      · rintro ⟨rfl, rfl, hk, hj, η⟩
        have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        exact ⟨rfl, rfl, hk', hj'⟩
    · simp only [γ, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, hk, hj, η⟩
      have hk' : k = 0 := by omega
      have hj' : j = 0 := by omega
      subst hk' hj'
      simp at η
      exact γ η
  · simp only [h0, if_false]
    by_cases γ : (C.bs r b).v ≤ n ∧ C.L ∣ (n - (C.bs r b).v)
    · simp only [γ, and_self, if_true]
      by_cases δ : (C.rg r).kd = 1
      · simp only [δ, if_true, Finset.mem_singleton, pairEq]
        constructor
        · rintro ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
          rw [add_zero]
          exact (val_iff hL).mpr ⟨γ.1, γ.2, rfl⟩
        · rintro ⟨rfl, rfl, hk, hj, η⟩
          have hj' : j = 0 := by omega
          subst hj'
          rw [add_zero] at η
          exact ⟨rfl, rfl, ((val_iff hL).mp η).2.2, rfl⟩
      · simp only [δ, if_false]
        rw [Finset.mem_map]
        constructor
        · rintro ⟨⟨p1, p2⟩, hp, he⟩
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          simp only [Function.Embedding.coeFn_mk, pairEq] at he
          obtain ⟨rfl, rfl, rfl, rfl⟩ := he
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), ?_⟩
          exact (val_iff hL).mpr ⟨γ.1, γ.2, hp⟩
        · rintro ⟨rfl, rfl, -, -, η⟩
          exact ⟨(k, j), Finset.HasAntidiagonal.mem_antidiagonal.mpr ((val_iff hL).mp η).2.2, rfl⟩
    · simp only [γ, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, -, -, η⟩
      have := (val_iff hL).mp η
      exact γ ⟨this.1, this.2.1⟩

lemma mem_Sph (hL : 0 < C.L) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.OK r b k j ∧ C.val r b k j = n := by
  unfold Sph OK
  simp only [inBU, Finset.mem_range]
  constructor
  · rintro ⟨r', ι', b', θ', h⟩
    obtain ⟨rfl, rfl, hk, hj, η⟩ := (mem_piece hL).mp h
    exact ⟨⟨ι', θ', hk, hj⟩, η⟩
  · rintro ⟨⟨ι, θ, hk, hj⟩, η⟩
    exact ⟨r, ι, b, θ, (mem_piece hL).mpr ⟨rfl, rfl, hk, hj, η⟩⟩

lemma piece_fst (hL : 0 < C.L) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hL).mp h
  exact ⟨this.1, this.2.1⟩

lemma card_piece (r b n : ℕ) : (C.piece r b n).card = C.pCd r b n := by
  unfold piece pCd
  split_ifs <;> simp

lemma lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((lr n).map f).sum = ∑ i ∈ fr n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

lemma card_Sph (hL : 0 < C.L) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [cardBU, lsum_range]
  · apply fsC rfl
    intro r _
    rw [cardBU, lsum_range]
    · apply fsC rfl
      intro b _
      exact card_piece r b n
    · intro b1 _ b2 _ hne
      rw [onF, disjL]
      intro c γ δ
      exact hne ((piece_fst hL γ).2.symm.trans (piece_fst hL δ).2)
  · intro ε _ ζ _ hne
    rw [onF, disjL]
    intro c γ δ
    simp only [inBU] at γ δ
    obtain ⟨b1, -, γ⟩ := γ
    obtain ⟨b2, -, δ⟩ := δ
    exact hne ((piece_fst hL γ).1.symm.trans (piece_fst hL δ).1)

lemma ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, inU]
  exact Or.inl hx

lemma sphere_eq (hc : C.ck = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (λ c ↦ C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  have F := facts C hc
  ext x
  rw [Finset.mem_sdiff, Finset.mem_image, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, η, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph F.Lpos).mpr ⟨η, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, η, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨η, hval⟩ := (mem_Sph F.Lpos).mp hc'
    refine ⟨⟨r, b, k, j, η, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', η', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc η' η hd
    omega

lemma card_step (hc : C.ck = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have F := facts C hc
  have γ := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have δ : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph F.Lpos]
    rintro ⟨r, b, k, j⟩ γ ⟨r', b', k', j'⟩ δ hd
    obtain ⟨η, -⟩ := (mem_Sph F.Lpos).mp γ
    obtain ⟨η', -⟩ := (mem_Sph F.Lpos).mp δ
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc η η' hd
    rfl
  omega

lemma pcard_rec (hL : 0 < C.L) {r b n : ℕ} (η : (C.bs r b).v < n) :
    C.pCd r b (n + 2 * C.L) + C.pCd r b n = 2 * C.pCd r b (n + C.L) := by
  unfold pCd
  set v := (C.bs r b).v
  have e2 : n + 2 * C.L - v = (n - v) + C.L * 2 := by omega
  have e1 : n + C.L - v = (n - v) + C.L * 1 := by omega
  rw [e2, e1]
  have d2 : C.L ∣ (n - v) + C.L * 2 ↔ C.L ∣ (n - v) :=
    (dvdL (Dvd.intro 2 rfl))
  have d1 : C.L ∣ (n - v) + C.L * 1 ↔ C.L ∣ (n - v) :=
    (dvdL (Dvd.intro 1 rfl))
  have q2 : ((n - v) + C.L * 2) / C.L = (n - v) / C.L + 2 := by
    rw [Nat.add_mul_div_left _ _ hL]
  have q1 : ((n - v) + C.L * 1) / C.L = (n - v) / C.L + 1 := by
    rw [Nat.add_mul_div_left _ _ hL]
  simp only [d2, d1, q2, q1]
  split_ifs <;> omega

lemma A_rec (hc : C.ck = true) {V : ℕ}
    (hV : ∀ r < C.rs.length, ∀ b < (C.rg r).bv.length, (C.bs r b).v ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  have F := facts C hc
  unfold A
  rw [← lAdd, ← sumML]
  congr 1
  apply lMap
  intro r ι
  rw [inR] at ι
  rw [← lAdd, ← sumML]
  congr 1
  apply lMap
  intro b θ
  rw [inR] at θ
  exact pcard_rec F.Lpos (lt_of_le_of_lt (hV r ι b θ) hn)

end Cfg

lemma zero_of_window {g : ℕ → ℤ} {L N : ℕ} (hL0 : 0 < L) (hrec : ∀ n, N ≤ n → g (n + 2 * L) + g n = 2 * g (n + L))
    (hw : ∀ n, N ≤ n → n < N + 2 * L → g n = 0) : ∀ n, N ≤ n → g n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases ltGe n (N + 2 * L) with h | h
    · exact hw n hn h
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 * L := ⟨n - 2 * L, by omega⟩
      have γ := hrec n' (by omega)
      rw [ih n' (by omega) (by omega), ih (n' + L) (by omega) (by omega)] at γ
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
lemma coeff_mul_polyOf (a : ℕ → ℤ) (l : List ℤ) (n : ℕ) :
    coeff n (mk a * polyOf l) = conv a l n := by
  induction l generalizing n with
  | nil => simp [polyOf, conv]
  | cons c l ih =>
    rw [polyOf, mul_add, mul_comm (mk a) (C c), mul_left_comm, map_add, coeff_C_mul, coeff_mk]
    cases n with
    | zero => simp [conv]
    | succ n => rw [coeff_succ_X_mul, ih]; simp [conv]

open PowerSeries in
lemma coeff_polyOf (l : List ℤ) (n : ℕ) : coeff n (polyOf l) = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [polyOf]
  | cons c l ih =>
    cases n with
    | zero => simp [polyOf]
    | succ n => rw [polyOf, map_add, coeff_C, coeff_succ_X_mul, ih]; simp

open PowerSeries in
lemma gf_of_conv (a : ℕ → ℤ) (dl pl : List ℤ) (h : ∀ n, conv a dl n = pl.getD n 0) :
    mk a * polyOf dl = polyOf pl := by
  ext n
  rw [coeff_mul_polyOf, coeff_polyOf, h]

end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

def vbound (C : Cfg m) (V : ℕ) : Bool :=
  (lr C.rs.length).all (λ r ↦
    (lr (C.rg r).bv.length).all (λ b ↦ decide ((C.bs r b).v ≤ V)))

lemma vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.rs.length, ∀ b < (C.rg r).bv.length, (C.bs r b).v ≤ V := by
  intro r ι b θ
  have := all_range (all_range h ι) θ
  simpa using this

lemma lin_rec (hc : C.ck = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2) (n : ℕ) (hn : V ≤ n) :
    (cs.map λ p ↦ p.1 * (C.A (n + 2 * C.L + p.2) : ℤ)).sum +
      (cs.map λ p ↦ p.1 * (C.A (n + p.2) : ℤ)).sum =
      2 * (cs.map λ p ↦ p.1 * (C.A (n + C.L + p.2) : ℤ)).sum := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [lCons, sumC]
    have γ := ih (λ q hq ↦ hs q (List.mem_cons_of_mem _ hq))
    have hp := hs p (List.mem_cons_self ..)
    have δ := A_rec hc (vbound_spec hV) (n := n + p.2) (by omega)
    rw [show n + p.2 + 2 * C.L = n + 2 * C.L + p.2 by omega,
      show n + p.2 + C.L = n + C.L + p.2 by omega] at δ
    have h3 : (C.A (n + 2 * C.L + p.2) : ℤ) + C.A (n + p.2) = 2 * C.A (n + C.L + p.2) := by
      exact_mod_cast δ
    linear_combination γ + p.1 * h3

lemma lin_zero (hc : C.ck = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2)
    (hw : ∀ n < V + 2 * C.L, (cs.map λ p ↦ p.1 * (C.A (n + p.2) : ℤ)).sum = 0) :
    ∀ n, (cs.map λ p ↦ p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  have F := facts C hc
  intro n
  rcases ltGe n (V + 2 * C.L) with h | h
  · exact hw n h
  · refine zero_of_window (g := λ n ↦ (cs.map λ p ↦ p.1 * (C.A (n + p.2) : ℤ)).sum)
      (L := C.L) (N := V) F.Lpos (λ n hn ↦ lin_rec hc hV cs hs n hn) (λ n _ δ ↦ hw n δ) n
      (by omega)

end Cfg
end GalCert

namespace GalCert

lemma conv_cs (a : ℕ → ℤ) (l : List ℤ) (k : ℕ) :
    conv a l (k + l.length) = ((lr l.length).map λ i ↦ l.getD i 0 * a (k + l.length - i)).sum := by
  induction l generalizing k with
  | nil => simp [conv]
  | cons c l ih =>
    rw [List.length_cons, show k + (l.length + 1) = (k + l.length) + 1 by omega, conv, ih,
      List.range_succ_eq_map, lCons, sumC, List.map_map]
    simp only [List.getD_cons_zero, Nat.sub_zero, Function.comp_def, List.getD_cons_succ]
    congr 2
    apply lMap
    intro i hi
    rw [inR] at hi
    congr 2
    omega

def csOf (l : List ℤ) (M : ℕ) : List (ℤ × ℕ) := (lr l.length).map λ i ↦ (l.getD i 0, M - i)

lemma csOf_pos (l : List ℤ) (M : ℕ) (hM : l.length ≤ M) : ∀ p ∈ csOf l M, 1 ≤ p.2 := by
  intro p hp
  unfold csOf at hp
  rw [inMap] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [inR] at hi
  simp only
  omega

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

lemma gf_from (hc : C.ck = true) {V : ℕ} (hV : C.vbound V = true) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → a n = C.A n) (dl pl : List ℤ) (M : ℕ) (hM : dl.length ≤ M)
    (hP : pl.length ≤ M)
    (hw : ∀ n < V + 2 * C.L, ((csOf dl M).map λ p ↦ p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases ltGe n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + M := ⟨n - M, by omega⟩
    rw [getD0 _ _ (by omega),
      show k + M = (k + (M - dl.length)) + dl.length by omega, conv_cs]
    have hz := lin_zero hc hV (csOf dl M) (csOf_pos dl M hM) hw k
    unfold csOf at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply lMap
    intro i hi
    rw [inR] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + (M - dl.length) + dl.length - i = k + (M - i) by omega]

end Cfg
end GalCert

namespace P315306
open OMA.S_oeis_a315306

/- Vertices with the same displacement use the same rule after translating
the target vertex index. These maps take the block offsets first and the index last. -/
/-- The six affine coefficients of a transition, in 2-bit fields. -/
def stepTo (r b coef : ℕ) : GalCert.Rule :=
  .f ⟨r, b, coef % 4, (coef >>> 2) % 4, (coef >>> 4) % 4, (coef >>> 6) % 4, (coef >>> 8) % 4, (coef >>> 10) % 4, 0⟩

set_option maxHeartbeats 4000000 in
/-- The low 5 bits select a transition pattern. The remaining 4-bit slots
give region numbers and tile indices. Each tile contains 8 vertices. -/
def moveAt (code i : ℕ) : List GalCert.Rule :=
  let ξ := (code >>> 5) % 16
  let v0 := ξ * 8 + i
  let p1 := (code >>> 9) % 16
  let ν := p1 * 8 + i
  let p2 := (code >>> 13) % 16
  let v2 := p2 * 8 + i
  let p3 := (code >>> 17) % 16
  let v3 := p3 * 8 + i
  let p4 := (code >>> 21) % 16
  let v4 := p4 * 8 + i
  match code % 32 with
  | 0 => [.s v0 0, .s v0 0, .s v0 0, .s v0 0]
  | 1 => [.s v0 0, .s v0 0]
  | 2 => [stepTo ξ ν 0, stepTo ξ ν 1088]
  | 3 => [stepTo ξ ν 0, stepTo ξ ν 17]
  | 4 => [stepTo ξ ν 0, stepTo ξ ν 17, .s v2 0, .s v2 0]
  | 5 => [stepTo ξ ν 0, .s v2 0, stepTo ξ ν 20, .s v2 0]
  | 6 => [stepTo ξ ν 0, .s ν 0, stepTo ξ ν 20, .s ν 0]
  | 7 => [stepTo ξ ν 0, stepTo ξ ν 17, .s ν 0, .s ν 0]
  | 8 => [stepTo ξ ν 16, .s v2 0, stepTo ξ ν 36, .s v2 0]
  | 9 => [stepTo ξ ν 0]
  | 10 => [stepTo ξ ν 0, stepTo p2 v3 64]
  | 11 => [stepTo ξ ν 0, stepTo p2 v3 1]
  | 12 => [stepTo ξ ν 16, stepTo ξ ν 33, .s v2 0, .s v2 0]
  | 13 => [stepTo ξ ν 16, .s ν 0, stepTo ξ ν 36, .s ν 0]
  | 14 => [stepTo ξ ν 16, stepTo ξ ν 33, .s ν 0, .s ν 0]
  | 15 => [stepTo ξ ν 16, stepTo ξ ν 33]
  | 16 => [stepTo ξ ν 1024, stepTo ξ ν 2112]
  | 17 => [stepTo ξ ν 0, stepTo p2 ν 1]
  | 18 => [stepTo ξ ν 0, .s v2 0]
  | 19 => [stepTo ξ ν 0, stepTo p2 ν 64]
  | 20 => [stepTo ξ ν 0, stepTo p2 ν 1, stepTo p3 ν 4, .s v4 0]
  | 21 => [stepTo ξ ν 1024, stepTo ξ ν 2112, .s v2 0, .s v2 0]
  | 22 => [.s v0 0]
  | 23 => [stepTo ξ ν 0, stepTo p2 v3 64, .s v4 0, .s v4 0]
  | 24 => [stepTo ξ ν 0, .s ν 0, stepTo p2 ν 4, .s ν 0]
  | 25 => [stepTo ξ ν 0, .s v2 0, stepTo p3 v4 4, .s v2 0]
  | 26 => [stepTo ξ ν 0, stepTo p2 ν 64, .s ν 0, .s ν 0]
  | _ => []

def changeEdge (e : ℕ) : GalCert.Rule → GalCert.Rule
  | .s b _ => .s b e
  | .g r b => .f ⟨r, b, 0, 0, 0, 0, 0, 0, e⟩
  | .f t => .f { t with e := e }

/-- Subtracting a common distance offset leaves just 19 distinct tile profiles.
Each 9-bit entry gives a relative distance in 3 bits, the outgoing edge
leading back in 3 bits and its reverse edge in 3 bits. Index 7 selects an explicit predecessor for a boundary case. -/
def tileAt (x y : ℤ) (d0 d1 d2 d3 d4 : ℕ) (offset profile : ℕ)
    (other : List (List GalCert.Rule) := []) : List (GalCert.Base 8) :=
  let patterns : List ℕ := [3102536591643668776131, 1549959697757930828947, 2456918633762636564677, 2392391058576282878656, 1430113915699998302920, 1496655163418424162453, 2465133789347416480919, 2403071614534129885896, 521434124036778858132, 1496661672527394871958, 2456919196688967637654, 3102536591643649831995, 2393832198362399113920, 1434599500997610513096, 1551690205914747942035, 2456918633762636494909, 2392391058576230449856, 1430690376452301726408, 1496656289318331005077]
  let word := patterns.getD profile 0
  (List.finRange 8).map λ i ↦
    let edges := (adj i).map λ a ↦
      let act :=
        if a.1 = -1 ∧ a.2.1 = 0 then d0 else
        if a.1 = 0 ∧ a.2.1 = -1 then d1 else
        if a.1 = 0 ∧ a.2.1 = 0 then d2 else
        if a.1 = 0 ∧ a.2.1 = 1 then d3 else
        d4
      moveAt act a.2.2.val
    let bits := word >>> (9 * i.val)
    let k := (bits >>> 3) % 8
    let e := (bits >>> 6) % 8
    let pred := if k = 7 then other.getD e [] else (edges.getD k []).map (changeEdge e)
    ⟨x, y, i, offset + bits % 8, edges, pred⟩

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 8) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 0 0 201 1257 22 841 105 0 8 [[.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩]]⟩,
  ⟨1, -2, -1, 0, 0, [(1, -2, 0), (-1, 2, 0), (-2, -1, 5)], -2, -1, 5, 5, 0, 0, 0, 0,
    tileAt (-2) (-1) 3970 1263 1 885450 227 6 9⟩,
  ⟨1, 2, -1, 0, 0, [(1, 2, 0), (-1, -2, 0), (2, -1, 5)], 2, -1, 5, 5, 0, 0, 0, 0,
    tileAt 2 (-1) 1762 1264 1 66161 259 6 10⟩,
  ⟨1, 8, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1)], 1, 0, 1, 8, 0, 0, 0, 0,
    tileAt 1 0 57362 853738 1 862027 33 1 11 [[.s 1 2, .s 56 3], [.f ⟨0, 3, 0, 0, 0, 0, 0, 0, 3⟩, .s 57 4], [.f ⟨0, 4, 0, 0, 0, 0, 0, 0, 3⟩, .s 58 4]] ++
    tileAt 2 0 1 983114 33 991371 65 2 0 ++
    tileAt 3 0 33 258 65 291 97 3 0 ++
    tileAt 4 0 65 770 97 803 129 4 0 ++
    tileAt 5 0 97 1282 129 1315 161 5 0 ++
    tileAt 6 0 129 1794 161 1827 193 6 0 ++
    tileAt 7 0 161 2306 193 2339 225 7 0 ++
    tileAt 8 0 193 2818 225 2851 1 8 0⟩,
  ⟨1, 2, 1, 0, 0, [(-1, 2, 0), (1, -2, 0), (2, 1, 5)], 2, 1, 5, 5, 0, 0, 0, 0,
    tileAt 2 1 1859 74355 1 847 290 5 12⟩,
  ⟨1, -2, 1, 0, 0, [(-1, -2, 0), (1, 2, 0), (-2, 1, 5)], -2, 1, 5, 5, 0, 0, 0, 0,
    tileAt (-2) 1 3939 877259 1 848 322 5 13⟩,
  ⟨1, -8, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1)], -1, 0, 1, 8, 0, 0, 0, 0,
    tileAt (-1) 0 33 229611 1 221514 57362 1 14 [[.f ⟨0, 7, 0, 0, 0, 0, 0, 0, 0⟩, .s 61 0], [.f ⟨0, 7, 0, 0, 0, 0, 0, 0, 1⟩, .s 62 0]] ++
    tileAt (-2) 0 65 98353 33 90291 1 2 1 ++
    tileAt (-3) 0 97 3971 65 3938 33 3 1 ++
    tileAt (-4) 0 129 3459 97 3426 65 4 1 ++
    tileAt (-5) 0 161 2947 129 2914 97 5 1 ++
    tileAt (-6) 0 193 2435 161 2402 129 6 1 ++
    tileAt (-7) 0 225 1923 193 1890 161 7 1 ++
    tileAt (-8) 0 1 1411 225 1378 193 8 1⟩,
  ⟨2, -2, -1, 2, -1, [(-1, -2, 1), (1, -2, 1)], -1, -2, 1, 4, 1, -2, 1, 4,
    tileAt (-1) (-1) 8228 96 0 7307479 64 5 6 ++
    tileAt 0 (-2) 96 64 32 64 0 13 6 ++
    tileAt 0 (-1) 0 32 64 2367508 96 5 6 ++
    tileAt 1 (-1) 64 0 96 65656 8261 5 6⟩,
  ⟨2, 2, -1, 8, 0, [(0, -8, 1), (1, 2, 1)], 0, -8, 1, 8, 1, 2, 1, 8,
    tileAt 3 (-1) 57412 50933 0 1126 32 7 15 [[.s 1 2, .s 1 2, .s 56 3, .s 56 3], [.f ⟨2, 3, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨2, 3, 1, 0, 1, 0, 0, 0, 3⟩, .s 57 4, .s 57 4]] ++
    tileAt 4 (-1) 0 57420 32 1638 64 8 2 ++
    tileAt 5 (-1) 32 0 64 2150 96 9 2 ++
    tileAt 6 (-1) 64 32 96 2662 128 10 2 ++
    tileAt 7 (-1) 96 64 128 3174 160 11 2 ++
    tileAt 8 (-1) 128 96 160 3686 192 12 2 ++
    tileAt 9 (-1) 160 128 192 109 224 13 2 ++
    tileAt 10 (-1) 192 160 224 621 0 14 2⟩,
  ⟨2, 8, 0, 2, 1, [(1, -2, 1), (0, 8, 1)], 1, -2, 1, 8, 0, 8, 1, 8,
    tileAt 3 1 57477 1127 0 51016 32 6 16 [[.f ⟨4, 4, 0, 0, 0, 0, 0, 0, 3⟩, .s 58 4, .f ⟨4, 4, 0, 1, 1, 0, 0, 0, 3⟩, .s 58 4]] ++
    tileAt 4 1 0 1639 32 57480 64 7 3 ++
    tileAt 5 1 32 2151 64 0 96 8 3 ++
    tileAt 6 1 64 2663 96 32 128 9 3 ++
    tileAt 7 1 96 3175 128 64 160 10 3 ++
    tileAt 8 1 128 3687 160 96 192 11 3 ++
    tileAt 9 1 160 110 192 128 224 12 3 ++
    tileAt 10 1 192 622 224 160 0 13 3⟩,
  ⟨2, 2, 1, -2, 1, [(1, 2, 1), (-1, 2, 1)], 1, 2, 1, 4, -1, 2, 1, 4,
    tileAt (-1) 1 16549 16146649 0 96 32 4 7 ++
    tileAt 0 1 0 4882452 32 64 96 4 7 ++
    tileAt 0 2 96 32 64 32 0 12 7 ++
    tileAt 1 1 32 73850 96 0 16516 4 7⟩,
  ⟨2, -2, 1, -8, 0, [(0, 8, 1), (-1, -2, 1)], 0, 8, 1, 8, -1, -2, 1, 8,
    tileAt (-10) 1 224 49864 0 64 32 13 4 ++
    tileAt (-9) 1 0 57544 32 96 64 12 4 ++
    tileAt (-8) 1 32 3781 64 128 96 11 4 ++
    tileAt (-7) 1 64 11461 96 160 128 10 4 ++
    tileAt (-6) 1 96 19141 128 192 160 9 4 ++
    tileAt (-5) 1 128 26821 160 224 192 8 4 ++
    tileAt (-4) 1 160 34501 192 174 224 7 4 ++
    tileAt (-3) 1 192 42181 224 8533 167 6 17 [[.f ⟨5, 7, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨5, 7, 1, 0, 1, 0, 0, 0, 1⟩, .s 6 0, .s 6 0]]⟩,
  ⟨2, -8, 0, -2, -1, [(-1, 2, 1), (0, -8, 1)], -1, 2, 1, 8, 0, -8, 1, 8,
    tileAt (-10) (-1) 224 64 0 49868 32 14 5 ++
    tileAt (-9) (-1) 0 96 32 57548 64 13 5 ++
    tileAt (-8) (-1) 32 128 64 3780 96 12 5 ++
    tileAt (-7) (-1) 64 160 96 11460 128 11 5 ++
    tileAt (-6) (-1) 96 192 128 19140 160 10 5 ++
    tileAt (-5) (-1) 128 224 160 26820 192 9 5 ++
    tileAt (-4) (-1) 160 45 192 34500 224 8 5 ++
    tileAt (-3) (-1) 192 8424 224 42180 38 7 18 [[.f ⟨1, 7, 0, 0, 0, 0, 0, 0, 0⟩, .s 5 0, .f ⟨1, 7, 0, 1, 1, 0, 0, 0, 0⟩, .s 5 0]]⟩]

/- A separating combination takes one or two inequalities from the first region
and one from the second. The indices come first and missing weights are one. -/
def gap (i j : ℕ) (u : ℕ := 1) (v : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (true, j, v)]

def wedge (i j k : ℕ) (u : ℕ := 1) (v : ℕ := 1) (w : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (false, j, v), (true, k, w)]

/- Row i contains only the certificates separating i from regions j < i.
   For the reverse ordering, swap the hypotheses in no_two_zones. -/
def certsData : List (List (List (Bool × ℕ × ℕ))) :=
  -- Each pair of regions selects one of these separating inequalities.
  -- Row r holds r indices of 6 bits each, starting with column 0 at the low end.
  let choices : List (List (Bool × ℕ × ℕ)) := [gap 1 0, gap 0 0, gap 0 1, gap 1 1, wedge 0 1 0 2 1 2, gap 2 2, wedge 0 1 1 1 2 2, wedge 0 1 0 1 2 2, wedge 0 1 1 2 1 2, wedge 0 2 2 4 3 5, wedge 0 2 2 1 2, wedge 0 2 1 2, wedge 0 1 0 1 1 4, wedge 0 1 1 1 1 4, gap 0 0 1 8, gap 0 1 1 8, gap 1 1 1 8, gap 1 0 1 8, wedge 0 2 2 2 1 5, wedge 0 2 1 1 2 5, gap 2 1, wedge 0 2 3 2 1 5, wedge 0 2 1 3 4 5, wedge 0 2 1 2 1 5, wedge 0 2 0 1 2 5, wedge 1 2 0 3 4 5, wedge 0 2 2 1 2 5, gap 2 0, wedge 1 2 0 2, wedge 0 2 0 2, wedge 0 1 2 1 1 4, gap 0 2 1 8, gap 1 3 1 8, wedge 0 1 3 1 1 4, wedge 0 1 0 2 2, gap 0 3 1 8, gap 1 2 1 8]
  let rows : List ℕ := [0, 18, 595, 45716, 6119765, 157832792, 11980363547, 895503831262, 1030913274271, 18764733120672, 9575373015883809, 126409618220646883, 4631962120983167076]
  rows.zipIdx.map λ p ↦ (lr p.2).map λ k ↦
    choices.getD ((p.1 >>> (6 * k)) % 64) []

def cfg : GalCert.Cfg 8 := ⟨adj, (0, 0, 7), 8, regsData, certsData, 0, 7⟩

set_option maxRecDepth 100000 in
/-- Verify the distance and adjacency conditions one region at a time. -/
def valid (r : ℕ) : Bool :=
  GalCert.Cfg.okRegCoord (cfg.rg r) &&
  (lr (cfg.rg r).bv.length).all (λ b ↦ cfg.bOk r b)

set_option maxRecDepth 100000 in
lemma valid0 : valid 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma valid1 : valid 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma valid2 : valid 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma valid3 : valid 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma valid4 : valid 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma valid5 : valid 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma valid6 : valid 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma valid7 : valid 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma valid8 : valid 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma valid9 : valid 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma valid10 : valid 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma valid11 : valid 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma valid12 : valid 12 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma hc : cfg.ck = true := by
  rw [GalCert.Cfg.ck, bAnd, bAnd]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  rw [lAll]
  intro r ι
  rw [inR] at ι
  change r < 13 at ι
  interval_cases r
  exacts [valid0, valid1, valid2, valid3, valid4, valid5, valid6, valid7, valid8, valid9, valid10, valid11, valid12]

lemma hV : cfg.vbound 20 = true := by decide +kernel

lemma hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

lemma ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

/-- The first values of the sphere counts, checked in small blocks. -/
def tab : List ℕ := [1, 6, 10, 16, 20, 24, 30, 34, 40, 46, 50, 56, 60, 64, 70, 74, 80, 86, 90, 96, 100, 104, 110, 114, 120, 126, 130, 136, 140, 144, 150, 154, 160, 166, 170, 176, 180, 184, 190, 194, 200, 206, 210]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma tab0 : (lrs 0 5).map cfg.A = [1, 6, 10, 16, 20] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma tab5 : (lrs 5 5).map cfg.A = [24, 30, 34, 40, 46] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma tab10 : (lrs 10 5).map cfg.A = [50, 56, 60, 64, 70] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma tab15 : (lrs 15 5).map cfg.A = [74, 80, 86, 90, 96] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma tab20 : (lrs 20 5).map cfg.A = [100, 104, 110, 114, 120] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma tab25 : (lrs 25 5).map cfg.A = [126, 130, 136, 140, 144] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma tab30 : (lrs 30 5).map cfg.A = [150, 154, 160, 166, 170] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma tab35 : (lrs 35 5).map cfg.A = [176, 180, 184, 190, 194] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma tab40 : (lrs 40 3).map cfg.A = [200, 206, 210] := by decide +kernel

set_option maxRecDepth 10000 in
lemma tab_eq {n : ℕ} (hn : n < 43) : cfg.A n = tab.getD n 0 := by
  have h : (lr 43).map cfg.A = tab := by
    rw [show lr 43 = lrs 0 5 ++ lrs 5 5 ++ lrs 10 5 ++ lrs 15 5 ++ lrs 20 5 ++ lrs 25 5 ++ lrs 30 5 ++ lrs 35 5 ++ lrs 40 3 by decide +kernel]
    simp only [List.map_append, tab0, tab5, tab10, tab15, tab20, tab25, tab30, tab35, tab40]
    rfl
  have h' : n < ((lr 43).map cfg.A).length := by simpa using hn
  rw [← h, getE _ _ h']
  simp

set_option maxHeartbeats 4000000 in
lemma cert (cs : List (ℤ × ℕ)) (h : ∀ p ∈ cs, 36 + p.2 ≤ 43)
    (hw : ∀ n < 36, (cs.map λ p ↦ p.1 * (tab.getD (n + p.2) 0 : ℤ)).sum = 0) :
    ∀ n < 36, (cs.map λ p ↦ p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  intro n hn
  refine Eq.trans (congrArg List.sum ?_) (hw n hn)
  apply lMap
  intro p hp
  rw [tab_eq (n := n + p.2) (by have := h p hp; omega)]

set_option maxHeartbeats 4000000 in
lemma hrec : ∀ k, (([(1, 7), (-2, 6), (1, 5), (1, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map λ p ↦ p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (cert _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 4000000 in
lemma hgfw : ∀ n < 20 + 2 * cfg.L, ((GalCert.csOf [1, -2, 1, 0, 1, -2, 1] 7).map λ p ↦ p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  cert _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma hsmall : ∀ n < 7, GalCert.conv a [1, -2, 1, 0, 1, -2, 1] n = ([1, 4, -1, 2, -1, 4, 1] : List ℤ).getD n 0 := by
  have e : a = λ n ↦ if n < 43 then (tab.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [ha n h]
      split
      · rw [tab_eq (by assumption)]
      · rfl
  rw [e]
  decide +kernel

end P315306

open PowerSeries OMA.S_oeis_a315306 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315306.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    have h := P315306.hrec k
    simp only [lCons, List.map_nil, sumC, List.sum_nil] at h
    simp (disch := omega) only [Nat.reduceSubDiff, P315306.ha]
    linarith
  · have hD : ((X - 1)^2*(X^4 + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -2, 1, 0, 1, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^6 + 4*X^5 - X^4 + 2*X^3 - X^2 + 4*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 4, -1, 2, -1, 4, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P315306.hc P315306.hV a P315306.ha _ _ 7 (by decide) (by decide) P315306.hgfw P315306.hsmall
