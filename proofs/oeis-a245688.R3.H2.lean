import OMAReductions.R_oeis_a245688_R3
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Int.Fib.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
-- Credit: @cngilliland (adapted from writeups/2026-12-17-A245688/MixedParity.lean)

/-!
# A245688. The mixed parity exclusion

This file proves a stronger version of H2 in broniu155's proposed reduction
https://github.com/lefttosolve2/open-math-agents/pull/215660 .
The final theorem is parametric in the Lucas sequence because the odd-gap
hypotheses alone imply False.

The finite sieve and periodic Jacobi tables are checked by kernel reduction.
The descent uses integer Fibonacci indices to handle both reflected centers.
The second symbol table works modulo 1680 to allow a uniform extra factor 2.
-/

namespace A245688
open Int (fib)

/-! ## Quadratic character test -/

/-- A finite Euclidean Jacobi test. Zero also denotes exhausted fuel. -/
def js : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | n+1, a, b =>
    if b = 1 then 1
    else if a = 0 then 0
    else if a % 2 = 0 then
      if b % 8 = 3 ∨ b % 8 = 5 then -js n (a/2) b else js n (a/2) b
    else
      if a % 4 = 3 ∧ b % 4 = 3 then -js n (b%a) a else js n (b%a) a

theorem js_ok (n a b : ℕ) (hb : b%2 = 1) (h : js n a b ≠ 0) :
    jacobiSym a b = js n a b := by
  induction n generalizing a b with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    rw [js] at h ⊢
    split_ifs at h ⊢ with hb1 ha0 ha2 hsgn hsgn'
    · subst b
      exact jacobiSym.one_right _
    · contradiction
    · rw [← jacobiSym.even_odd (a := (a:ℤ)) (by omega) hb, if_pos hsgn,
          show (a:ℤ) / 2 = ↑(a/2) by omega, ih _ _ hb (by simpa using h)]
    · rw [← jacobiSym.even_odd (a := (a:ℤ)) (by omega) hb, if_neg hsgn,
          show (a:ℤ) / 2 = ↑(a/2) by omega, ih _ _ hb h]
    · have ha : a % 2 = 1 := by omega
      rw [← jacobiSym.quadratic_reciprocity_if ha hb, if_pos hsgn',
          jacobiSym.mod_left, ← Int.natCast_emod, ih _ _ ha (by simpa using h)]
    · have ha : a % 2 = 1 := by omega
      rw [← jacobiSym.quadratic_reciprocity_if ha hb, if_neg hsgn',
          jacobiSym.mod_left, ← Int.natCast_emod, ih _ _ ha h]

def sym (a : ℤ) (b : ℕ) : ℤ := js 44 (a % b).toNat b

theorem sym_ok (a : ℤ) (b : ℕ) (hb : b%2 = 1) (h : sym a b ≠ 0) :
    jacobiSym a b = sym a b := by
  unfold sym at *
  rw [jacobiSym.mod_left, ← js_ok 44 _ b hb h]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (b:ℤ) ≠ 0))]

theorem square_sym {a y : ℤ} {b : ℕ} (h : a ≡ y*y [ZMOD (b:ℤ)]) :
    jacobiSym a b ≠ -1 := by
  rw [jacobiSym.mod_left' h.eq, jacobiSym.mul_left]
  nlinarith [sq_nonneg (jacobiSym y b)]

/-! ## Periodic sieve certificates -/

def qr (p x y : ℕ) : Bool :=
  decide (js 44 ((5*x*y + p - 1) % p) p ≠ -1)

def test (ps : List ℕ) (v : ℕ × ℕ) : Bool :=
  ps.all fun p => qr p (Nat.fastFib v.1) (Nat.fastFib v.2)

def checks (t : ℕ) (ps : List ℕ) : Bool :=
  ps.all fun p => decide (p%2 = 1 ∧ Nat.fastFib t % p = 0 ∧ Nat.fastFib (t+1) % p = 1)

def lift (t r : ℕ) (ps : List ℕ) (vs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (vs.flatMap fun v => (List.range r).flatMap fun i =>
    (List.range r).map fun j => (v.1 + t*i, v.2 + t*j)).filter (test ps)

def good (j k : ℕ) : Bool :=
  let x := j%840
  let y := k%840
  let z := min x (840-x)
  decide ((y = 2 ∧ (z = 1 ∨ z = 3 ∨ z = 7 ∨ z = 9)) ∨ (y = 422 ∧ z = 419))

def p1 : List ℕ := [19]
def p2 : List ℕ := [17]
def p3 : List ℕ := [3,107]
def p4 : List ℕ := [11,31,41,61,181,541,2521,109441]
def p5 : List ℕ := [7,23,241,20641]
def p6 : List ℕ := [13,29,71,83,167,211,281,421,503,631,911,1009,45361]


theorem lift_append (t r : ℕ) (p : List ℕ) (a b : List (ℕ × ℕ)) :
    lift t r p (a ++ b) = lift t r p a ++ lift t r p b := by
  simp only [lift, List.flatMap_append, List.filter_append]

def V0 : List (ℕ × ℕ) := [(1,0)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk1_0 : lift 2 9 p1 [(1,0)] = [(1,2),(1,6),(1,8),(1,12),(3,2),(3,8),(3,10),(3,14),(5,2),(5,4),(5,6),(5,8),(5,10),(5,14),(7,2),(7,4),(7,6),(7,12),(9,2),(9,8),(9,10),(9,12),(9,16),(11,2),(11,4),(11,6),(11,12),(13,2),(13,4),(13,6),(13,8),(13,10),(13,14),(15,2),(15,8),(15,10),(15,14),(17,2),(17,6),(17,8),(17,12)] := by decide +kernel

def V1 : List (ℕ × ℕ) := [(1,2),(1,6),(1,8),(1,12),(3,2),(3,8),(3,10),(3,14),(5,2),(5,4),(5,6),(5,8),(5,10),(5,14),(7,2),(7,4),(7,6),(7,12),(9,2),(9,8),(9,10),(9,12),(9,16),(11,2),(11,4),(11,6),(11,12),(13,2),(13,4),(13,6),(13,8),(13,10),(13,14),(15,2),(15,8),(15,10),(15,14),(17,2),(17,6),(17,8),(17,12)]
theorem stage1 : lift 2 9 p1 V0 = V1 := by
  exact chk1_0
set_option maxHeartbeats 2000000 in
theorem periods1 : checks 18 p1 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk2_0 : lift 18 2 p2 [(1,2),(1,6),(1,8),(1,12),(3,2),(3,8),(3,10),(3,14),(5,2),(5,4),(5,6),(5,8),(5,10),(5,14),(7,2),(7,4),(7,6),(7,12),(9,2),(9,8),(9,10),(9,12),(9,16),(11,2)] = [(1,2),(19,20),(1,8),(1,26),(19,8),(19,26),(3,2),(21,20),(5,20),(23,2),(5,22),(23,4),(5,26),(23,8),(5,28),(23,10),(5,32),(23,14),(7,2),(7,20),(25,2),(25,20),(7,22),(25,4),(7,6),(25,24),(7,12),(25,30),(9,2),(9,20),(27,2),(27,20),(9,8),(9,26),(27,8),(27,26),(9,10),(9,28),(27,10),(27,28),(9,12),(9,30),(27,12),(27,30),(9,16),(9,34),(27,16),(27,34),(11,2),(11,20),(29,2),(29,20)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk2_1 : lift 18 2 p2 [(11,4),(11,6),(11,12),(13,2),(13,4),(13,6),(13,8),(13,10),(13,14),(15,2),(15,8),(15,10),(15,14),(17,2),(17,6),(17,8),(17,12)] = [(11,4),(29,22),(11,24),(29,6),(11,30),(29,12),(13,2),(31,20),(13,4),(31,22),(13,8),(31,26),(13,10),(31,28),(13,14),(31,32),(15,20),(33,2),(17,20),(35,2),(17,8),(17,26),(35,8),(35,26)] := by decide +kernel

def V2 : List (ℕ × ℕ) := [(1,2),(19,20),(1,8),(1,26),(19,8),(19,26),(3,2),(21,20),(5,20),(23,2),(5,22),(23,4),(5,26),(23,8),(5,28),(23,10),(5,32),(23,14),(7,2),(7,20),(25,2),(25,20),(7,22),(25,4),(7,6),(25,24),(7,12),(25,30),(9,2),(9,20),(27,2),(27,20),(9,8),(9,26),(27,8),(27,26),(9,10),(9,28),(27,10),(27,28),(9,12),(9,30),(27,12),(27,30),(9,16),(9,34),(27,16),(27,34),(11,2),(11,20),(29,2),(29,20),(11,4),(29,22),(11,24),(29,6),(11,30),(29,12),(13,2),(31,20),(13,4),(31,22),(13,8),(31,26),(13,10),(31,28),(13,14),(31,32),(15,20),(33,2),(17,20),(35,2),(17,8),(17,26),(35,8),(35,26)]
theorem stage2 : lift 18 2 p2 V1 = V2 := by
  change lift 18 2 p2 ([(1,2),(1,6),(1,8),(1,12),(3,2),(3,8),(3,10),(3,14),(5,2),(5,4),(5,6),(5,8),(5,10),(5,14),(7,2),(7,4),(7,6),(7,12),(9,2),(9,8),(9,10),(9,12),(9,16),(11,2)] ++ [(11,4),(11,6),(11,12),(13,2),(13,4),(13,6),(13,8),(13,10),(13,14),(15,2),(15,8),(15,10),(15,14),(17,2),(17,6),(17,8),(17,12)]) = _
  simp only [lift_append, chk2_0, chk2_1]
  rfl
set_option maxHeartbeats 2000000 in
theorem periods2 : checks 36 p2 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk3_0 : lift 36 2 p3 [(1,2),(19,20),(1,8),(1,26),(19,8),(19,26),(3,2),(21,20),(5,20),(23,2),(5,22),(23,4),(5,26),(23,8),(5,28),(23,10),(5,32),(23,14),(7,2),(7,20),(25,2),(25,20),(7,22),(25,4)] = [(1,2),(1,38),(37,2),(37,38),(3,2),(39,38),(23,2),(59,38),(5,26),(41,62),(23,14),(23,50),(59,14),(59,50),(7,2),(7,38),(43,2),(43,38),(25,2),(25,38),(61,2),(61,38),(7,22),(43,58)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk3_1 : lift 36 2 p3 [(7,6),(25,24),(7,12),(25,30),(9,2),(9,20),(27,2),(27,20),(9,8),(9,26),(27,8),(27,26),(9,10),(9,28),(27,10),(27,28),(9,12),(9,30),(27,12),(27,30),(9,16),(9,34),(27,16),(27,34)] = [(7,42),(43,6),(9,2),(45,38),(27,38),(63,2),(9,26),(45,62),(27,62),(63,26),(9,10),(45,46),(27,46),(63,10),(9,30),(9,66),(45,30),(45,66),(27,30),(27,66),(63,30),(63,66),(9,34),(45,70),(27,70),(63,34)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk3_2 : lift 36 2 p3 [(11,2),(11,20),(29,2),(29,20),(11,4),(29,22),(11,24),(29,6),(11,30),(29,12),(13,2),(31,20),(13,4),(31,22),(13,8),(31,26),(13,10),(31,28),(13,14),(31,32),(15,20),(33,2),(17,20),(35,2)] = [(11,2),(11,38),(47,2),(47,38),(29,2),(29,38),(65,2),(65,38),(29,58),(65,22),(29,6),(65,42),(13,38),(49,2),(31,62),(67,26),(13,14),(13,50),(49,14),(49,50),(33,38),(69,2),(35,2),(35,38),(71,2),(71,38)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk3_3 : lift 36 2 p3 [(17,8),(17,26),(35,8),(35,26)] = [] := by decide +kernel

def V3 : List (ℕ × ℕ) := [(1,2),(1,38),(37,2),(37,38),(3,2),(39,38),(23,2),(59,38),(5,26),(41,62),(23,14),(23,50),(59,14),(59,50),(7,2),(7,38),(43,2),(43,38),(25,2),(25,38),(61,2),(61,38),(7,22),(43,58),(7,42),(43,6),(9,2),(45,38),(27,38),(63,2),(9,26),(45,62),(27,62),(63,26),(9,10),(45,46),(27,46),(63,10),(9,30),(9,66),(45,30),(45,66),(27,30),(27,66),(63,30),(63,66),(9,34),(45,70),(27,70),(63,34),(11,2),(11,38),(47,2),(47,38),(29,2),(29,38),(65,2),(65,38),(29,58),(65,22),(29,6),(65,42),(13,38),(49,2),(31,62),(67,26),(13,14),(13,50),(49,14),(49,50),(33,38),(69,2),(35,2),(35,38),(71,2),(71,38)]
theorem stage3 : lift 36 2 p3 V2 = V3 := by
  change lift 36 2 p3 ([(1,2),(19,20),(1,8),(1,26),(19,8),(19,26),(3,2),(21,20),(5,20),(23,2),(5,22),(23,4),(5,26),(23,8),(5,28),(23,10),(5,32),(23,14),(7,2),(7,20),(25,2),(25,20),(7,22),(25,4)] ++ [(7,6),(25,24),(7,12),(25,30),(9,2),(9,20),(27,2),(27,20),(9,8),(9,26),(27,8),(27,26),(9,10),(9,28),(27,10),(27,28),(9,12),(9,30),(27,12),(27,30),(9,16),(9,34),(27,16),(27,34)] ++ [(11,2),(11,20),(29,2),(29,20),(11,4),(29,22),(11,24),(29,6),(11,30),(29,12),(13,2),(31,20),(13,4),(31,22),(13,8),(31,26),(13,10),(31,28),(13,14),(31,32),(15,20),(33,2),(17,20),(35,2)] ++ [(17,8),(17,26),(35,8),(35,26)]) = _
  simp only [lift_append, chk3_0, chk3_1, chk3_2, chk3_3]
  rfl
set_option maxHeartbeats 2000000 in
theorem periods3 : checks 72 p3 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_0 : lift 72 5 p4 [(1,2),(1,38),(37,2),(37,38)] = [(1,2),(181,182)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_1 : lift 72 5 p4 [(3,2),(39,38),(23,2),(59,38)] = [(3,2),(183,182),(239,2),(59,182)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_2 : lift 72 5 p4 [(5,26),(41,62),(23,14),(23,50)] = [] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_3 : lift 72 5 p4 [(59,14),(59,50),(7,2),(7,38)] = [(7,2)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_4 : lift 72 5 p4 [(43,2),(43,38),(25,2),(25,38)] = [(187,182),(241,2)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_5 : lift 72 5 p4 [(61,2),(61,38),(7,22),(43,58)] = [(61,182)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_6 : lift 72 5 p4 [(7,42),(43,6),(9,2),(45,38)] = [(9,2),(81,2),(189,182),(261,182)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_7 : lift 72 5 p4 [(27,38),(63,2),(9,26),(45,62)] = [(99,182),(171,182),(279,2),(351,2)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_8 : lift 72 5 p4 [(27,62),(63,26),(9,10),(45,46)] = [] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_9 : lift 72 5 p4 [(27,46),(63,10),(9,30),(9,66)] = [] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_10 : lift 72 5 p4 [(45,30),(45,66),(27,30),(27,66)] = [] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_11 : lift 72 5 p4 [(63,30),(63,66),(9,34),(45,70)] = [] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_12 : lift 72 5 p4 [(27,70),(63,34),(11,2),(11,38)] = [(299,182)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_13 : lift 72 5 p4 [(47,2),(47,38),(29,2),(29,38)] = [(119,2),(173,182)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_14 : lift 72 5 p4 [(65,2),(65,38),(29,58),(65,22)] = [(353,2)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_15 : lift 72 5 p4 [(29,6),(65,42),(13,38),(49,2)] = [(301,182),(121,2)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_16 : lift 72 5 p4 [(31,62),(67,26),(13,14),(13,50)] = [] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_17 : lift 72 5 p4 [(49,14),(49,50),(33,38),(69,2)] = [(177,182),(357,2)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk4_18 : lift 72 5 p4 [(35,2),(35,38),(71,2),(71,38)] = [(179,182),(359,2)] := by decide +kernel

def V4 : List (ℕ × ℕ) := [(1,2),(181,182),(3,2),(183,182),(239,2),(59,182),(7,2),(187,182),(241,2),(61,182),(9,2),(81,2),(189,182),(261,182),(99,182),(171,182),(279,2),(351,2),(299,182),(119,2),(173,182),(353,2),(301,182),(121,2),(177,182),(357,2),(179,182),(359,2)]
theorem stage4 : lift 72 5 p4 V3 = V4 := by
  change lift 72 5 p4 ([(1,2),(1,38),(37,2),(37,38)] ++ [(3,2),(39,38),(23,2),(59,38)] ++ [(5,26),(41,62),(23,14),(23,50)] ++ [(59,14),(59,50),(7,2),(7,38)] ++ [(43,2),(43,38),(25,2),(25,38)] ++ [(61,2),(61,38),(7,22),(43,58)] ++ [(7,42),(43,6),(9,2),(45,38)] ++ [(27,38),(63,2),(9,26),(45,62)] ++ [(27,62),(63,26),(9,10),(45,46)] ++ [(27,46),(63,10),(9,30),(9,66)] ++ [(45,30),(45,66),(27,30),(27,66)] ++ [(63,30),(63,66),(9,34),(45,70)] ++ [(27,70),(63,34),(11,2),(11,38)] ++ [(47,2),(47,38),(29,2),(29,38)] ++ [(65,2),(65,38),(29,58),(65,22)] ++ [(29,6),(65,42),(13,38),(49,2)] ++ [(31,62),(67,26),(13,14),(13,50)] ++ [(49,14),(49,50),(33,38),(69,2)] ++ [(35,2),(35,38),(71,2),(71,38)]) = _
  simp only [lift_append, chk4_0, chk4_1, chk4_2, chk4_3, chk4_4, chk4_5, chk4_6, chk4_7, chk4_8, chk4_9, chk4_10, chk4_11, chk4_12, chk4_13, chk4_14, chk4_15, chk4_16, chk4_17, chk4_18]
  rfl
set_option maxHeartbeats 2000000 in
theorem periods4 : checks 360 p4 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk5_0 : lift 360 2 p5 [(1,2),(181,182),(3,2),(183,182),(239,2),(59,182),(7,2),(187,182),(241,2),(61,182),(9,2),(81,2),(189,182),(261,182),(99,182),(171,182),(279,2),(351,2),(299,182),(119,2)] = [(1,2),(361,362),(181,542),(541,182),(3,2),(363,362),(239,2),(599,362),(59,542),(419,182),(7,2),(367,362),(241,2),(601,362),(61,182),(421,542),(9,2),(369,362),(81,2),(441,362),(279,362),(639,2),(351,362),(711,2),(299,542),(659,182),(119,362),(479,2)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk5_1 : lift 360 2 p5 [(173,182),(353,2),(301,182),(121,2),(177,182),(357,2),(179,182),(359,2)] = [(353,362),(713,2),(301,182),(661,542),(121,362),(481,2),(357,362),(717,2),(179,182),(539,542),(359,362),(719,2)] := by decide +kernel

def V5 : List (ℕ × ℕ) := [(1,2),(361,362),(181,542),(541,182),(3,2),(363,362),(239,2),(599,362),(59,542),(419,182),(7,2),(367,362),(241,2),(601,362),(61,182),(421,542),(9,2),(369,362),(81,2),(441,362),(279,362),(639,2),(351,362),(711,2),(299,542),(659,182),(119,362),(479,2),(353,362),(713,2),(301,182),(661,542),(121,362),(481,2),(357,362),(717,2),(179,182),(539,542),(359,362),(719,2)]
theorem stage5 : lift 360 2 p5 V4 = V5 := by
  change lift 360 2 p5 ([(1,2),(181,182),(3,2),(183,182),(239,2),(59,182),(7,2),(187,182),(241,2),(61,182),(9,2),(81,2),(189,182),(261,182),(99,182),(171,182),(279,2),(351,2),(299,182),(119,2)] ++ [(173,182),(353,2),(301,182),(121,2),(177,182),(357,2),(179,182),(359,2)]) = _
  simp only [lift_append, chk5_0, chk5_1]
  rfl
set_option maxHeartbeats 2000000 in
theorem periods5 : checks 720 p5 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_0 : lift 720 7 p6 [(1,2),(361,362)] = [(1,2),(2521,2522)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_1 : lift 720 7 p6 [(181,542),(541,182)] = [(3781,1262),(1261,3782)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_2 : lift 720 7 p6 [(3,2),(363,362)] = [(3,2),(2523,2522)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_3 : lift 720 7 p6 [(239,2),(599,362)] = [(1679,2),(4199,2522)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_4 : lift 720 7 p6 [(59,542),(419,182)] = [] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_5 : lift 720 7 p6 [(7,2),(367,362)] = [(7,2),(2527,2522)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_6 : lift 720 7 p6 [(241,2),(601,362)] = [(1681,2),(4201,2522)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_7 : lift 720 7 p6 [(61,182),(421,542)] = [] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_8 : lift 720 7 p6 [(9,2),(369,362)] = [(9,2),(2529,2522)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_9 : lift 720 7 p6 [(81,2),(441,362)] = [] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_10 : lift 720 7 p6 [(279,362),(639,2)] = [] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_11 : lift 720 7 p6 [(351,362),(711,2)] = [(2511,2522),(5031,2)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_12 : lift 720 7 p6 [(299,542),(659,182)] = [] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_13 : lift 720 7 p6 [(119,362),(479,2)] = [(839,2522),(3359,2)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_14 : lift 720 7 p6 [(353,362),(713,2)] = [(2513,2522),(5033,2)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_15 : lift 720 7 p6 [(301,182),(661,542)] = [] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_16 : lift 720 7 p6 [(121,362),(481,2)] = [(841,2522),(3361,2)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_17 : lift 720 7 p6 [(357,362),(717,2)] = [(2517,2522),(5037,2)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_18 : lift 720 7 p6 [(179,182),(539,542)] = [(3779,3782),(1259,1262)] := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem chk6_19 : lift 720 7 p6 [(359,362),(719,2)] = [(2519,2522),(5039,2)] := by decide +kernel

def V6 : List (ℕ × ℕ) := [(1,2),(2521,2522),(3781,1262),(1261,3782),(3,2),(2523,2522),(1679,2),(4199,2522),(7,2),(2527,2522),(1681,2),(4201,2522),(9,2),(2529,2522),(2511,2522),(5031,2),(839,2522),(3359,2),(2513,2522),(5033,2),(841,2522),(3361,2),(2517,2522),(5037,2),(3779,3782),(1259,1262),(2519,2522),(5039,2)]
theorem stage6 : lift 720 7 p6 V5 = V6 := by
  change lift 720 7 p6 ([(1,2),(361,362)] ++ [(181,542),(541,182)] ++ [(3,2),(363,362)] ++ [(239,2),(599,362)] ++ [(59,542),(419,182)] ++ [(7,2),(367,362)] ++ [(241,2),(601,362)] ++ [(61,182),(421,542)] ++ [(9,2),(369,362)] ++ [(81,2),(441,362)] ++ [(279,362),(639,2)] ++ [(351,362),(711,2)] ++ [(299,542),(659,182)] ++ [(119,362),(479,2)] ++ [(353,362),(713,2)] ++ [(301,182),(661,542)] ++ [(121,362),(481,2)] ++ [(357,362),(717,2)] ++ [(179,182),(539,542)] ++ [(359,362),(719,2)]) = _
  simp only [lift_append, chk6_0, chk6_1, chk6_2, chk6_3, chk6_4, chk6_5, chk6_6, chk6_7, chk6_8, chk6_9, chk6_10, chk6_11, chk6_12, chk6_13, chk6_14, chk6_15, chk6_16, chk6_17, chk6_18, chk6_19]
  rfl
set_option maxHeartbeats 2000000 in
theorem periods6 : checks 5040 p6 = true := by decide +kernel
theorem initial : V6.all (fun v => good v.1 v.2) = true := by decide +kernel

/-! ## Soundness of each lift -/

theorem fib_period {p t : ℕ} (h0 : Nat.fib t % p = 0) (h1 : Nat.fib (t+1) % p = 1)
    (n : ℕ) : Nat.fib (n%t) ≡ Nat.fib n [MOD p] := by
  have h (x : ℕ) : Nat.fib (x+t) ≡ Nat.fib x [MOD p] := by
    cases x with
    | zero => simpa [Nat.ModEq] using h0
    | succ x =>
      rw [show x+1+t=x+t+1 by omega,Nat.fib_add]
      unfold Nat.ModEq
      rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod (Nat.fib (x+1)), h0,h1]
      simp
  have step (i : ℕ) : Nat.fib (n%t) ≡ Nat.fib (n%t+t*i) [MOD p] := by
    induction i with
    | zero => simp [Nat.ModEq]
    | succ i ih =>
      rw [Nat.mul_succ, ← add_assoc]
      exact ih.trans (h _).symm
  simpa only [Nat.mod_add_div] using step (n/t)

theorem pass {t j k n : ℕ} {ps : List ℕ} (ht : checks t ps = true)
    (eqn : n^2+1=5*Nat.fib j*Nat.fib k) : test ps (j%t,k%t) = true := by
  rw [test,List.all_eq_true]
  intro p hp
  have E := (List.all_eq_true.mp ht p hp)
  simp only [decide_eq_true_eq,Nat.fastFib_eq] at E
  obtain ⟨ho,h0,h1⟩ := E
  have h := ((fib_period h0 h1 j).mul_left 5).mul (fib_period h0 h1 k)
  have he : 5*Nat.fib (j%t)*Nat.fib (k%t)+p-1 ≡ n*n [MOD p] := by
    rw [← eqn] at h
    have H := h.add_right (p-1)
    rw [show 5*Nat.fib (j%t)*Nat.fib (k%t)+p-1 =
          5*Nat.fib (j%t)*Nat.fib (k%t)+(p-1) by omega]
    refine H.trans ?_
    rw [show n^2+1+(p-1)=n*n+p by rw [sq]; omega]
    simp [Nat.ModEq]
  simp only [qr, decide_eq_true_eq,Nat.fastFib_eq]
  rw [show (5*Nat.fib (j%t)*Nat.fib (k%t)+p-1)%p = n*n%p from he]
  intro hj
  have hjs := js_ok 44 ((n*n)%p) p ho (by rw [hj]; decide)
  rw [hj,Int.natCast_emod,Int.natCast_mul,← jacobiSym.mod_left] at hjs
  exact square_sym (a := (n:ℤ)*n) (y := n) (b := p) (Int.ModEq.refl _) hjs

theorem decomp {t r : ℕ} (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    ∃ i < r, n%(t*r) = n%t+t*i := by
  have h : n%(t*r)%t = n%t := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  have h' := Nat.mod_add_div (n%(t*r)) t
  exact ⟨n%(t*r)/t, (Nat.div_lt_iff_lt_mul ht).mpr
    (by rw [mul_comm]; exact Nat.mod_lt _ (by positivity)),by omega⟩

theorem advance {j k n t r : ℕ} {ps : List ℕ} {v : List (ℕ × ℕ)}
    (eqn : n^2+1=5*Nat.fib j*Nat.fib k) (ht : 0 < t) (hr : 0 < r)
    (hc : checks (t*r) ps = true) (hv : (j%t,k%t) ∈ v) :
    (j%(t*r),k%(t*r)) ∈ lift t r ps v := by
  refine List.mem_filter.mpr ⟨?_,pass hc eqn⟩
  obtain ⟨i,hi,hj⟩ := decomp ht hr j
  obtain ⟨l,hl,hk⟩ := decomp ht hr k
  refine List.mem_flatMap.mpr ⟨_,hv,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩⟩
  exact List.mem_map.mpr ⟨l,List.mem_range.mpr hl,by simp only [hj,hk]⟩


theorem base_filter {j k n : ℕ} (hj : j%2=1) (hk : k%2=0)
    (he : n^2+1=5*Nat.fib j*Nat.fib k) : good j k = true := by
  have h0 : (j%2,k%2) ∈ V0 := by simp [hj,hk,V0]
  have h1 := advance (t := 2) (r := 9) he (by decide) (by decide) periods1 h0
  rw [stage1] at h1
  have h2 := advance (t := 18) (r := 2) he (by decide) (by decide) periods2 h1
  rw [stage2] at h2
  have h3 := advance (t := 36) (r := 2) he (by decide) (by decide) periods3 h2
  rw [stage3] at h3
  have h4 := advance (t := 72) (r := 5) he (by decide) (by decide) periods4 h3
  rw [stage4] at h4
  have h5 := advance (t := 360) (r := 2) he (by decide) (by decide) periods5 h4
  rw [stage5] at h5
  have h6 := advance (t := 720) (r := 7) he (by decide) (by decide) periods6 h5
  rw [stage6] at h6
  have h := List.all_eq_true.mp initial _ h6
  change good (j%5040) (k%5040) = true at h
  simpa only [good,Nat.mod_mod_of_dvd _ (by decide : 840 ∣ 5040)] using h

/-! ## Lucas identities -/

def L (s : ℤ) : ℤ := 2*fib (s+1) - fib s

theorem before (s : ℤ) : fib (s-1) = fib (s+1) - fib s := by
  have h := Int.fib_add_two (s-1)
  rw [show s-1+2=s+1 by omega, show s-1+1=s by omega] at h
  omega

theorem ladder (s : ℤ) : L (s+2) = L s + L (s+1) := by
  unfold L
  rw [show s+2+1=s+1+2 by omega, Int.fib_add_two (s+1), show s+1+1=s+2 by omega,
      Int.fib_add_two s]
  ring

theorem Ladd (s t : ℤ) :
    L (s+t) = (3*fib s - fib (s+1))*fib t + L s*fib (t+1) := by
  unfold L
  rw [show s+t+1=s+1+t by omega, Int.fib_add (s+1) t, Int.fib_add s t, before s,
      show s+1-1=s by omega]
  ring

theorem twin (s t : ℤ) (h : Even t) :
    L (s+t) + L (s-t) = L s * L t ∧
    L (s+t) - L (s-t) = 5 * fib s * fib t := by
  have hn : ¬ Even (t-1) := by rw [Int.even_iff] at *; omega
  rw [sub_eq_add_neg, Ladd s t, Ladd s (-t), Int.fib_neg t, if_pos h,
      show -t+1= -(t-1) by omega, Int.fib_neg (t-1), if_neg hn, before t]
  unfold L
  constructor <;> ring

theorem Ldouble (t : ℤ) (h : Even t) : L (2*t) = L t ^ 2 - 2 := by
  have e := (twin t t h).1
  rw [sub_self, show L 0=2 by decide, ← two_mul] at e
  linear_combination e

theorem jump {m : ℤ} {b : ℕ} (hm : Even m) (hb : (b:ℤ) ∣ L m) (x : ℤ) :
    L (x+2*m) ≡ -L x [ZMOD (b:ℤ)] := by
  have e := (twin (x+m) m hm).1
  rw [show x+m+m=x+2*m by ring,add_sub_cancel_right] at e
  rw [Int.modEq_iff_dvd,show -L x - L (x+2*m) = -(L (x+2*m)+L x) by ring,e]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right hb _)

theorem cycle {m : ℤ} {b : ℕ} (hm : Even m) (hb : (b:ℤ) ∣ L m) (x q : ℤ) :
    L (x+4*m*q) ≡ L x [ZMOD (b:ℤ)] := by
  have p (y : ℤ) : L (y+4*m) ≡ L y [ZMOD (b:ℤ)] := by
    rw [show y+4*m=y+2*m+2*m by ring]
    exact (jump hm hb _).trans (by simpa only [neg_neg] using (jump hm hb y).neg)
  induction q using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show x+4*m*(↑i+1)=x+4*m*↑i+4*m by ring]
    exact (p _).trans ih
  | pred i ih =>
    have e := p (x+4*m*(-↑i-1))
    rw [show x+4*m*(-↑i-1)+4*m=x+4*m*(-↑i) by ring] at e
    exact e.symm.trans ih

/-! ## Reduction to finite states -/

def W (e : ℕ) : ℤ := 4*2^e

theorem Wsucc (e : ℕ) : W (e+1) = 2*W e := by unfold W; rw [pow_succ]; ring
theorem Wpos (e : ℕ) : 4 ≤ W e := by
  induction e with
  | zero => decide
  | succ e ih => rw [Wsucc]; omega

theorem Weven (e : ℕ) (d : ℤ) : Even (W e*d) :=
  ⟨2*2^e*d, by unfold W; ring⟩

theorem Lpos {t : ℤ} (ht : 0 ≤ t) : 0 ≤ L t := by
  have hh := @Nat.fib_le_fib_succ t.toNat
  unfold L
  rw [Int.fib_of_nonneg ht, Int.fib_of_nonneg (by omega),
      show (t+1).toNat=t.toNat+1 by omega]
  omega

def half (x : ℕ) := if x%2 = 0 then x/2 else x

theorem half_dvd {x : ℤ} (hx : 0 ≤ x) : (half x.toNat : ℤ) ∣ x := by
  unfold half
  split
  · exact ⟨2,by omega⟩
  · rw [Int.toNat_of_nonneg hx]

def red (c x : ℤ) : ℤ :=
  let b := half (x % (8*(c.natAbs:ℤ))).toNat
  if b%2 = 1 then sym c b else 0

theorem red_ok {c x : ℤ} (hx : 0 ≤ x) (h : red c x ≠ 0) :
    Odd (half x.toNat) ∧ jacobiSym c (half x.toNat) = red c x := by
  let z := x.toNat
  let m := 4*c.natAbs
  have he : (x%(8*(c.natAbs:ℤ))).toNat = z%(2*m) := by
    rw [show x% (8*(c.natAbs:ℤ)) = (↑z:ℤ)%↑(2*m) by
      dsimp [z,m]; rw [Int.toNat_of_nonneg hx]; push_cast; ring_nf, ← Int.natCast_emod]
    exact Int.toNat_natCast _
  let b := half (z%(2*m))
  have hb : b % m = half z % m := by
    have h2 := Nat.mod_mod_of_dvd z (dvd_mul_right 2 m)
    dsimp [b,half]
    rw [h2]
    split
    · rw [Nat.mod_mul_right_div_self, Nat.mod_mod]
    · exact Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
  have h2m : 2 ∣ m := ⟨2*c.natAbs,by dsimp [m];ring⟩
  have hpar : b % 2 = half z % 2 := by
    rw [← Nat.mod_mod_of_dvd b h2m, hb, Nat.mod_mod_of_dvd _ h2m]
  unfold red at h ⊢
  rw [he] at h ⊢
  change (if b%2=1 then sym c b else 0) ≠ 0 at h
  have ho : b%2=1 := by by_contra hn; simp [hn] at h
  rw [if_pos ho] at h
  have ho' : Odd (half z) := Nat.odd_iff.mpr (hpar.symm.trans ho)
  refine ⟨ho',?_⟩
  change jacobiSym c (half z) = if b%2=1 then sym c b else 0
  rw [if_pos ho, ← sym_ok c b ho h, jacobiSym.mod_right c ho',
    jacobiSym.mod_right c (Nat.odd_iff.mpr ho), hb]

theorem red_congr {c x y : ℤ} (h : x ≡ y [ZMOD 8*(c.natAbs:ℤ)]) :
    red c x = red c y := by unfold red; rw [h.eq]

theorem recurrent {α : Type} (seq : ℕ → α) (P : α → Bool)
    (step : ∀ i j, seq i = seq j → seq (i+1) = seq (j+1))
    {l r : ℕ} (hlt : l < r) (he : seq r = seq l)
    (hc : (List.range r).all (fun n => P (seq n)) = true)
    (i : ℕ) : P (seq i) = true := by
  have hs (k : ℕ) : seq (r+k) = seq (l+k) := by
    induction k with
    | zero => exact he
    | succ k ih => exact step _ _ ih
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i < r
    · exact List.all_eq_true.mp hc i (List.mem_range.mpr h)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : r ≤ i)
    rw [hs]
    exact ih _ (by omega)

/-! ## The eleven constant obstructions -/

def bad : List ℤ := [-6,-11,-66,-171,11,-13,86,-88,227,-229,-4]
def ds : List ℤ := [1,3,5,7]
def modL (c d : ℤ) : ℕ → ℤ
  | 0 => L (4*d) % (8*(c.natAbs:ℤ))
  | e+1 => ((modL c d e)^2 - 2) % (8*(c.natAbs:ℤ))

theorem modL_ok (c d : ℤ) (e : ℕ) :
    L (W e*d) ≡ modL c d e [ZMOD 8*(c.natAbs:ℤ)] := by
  induction e with
  | zero => simp [modL,W,Int.ModEq]
  | succ e ih =>
    rw [Wsucc, mul_assoc, Ldouble _ (Weven e d), modL]
    refine ((ih.pow 2).sub (Int.ModEq.refl _)).trans ?_
    simp [Int.ModEq]

def states (c : ℤ) (e : ℕ) := ds.map fun d => modL c d e
def hits (c : ℤ) (v : List ℤ) : Bool := v.any fun x => decide (red c x = -1)

theorem state_step (c : ℤ) (i j : ℕ) (h : states c i = states c j) :
    states c (i+1) = states c (j+1) := by
  have h' := congrArg (List.map (fun x : ℤ => (x^2-2)%(8*(c.natAbs:ℤ)))) h
  simpa only [states,List.map_map,Function.comp_def,modL] using h'

def covers (c : ℤ) (l r : ℕ) : Prop :=
  l < r ∧ states c r = states c l ∧
  (List.range r).all (fun n => hits c (states c n)) = true

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check_constants {c : ℤ} (h : c ∈ bad) : ∃ l r, covers c l r := by
  simp only [bad,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,2,?_⟩; unfold covers; decide +kernel
  · refine ⟨0,2,?_⟩; unfold covers; decide +kernel
  · refine ⟨1,3,?_⟩; unfold covers; decide +kernel
  · refine ⟨1,4,?_⟩; unfold covers; decide +kernel
  · refine ⟨0,2,?_⟩; unfold covers; decide +kernel
  · refine ⟨1,4,?_⟩; unfold covers; decide +kernel
  · refine ⟨1,6,?_⟩; unfold covers; decide +kernel
  · refine ⟨3,5,?_⟩; unfold covers; decide +kernel
  · refine ⟨1,10,?_⟩; unfold covers; decide +kernel
  · refine ⟨0,9,?_⟩; unfold covers; decide +kernel
  · refine ⟨2,3,?_⟩; unfold covers; decide +kernel

theorem witness {c : ℤ} (hc : c ∈ bad) (e : ℕ) :
    ∃ d : ℤ, d ∣ 105 ∧ ∃ b : ℕ, (b:ℤ) ∣ L (W e*d) ∧ jacobiSym c b = -1 := by
  obtain ⟨l,r,hlt,he,ht⟩ := check_constants hc
  have h := recurrent (states c) (hits c) (state_step c) hlt he ht e
  obtain ⟨x,hx,hj⟩ := List.any_eq_true.mp h
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  have hv : 0 < d ∧ d ∣ 105 := by
    simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> decide
  have hp := Lpos (mul_nonneg (show 0 ≤ W e by have := Wpos e; omega) hv.1.le)
  have hn := (red_congr (modL_ok c d e)).trans (of_decide_eq_true hj)
  exact ⟨d,hv.2,_,half_dvd hp,(red_ok hp (by rw [hn];decide)).2.trans hn⟩

/-! ## Reciprocity for the doubled modulus -/

theorem drop_two (m : ℤ) {b : ℕ} (hb : b%8=7) :
    jacobiSym (2*m) b = jacobiSym m b := by
  rw [← jacobiSym.even_odd (a := 2*m) (by omega) (by omega : b%2=1), if_neg (by omega),
      show 2*m/2=m by omega]

theorem negsym (m : ℤ) {a : ℕ} (ha : Odd a) :
    jacobiSym (-m) a = if a%4=3 then -jacobiSym m a else jacobiSym m a := by
  rw [neg_eq_neg_one_mul, jacobiSym.mul_left,jacobiSym.mod_right (-1) ha]
  change jacobiSym (-1) (a%4) * _ = _
  have := Nat.odd_iff.mp ha
  rcases (show a%4=1 ∨ a%4=3 by omega) with h|h
  · rw [h,jacobiSym.one_right]; simp
  · rw [h,show jacobiSym (-1) 3 = -1 by norm_num]; simp

theorem flip {x c : ℤ} {b : ℕ} (hx : 0 ≤ x) (hb : b%8=7)
    (hd : x ∣ (b:ℤ)+c) (hr : red c x ≠ 0) :
    jacobiSym x b = red c x := by
  let a := half x.toNat
  obtain ⟨ha,hj⟩ := red_ok hx hr
  have h1 : (a:ℤ) ∣ (b:ℤ)+c := (half_dvd hx).trans hd
  have e : jacobiSym x b = jacobiSym a b := by
    unfold a half
    split
    · exact (congrArg (fun m => jacobiSym m b)
          (show x = 2*(↑(x.toNat/2):ℤ) by omega)).trans (drop_two _ hb)
    · rw [Int.toNat_of_nonneg hx]
  have hf : -(b:ℤ) ≡ c [ZMOD (a:ℤ)] := by
    rw [Int.modEq_iff_dvd, sub_neg_eq_add,add_comm]
    exact h1
  have hn : jacobiSym (-(b:ℤ)) a = red c x :=
    (jacobiSym.mod_left' hf.eq).trans hj
  rw [e,← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp ha) (by omega : b%2=1)]
  rw [negsym _ ha] at hn
  simpa only [show b%4=3 by omega,and_true] using hn

theorem red_odd {c x : ℤ} (hx : 0 ≤ x) (hx' : x%2=1) (h : red c x ≠ 0) :
    jacobiSym c x.toNat = red c x := by
  have hh : half x.toNat = x.toNat := if_neg (by omega)
  rw [← (red_ok hx h).2,hh]

theorem flipU {u x : ℤ} (hu : 0 ≤ u) (hu' : u%8=7) (hx : 0 ≤ x) (hx' : x%8=7)
    (he : x=u^2-2) : jacobiSym u x.toNat = 1 := by
  have hr : red 2 u = 1 := by
    have hh : u%16 = 7 ∨ u%16 = 15 := by omega
    unfold red
    change (let b := half (u%16).toNat; if b%2=1 then sym 2 b else 0) = 1
    rcases hh with h|h <;> rw [h] <;> decide +kernel
  have hd : u ∣ (x.toNat:ℤ)+2 := by
    rw [Int.toNat_of_nonneg hx,he,sub_add_cancel,pow_two]
    exact dvd_mul_right _ _
  exact (flip hu (by omega) hd (by rw [hr];decide)).trans hr

/-! ## Arithmetic identities for the last sign -/

theorem Lnear (u : ℤ) : L (u+2) = fib u + 3*fib (u+1) ∧
    L (u-2) = 3*fib (u+1)-4*fib u := by
  have h := ladder (u-2)
  have e := ladder (u-1)
  rw [show u-2+2=u by omega, show u-2+1=u-1 by omega] at h
  rw [show u-1+2=u+1 by omega, sub_add_cancel] at e
  have p : L (u+1) = 2*fib u + fib (u+1) := by
    unfold L
    rw [show u+1+1=u+2 by omega, Int.fib_add_two]
    ring
  rw [ladder, p]
  rw [p] at e
  unfold L at *
  constructor <;> omega

theorem identities {u : ℤ} (hu : Even u) :
    L (2*u)+7=L (u+2)*L (u-2) ∧
    L (2*u)+3=5*fib (u-1)*fib (u+1) ∧
    L u * L (2*u-1) = 5*fib u + L (2*u)*L (u-1) := by
  have e := (twin (u+2) (u-2) (by rw [Int.even_iff] at *;omega)).1
  rw [show u+2+(u-2)=2*u by omega,show u+2-(u-2)=4 by omega,show L 4=7 by decide] at e
  refine ⟨e,?_,?_⟩
  · have h1 := (twin u u hu).2
    rw [← two_mul, sub_self, show L 0=2 by decide] at h1
    have h2 := Ldouble u hu
    unfold L at h1 h2 ⊢
    rw [before]
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    linear_combination 5*h2 - h1
  · have h := (twin (u-1) u hu).1
    rw [show u-1+u=2*u-1 by omega,show u-1-u= -1 by omega,show L (-1)= -1 by decide] at h
    rw [show L (2*u-1)=L (u-1)*L u + 1 by omega,Ldouble u hu]
    unfold L
    rw [sub_add_cancel,before]
    ring

theorem jac_shift {u A D : ℤ} {b : ℕ}
    (hu : jacobiSym u b=1) (he : u*A ≡ D [ZMOD (b:ℤ)]) :
    jacobiSym A b = jacobiSym D b := by
  have h := jacobiSym.mod_left' he.eq
  rwa [jacobiSym.mul_left,hu,one_mul] at h

/-! ## Second recurrence table -/

def fp (u : ℤ) := (fib u % 1680, fib (u+1) % 1680)
def nxt (v : ℤ × ℤ) : ℤ × ℤ := ((v.1*(2*v.2-v.1)) % 1680, (v.2^2+v.1^2)%1680)
theorem fp2 (u : ℤ) : fp (2*u) = nxt (fp u) := by
  have a : fib u ≡ fib u%1680 [ZMOD 1680] := by simp [Int.ModEq]
  have b : fib (u+1) ≡ fib (u+1)%1680 [ZMOD 1680] := by simp [Int.ModEq]
  unfold fp nxt
  rw [Int.fib_two_mul,Int.fib_two_mul_add_one]
  exact Prod.ext (a.mul ((b.mul_left 2).sub a)).eq ((b.pow 2).add (a.pow 2)).eq

def fpState (e : ℕ) := (fp (W e),fp (W e*5))
theorem fpStep (i j : ℕ) (he : fpState i = fpState j) :
    fpState (i+1) = fpState (j+1) := by
  unfold fpState at *
  rw [Wsucc, Wsucc, mul_assoc 2 (W i), mul_assoc 2 (W j), fp2,fp2,fp2,fp2]
  exact congrArg (fun p => (nxt p.1, nxt p.2)) he

def probe (C t a b : ℤ) : Bool :=
  let u := 2*b-a
  let x := u^2-2
  decide (u%8=7 ∧ x%8=7 ∧ red (-10) x=1 ∧
    (if C=3 then red 7 (if t=1 then a+3*b else 3*b-4*a)
     else red 3 (if t=1 then b-a else b)) = -1)

def testTwo (C t : ℤ) (p : (ℤ × ℤ) × (ℤ × ℤ)) : Bool :=
  probe C t p.1.1 p.1.2 || probe C t p.2.1 p.2.2

def testAll (p : (ℤ × ℤ) × (ℤ × ℤ)) : Bool :=
  testTwo 3 1 p && testTwo 3 (-1) p && testTwo (-5) 1 p && testTwo (-5) (-1) p

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem hardTable (e : ℕ) : testAll (fpState e) = true := by
  exact recurrent fpState testAll fpStep (show 2<6 by decide) (by decide +kernel)
    (by decide +kernel) e

theorem probe_true {u C t : ℤ} (h : probe C t (fp u).1 (fp u).2 = true) :
    L u%8=7 ∧ (L u^2-2)%8=7 ∧ red (-10) (L u^2-2)=1 ∧
    (if C=3 then red 7 (if t=1 then fib u+3*fib (u+1) else 3*fib (u+1)-4*fib u)
     else red 3 (if t=1 then fib (u+1)-fib u else fib (u+1))) = -1 := by
  have a : fib u ≡ fib u%1680 [ZMOD 1680] := by simp [Int.ModEq]
  have b : fib (u+1) ≡ fib (u+1)%1680 [ZMOD 1680] := by simp [Int.ModEq]
  have hh := (b.mul_left 2).sub a
  have hx := (hh.pow 2).sub (Int.ModEq.refl 2)
  have R := red_congr (c := -10) (hx.of_dvd (by decide))
  have A := red_congr (c := 7) ((a.add (b.mul_left 3)).of_dvd (by decide))
  have B := red_congr (c := 7) (((b.mul_left 3).sub (a.mul_left 4)).of_dvd (by decide))
  have D := red_congr (c := 3) ((b.sub a).of_dvd (by decide))
  have E := red_congr (c := 3) (b.of_dvd (by decide))
  dsimp only [probe,fp] at h
  have h' := of_decide_eq_true h
  unfold L
  rw [(hh.of_dvd (by decide : (8:ℤ) ∣ 1680)).eq,
      (hx.of_dvd (by decide : (8:ℤ) ∣ 1680)).eq,R]
  by_cases ht : t = 1
  · rw [if_pos ht,if_pos ht,A,D]; rwa [if_pos ht,if_pos ht] at h'
  · rw [if_neg ht,if_neg ht,B,E]; rwa [if_neg ht,if_neg ht] at h'

/-! ## The last obstruction -/

theorem key_symbol {u C t : ℤ} (hu : Even u) (hp : 4 ≤ u)
    (hc : C=3 ∨ C= -5) (ht : t=1 ∨ t= -1)
    (h : probe C t (fp u).1 (fp u).2 = true) :
    jacobiSym (C+t*L (2*u-1)) (L (2*u)).toNat = -1 := by
  obtain ⟨hu8,hx8,h10,hr⟩ := probe_true h
  rw [← Ldouble u hu] at hx8 h10
  have hxp : 0 ≤ L (2*u) := Lpos (by omega)
  have hx : ((L (2*u)).toNat:ℤ) = L (2*u) := Int.toNat_of_nonneg hxp
  have hx7 : (L (2*u)).toNat%8=7 := by omega
  have hj := flipU (Lpos (by omega : 0 ≤ u)) hu8 hxp hx8 (Ldouble u hu)
  obtain ⟨h7,h3,hy⟩ := identities hu
  have hm : L u*(C+t*L (2*u-1)) ≡ C*L u + t*5*fib u [ZMOD ((L (2*u)).toNat:ℤ)] := by
    rw [hx,Int.modEq_iff_dvd]
    refine ⟨-t*L (u-1),?_⟩
    linear_combination -t*hy
  rw [jac_shift hj hm]
  rcases hc with rfl|rfl
  · rw [if_pos rfl] at hr
    have e : 3*L u+t*5*fib u = 2*L (u+2*t) := by
      rcases ht with rfl|rfl
      · rw [mul_one,(Lnear u).1];unfold L;ring
      · rw [show u+2*(-1)=u-2 by ring,(Lnear u).2];unfold L;ring
    have hd : L (u+2*t) ∣ ((L (2*u)).toNat:ℤ)+7 := by
      rw [hx,h7]
      rcases ht with rfl|rfl
      · rw [mul_one];exact dvd_mul_right _ _
      · rw [show u+2*(-1)=u-2 by ring];exact dvd_mul_left _ _
    have hr' : red 7 (L (u+2*t))= -1 := by
      rcases ht with rfl|rfl
      · rw [mul_one,(Lnear u).1];exact hr
      · rw [show u+2*(-1)=u-2 by ring,(Lnear u).2];rwa [if_neg (by decide : (-1:ℤ) ≠ 1)] at hr
    rw [e,drop_two _ hx7,flip (Lpos (by omega)) hx7 hd (by rw [hr'];decide),hr']
  · rw [if_neg (by decide : (-5:ℤ) ≠ 3)] at hr
    have e : -5*L u+t*5*fib u = -10*fib (u-t) := by
      rcases ht with rfl|rfl
      · rw [before];unfold L;ring
      · rw [sub_neg_eq_add];unfold L;ring
    have hd : fib (u-t) ∣ ((L (2*u)).toNat:ℤ)+3 := by
      rw [hx,h3]
      rcases ht with rfl|rfl
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · rw [sub_neg_eq_add];exact dvd_mul_left _ _
    have hr' : red 3 (fib (u-t))= -1 := by
      rcases ht with rfl|rfl
      · rw [before];exact hr
      · rw [sub_neg_eq_add];rwa [if_neg (by decide : (-1:ℤ) ≠ 1)] at hr
    have hfp : 0 ≤ fib (u-t) := by rw [Int.fib_of_nonneg (by omega)];omega
    have J := (red_odd hxp (by omega) (by rw [h10];decide : red (-10) (L (2*u)) ≠ 0)).trans h10
    rw [e,jacobiSym.mul_left,J,one_mul,flip hfp hx7 hd (by rw [hr'];decide),hr']

theorem key_witness (e : ℕ) {C t : ℤ} (hc : C=3 ∨ C= -5) (ht : t=1 ∨ t= -1) :
    ∃ d : ℤ, (d=1 ∨ d=5) ∧ ∃ b : ℕ, (b:ℤ) ∣ L (2*(W e*d)) ∧
        jacobiSym (C+t*L (2*(W e*d)-1)) b = -1 := by
  have h := hardTable e
  simp only [testAll,Bool.and_eq_true] at h
  have h' : testTwo C t (fpState e) = true := by
    rcases hc with rfl|rfl <;> rcases ht with rfl|rfl <;> tauto
  have hx : ∃ d : ℤ, (d=1 ∨ d=5) ∧ probe C t (fp (W e*d)).1 (fp (W e*d)).2 = true := by
    rcases Bool.or_eq_true_iff.mp h' with h1|h5
    · exact ⟨1,Or.inl rfl,by rw [mul_one];exact h1⟩
    · exact ⟨5,Or.inr rfl,h5⟩
  obtain ⟨d,hd,hh⟩ := hx
  have hp : 4 ≤ W e*d := by have := Wpos e; rcases hd with rfl|rfl <;> omega
  refine ⟨d,hd,_,?_,key_symbol (Weven e d) hp hc ht hh⟩
  rw [Int.toNat_of_nonneg (Lpos (by omega))]

/-! ## Shifts at a fixed binary digit -/

def phase (q : ℤ) := if q%2=0 then (1:ℤ) else -1

theorem rotation {m : ℤ} {b : ℕ} (hm : Even m) (hb : (b:ℤ) ∣ L m) (x q : ℤ) :
    L (x+2*m*q) ≡ phase q * L x [ZMOD (b:ℤ)] := by
  unfold phase
  split
  · rename_i h
    rw [one_mul,show x+2*m*q=x+4*m*(q/2) by
      have h' : q=2*(q/2) := by omega
      linear_combination 2*m*h']
    exact cycle hm hb _ _
  · rename_i h
    rw [neg_one_mul,show x+2*m*q=x+2*m+4*m*(q/2) by
      have h' : q=2*(q/2)+1 := by omega
      linear_combination 2*m*h']
    exact (cycle hm hb _ _).trans (jump hm hb _)

theorem turn (e : ℕ) {d : ℤ} {b : ℕ} (hd : d ∣ 105) (hb : (b:ℤ) ∣ L (W e*d))
    (x h : ℤ) :
    L (x+2*W e*105*h) ≡ phase h * L x [ZMOD (b:ℤ)] := by
  obtain ⟨a,ha⟩ := hd
  have ha' : a%2=1 := by
    have hs := congrArg (fun t : ℤ => t%2) ha
    change 105%2=(d*a)%2 at hs
    rw [Int.mul_emod] at hs
    by_contra h
    rw [show a%2=0 by omega, mul_zero] at hs
    omega
  have hh : phase (a*h) = phase h := by
    unfold phase
    rw [Int.mul_emod,ha',one_mul,Int.emod_emod]
  rw [ha,show x+2*W e*(d*a)*h=x+2*(W e*d)*(a*h) by ring,← hh]
  exact rotation (Weven e d) hb x _

theorem small (e : ℕ) (x y h g n : ℤ)
    (hn : n*n = L (x+2*W e*105*h)-L (y+2*W e*105*g)-1) :
    phase h*L x - phase g*L y - 1 ∉ bad := by
  intro hc
  obtain ⟨d,hd,b,hb,hj⟩ := witness hc e
  have eqn := ((turn e hd hb x h).sub (turn e hd hb y g)).sub (Int.ModEq.refl 1)
  rw [← hn] at eqn
  exact square_sym eqn.symm hj

theorem double_turn (e : ℕ) {d : ℤ} {b : ℕ} (hd : d=1 ∨ d=5)
    (hb : (b:ℤ) ∣ L (2*(W e*d))) (s t : ℤ) :
    L (3+W e*105*(4*s)) ≡ phase s * 4 [ZMOD (b:ℤ)] ∧
    L (-1+W e*105*(2+4*t)) ≡ phase t * L (2*(W e*d)-1) [ZMOD (b:ℤ)] := by
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℤ, 105=d*(4*a+1) ∧ 0 ≤ a := by
    rcases hd with rfl|rfl
    · exact ⟨26,by decide⟩
    · exact ⟨5,by decide⟩
  have hm : Even (2*(W e*d)) := ⟨W e*d, by ring⟩
  constructor
  · rw [ha,show 3+W e*(d*(4*a+1))*(4*s)=3+2*(2*(W e*d))*((4*a+1)*s) by ring]
    have hh : phase ((4*a+1)*s) = phase s := by
      unfold phase; rw [show (4*a+1)*s=4*(a*s)+s by ring];split_ifs <;> omega
    simpa only [hh,show L 3=4 by decide] using rotation hm hb 3 ((4*a+1)*s)
  · rw [ha,show -1+W e*(d*(4*a+1))*(2+4*t) =
          2*(W e*d)-1+2*(2*(W e*d))*(2*a+(4*a+1)*t) by ring]
    have hh : phase (2*a+(4*a+1)*t) = phase t := by
      unfold phase; rw [show (4*a+1)*t=4*(a*t)+t by ring];split_ifs <;> omega
    simpa only [hh] using rotation hm hb (2*(W e*d)-1) (2*a+(4*a+1)*t)

theorem no_last (e : ℕ) (s t n : ℤ)
    (hn : n*n=L (3+W e*105*(4*s))-L (-1+W e*105*(2+4*t))-1) : False := by
  have hc : phase s * 4 - 1 = 3 ∨ phase s * 4 - 1 = -5 := by
    unfold phase; split <;> decide
  have ht : -phase t = 1 ∨ -phase t = -1 := by unfold phase;split <;> decide
  obtain ⟨d,hd,b,hb,hj⟩ := key_witness e hc ht
  obtain ⟨hx,hy⟩ := double_turn e hd hb s t
  have h := (hx.sub hy).sub (Int.ModEq.refl 1)
  rw [← hn,show phase s*4-phase t*L (2*(W e*d)-1)-1 =
    phase s*4-1+ -phase t*L (2*(W e*d)-1) by ring] at h
  exact square_sym h.symm hj

/-! ## Descent -/

def centre (r : ℤ) : Prop := r=1 ∨ r=3 ∨ r=7 ∨ r=9

theorem up {r n h g : ℤ} (e : ℕ) (hr : centre r) (h0 : e=0 → h%2=g%2)
    (hn : n*n=L (r+2+W e*105*(h+g))-L (r-2+W e*105*(h-g))-1) :
    h%2=0 ∧ g%2=0 := by
  by_cases he : h%2=g%2
  · by_cases hd : h%2=0
    · exact ⟨hd,he.symm.trans hd⟩
    let s := (h+g)/2
    let t := (h-g)/2
    have hs : h+g=2*s := by dsimp [s];omega
    have ht : h-g=2*t := by dsimp [t];omega
    have hn' : n*n=L (r+2+2*W e*105*s)-L (r-2+2*W e*105*t)-1 := by
      rw [hs,ht] at hn
      convert hn using 1; ring_nf
    have hp := small e _ _ _ _ _ hn'
    by_cases hse : s%2=0
    · have hc : r = 1 := by
        rw [show phase s=1 from if_pos hse,show phase t= -1 from if_neg (by omega)] at hp
        rcases hr with rfl|rfl|rfl|rfl
        · rfl
        all_goals exact False.elim (hp (by decide +kernel))
      subst r
      have hj : h+g = 4*(s/2) := by omega
      have hk : h-g = 2+4*(t/2) := by omega
      rw [hj,hk] at hn
      exact False.elim (no_last e (s/2) (t/2) n hn)
    · rw [show phase s= -1 from if_neg hse,show phase t=1 from if_pos (by omega)] at hp
      rcases hr with rfl|rfl|rfl|rfl <;> exact False.elim (hp (by decide +kernel))
  · cases e with
    | zero => exact False.elim (he (h0 rfl))
    | succ e =>
      rw [Wsucc] at hn
      have hp := small e _ _ _ _ _ hn
      rw [show phase (h+g)= -1 from if_neg (by omega),show phase (h-g)= -1 from if_neg (by omega)] at hp
      rcases hr with rfl|rfl|rfl|rfl <;> exact False.elim (hp (by decide +kernel))

theorem infinite {r n : ℤ} (hr : centre r) (m : ℕ) (e : ℕ) (h g : ℤ)
    (hg : g.natAbs=m) (hg0 : g ≠ 0) (h0 : e=0 → h%2=g%2)
    (hn : n*n=L (r+2+W e*105*(h+g))-L (r-2+W e*105*(h-g))-1) : False := by
  induction m using Nat.strong_induction_on generalizing e h g with
  | h m ih =>
    obtain ⟨hh,hg'⟩ := up e hr h0 hn
    obtain ⟨a,ha⟩ := Int.dvd_of_emod_eq_zero hh
    obtain ⟨b,hb⟩ := Int.dvd_of_emod_eq_zero hg'
    refine ih b.natAbs (by omega) (e+1) a b rfl (by omega) (by omega) ?_
    rw [ha,hb] at hn
    rw [Wsucc]
    convert hn using 1; ring_nf

/-! ## Mixed parity exclusion -/

theorem centres {j k : ℕ} (hv : good j k = true) :
    ∃ J r h g : ℤ, (J=(j:ℤ) ∨ J= -(j:ℤ)) ∧ centre r ∧
      J=r+420*h ∧ (k:ℤ)=2+420*g ∧ h%2=g%2 := by
  unfold good at hv
  dsimp only at hv
  have h := of_decide_eq_true hv
  let z : ℤ := ↑(min (j%840) (840-j%840))
  rcases h with ⟨hy,hz⟩|⟨hy,hz⟩
  · have hc : centre z := by unfold centre z; omega
    by_cases hd : j%840 ≤ 420
    · refine ⟨j,z,((j:ℤ)-z)/420,((k:ℤ)-2)/420,Or.inl rfl,hc,?_⟩
      unfold z;omega
    · refine ⟨-(j:ℤ),z,(-(j:ℤ)-z)/420,((k:ℤ)-2)/420,Or.inr rfl,hc,?_⟩
      unfold z;omega
  · by_cases hd : j%840 ≤ 420
    · refine ⟨-(j:ℤ),1,(-(j:ℤ)-1)/420,((k:ℤ)-2)/420,Or.inr rfl,Or.inl rfl,?_⟩
      omega
    · refine ⟨j,1,((j:ℤ)-1)/420,((k:ℤ)-2)/420,Or.inl rfl,Or.inl rfl,?_⟩
      omega

/-- For an odd index and an even index, the even index must be 2. -/
theorem odd_even {n j k : ℕ} (hj : j%2=1) (hk : k%2=0)
    (hn : n^2+1=5*Nat.fib j*Nat.fib k) : k=2 := by
  by_contra hne
  obtain ⟨J,r,h,g,hJ,hr,hj',hk',hp⟩ := centres (base_filter hj hk hn)
  have hf : Int.fib J = (Nat.fib j:ℤ) := by
    rcases hJ with rfl|rfl
    · rfl
    · rw [Int.fib_neg,if_neg (by rw [Int.even_iff];omega), Int.fib_natCast]
  have ht := (twin J k (by rw [Int.even_iff];omega)).2
  rw [hf,Int.fib_natCast] at ht
  have hcast : (n:ℤ)^2+1=5*(Nat.fib j:ℤ)*(Nat.fib k:ℤ) := by exact_mod_cast hn
  apply infinite (n := n) hr g.natAbs 0 h g rfl (by omega) (fun _ => hp)
  rw [show W 0 = 4 by decide,show r+2+4*105*(h+g)=J+k by omega,
      show r-2+4*105*(h-g)=J-k by omega,ht,← hcast,pow_two,add_sub_cancel_right]

/-- An odd gap is impossible when both remaining Fibonacci factors exceed one. -/
theorem mixed_parity {n j k : ℕ} (hj : 1 < Nat.fib j) (hk : 1 < Nat.fib k)
    (hn : n^2+1=5*Nat.fib j*Nat.fib k) (hd : (k-j)%2=1) : False := by
  by_cases ho : j%2=1
  · have he := odd_even ho (by omega : k%2=0) hn
    rw [he,Nat.fib_two] at hk;omega
  · have he := odd_even (by omega : k%2=1) (by omega : j%2=0)
      (show n^2+1=5*Nat.fib k*Nat.fib j by rw [hn];ring)
    rw [he,Nat.fib_two] at hj;omega

theorem proposed_H2 (lucas : ℕ → ℕ) :
    ∀ n j k : ℕ, 0 < n → 5 < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k → (k - j) % 2 = 1 →
    n ≠ 99 → n ≠ 15075 → ∃ m, n = lucas (2 * m) := by
  intro n j k _ hj hk hn hd _ _
  exact (mixed_parity (by omega : 1 < Nat.fib j) (by omega : 1 < Nat.fib k) hn hd).elim

end A245688

theorem OMA.solution : OMA.R_oeis_a245688_R3.H2 :=
  A245688.proposed_H2 OMA.S_oeis_a245688.lucas
