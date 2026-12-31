import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# H3: residual ap bucket (ms0[24] ∈ g)

Residual arithmetic-progression bucket from `g-gasca-maeztu-7` PR #414105.
Degree-seven statement by @thatoneguy006; chart and sieve arguments adapted
from @drdedge (lefttosolve2/open-math-agents PR #354602, Apache-2.0) and
PR #396481, following Qiyue Tang (degree six, Lemmas 2.2 and 2.7) and
@nikcron (PR #286368, Apache-2.0).
-/

namespace DisjointRows
abbrev Pt := ℝ × ℝ
abbrev N := Finset Pt
end DisjointRows

namespace DisjointRows.Thin
open Finset
open scoped Classical
noncomputable section
abbrev Cell := Fin 7 × Fin 7 × Fin 7
abbrev Match := Finset Cell
abbrev Group := Finset Match

def clash (m n : Cell) : Prop := m.1 = n.1 ∨ m.2.1 = n.2.1 ∨ m.2.2 = n.2.2
def used (g : Group) : Match := g.biUnion id
def users (g : Group) (z : Cell) := g.filter fun l => z ∈ l
def tier (g : Group) (r : ℕ) := (used g).filter fun z => (users g z).card = r

structure Fits (table l : Match) : Prop where
  sub : l ⊆ table
  seven : l.card = 7
  first : l.image Prod.fst = univ
  second : l.image (fun z => z.2.1) = univ
  third : l.image (fun z => z.2.2) = univ

structure Packet (table : Match) (g : Group) : Prop where
  ten : g.card = 10
  fit : ∀ l ∈ g, Fits table l
  cap : ∀ z ∈ used g, (users g z).card ≤ 4
  slots : 58 + (tier g 1).card ≤ 2*(used g).card
  four : (tier g 4).card ≤ 4
  three : (tier g 3).card ≤ 6
  heavy : (tier g 4).card + (tier g 3).card ≤ 9
  pairs : 3*(tier g 4).card + (tier g 3).card ≤ 15
  pure : ∀ z ∈ tier g 4, ∀ w ∈ tier g 4,
    Disjoint (users g z) (users g w) ∨ 3 ≤ (users g z ∩ users g w).card
  free : ∀ z ∈ tier g 4, ∀ w ∈ tier g 4, z ≠ w → ¬ clash z w

structure Residual (g : Group) : Prop where
  chart : 4 ≤ (tier g 3).card → ∃ (f : Cell → N) (a b c d e h : Pt),
    ({a,b,c,d,e,h} : N).card = 6 ∧
    (∀ z ∈ tier g 4, f z = {b,c,d} ∨ f z = {c,a,e} ∨ f z = {a,b,h}) ∧
    (∀ z ∈ tier g 3, f z = {a,d} ∨ f z = {b,e} ∨ f z = {c,h} ∨
      f z = {d,e} ∨ f z = {d,h} ∨ f z = {e,h}) ∧
    (∀ z ∈ used g, ∀ w ∈ used g, z ≠ w → (f z ∩ f w).card ≤ 1) ∧
    (∀ z ∈ used g, ∀ w ∈ used g, z ≠ w → clash z w → Disjoint (f z) (f w)) ∧
    (∀ l ∈ g, ∀ p ∈ ({a,b,c,d,e,h} : N), ∃ z ∈ l, p ∈ f z)

def ap : Match := univ.filter fun z => z.1.val + z.2.1.val + z.2.2.val = 9
end
end DisjointRows.Thin


namespace DisjointRows.Thin
def ms0 : List (List Cell) := [
  [(0,5,4),(1,3,5),(2,1,6),(3,6,0),(4,4,1),(5,2,2),(6,0,3)],
  [(0,3,6),(1,4,4),(2,6,1),(3,1,5),(4,5,0),(5,2,2),(6,0,3)],
  [(0,4,5),(1,2,6),(2,5,2),(3,6,0),(4,1,4),(5,3,1),(6,0,3)],
  [(0,4,5),(1,6,2),(2,1,6),(3,2,4),(4,5,0),(5,3,1),(6,0,3)],
  [(0,3,6),(1,6,2),(2,2,5),(3,5,1),(4,1,4),(5,4,0),(6,0,3)],
  [(0,5,4),(1,2,6),(2,6,1),(3,1,5),(4,3,2),(5,4,0),(6,0,3)],
  [(0,3,6),(1,5,3),(2,2,5),(3,6,0),(4,4,1),(5,0,4),(6,1,2)],
  [(0,4,5),(1,2,6),(2,6,1),(3,3,3),(4,5,0),(5,0,4),(6,1,2)],
  [(0,5,4),(1,2,6),(2,4,3),(3,6,0),(4,0,5),(5,3,1),(6,1,2)],
  [(0,6,3),(1,4,4),(2,2,5),(3,0,6),(4,5,0),(5,3,1),(6,1,2)],
  [(0,3,6),(1,5,3),(2,6,1),(3,2,4),(4,0,5),(5,4,0),(6,1,2)],
  [(0,5,4),(1,2,6),(2,6,1),(3,3,3),(4,0,5),(5,4,0),(6,1,2)],
  [(0,6,3),(1,2,6),(2,3,4),(3,5,1),(4,0,5),(5,4,0),(6,1,2)],
  [(0,5,4),(1,3,5),(2,6,1),(3,0,6),(4,2,3),(5,4,0),(6,1,2)],
  [(0,4,5),(1,5,3),(2,1,6),(3,6,0),(4,3,2),(5,0,4),(6,2,1)],
  [(0,3,6),(1,6,2),(2,4,3),(3,1,5),(4,5,0),(5,0,4),(6,2,1)],
  [(0,4,5),(1,6,2),(2,1,6),(3,3,3),(4,5,0),(5,0,4),(6,2,1)],
  [(0,6,3),(1,3,5),(2,1,6),(3,4,2),(4,5,0),(5,0,4),(6,2,1)],
  [(0,3,6),(1,4,4),(2,5,2),(3,6,0),(4,0,5),(5,1,3),(6,2,1)],
  [(0,4,5),(1,6,2),(2,3,4),(3,0,6),(4,5,0),(5,1,3),(6,2,1)],
  [(0,5,4),(1,6,2),(2,1,6),(3,3,3),(4,0,5),(5,4,0),(6,2,1)],
  [(0,6,3),(1,3,5),(2,5,2),(3,0,6),(4,1,4),(5,4,0),(6,2,1)],
  [(0,4,5),(1,6,2),(2,1,6),(3,5,1),(4,2,3),(5,0,4),(6,3,0)],
  [(0,6,3),(1,2,6),(2,5,2),(3,1,5),(4,4,1),(5,0,4),(6,3,0)],
  [(0,5,4),(1,2,6),(2,6,1),(3,4,2),(4,0,5),(5,1,3),(6,3,0)],
  [(0,5,4),(1,6,2),(2,2,5),(3,0,6),(4,4,1),(5,1,3),(6,3,0)],
  [(0,6,3),(1,4,4),(2,1,6),(3,5,1),(4,0,5),(5,2,2),(6,3,0)],
  [(0,4,5),(1,5,3),(2,6,1),(3,0,6),(4,1,4),(5,2,2),(6,3,0)]]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem size_ms0 : ms0.length = 28 := by decide +kernel
end DisjointRows.Thin

namespace TraceSieve
abbrev Mask := Nat
def full (n : Nat) := (1 <<< (1 <<< n)) - 1
def vars : Nat → List Nat
| 0 => []
| n+1 => (vars n).map (fun m => m ||| (m <<< (1 <<< n))) ++ [full n <<< (1 <<< n)]

def step (x : Nat) : Nat → List Nat → List Nat
| _, [] => []
| p, a::as => (a ||| (x &&& p)) :: step x a as

def thresholds (one k : Nat) (xs : List Nat) :=
  xs.foldl (fun t x => step x one t) (List.replicate k 0)
def pick (xs is : List Nat) := is.map (fun i => xs[i]?.getD 0)
def slot (one : Nat) (xs is : List Nat) := thresholds one 5 (pick xs is)
def col (T : List (List Nat)) (i : Nat) := T.map (fun t => t[i]?.getD 0)
def test (one : Nat) (xs : List Nat) (G : List (List Nat)) : Nat :=
 let T := G.map (slot one xs)
 let a := thresholds one 11 xs
 let w := thresholds one 10 (col T 2)
 let u := thresholds one 5 (col T 3)
 let v := thresholds one 7 (T.map (fun t => t[2]?.getD 0 ^^^ t[3]?.getD 0))
 let tooMany := (col T 4).foldr Nat.lor 0
 a[9]?.getD 0 &&& (one ^^^ (tooMany ||| a[10]?.getD 0 ||| w[9]?.getD 0 ||| u[4]?.getD 0 ||| v[6]?.getD 0 ||| ((u[3]?.getD 0) &&& w[7]?.getD 0)))
end TraceSieve
namespace TraceSieve
def atBit (i : Nat) (x : Nat) := x.testBit i

end TraceSieve
namespace TraceSieve
structure Grid where
  supporters : List (List Nat)
  pairTests : List (Nat × Nat × List Nat)

def pairViolation (one : Nat) (xs fours : List Nat) (p : Nat × Nat × List Nat) : Nat :=
  let both := (fours[p.1]?.getD 0) &&& (fours[p.2.1]?.getD 0)
  match p.2.2 with
  | [] => both
  | ys =>
    let a := thresholds one 3 (pick xs ys)
    both &&& ((a[0]?.getD 0) ^^^ (a[2]?.getD 0))

def run (G : Grid) (n m hi : Nat) : Nat :=
  let one := full n
  let xs := vars n ++ (List.range m).map (fun i => if hi.testBit i then one else 0)
  let fours := col (G.supporters.map (slot one xs)) 3
  let bad := (G.pairTests.map (pairViolation one xs fours)).foldr Nat.lor 0
  test one xs G.supporters &&& (one ^^^ bad)

def mark (results : List Nat) : Nat :=
  results.foldr (fun x s => (1 <<< x) ||| s) 0

end TraceSieve
namespace TraceSieve
def grid0 : Grid := ⟨[[1, 4, 6, 10, 15, 18], [2, 3, 7, 14, 16, 19, 22, 27], [0, 5, 8, 11, 13, 20, 24, 25], [9, 12, 17, 21, 23, 26], [2, 5, 7, 8, 11, 12, 23, 24], [0, 13, 17, 21], [1, 9, 18, 26], [6, 10, 14, 27], [3, 4, 15, 16, 19, 20, 22, 25], [0, 3, 14, 16, 17, 20, 22, 26], [4, 6, 9, 25], [12, 19], [8, 15], [2, 18, 21, 23], [1, 5, 7, 10, 11, 13, 24, 27], [9, 13, 19, 21, 25, 27], [1, 5, 15, 23], [3, 10], [7, 11, 16, 20], [17, 24], [4, 12, 22, 26], [0, 2, 6, 8, 14, 18], [8, 10, 11, 12, 18, 20, 24, 26], [2, 4, 21, 27], [13, 22], [5, 14], [0, 6, 23, 25], [1, 3, 7, 9, 15, 16, 17, 19], [6, 7, 14, 15, 16, 17, 22, 23], [18, 19, 24, 25], [0, 1, 26, 27], [2, 3, 8, 9], [4, 5, 10, 11, 12, 13, 20, 21], [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21], [22, 23, 24, 25, 26, 27]], [(0, 1, []), (0, 2, []), (0, 3, []), (0, 4, []), (0, 5, []), (0, 6, [1, 18]), (0, 7, [6, 10]), (0, 8, [4, 15]), (0, 9, []), (0, 10, [4, 6]), (0, 11, []), (0, 12, [15]), (0, 13, [18]), (0, 14, [1, 10]), (0, 15, []), (0, 16, [1, 15]), (0, 17, [10]), (0, 18, []), (0, 20, [4]), (0, 21, [6, 18]), (0, 22, [10, 18]), (0, 23, [4]), (0, 25, []), (0, 26, [6]), (0, 27, [1, 15]), (0, 28, [6, 15]), (0, 29, [18]), (0, 30, [1]), (0, 31, []), (0, 32, [4, 10]), (0, 33, [1, 4]), (0, 34, [6, 10]), (0, 35, [15, 18]), (0, 36, []), (1, 2, []), (1, 3, []), (1, 4, [2, 7]), (1, 5, []), (1, 6, []), (1, 7, [14, 27]), (1, 8, [3, 16, 19, 22]), (1, 9, [3, 14, 16, 22]), (1, 10, []), (1, 11, [19]), (1, 12, []), (1, 13, [2]), (1, 14, [7, 27]), (1, 15, [19, 27]), (1, 16, []), (1, 17, [3]), (1, 18, [7, 16]), (1, 19, []), (1, 20, [22]), (1, 21, [2, 14]), (1, 22, []), (1, 23, [2, 27]), (1, 24, [22]), (1, 25, [14]), (1, 26, []), (1, 27, [3, 7, 16, 19]), (1, 28, [7, 14, 16, 22]), (1, 29, [19]), (1, 30, [27]), (1, 31, [2, 3]), (1, 32, []), (1, 33, [2, 3]), (1, 34, [7]), (1, 35, [14, 16, 19]), (1, 36, [22, 27]), (2, 3, []), (2, 4, [5, 8, 11, 24]), (2, 5, [0, 13]), (2, 6, []), (2, 7, []), (2, 8, [20, 25]), (2, 9, [0, 20]), (2, 10, [25]), (2, 11, []), (2, 12, [8]), (2, 13, []), (2, 14, [5, 11, 13, 24]), (2, 15, [13, 25]), (2, 16, [5]), (2, 17, []), (2, 18, [11, 20]), (2, 19, [24]), (2, 20, []), (2, 21, [0, 8]), (2, 22, [8, 11, 20, 24]), (2, 23, []), (2, 24, [13]), (2, 25, [5]), (2, 26, [0, 25]), (2, 27, []), (2, 28, []), (2, 29, [24, 25]), (2, 30, [0]), (2, 31, [8]), (2, 32, [5, 11, 13, 20]), (2, 33, [0, 5]), (2, 34, [8, 11, 13]), (2, 35, [20]), (2, 36, [24, 25]), (3, 4, [12, 23]), (3, 5, [17, 21]), (3, 6, [9, 26]), (3, 7, []), (3, 8, []), (3, 9, [17, 26]), (3, 10, [9]), (3, 11, [12]), (3, 12, []), (3, 13, [21, 23]), (3, 14, []), (3, 15, [9, 21]), (3, 16, [23]), (3, 18, []), (3, 19, [17]), (3, 20, [12, 26]), (3, 21, []), (3, 22, [12, 26]), (3, 23, [21]), (3, 24, []), (3, 26, [23]), (3, 27, [9, 17]), (3, 28, [17, 23]), (3, 29, []), (3, 30, [26]), (3, 31, [9]), (3, 32, [12, 21]), (3, 33, []), (3, 34, [9, 12]), (3, 35, [17, 21]), (3, 36, [23, 26]), (4, 5, []), (4, 6, []), (4, 7, []), (4, 8, []), (4, 9, []), (4, 10, []), (4, 11, [12]), (4, 12, [8]), (4, 13, [2, 23]), (4, 14, [5, 7, 11, 24]), (4, 15, []), (4, 16, [5, 23]), (4, 17, []), (4, 18, [7, 11]), (4, 19, [24]), (4, 20, [12]), (4, 21, [2, 8]), (4, 22, [8, 11, 12, 24]), (4, 23, [2]), (4, 24, []), (4, 25, [5]), (4, 26, [23]), (4, 27, [7]), (4, 28, [7, 23]), (4, 29, [24]), (4, 30, []), (4, 31, [2, 8]), (4, 32, [5, 11, 12]), (4, 33, [2, 5]), (4, 34, [7, 8, 11, 12]), (4, 35, []), (4, 36, [23, 24]), (5, 6, []), (5, 7, []), (5, 8, []), (5, 9, [0, 17]), (5, 10, []), (5, 11, []), (5, 13, [21]), (5, 14, [13]), (5, 15, [13, 21]), (5, 16, []), (5, 18, []), (5, 19, [17]), (5, 21, [0]), (5, 22, []), (5, 23, [21]), (5, 24, [13]), (5, 25, []), (5, 26, [0]), (5, 27, [17]), (5, 28, [17]), (5, 30, [0]), (5, 31, []), (5, 32, [13, 21]), (5, 33, [0]), (5, 34, [13]), (5, 35, [17, 21]), (5, 36, []), (6, 7, []), (6, 8, []), (6, 9, [26]), (6, 10, [9]), (6, 11, []), (6, 12, []), (6, 13, [18]), (6, 14, [1]), (6, 15, [9]), (6, 16, [1]), (6, 17, []), (6, 19, []), (6, 20, [26]), (6, 21, [18]), (6, 22, [18, 26]), (6, 23, []), (6, 26, []), (6, 27, [1, 9]), (6, 28, []), (6, 29, [18]), (6, 30, [1, 26]), (6, 31, [9]), (6, 32, []), (6, 33, [1]), (6, 34, [9]), (6, 35, [18]), (6, 36, [26]), (7, 8, []), (7, 9, [14]), (7, 10, [6]), (7, 12, []), (7, 13, []), (7, 14, [10, 27]), (7, 15, [27]), (7, 17, [10]), (7, 18, []), (7, 20, []), (7, 21, [6, 14]), (7, 22, [10]), (7, 23, [27]), (7, 24, []), (7, 25, [14]), (7, 26, [6]), (7, 27, []), (7, 28, [6, 14]), (7, 29, []), (7, 30, [27]), (7, 32, [10]), (7, 33, []), (7, 34, [6, 10]), (7, 35, [14]), (7, 36, [27]), (8, 9, [3, 16, 20, 22]), (8, 10, [4, 25]), (8, 11, [19]), (8, 12, [15]), (8, 13, []), (8, 14, []), (8, 15, [19, 25]), (8, 16, [15]), (8, 17, [3]), (8, 18, [16, 20]), (8, 19, []), (8, 20, [4, 22]), (8, 21, []), (8, 22, [20]), (8, 23, [4]), (8, 24, [22]), (8, 25, []), (8, 26, [25]), (8, 27, [3, 15, 16, 19]), (8, 28, [15, 16, 22]), (8, 29, [19, 25]), (8, 30, []), (8, 31, [3]), (8, 32, [4, 20]), (8, 33, [3, 4]), (8, 34, []), (8, 35, [15, 16, 19, 20]), (8, 36, [22, 25]), (9, 10, []), (9, 11, []), (9, 12, []), (9, 13, []), (9, 14, []), (9, 15, []), (9, 16, []), (9, 17, [3]), (9, 18, [16, 20]), (9, 19, [17]), (9, 20, [22, 26]), (9, 21, [0, 14]), (9, 22, [20, 26]), (9, 23, []), (9, 24, [22]), (9, 25, [14]), (9, 26, [0]), (9, 27, [3, 16, 17]), (9, 28, [14, 16, 17, 22]), (9, 29, []), (9, 30, [0, 26]), (9, 31, [3]), (9, 32, [20]), (9, 33, [0, 3]), (9, 34, []), (9, 35, [14, 16, 17, 20]), (9, 36, [22, 26]), (10, 11, []), (10, 12, []), (10, 13, []), (10, 14, []), (10, 15, [9, 25]), (10, 16, []), (10, 17, []), (10, 20, [4]), (10, 21, [6]), (10, 22, []), (10, 23, [4]), (10, 24, []), (10, 26, [6, 25]), (10, 27, [9]), (10, 28, [6]), (10, 29, [25]), (10, 30, []), (10, 31, [9]), (10, 32, [4]), (10, 33, [4]), (10, 34, [6, 9]), (10, 35, []), (10, 36, [25]), (11, 12, []), (11, 13, []), (11, 14, []), (11, 15, [19]), (11, 17, []), (11, 18, []), (11, 20, [12]), (11, 22, [12]), (11, 23, []), (11, 25, []), (11, 27, [19]), (11, 28, []), (11, 29, [19]), (11, 31, []), (11, 32, [12]), (11, 34, [12]), (11, 35, [19]), (11, 36, []), (12, 13, []), (12, 14, []), (12, 16, [15]), (12, 18, []), (12, 19, []), (12, 21, [8]), (12, 22, [8]), (12, 24, []), (12, 26, []), (12, 27, [15]), (12, 28, [15]), (12, 29, []), (12, 31, [8]), (12, 32, []), (12, 33, []), (12, 34, [8]), (12, 35, [15]), (13, 14, []), (13, 15, [21]), (13, 16, [23]), (13, 19, []), (13, 20, []), (13, 21, [2, 18]), (13, 22, [18]), (13, 23, [2, 21]), (13, 25, []), (13, 26, [23]), (13, 27, []), (13, 28, [23]), (13, 29, [18]), (13, 30, []), (13, 31, [2]), (13, 32, [21]), (13, 33, [2]), (13, 34, []), (13, 35, [18, 21]), (13, 36, [23]), (14, 15, [13, 27]), (14, 16, [1, 5]), (14, 17, [10]), (14, 18, [7, 11]), (14, 19, [24]), (14, 20, []), (14, 21, []), (14, 22, [10, 11, 24]), (14, 23, [27]), (14, 24, [13]), (14, 25, [5]), (14, 26, []), (14, 27, [1, 7]), (14, 28, [7]), (14, 29, [24]), (14, 30, [1, 27]), (14, 31, []), (14, 32, [5, 10, 11, 13]), (14, 33, [1, 5]), (14, 34, [7, 10, 11, 13]), (14, 35, []), (14, 36, [24, 27]), (15, 16, []), (15, 17, []), (15, 18, []), (15, 19, []), (15, 20, []), (15, 21, []), (15, 22, []), (15, 23, [21, 27]), (15, 24, [13]), (15, 26, [25]), (15, 27, [9, 19]), (15, 28, []), (15, 29, [19, 25]), (15, 30, [27]), (15, 31, [9]), (15, 32, [13, 21]), (15, 33, []), (15, 34, [9, 13]), (15, 35, [19, 21]), (15, 36, [25, 27]), (16, 17, []), (16, 18, []), (16, 19, []), (16, 20, []), (16, 21, []), (16, 22, []), (16, 23, []), (16, 25, [5]), (16, 26, [23]), (16, 27, [1, 15]), (16, 28, [15, 23]), (16, 29, []), (16, 30, [1]), (16, 32, [5]), (16, 33, [1, 5]), (16, 34, []), (16, 35, [15]), (16, 36, [23]), (17, 18, []), (17, 19, []), (17, 20, []), (17, 21, []), (17, 22, [10]), (17, 23, []), (17, 24, []), (17, 27, [3]), (17, 28, []), (17, 30, []), (17, 31, [3]), (17, 32, [10]), (17, 33, [3]), (17, 34, [10]), (17, 35, []), (18, 19, []), (18, 20, []), (18, 21, []), (18, 22, [11, 20]), (18, 24, []), (18, 25, []), (18, 27, [7, 16]), (18, 28, [7, 16]), (18, 29, []), (18, 31, []), (18, 32, [11, 20]), (18, 33, []), (18, 34, [7, 11]), (18, 35, [16, 20]), (18, 36, []), (19, 20, []), (19, 21, []), (19, 22, [24]), (19, 25, []), (19, 26, []), (19, 27, [17]), (19, 28, [17]), (19, 29, [24]), (19, 30, []), (19, 32, []), (19, 34, []), (19, 35, [17]), (19, 36, [24]), (20, 21, []), (20, 22, [12, 26]), (20, 23, [4]), (20, 24, [22]), (20, 26, []), (20, 27, []), (20, 28, [22]), (20, 30, [26]), (20, 31, []), (20, 32, [4, 12]), (20, 33, [4]), (20, 34, [12]), (20, 35, []), (20, 36, [22, 26]), (21, 22, [8, 18]), (21, 23, [2]), (21, 25, [14]), (21, 26, [0, 6]), (21, 27, []), (21, 28, [6, 14]), (21, 29, [18]), (21, 30, [0]), (21, 31, [2, 8]), (21, 32, []), (21, 33, [0, 2]), (21, 34, [6, 8]), (21, 35, [14, 18]), (21, 36, []), (22, 23, []), (22, 24, []), (22, 25, []), (22, 26, []), (22, 27, []), (22, 28, []), (22, 29, [18, 24]), (22, 30, [26]), (22, 31, [8]), (22, 32, [10, 11, 12, 20]), (22, 33, []), (22, 34, [8, 10, 11, 12]), (22, 35, [18, 20]), (22, 36, [24, 26]), (23, 24, []), (23, 25, []), (23, 26, []), (23, 27, []), (23, 28, []), (23, 29, []), (23, 30, [27]), (23, 31, [2]), (23, 32, [4, 21]), (23, 33, [2, 4]), (23, 34, []), (23, 35, [21]), (23, 36, [27]), (24, 25, []), (24, 26, []), (24, 27, []), (24, 28, [22]), (24, 29, []), (24, 30, []), (24, 32, [13]), (24, 33, []), (24, 34, [13]), (24, 35, []), (24, 36, [22]), (25, 26, []), (25, 27, []), (25, 28, [14]), (25, 30, []), (25, 31, []), (25, 32, [5]), (25, 33, [5]), (25, 34, []), (25, 35, [14]), (25, 36, []), (26, 27, []), (26, 28, [6, 23]), (26, 29, [25]), (26, 30, [0]), (26, 31, []), (26, 32, []), (26, 33, [0]), (26, 34, [6]), (26, 35, []), (26, 36, [23, 25]), (27, 28, [7, 15, 16, 17]), (27, 29, [19]), (27, 30, [1]), (27, 31, [3, 9]), (27, 32, []), (27, 33, [1, 3]), (27, 34, [7, 9]), (27, 35, [15, 16, 17, 19]), (27, 36, []), (28, 29, []), (28, 30, []), (28, 31, []), (28, 32, []), (28, 33, []), (28, 34, [6, 7]), (28, 35, [14, 15, 16, 17]), (28, 36, [22, 23]), (29, 30, []), (29, 31, []), (29, 32, []), (29, 33, []), (29, 34, []), (29, 35, [18, 19]), (29, 36, [24, 25]), (30, 31, []), (30, 32, []), (30, 33, [0, 1]), (30, 34, []), (30, 35, []), (30, 36, [26, 27]), (31, 32, []), (31, 33, [2, 3]), (31, 34, [8, 9]), (31, 35, []), (31, 36, []), (32, 33, [4, 5]), (32, 34, [10, 11, 12, 13]), (32, 35, [20, 21]), (32, 36, []), (33, 34, []), (33, 35, []), (33, 36, []), (34, 35, []), (34, 36, []), (35, 36, [])]⟩
end TraceSieve

namespace TraceSieve
def cand16 : List Nat := [500324]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block16 : run grid0 20 8 16 = mark cand16 := by decide +kernel
def cand17 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block17 : run grid0 20 8 17 = mark cand17 := by decide +kernel
def cand18 : List Nat := [626963, 624149, 230981, 624401, 231012]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block18 : run grid0 20 8 18 = mark cand18 := by decide +kernel
def cand19 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block19 : run grid0 20 8 19 = mark cand19 := by decide +kernel
def cand20 : List Nat := [660070, 553542, 402996, 159252, 222740, 451092, 436772, 500260, 420400, 483888]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block20 : run grid0 20 8 20 = mark cand20 := by decide +kernel
def cand21 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block21 : run grid0 20 8 21 = mark cand21 := by decide +kernel
def cand22 : List Nat := [34375, 83463, 544843, 561227, 528739, 526947, 529731, 86595, 563459, 626947, 35429, 279193, 531529, 595017, 284169, 263089, 557873, 83601, 297633, 542246, 530762, 594250, 94282, 657762, 53860]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block22 : run grid0 20 8 22 = mark cand22 := by decide +kernel
def cand23 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block23 : run grid0 20 8 23 = mark cand23 := by decide +kernel
def cand24 : List Nat := [542231, 595463, 543507, 594707, 551443, 624149, 690709, 575001, 369177, 827929, 542513, 475697, 854801, 920337, 554513, 476689, 477713, 887313, 889361, 385553, 483857, 500241, 893457, 667726, 674326, 451092, 500244, 288312]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block24 : run grid0 20 8 24 = mark cand24 := by decide +kernel
def cand25 : List Nat := [624133, 543506]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block25 : run grid0 20 8 25 = mark cand25 := by decide +kernel
def cand26 : List Nat := [20763, 528667, 17947, 542995, 622867, 545299, 558617, 560393, 623881, 541489, 330513, 623377, 631057, 116241, 624145, 625169, 590170]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block26 : run grid0 20 8 26 = mark cand26 := by decide +kernel
def cand27 : List Nat := [526666]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block27 : run grid0 20 8 27 = mark cand27 := by decide +kernel
def cand28 : List Nat := [83463, 149011, 83477, 149013, 591381, 90645, 91653, 336409, 787249, 297745, 330513, 396049, 789265, 566033, 411153, 673297, 352785, 418321, 369169, 664646, 91654, 550406, 418328]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block28 : run grid0 20 8 28 = mark cand28 := by decide +kernel
def cand29 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block29 : run grid0 20 8 29 = mark cand29 := by decide +kernel
def cand30 : List Nat := [264459, 21003, 526611, 526435, 529667, 788739, 83459, 83461, 525105, 264977, 83473, 91142]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block30 : run grid0 20 8 30 = mark cand30 := by decide +kernel
def cand31 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block31 : run grid0 20 8 31 = mark cand31 := by decide +kernel
def cand48 : List Nat := [150118, 258054, 234084, 183844, 247332]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block48 : run grid0 20 8 48 = mark cand48 := by decide +kernel
def cand49 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block49 : run grid0 20 8 49 = mark cand49 := by decide +kernel
def cand50 : List Nat := [626695, 217155, 626755, 590926, 102478, 593998, 196966, 19046, 68198, 84070, 149606, 198758, 657510, 51750, 84518, 150054, 229702, 182342, 231494, 118854, 184390, 217158, 233542, 626758, 237638, 20842, 55562, 229988, 230980]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block50 : run grid0 20 8 50 = mark cand50 := by decide +kernel
def cand51 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block51 : run grid0 20 8 51 = mark cand51 := by decide +kernel
def cand52 : List Nat := [333321, 133734, 150054, 395814]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block52 : run grid0 20 8 52 = mark cand52 := by decide +kernel
def cand53 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block53 : run grid0 20 8 53 = mark cand53 := by decide +kernel
def cand54 : List Nat := [66637, 67085, 70669, 332809, 69710, 528462, 131430, 2662, 18534, 67686, 133222, 18982, 133670, 133446, 86086, 102470, 136454, 395526, 151626, 168036]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block54 : run grid0 20 8 54 = mark cand54 := by decide +kernel
def cand55 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block55 : run grid0 20 8 55 = mark cand55 := by decide +kernel
def cand56 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block56 : run grid0 20 8 56 = mark cand56 := by decide +kernel
def cand57 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block57 : run grid0 20 8 57 = mark cand57 := by decide +kernel
def cand58 : List Nat := [18714, 18538, 21770, 280842]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block58 : run grid0 20 8 58 = mark cand58 := by decide +kernel
def cand59 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block59 : run grid0 20 8 59 = mark cand59 := by decide +kernel
def cand60 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block60 : run grid0 20 8 60 = mark cand60 := by decide +kernel
def cand61 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block61 : run grid0 20 8 61 = mark cand61 := by decide +kernel
def cand62 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block62 : run grid0 20 8 62 = mark cand62 := by decide +kernel
def cand63 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block63 : run grid0 20 8 63 = mark cand63 := by decide +kernel
def cand80 : List Nat := [688693, 559893, 690453, 624149, 631317, 559717, 598620, 696412, 634956, 663924, 664692, 58932, 712788, 698644, 762132, 713236, 893460, 698468, 761956, 682096, 483440, 745584, 576304, 639792]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block80 : run grid0 20 8 80 = mark cand80 := by decide +kernel
def cand81 : List Nat := [623204]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block81 : run grid0 20 8 81 = mark cand81 := by decide +kernel
def cand82 : List Nat := [559367, 622867, 575747, 559381, 623125, 559205, 563269, 624133, 578565, 557273, 559385, 524785, 622897, 83505, 623153, 623185, 559505, 622993, 623377, 574737, 623889, 575761, 631057, 624145, 625169, 559329, 623201, 90190, 598094, 622870, 561478, 594246, 229702, 688454, 231494, 690246, 122950, 221254, 614470, 237638, 630854, 696390, 574726, 590170, 213106, 213330, 721234, 215122, 221266, 673042, 631058, 42092, 221268, 623892, 115300, 623204, 590296, 559464, 622952, 59496, 213360, 623216, 623408]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block82 : run grid0 20 8 82 = mark cand82 := by decide +kernel
def cand83 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block83 : run grid0 20 8 83 = mark cand83 := by decide +kernel
def cand84 : List Nat := [559889, 90694, 90708, 90724]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block84 : run grid0 20 8 84 = mark cand84 := by decide +kernel
def cand85 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block85 : run grid0 20 8 85 = mark cand85 := by decide +kernel
def cand86 : List Nat := [35079, 35589, 559365, 559377, 24654, 73806, 526438, 82022, 526662, 528710, 82502, 527430, 84038, 90182, 549894, 532834, 73820, 565324, 82532, 90692]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block86 : run grid0 20 8 86 = mark cand86 := by decide +kernel
def cand87 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block87 : run grid0 20 8 87 = mark cand87 := by decide +kernel
def cand88 : List Nat := [542995, 656917, 565529, 558617, 565785, 541489, 51985, 543505, 559889, 592657, 575761, 549902, 598108]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block88 : run grid0 20 8 88 = mark cand88 := by decide +kernel
def cand89 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block89 : run grid0 20 8 89 = mark cand89 := by decide +kernel
def cand90 : List Nat := [526611, 35097, 526617, 526665, 559369, 526673, 542993, 559377, 592145, 542225, 526666, 542994, 526680]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block90 : run grid0 20 8 90 = mark cand90 := by decide +kernel
def cand91 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block91 : run grid0 20 8 91 = mark cand91 := by decide +kernel
def cand92 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block92 : run grid0 20 8 92 = mark cand92 := by decide +kernel
def cand93 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block93 : run grid0 20 8 93 = mark cand93 := by decide +kernel
def cand94 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block94 : run grid0 20 8 94 = mark cand94 := by decide +kernel
def cand95 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block95 : run grid0 20 8 95 = mark cand95 := by decide +kernel
def cand112 : List Nat := [593998, 51478, 149782, 166166, 198934, 657686, 157718, 149606, 542822, 198758, 657510, 155750, 204902, 663654, 51750, 657734, 155930, 657748, 51988, 182548, 58916]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block112 : run grid0 20 8 112 = mark cand112 := by decide +kernel
def cand113 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block113 : run grid0 20 8 113 = mark cand113 := by decide +kernel
def cand114 : List Nat := [2382, 33870, 135246, 589902, 35086, 18710, 67862, 133398, 16614, 65766, 131302, 65894, 131430, 18534, 34918, 67686, 133222, 526438, 24678, 73830, 51238, 164038, 35142, 67910, 133446, 526662, 37190, 69958, 68678, 71750, 75846, 180294, 213062, 229446, 622662, 51462, 84230, 149766, 100614, 166150, 198918, 53510, 102662, 52230, 55302, 59398, 18538, 24682, 18762, 26698, 213074, 90210, 213090, 213314, 215106, 33132, 34924, 35148, 133452, 38988, 51476, 166164, 98660, 164196, 180324, 213092, 100676, 166212, 214084, 50456, 213104]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block114 : run grid0 20 8 114 = mark cand114 := by decide +kernel
def cand115 : List Nat := [33094, 65862, 131398, 147526]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block115 : run grid0 20 8 115 = mark cand115 := by decide +kernel
def cand116 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block116 : run grid0 20 8 116 = mark cand116 := by decide +kernel
def cand117 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block117 : run grid0 20 8 117 = mark cand117 := by decide +kernel
def cand118 : List Nat := [34309, 132166, 41030]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block118 : run grid0 20 8 118 = mark cand118 := by decide +kernel
def cand119 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block119 : run grid0 20 8 119 = mark cand119 := by decide +kernel
def cand120 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block120 : run grid0 20 8 120 = mark cand120 := by decide +kernel
def cand121 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block121 : run grid0 20 8 121 = mark cand121 := by decide +kernel
def cand122 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block122 : run grid0 20 8 122 = mark cand122 := by decide +kernel
def cand123 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block123 : run grid0 20 8 123 = mark cand123 := by decide +kernel
def cand124 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block124 : run grid0 20 8 124 = mark cand124 := by decide +kernel
def cand125 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block125 : run grid0 20 8 125 = mark cand125 := by decide +kernel
def cand126 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block126 : run grid0 20 8 126 = mark cand126 := by decide +kernel
def cand127 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block127 : run grid0 20 8 127 = mark cand127 := by decide +kernel
def cand144 : List Nat := [100965, 166501, 559717, 658021, 690277, 689701, 363045, 428581, 561753, 594521, 692313, 348697, 365081, 463385, 856601, 303721, 427561, 659825, 54065, 320049, 694545, 758033, 709137, 479761, 496145, 889361, 954897, 231009, 492129, 694369, 757857, 496193, 594266, 166508, 428588, 231012, 690788, 234084, 238180, 492132, 500292, 661848, 725336, 434792, 183088, 246576, 496224]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block144 : run grid0 20 8 144 = mark cand144 := by decide +kernel
def cand145 : List Nat := [166500, 229988]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block145 : run grid0 20 8 145 = mark cand145 := by decide +kernel
def cand146 : List Nat := [233539, 35429, 37225, 35433, 557921, 229985, 361249, 229702, 233542, 590170, 233794, 229988, 166248, 229736, 230240]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block146 : run grid0 20 8 146 = mark cand146 := by decide +kernel
def cand147 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block147 : run grid0 20 8 147 = mark cand147 := by decide +kernel
def cand148 : List Nat := [35429, 166437, 297509, 395813, 303653, 301573, 329241, 330265, 283161, 332313, 336409, 398857, 395825, 303665, 401969, 396049, 396817, 303713, 307745, 176198, 166500, 168548, 402224]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block148 : run grid0 20 8 148 = mark cand148 := by decide +kernel
def cand149 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block149 : run grid0 20 8 149 = mark cand149 := by decide +kernel
def cand150 : List Nat := [86083, 35365, 65881, 69721, 328217, 561225, 331849, 283145, 525153, 35425, 297505, 165988]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block150 : run grid0 20 8 150 = mark cand150 := by decide +kernel
def cand151 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block151 : run grid0 20 8 151 = mark cand151 := by decide +kernel
def cand152 : List Nat := [264985, 297241, 395545, 299289, 397593, 296473, 558617, 591385, 561689, 594457, 397849, 852505, 264809, 281129, 297513, 330281, 395817, 303657, 297737, 298505, 301577, 305673, 655729, 657521, 279217, 328369, 393905, 49969, 541489, 328497, 394033, 656177, 51761, 84529, 150065, 281137, 543281, 297521, 330289, 395825, 657969, 789041, 287281, 336433, 919601, 426641, 51985, 297745, 330513, 396049, 789265, 299793, 332561, 660753, 428305, 461073, 919825, 921873, 331281, 334353, 59921, 338449, 442897, 475665, 492049, 885265, 479249, 483345, 330337, 313889, 363041, 493057, 590170, 594010, 282906, 545050, 397594, 594250, 205138, 281144, 397656, 283416, 405784, 285208, 467056, 492304, 451088, 500240]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block152 : run grid0 20 8 152 = mark cand152 := by decide +kernel
def cand153 : List Nat := [295697, 328465, 394001, 410129, 21266, 270952]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block153 : run grid0 20 8 153 = mark cand153 := by decide +kernel
def cand154 : List Nat := [34921, 526441, 38153, 297225, 299273]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block154 : run grid0 20 8 154 = mark cand154 := by decide +kernel
def cand155 : List Nat := [4426]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block155 : run grid0 20 8 155 = mark cand155 := by decide +kernel
def cand156 : List Nat := [394769, 303633]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block156 : run grid0 20 8 156 = mark cand156 := by decide +kernel
def cand157 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block157 : run grid0 20 8 157 = mark cand157 := by decide +kernel
def cand158 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block158 : run grid0 20 8 158 = mark cand158 := by decide +kernel
def cand159 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block159 : run grid0 20 8 159 = mark cand159 := by decide +kernel
def cand176 : List Nat := [165996, 395372, 166500, 182820, 428580]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block176 : run grid0 20 8 176 = mark cand176 := by decide +kernel
def cand177 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block177 : run grid0 20 8 177 = mark cand177 := by decide +kernel
def cand178 : List Nat := [229698, 233538, 133228, 165988]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block178 : run grid0 20 8 178 = mark cand178 := by decide +kernel
def cand179 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block179 : run grid0 20 8 179 = mark cand179 := by decide +kernel
def cand180 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block180 : run grid0 20 8 180 = mark cand180 := by decide +kernel
def cand181 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block181 : run grid0 20 8 181 = mark cand181 := by decide +kernel
def cand182 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block182 : run grid0 20 8 182 = mark cand182 := by decide +kernel
def cand183 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block183 : run grid0 20 8 183 = mark cand183 := by decide +kernel
def cand184 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block184 : run grid0 20 8 184 = mark cand184 := by decide +kernel
def cand185 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block185 : run grid0 20 8 185 = mark cand185 := by decide +kernel
def cand186 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block186 : run grid0 20 8 186 = mark cand186 := by decide +kernel
def cand187 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block187 : run grid0 20 8 187 = mark cand187 := by decide +kernel
def cand188 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block188 : run grid0 20 8 188 = mark cand188 := by decide +kernel
def cand189 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block189 : run grid0 20 8 189 = mark cand189 := by decide +kernel
def cand190 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block190 : run grid0 20 8 190 = mark cand190 := by decide +kernel
def cand191 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block191 : run grid0 20 8 191 = mark cand191 := by decide +kernel
def cand208 : List Nat := [35429, 559205, 57905, 590456, 303224, 663920, 434288, 58160]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block208 : run grid0 20 8 208 = mark cand208 := by decide +kernel
def cand209 : List Nat := [41572]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block209 : run grid0 20 8 209 = mark cand209 := by decide +kernel
def cand210 : List Nat := [37224, 41320]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block210 : run grid0 20 8 210 = mark cand210 := by decide +kernel
def cand211 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block211 : run grid0 20 8 211 = mark cand211 := by decide +kernel
def cand212 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block212 : run grid0 20 8 212 = mark cand212 := by decide +kernel
def cand213 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block213 : run grid0 20 8 213 = mark cand213 := by decide +kernel
def cand214 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block214 : run grid0 20 8 214 = mark cand214 := by decide +kernel
def cand215 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block215 : run grid0 20 8 215 = mark cand215 := by decide +kernel
def cand216 : List Nat := [557400, 565336, 401496]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block216 : run grid0 20 8 216 = mark cand216 := by decide +kernel
def cand217 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block217 : run grid0 20 8 217 = mark cand217 := by decide +kernel
def cand218 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block218 : run grid0 20 8 218 = mark cand218 := by decide +kernel
def cand219 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block219 : run grid0 20 8 219 = mark cand219 := by decide +kernel
def cand220 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block220 : run grid0 20 8 220 = mark cand220 := by decide +kernel
def cand221 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block221 : run grid0 20 8 221 = mark cand221 := by decide +kernel
def cand222 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block222 : run grid0 20 8 222 = mark cand222 := by decide +kernel
def cand223 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block223 : run grid0 20 8 223 = mark cand223 := by decide +kernel
def cand240 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block240 : run grid0 20 8 240 = mark cand240 := by decide +kernel
def cand241 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block241 : run grid0 20 8 241 = mark cand241 := by decide +kernel
def cand242 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block242 : run grid0 20 8 242 = mark cand242 := by decide +kernel
def cand243 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block243 : run grid0 20 8 243 = mark cand243 := by decide +kernel
def cand244 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block244 : run grid0 20 8 244 = mark cand244 := by decide +kernel
def cand245 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block245 : run grid0 20 8 245 = mark cand245 := by decide +kernel
def cand246 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block246 : run grid0 20 8 246 = mark cand246 := by decide +kernel
def cand247 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block247 : run grid0 20 8 247 = mark cand247 := by decide +kernel
def cand248 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block248 : run grid0 20 8 248 = mark cand248 := by decide +kernel
def cand249 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block249 : run grid0 20 8 249 = mark cand249 := by decide +kernel
def cand250 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block250 : run grid0 20 8 250 = mark cand250 := by decide +kernel
def cand251 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block251 : run grid0 20 8 251 = mark cand251 := by decide +kernel
def cand252 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block252 : run grid0 20 8 252 = mark cand252 := by decide +kernel
def cand253 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block253 : run grid0 20 8 253 = mark cand253 := by decide +kernel
def cand254 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block254 : run grid0 20 8 254 = mark cand254 := by decide +kernel
def cand255 : List Nat := []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem block255 : run grid0 20 8 255 = mark cand255 := by decide +kernel
end TraceSieve

namespace DisjointRows.Thin
open Finset
open scoped Classical
noncomputable section

/-! Read residual traces in the six-point chart. The indices are the
three pairwise intersections followed by the remaining three points. -/

def bitIndices (m : ℕ) := (range 6).filter fun i => m.testBit i = true

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem numeric_size (m : ℕ)
    (h : m ∈ ([14,21,35] : List ℕ) ∨ m ∈ ([9,18,36,24,40,48] : List ℕ)) :
    2 ≤ (bitIndices m).card := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl) <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem numericChart {g : Group} (res : Residual g) (size : 4 ≤ (tier g 3).card) :
    ∃ (f : Cell → N) (pt : Nat → Pt) (mask : Cell → Nat),
      (∀ z ∈ tier g 4, mask z ∈ [14,21,35]) ∧
      (∀ z ∈ tier g 3, mask z ∈ [9,18,36,24,40,48]) ∧
      (∀ n ∈ [3,4], ∀ z ∈ tier g n, ∀ w ∈ tier g n, mask z = mask w → z = w) ∧
      (∀ n ∈ [3,4], ∀ z ∈ tier g n, ∀ k < 6, (mask z).testBit k = true → pt k ∈ f z) ∧
      (∀ z ∈ used g, ∀ w ∈ used g, z ≠ w → clash z w → Disjoint (f z) (f w)) ∧
      (∀ k < 6, ∀ l ∈ g, ∃ z ∈ l, pt k ∈ f z) := by
  obtain ⟨f,a,b,c,d,e,h,six,four,three,meet,dis,cov⟩ := res.chart size
  let pt : ℕ → Pt
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | 4 => e
    | _ => h
  have full : (range 6).image pt = {a,b,c,d,e,h} := by
    rw [show range 6 = ({0,1,2,3,4,5} : Finset ℕ) by decide +kernel,
      image_insert,image_insert,image_insert,image_insert,image_insert,image_singleton]; rfl
  have inj : Set.InjOn pt ↑(range 6) := card_image_iff.mp (by rw [full,six,card_range])
  have big (z) (hz : z ∈ tier g 4) :
      ∃ m ∈ ([14,21,35] : List ℕ), (bitIndices m).image pt = f z := by
    rcases four z hz with eq|eq|eq
    · refine ⟨14,by decide,?_⟩
      rw [eq,show bitIndices 14 = {1,2,3} by decide +kernel,image_insert,image_insert,image_singleton]; rfl
    · refine ⟨21,by decide,?_⟩
      rw [eq,show bitIndices 21 = {2,0,4} by decide +kernel,image_insert,image_insert,image_singleton]; rfl
    refine ⟨35,by decide,?_⟩
    rw [eq,show bitIndices 35 = {0,1,5} by decide +kernel,image_insert,image_insert,image_singleton]; rfl
  have little (z) (hz : z ∈ tier g 3) :
      ∃ m ∈ ([9,18,36,24,40,48] : List ℕ), (bitIndices m).image pt = f z := by
    rcases three z hz with eq|eq|eq|eq|eq|eq
    · refine ⟨9,by decide,?_⟩
      rw [eq,show bitIndices 9 = {0,3} by decide +kernel,image_insert,image_singleton]; rfl
    · refine ⟨18,by decide,?_⟩
      rw [eq,show bitIndices 18 = {1,4} by decide +kernel,image_insert,image_singleton]; rfl
    · refine ⟨36,by decide,?_⟩
      rw [eq,show bitIndices 36 = {2,5} by decide +kernel,image_insert,image_singleton]; rfl
    · refine ⟨24,by decide,?_⟩
      rw [eq,show bitIndices 24 = {3,4} by decide +kernel,image_insert,image_singleton]; rfl
    · refine ⟨40,by decide,?_⟩
      rw [eq,show bitIndices 40 = {3,5} by decide +kernel,image_insert,image_singleton]; rfl
    refine ⟨48,by decide,?_⟩
    rw [eq,show bitIndices 48 = {4,5} by decide +kernel,image_insert,image_singleton]; rfl
  choose! q hq eqQ using big
  choose! r hr eqR using little
  let mask := fun z => if z ∈ tier g 4 then q z else r z
  have mq (z) (hz : z ∈ tier g 4) : mask z = q z := if_pos hz
  have mr (z) (hz : z ∈ tier g 3) : mask z = r z := by
    have ne : z ∉ tier g 4 := fun h' => by
      have a' := (mem_filter.mp hz).2
      have b' := (mem_filter.mp h').2
      omega
    exact if_neg ne
  have decode (n) (hn : n ∈ ([3,4] : List ℕ)) (z) (hz : z ∈ tier g n) :
      (bitIndices (mask z)).image pt = f z ∧ 2 ≤ (bitIndices (mask z)).card := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · rw [mr z hz]
      exact ⟨eqR _ hz,numeric_size _ (.inr (hr _ hz))⟩
    rw [mq z hz]
    exact ⟨eqQ _ hz,numeric_size _ (.inl (hq _ hz))⟩
  refine ⟨f,pt,mask,?_,?_,?_,?_,dis,?_⟩
  · intro z hz
    rw [mq z hz]
    exact hq z hz
  · intro z hz
    rw [mr z hz]
    exact hr z hz
  · intro n hn z hz w hw eq
    by_contra ne
    have upper := meet z (mem_filter.mp hz).1 w (mem_filter.mp hw).1 ne
    obtain ⟨iz,sz⟩ := decode n hn z hz
    have sub : Set.InjOn pt ↑(bitIndices (mask z)) :=
      inj.mono (fun _ h' => (mem_filter.mp h').1)
    rw [← iz,← (decode n hn w hw).1,← eq,inter_self,card_image_of_injOn sub] at upper
    omega
  · intro n hn z hz k hk ht
    rw [← (decode n hn z hz).1]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hk,ht⟩)
  intro k hk l hl
  apply cov l hl
  rw [← full]
  exact mem_image_of_mem _ (mem_range.mpr hk)

end
end DisjointRows.Thin

namespace TraceSieve.Residual
abbrev Edge := Nat × Nat × Nat × Nat
abbrev Record := Nat × List Nat × List Nat × List Edge
/-- The incidence data and the six-point chart. Each chart entry gives the permutations
in which the indicated slot contains the given point. -/
structure Data where
  users : List (List Nat)
  supports : List Nat
  neighbours : List Nat
  chart : List (List Nat)

def loc (q r : List Nat) (x : Nat) :=
  if x < 3 then q[x]?.getD 99 else r[x-3]?.getD 99

def justified (D : Data) (e : Nat) (q r : List Nat) (b : Edge) : Bool :=
  let x := loc q r b.1
  let y := loc q r b.2.1
  let z := loc q r b.2.2.1
  let m := b.2.2.2
  let a := D.neighbours[x]?.getD 0
  let c := D.neighbours[y]?.getD 0
  let d := D.neighbours[z]?.getD 0
  let t := D.supports[m]?.getD 0
  x < 37 && y < 37 && z < 37 &&
   (a.testBit y || (m < 28 && e.testBit m && ((a ||| c ||| d) &&& t == t)))

def meet (D : Data) (b : Edge) :=
  (D.chart.map (fun row =>
    row[b.1]?.getD 0 &&& row[b.2.1]?.getD 0 &&& row[b.2.2.1]?.getD 0)).foldr Nat.lor 0

def fits (D : Data) (e : Nat) (q r : List Nat) (edges : List Edge) : Bool :=
  let countAt := fun (i : Nat) => ((D.users[i]?.getD []).filter e.testBit).length
  q.length ≤ 3 && 4 ≤ r.length && r.length ≤ 6 &&
  decide (q ++ r).Nodup && q.all (fun x => countAt x == 4) &&
  r.all (fun x => countAt x == 3) && edges.all (justified D e q r)

def certified (D : Data) (hi : Nat) (a : Record) : Bool :=
  let e := hi * 1048576 + a.1
  fits D e a.2.1 a.2.2.1 a.2.2.2 &&
    ((a.2.2.2.map (meet D)).foldr Nat.lor 0 == (1 <<< 4320) - 1)

/-- Every list of witnessed obstructions must permit a placement of the ordinary secants. -/
def Placeable (D : Data) (e : Nat) : Prop :=
  ∀ q r edges, fits D e q r edges = true →
    ∃ i < 4320, ∀ b ∈ edges, (meet D b).testBit i = false

theorem covered {i : Nat} (xs : List Nat) (h : ∀ b ∈ xs, Nat.testBit b i = false) :
    Nat.testBit (xs.foldr Nat.lor 0) i = false := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    change (a ||| l.foldr Nat.lor 0).testBit i = false
    rw [Nat.testBit_or,h a (by simp),ih (fun b hb => h b (by simp [hb]))]
    rfl

theorem reject {D : Data} {hi lo : Nat} {rows : List Record}
    (ok : rows.all (certified D hi) = true) (mem : lo ∈ rows.map Prod.fst) :
    ¬ Placeable D (hi * 1048576 + lo) := by
  obtain ⟨⟨x,q,r,edges⟩,hx,rfl⟩ := List.mem_map.mp mem
  have h := List.all_eq_true.mp ok _ hx
  simp only [certified,Bool.and_eq_true,beq_iff_eq] at h
  intro hp
  obtain ⟨i,hi',no⟩ := hp q r edges h.1
  have b := covered (i:=i) (edges.map (meet D)) (by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact no z hz)
  have read_full (n j : Nat) : (((1 : Nat) <<< n) - 1).testBit j = decide (j < n) := by
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  rw [h.2,read_full] at b
  simp [hi'] at b

def ap : Data := ⟨[[1, 4, 6, 10, 15, 18], [2, 3, 7, 14, 16, 19, 22, 27], [0, 5, 8, 11, 13, 20, 24, 25], [9, 12, 17, 21, 23, 26], [2, 5, 7, 8, 11, 12, 23, 24], [0, 13, 17, 21], [1, 9, 18, 26], [6, 10, 14, 27], [3, 4, 15, 16, 19, 20, 22, 25], [0, 3, 14, 16, 17, 20, 22, 26], [4, 6, 9, 25], [12, 19], [8, 15], [2, 18, 21, 23], [1, 5, 7, 10, 11, 13, 24, 27], [9, 13, 19, 21, 25, 27], [1, 5, 15, 23], [3, 10], [7, 11, 16, 20], [17, 24], [4, 12, 22, 26], [0, 2, 6, 8, 14, 18], [8, 10, 11, 12, 18, 20, 24, 26], [2, 4, 21, 27], [13, 22], [5, 14], [0, 6, 23, 25], [1, 3, 7, 9, 15, 16, 17, 19], [6, 7, 14, 15, 16, 17, 22, 23], [18, 19, 24, 25], [0, 1, 26, 27], [2, 3, 8, 9], [4, 5, 10, 11, 12, 13, 20, 21], [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21], [22, 23, 24, 25, 26, 27]],[9732882980, 9797976129, 10747912210, 10871767810, 12894340353, 12918538260, 17517511809, 17582800914, 19333648404, 19461604424, 21479178369, 21479309332, 21480081432, 21491662884, 34663826050, 34762461441, 34762654466, 34762916392, 34902908993, 35030862082, 38659162884, 38663135272, 69005738754, 69055094808, 69261082644, 69323490564, 69798462024, 69801656450],[70900812350, 4366865517, 412231883, 9145962887, 35450423265, 70905040339, 4639562166, 9279123836, 18289811704, 17725258769, 35454679602, 71177762405, 13506473674, 18422980484, 36577492744, 8866693649, 17733420578, 35731115092, 80048003241, 22652891458, 36711686276, 73150742792, 9118516258, 18241227332, 44808148120, 89352055073, 41000915010, 73147621508, 16655747140, 33579930248, 58838361360, 109355223073, 72949960770, 121085661320, 113322304256, 97795589136, 66742126625],[[28156668542663705699395604552789630613945485348486303918133975794772382997068457319277538218538986801890799181444726559921054440242858215289426837061125949703993155640122287103650569452163860248003428393980647356056411341467956536682616868577152325724109115893401488035471517601534480024605555506325167151204073689354006153017727647437147255686718819493699047449403740035128574507998873332005609883760384416371312147718371745917350806112914818017399616800260915735009030952734300926430252849636108625493171766713210167739293613636939885165431014769711138957019552458640145460147330380534516880451206358654816032057291548433098808772178227457924928852967696951333606169697251910977814473801018701250795780573473913382099525803185228241953824860515986734603965441411751480289095817132988998200319461094320161463207362552480137307123172071737199908220498306419567574224206150289474479381470107191296663137534135576492990078516729439761071531233896020962435732731772573180442102587705922927787053323144982719830415127703821152664178117307894899896334015489985936494654976419546906124126374301787729718459681189980962304224121003572906065439963900358652801037845933576629358831994903849831578635221504673874515700180474466441945034188354009911662720390549674242008890220115808344437845943896685847301324800, 28156668542663705699395604552789630613945485348486303918133975794772382997068457319277538218538986801890799181444726559921054440242858215289426837061125949703993155640122287103650569452163860248003428393980647356056406236601442194737026157734500757442189014222437547733854218716944696077579900517115740767336748075829462801600894049673019798739802373411917238438853753481770833008808650195564358249270797763429037610333507398829088093096939193849129370724954604377851487526862319503206967284354732227535563285110957012948579551857071705299142072727506406495811600144640433655408003588711562798401808248905745415943868420658237779435405409543676465647198076056876637039249445977090804458732082307617179469899966920715147269543177440960226635109592543512358639312686173134830258227788042045007364044550511159084473636357805161315139497136459220286777672811939164597324206232588943280543476574060713309425990590017136818543773207178122552959855575172680558029481406161672460432451074809405955057492756577449871644109491858387286847120812034325455391039375225869990339421870411028939670440683016395210592127810962143187966635453396690264675468464748359136808479064358998625808517718014018833381257590579006039058217863925631796511210342234693714014069604623373318416326404942186711256018099491669253554175, 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858770825570206753383445714529719433844951017510922560967589448117731553954675476206731943407755031330022461204926749481415185178765267375267793456949175152886732849435759617144096735148056218126404621496460786071000994374448209902630588296244719345288381789412619505627760368312918580481849237362226036368961039235583500402388983317125854157315785343636654163512136981901064423031616910371048717644828486056318401860543364890442399245938673776032297342240856692180393273111354990213839061185751293312694019486443015412902708818011124870913938671657589774659307099224388205595728065568218516196475713127237097122603769114707281526639722626200858762674175, 446931246708947709514215945282375089110245799182322284414825012615434650747118370147262511405380742887155542562614707300334197464172352623641695826367078566730050089525750588946834435748632702349260768158422973905657322880443754550517728072653211519430303426879388698975738374627531428961992944544843923034985296656412796079646470594240432629947917769741254721419106984684580547746013862412787458472387054228116065836799551522497631857752991267086468814413806837272751967614679347671754926050315390514857098077311215123346387285860173288827181201132589546584967924219437028636556129784366197393993994978181347637895968992117195289223838192505113518721719036336642830098352479506254387122889829522147112841768959935149212301760625999477173553374125875154157219689265127224639149287209573896834448054126858787940717735475416212055538232257258306346187837929720660099545927230859685638993991475963136991629477287405836796687763885210032590002593916029201291454384240621851626381127760779269043068263850768443377550588710957177571879801827779952931507010724350197514721759165463313198752013163334581161857538552660999090983077872696906104576334257145433586236598737706673709121671690386677190120244070179803286234107641113328073598922733834298200080740329640574999288219329030259331283211288717264425025, 893862493417895419028431890564750178220491598364644568829650025230869301494236740294525022810761485774311085125229414600668394928344705247283391652734157133460100179051501177893668871497265404698521536316845947811314645760887509101035456145306423038860606853758777397951476749255062857923985889089687846069970593312825592159292941188480865259895835539482509442838213969369161095492027724825574916944774108456232131673599103044995263715505982534172937628827613674545503935229358695343509852100630781029714196154622430246692774571720346577654362402265179093169935848438874057273112259568732394787987989956362695275791937984234390578447676385010227037443438072673285660196704959012508774245779659044294225683537919870298424603521251998954347106748251750308314439378530254449278298574419147793668896108253717575881435470950832424111076464514516612692375675859441320199091854461719371277987982951926273983258954574811673593375527770420065180005187832058402582908768481243703252762255521558538086136527701536886755101177421914355143759603655559905863014021448700395029443518330926626397504026326669162323715077105321998181966155745393812209152668514290867172473197475413347418243343380773354380240488140359606572468215282226656147197845467668596400161480659281149998576438658060518662566422577434528850050, 1787724986835790838056863781129500356440983196729289137659300050461738602988473480589050045621522971548622170250458829201336789856689410494566783305468314266920200358103002355787337742994530809397043072633691895622629291521775018202070912290612846077721213707517554795902953498510125715847971778179375692139941186625651184318585882376961730519791671078965018885676427938738322190984055449651149833889548216912464263347198206089990527431011965068345875257655227349091007870458717390687019704201261562059428392309244860493385549143440693155308724804530358186339871696877748114546224519137464789575975979912725390551583875968468781156895352770020454074886876145346571320393409918025017548491559318088588451367075839740596849207042503997908694213496503500616628878757060508898556597148838295587337792216507435151762870941901664848222152929029033225384751351718882640398183708923438742555975965903852547966517909149623347186751055540840130360010375664116805165817536962487406505524511043117076172273055403073773510202354843828710287519207311119811726028042897400790058887036661853252795008052653338324647430154210643996363932311490787624418305337028581734344946394950826694836486686761546708760480976280719213144936430564453312294395690935337192800322961318562299997152877316121037325132845154869057700100, 3575449973671581676113727562259000712881966393458578275318600100923477205976946961178100091243045943097244340500917658402673579713378820989133566610936628533840400716206004711574675485989061618794086145267383791245258583043550036404141824581225692155442427415035109591805906997020251431695943556358751384279882373251302368637171764753923461039583342157930037771352855877476644381968110899302299667779096433824928526694396412179981054862023930136691750515310454698182015740917434781374039408402523124118856784618489720986771098286881386310617449609060716372679743393755496229092449038274929579151951959825450781103167751936937562313790705540040908149773752290693142640786819836050035096983118636177176902734151679481193698414085007995817388426993007001233257757514121017797113194297676591174675584433014870303525741883803329696444305858058066450769502703437765280796367417846877485111951931807705095933035818299246694373502111081680260720020751328233610331635073924974813011049022086234152344546110806147547020404709687657420575038414622239623452056085794801580117774073323706505590016105306676649294860308421287992727864622981575248836610674057163468689892789901653389672973373523093417520961952561438426289872861128906624588791381870674385600645922637124599994305754632242074650265690309738115400200, 7150899947343163352227455124518001425763932786917156550637200201846954411953893922356200182486091886194488681001835316805347159426757641978267133221873257067680801432412009423149350971978123237588172290534767582490517166087100072808283649162451384310884854830070219183611813994040502863391887112717502768559764746502604737274343529507846922079166684315860075542705711754953288763936221798604599335558192867649857053388792824359962109724047860273383501030620909396364031481834869562748078816805046248237713569236979441973542196573762772621234899218121432745359486787510992458184898076549859158303903919650901562206335503873875124627581411080081816299547504581386285281573639672100070193966237272354353805468303358962387396828170015991634776853986014002466515515028242035594226388595353182349351168866029740607051483767606659392888611716116132901539005406875530561592734835693754970223903863615410191866071636598493388747004222163360521440041502656467220663270147849949626022098044172468304689092221612295094040809419375314841150076829244479246904112171589603160235548146647413011180032210613353298589720616842575985455729245963150497673221348114326937379785579803306779345946747046186835041923905122876852579745722257813249177582763741348771201291845274249199988611509264484149300531380619476230800400, 14301799894686326704454910249036002851527865573834313101274400403693908823907787844712400364972183772388977362003670633610694318853515283956534266443746514135361602864824018846298701943956246475176344581069535164981034332174200145616567298324902768621769709660140438367223627988081005726783774225435005537119529493005209474548687059015693844158333368631720151085411423509906577527872443597209198671116385735299714106777585648719924219448095720546767002061241818792728062963669739125496157633610092496475427138473958883947084393147525545242469798436242865490718973575021984916369796153099718316607807839301803124412671007747750249255162822160163632599095009162772570563147279344200140387932474544708707610936606717924774793656340031983269553707972028004933031030056484071188452777190706364698702337732059481214102967535213318785777223432232265803078010813751061123185469671387509940447807727230820383732143273196986777494008444326721042880083005312934441326540295699899252044196088344936609378184443224590188081618838750629682300153658488958493808224343179206320471096293294826022360064421226706597179441233685151970911458491926300995346442696228653874759571159606613558691893494092373670083847810245753705159491444515626498355165527482697542402583690548498399977223018528968298601062761238952461600800], [28156668542663705699395604552789630613945485348486303918133975794772382997068457319277538218538986801890799181444726559921054440242858215289426837061125949703993155640122287103650569452163860248003428393980647356056411341467956536682616868577152325724109115893401488035471517601534480024605555506325167151204073689354006153017727647437147255686718819493699047449403740035128574507998873332005609883760384416371312147718371745917350807038438449826447535308069830748183373959724798903320560341169869602435997178870606552770822399009190917196112415671353141434852979225824532804103036176415070435821621683625424901187446046503383303221101806127822151679300499800107179201329564375532441887416527851814911493372741061122164224009321511713449041091978013162774112070531208853993584418927361849591088410460978791742213028655103571874626534701071649108857442427565348881447686694901489341666718818960201966174199891738152844083690776388198352983990470376897834968122536140024826314643549815970782115994599297166884796981000984168163838615421137454057240879279542054894385457426075155258350838735239104035277733657497499764857755341656075670279305926509791340114111580035503878221496533942598557136820465394913404052076910574783119936278603147838040216733876300512263119243951375914450588184970903132544434175, 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997696641975576343860751434216573702938766124166198630901624439464793581607521987353750595573887822793123705818050746432686022104079817609890994191214546801218255872018703385608345194043092491620892210302046725582683029489136603774682567680282632685757711764405303795386293220314902546474539632698134739750566765427099848313932250566220370411327184400103674050953389288436199976675787117961672125223075079904461754382704266537971440262476284944935399081456422356715537790826269248828273136348833480926251728487826406345912383237324559126154444800, 28156668542663705699395604552789630613945485348486303918133975794772382997068457319277538218538986801890799181444726559921054440242858215289426837061125949703993155640122287103650569452163860248003428393980647356056406236601442194737026157734500757442189014222437547733854218716944696077579900517115740767336748075829462801600894049673019798739802373411917238438853753481770833008808650195564358249270797763429037610333507398829088092171415562040081452217145689364677144519871821526316659792820971250592737872953560627917050766484820673268460671825864404017978173377456046311452297792831009243031392923935136546813713922587953284986481830873779242820697473719001744912750491679174592543791041748972707141441996358182846420335443231235118526107538600112250699913674221599967087639826827887707113278234839216907415781575334077262763760575989146895188337328786330585277049389754145026742444289401262300579899699673764336426948769762657408162293270551160635544827831452745795579889411438442434742926363266971223062628771292640823925019294260273537589371373591330241902718801673373890759664357120682779789131800034112069652723181867534522221525071928861166528624781011075254745129832508151328555854002502806410931964229848780679546359392066455259857090571753273935062583857675552312770262326916116618674175, 1625822345978554430735373788521001941138526455261444019326707831213805430598603360721665183334688064690602583754971279269155724499572938166109288170839750256843237119289877749715198814635498588915645283965808730610931509902649386950742111357418406337791282239539711268375576808741981694723969452191265128148643017642750776493782075713281711159141993120081102533213919415503638829104200914212082258430520158489739067524930570062069520445962161137910474396320808588255362374482955696516512369428802546840006831968188693970422896285534587830019702763896060672455416419037186962451390182030503218110132741271433499776809620354342633070471645379808376341998028473862405277999648882961905113480903941760222021974782999122027142320484060304650943916412330777164985311470231878021426866890180355432644215907960875270569062554590439683645378815794577598928275791818056898346993411062966420472484967836734821019731051571982214320306312344909365886318960899793562613627302886449038366874422319678819926365705698232395137608977633163065862772587502450760130693338830028856473539069084300445801229969800649996678219681852416642291281879378516221999182723097123938319239852008151001777481521852437297773591215826304189360080858512101246013844980124572058109647994709409848467101932658156497037176713655615550, 100722316627477864007331785834018846063114195397729136745707819027293978369826379169869612406266723491558137487142656188271405448433220249935899610712830334460239899599877748978323849145402420645564411866333408617364321444130262827061297576191033850700908307775355338416622427780289543377980107513978215439015126302674286008268015367979275041326845089906959916614107491531443173267568317927235612171477869818694963844568682574329177871499042918237324712197874609475626562586919884359998774370581138426007520025642141508716037816657070191211381908324593049079052491379384437464125640148051013883242255793928646332947189544855323445543251450061999573058297215614604817303171796120268992594841161940338915909760346768188810542789988316615552831982899395404688848086405816830327428963309399116399781182298027772810576923744869013304546774701080202540056569618921879783077446643433129371529270346143523347367531759483607825875750737367691522086308529292049580628104361078238005922010582740102376405978638498558543928323920789989289982411428982473704225695394292594156691347812141903424556843774262848987758738677340843920013124172465819495142916764775049146519359218763032223021072990890510657231675161110232118259202863628723966760944655781956051599321736755535934873201989354501695480576728245473025, 6019948134219431992823520804567570542311116794862244848851510699936949759542906069583084400125446284433746031410665268375186150998676778530925436561344190112306262241953849278171270346423260323551400912088109333369198788150506684895289758388706914615388210986558910265458780916601278285393422890332973434497220649584048552550396186408817030119063049622431912037820210522231279979351503152803859675860929866841490616992955824322728639834494216259803738487331861064332371444924244731256495348790828114080107877439889388667774894427058133209063921356485336394423307040089176396710334537231912302824305695938716865754235982669447251431000559460513699033545216140123300884835861205867719888573938001645333050656564250684605274326272334774485611177466870191164699161025777286671337467391047158644536570283205842163129008911809968666050037483618219197270426080259478807092299732111339922823023049941024828900929323343174402856194830845099246899846309932964654549761172081231174835590764243290763433160037511803459466945448020806108128789957544558324220693684008581685853506725992656205511238092051542232861702192314444898992338685244632452450135151225170133420504102351729180258917387235811702827222390884080647467984556885581594272683296729641261872833400797577420853155749620446301803719093556328235200, 330712823957832280674054004924691157174702935915353922758651600916302083026620267200380339991948687768434975736175092033716387558181001190462794208818578401664517092932940541778454934314129352193405313111913708613437646054582170420609483866474778301212695652123599838659115007611313491443124154189421358547054450048629571109944485896006648644310590550989111474358711849642823280627568944878426922856551824878817054647940870621059273724902729935682153747242728523527482516713407295724137147324038311917527108418398339384810997935940442569736632307450118329673676942317204556462266987055693256410746134156370167465309931921079062608861791537510729711947110708588831106540901997709358631269257297700647546593303575406441476704108703986986628546469727229548411195393112787566854495671650456898204014048990078180456523551749547026890760018503449066667778389091611891778751105662373069370452642913069023887343609908199770038815257481742926455839452035168743509048714113643459823920316040904907911648950195686072625792696460883180497191757422330773665356290659602752352257770113523518604188049475134849801727233679597227213781514346129437566215174898195463008450196931425242638723508407900783638784816129928462801073645063185159364649534351925338304882369285633514425324633230333612056937181405028106137600, 14181447084378211004208086514523164294930294912236443367869531722046507510935604780448397872626492089458267852029447791944021462189592058843515311782635447719574381557038650734684300710413487050600743845661640394819551569950825958094807201642870389303577340805840576127911748192574518643136917286761182465633222847944351910616495732972247428972268883282947179663049510533303424289645723588888750723805212907567383357998353046391587537657147528050661293782381270678265856332154787940581122388920891977620961084344907289917299668554104746140781759278094843554230241652492741798904200985689279646126545496893103589080805758819068137178707392101531882211042845429165491607277808561728495876499701049045760594935712136428477119908048199028846554156379027467273733988354487680424466636089429400839127113646072751647299680930365765850744016486861769136174120256103832833820092881719532671360702614192377188013560085547071139254581382211588848917633819781552303665709588130098501939541139172704384992151410275032004198980610303127017669770092882486751732485147245427281121564762464675936456043049139657190328564507042735012500812244932822962241806421616935164641668204368281141953862378081180989086078870823876193748410362124866177730889028760443737275163683507880538033277679333357410555872015351955475660800, 13638386338054469526102202445377585051450172130817791392076175926582777945562888940576646330242830976968106358907622113047473863782913545683729703624211695722557233644772022810282914498041860546966493354237854844072704951421443868570090881269730902752446652524860738263585510622427457580215047938407264184108732006942120305701952270585040668483267796623057297358938550120249148710934132622566786929728328845668293059752172779467236875769161752618764908804771905489907638857486718019443987794289408474842456030703003423749841271164005727747605918762840605725444885816066698850715431292102535539464404394491477227695743395781401446516023008206223584249495397640069963814270078616805300930186818653081332535313840464699029862286751152144077345344767809255972413103681678893825565587009902051025122730719247861981697802697937799053745093897204920002990525733451286641928775703990088618506851181074976413484684057065142578905036094187005465948902325955695477689174902011689494836669714066236306264870769745837855710507770645372759600981029703758466038415187656290705644781623233115394051764134509490967334887048944637064857785503609656207992120184434318645976281976474391558718595714063530335601929461810261933299489170361480609121708111032826163235058045603313130129919009111672856298036877585205847654400], [925523631809047918507808915013174343006990497976890307491533760976942825412157396385031528785372251032030681400901642002477833426767184387343955705795880553555370415324970608869130154498070284494448923578669897222826668401826976211221365596131277796416266571966724828944116673977324537000209332135978721001772645860372045732168904445696021852574128055463209732583264685254075110043462318733537248110491605697582541726845159886716870893985897356569465053999819856631633580110898489602220450743708504681825102467021819092022398105605148036506790842119289330257283500916937150359265472775283546040122301267920115794988581740133497814507809226316080565540621553323472656635010156823816381991466730828433457348289531880490713853927338907650295839195196291190183108782773867294313240177739054272302997307305371870273048855559958177900851568273553787307555754789395471794175, 28156668542663705699395604552789630613945485348486303918133975794772382997068457319277538218538986801890799181444726559921054440242858215289426837061125949703993155640122287103650569452163860248003428393980647356056411341467956536682616868577152325724109115893401488035471517601534480024605555506325167151204073689354006153017727647437147255686718819493699047449403740035128574507998873332005609883760384416371312147718371745917350806112914818017399616800260915735009030952734300926430252849636108625493171766713210167739293613636939885165431014769711138957019552458640145460147330380534516880451206358654816032057291548433098808772178227457924928852799897462232287074830610077616229972475487293170439164914770498589863374801587301988340932089924069762666172671519257319130413830966147692290837644145306849565155173872632487822250798140601575717268106944412514869400529852066691087865686534300750957328109001394780361966866338972733208186428165755377912483468961431098161462081886445007261801428205986688236215500280418421700916513903363402139439211277907515145948754357337500209440062409343391604474737646569468646543843070126919927825362533690293369834257296687580507158108648436731052311416877318713775925823276497932002971427652979599586059754843430412879765501404109280052102429198327579909554175, 28156668542663705699395604552789630613945485348486303918133975794772382997068457319277538218538986801890799181444726559921054440242858215289426837061125949703993155640122287103650569452163860248003428393980647356056411341467956536682616868577152325724109115893401488035471517601534480024605555506325167151204073689354006153017727647437147255686718819493699047449403740035128574507998873332005609883760384416371312147718371745917350807038438449826447535308069830748183373959724798903320560341169869602435997178870606552770822399009190917196112415671353141434852979225824532804103036176415070435821621683625424901187446046503383303221101806127822151679468299289208498296196206208894026388742059259895268109031444475914400375010919437967061933862569930134711904840423703015152266405094203155500570227409992103640265217334951221359498908632207273299809833789572401586271362993124272733182502391850747671983625025919865472195341166855226216328796200642482358217385347282107106955149369293891307367889538293198478996608424386899127100218825668951814135683491620476243091679488284561173037150627683442149262677200908993422538033275102061807893907293178150771317700216924552729895382789355699083460625092750074143826434108543293061999039304178150116877369582544341392243962663074978836331699669261399936204800, 22383746195269341314702147267795090579050270292662627790752892148845569049129749738181522210842737373596465639327201278743135592939249345099272516249368911796057049012003286898343871592116794430090136233655351427454986488523701720027430314871389483966749538183235750814991767219942410298571783154608903370221922138358121271559718230083492749437432041197323762158239091137117241219938251026806335152391226236687630877391332302969332773283812529821719044925649987331727486896953977547688080318247409369597132051701950059100010084421537066684580146721947036347553723230575392706310438350355003017791869240089080325190471824492558693787912945014771621492680686271318321248963929288759624357491434752830506003265829958541976725497825988064221609587412220373997536349002816263489118989682261572206170212488190268819483654217803237642697114701417466128447375830777720517060607118077919602121614870749691660485776846056898590003938916456639562160991522971472469117549509162726202398371930506469805039400751920036513824449596697169262738447693370410959986724328744266146459660241278901983738391820685179473126930928213325367856294938981176543653809884696526123186106785799308600168458548550190056177696637901628501295049492996068387594639340738036798817880470332867647909553145376640, 23258975048481859106678833687222740799425748797861374843522617499553655747133467396429730665434010534119849257790268665925955625028536608091961532368881019337605104517280972252178303356733963653481441869935583971224235141550167412936634836997784020932711503458884115233310878779676101088012926540193732381146315141738095301204208247896564324681844707685464407327323410015323389531463107558729721450340776684510447790647121202903605939783826027585201133528467215312691064217829899331774401924807399683783768952452973767359866593383267760371731756222190920727305304609214799484883834199771700838322126330301517876552441378870486960008364609206901909123102552222116620021460611814108060411244279733068103651814211475957780096485751091283516806806276073488427033962848329876147127688262852280704086683649347553821793292764011868278676737416968706329792723730578513522511601454356105197220036480219521179901657230614697335082726914915600966719787465676625922538137955705760254512804175904785398448179782101776402782205930909609344204670637411751466227785709325998838317920604939245322315415392783697404149269476439678996081407785030153876257105609472043765654980604973135774675827075082457992749040914695522858209540709110525536928289629135690542274427447507733884847931191044490507063420, 23303590182970527977774675461235580349818375798696394588930628389896645863821793229639089623328724855805010250493119419685389355138290099554537443354839196331106868654170676259270915487421115000199120345167917778073302972549797649892071409590429746305432530240093958310747669118105995571012063567849035103538978706197330671540246454859958452221189167451893967883512717887133130702377968997584236450573936249106162289839876176418984999519869349009594170426332613315985264429457935202738933496977483821421377896130987255244017489840317903599210370420537672925408270275874592634823087980500136937196484806297097086688202498042127682402976532624132724609491524788742972870271029861006415595291816631459490574280538232592383073592038968517249703043430373427095146582975352918181782349489831138068166663997388025842334894154201595551425413165656509689417245332552977439649648877615447500081173373362384943048246292363276899436610219712372148290940080332259426687381231448422538340926364858984871670319111645008719415611674027107156943995537743588602776205514418209982096563608033930502912360322875726532639511939578729146907423846691064727864356997371862940601414458425389209378388601989556313031889528176248833652630752069298511170894370075529802520505048451961738804578787518996475570765852311555, 21117501409915605807876662487181979716704245998545396202249801746801891147607989232875261106326167227822047693351416529042300265750272960062859084668247965416910839581400164134665996577037066008496269656210283744061371254046381599001501206758373788546779030292939463114903458330963388682141676808782819465361747923608418232421633369022458662772926931637942348435060290895887765634846325768518143005266236170007670151527409012882371124809532163971932842481477884582612491858380199571023627271808018034223230681618881079811322409213852695701221875788574336472083681041246632029833652462182024908507268065785349467161683352155414470123394866440756337868128479845756979860823952100707754984933139144366731468467909980881404817544783801963634575910382029378432960359771701891359866955527669745700012584931877266222281208740551683695161270583612096030236276486923069528235800816910321936074571999214780249195808999821158805137906351977226331967307793832082640570583247587793249874845421473597135301512996891268605764487422640096781872167490003884469480105642352908538172510047230393580784199852089658932759718131688513284081751331267716762214672888603676952923283701696431742201558635028255350671254030532491887270272954669468525036614567058624024151865605229876342028841007982067659559866212850705262182400, 6822684799723215078687057157449387978809964885169101032272256293155794177382105048563328911565467726226946097927762224161941644665859230757958227141477673660118145542174015083104761793215096059557245095872430887705116166764578712891308997305602228133071440517707735640595187040498575705621205262597085473025425747078347788879682249714259251571598924177241178670997756253461983604677779500450827258938884641310619221578508777261626190271713729141999788074588716102668991929749572339452449835638584062657825389567275903887048834285421852543994367920049311669677615649865880852035840231674779240997712932027780898482481638281565552364673842666371090747614138138893348312326966586273746038732645307749809990838815512975724927941381022377671807879908303152248617214157755557268226083461400219470755456616212343418410048772660572974390025331217312770741690517312565452247613090785990587592563425231972813551282476212217219893229480212159099452169177379798993741576951073417051352496200052021401148049355608796560760451580610688658124935920660287476757242938827188287655481356736029903026884928697136267408730935812963193195189752836441688646734774903830503613852981241079474194681996656195443722817505499939546509001971083313204636028371803730179925598812138122318276122043171027654042778521700994058813440, 216482309721294606602381859517982155247519113028542817694683788972424145996471883710607075029225778953600130745004811261106478754602364077162521925190666240914096717287703644735118509302761428347208386620977133523769842557973047360422445615950997993492341752107423235777926493691193102190048269265330337012528076362745889763862845200165446919904992001043798126114267879369658856694465187096189953390678375811114048359179829031803288203455476897707312989250258767555613505423502325045496481426947779849077813767591670910285578215793060048761615880241278079285186702532682197106609890966655590357276842533670540569054621284813666049383710556759405938669653700251791196428140936844189211290926149414920318261324317217193992287654060810106526527302077779257158968901415907709566111077484615690027096041764559615837678123886304225762455582456928836695382036253700242024812209172309440684716567041038879065224567683809350145567502041762220898688792287478083540779553972967674276636464239239284729223020124870325661089778982727918301974502807910609802164591527560943583072772048478472614174794192017526558531952154565301041814725401712862741103513941849046785623943810741118501528747272278706118811852106090103777994051111507690783621471792737182527734404148522633185768781445617881568402262112678833029120], [925523631809047918507808915013174343006990497976890307491533760976942825412157396385031528785372251032030681400901642002477833426767184387343955705795880553555370415324970608869130154498070284494448923578669897222826500602337874892126498954297916211914941040558644472328457970562532300849207734209725108109002053943400107939399011951534863170587961214157300250766315671942177057854782471084052375736560470073391589335483152834012047187265254685715875151355794380967335122933530074728112812395328470981638929520688877245628894434585996210359423343006166162659977477615692102370559384969149522850310207255237138350926185648125948772494407877282607395002527502348894737343738836680638507812902406999019148345157841509514895059786898891084842670412644529084342353871747453091332568306923697723602543778221649123884696091093114216064937701920561900024898414503340357451775, 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262713941499255977318164583115226370331886432862479400113593056815137374900433893759649539822242847152119211896970342943846734939041379081184099148695032587703507637419813434719679485243577625845145523785696396584145686032270223232331861256946760231803221930009976952278088639131477555199253105467741997006835298752977386622353265527737529880322008177306161110493206182859480944555791580977146060044359411495748053013032160977633236988947187182955216914713144888924964321046666479089430899647555917590109500210307841537159123332144800997504192029559974119687994655807866020962061141577596931914900181306703115811579293902300408192453088048957013159791850936146273683402604897117855499754765298452583214819912840593451803179124426656116521817866147598480341829596317785842321567974530917464507872125521789996867072591017036143982906538831412786719626614824211697518405222400, 28156668542663705699395604552789630613945485348486303918133975794772382997068457319277538218538986801890799181444726559921054440242858215289426837061125949703993155640122287103650569452163860248003428393980647356056406236601442194737026157734500757442189014222437547733854218716944696077579900517115740767336748075829462801600894049673019798739802373411917238438853753481770833008808650195564358249270797763429037610333507398829088092171415562040081452217145689364677144519871821526316659792820971250592737872953560627917050766484820673268460671825864404017978173377456046311452297792831009243031392923935136546813713922587953284986481830873779242820697473719001744912750491679174592543791041748972707141441996358182846420335443231235118526107538600112250699913674221599967087639826827887707113278234839216907415781575334077262763760575989146895188337328786330585277018967334257564668325218266332342090867656487062090430960811849651571320926054483803312400586971575676250073027731803239792397515278961757769273550106889237763996810604779088317040113189577744041566927462533746332275438155514046315854784072125462549458822550989691245527123306906849621913419277460107540965847305369489749038903718831552947725649557001934072908666564013044590129373513530259102351388703021624811231119684988328896102400, 446931246708947709514215945282375089110245799182322284414825012615434666430272969387035893877661350995637903772180349029374469963259737392288018374498669725511701896976683002064388289202399416028865352535013050960920482796729573497843110102005190990163902897696513497134658576049664837323635823391876533607614014905955461434149100798491251322214434653652671897657592104708426033616284411288897925021558668221499276594816409413748043319009125314315253722025654101527687787639960726739376761664655369277066071445377613664709149320024217932120945104188574924657939897977143649714571326054198703125190884713471771883637354935615518326885351216349573824217537757736688855559772412566960790718632329487566573947590169089626827202797947174376410289012238595587479528212970667669220215805655037138518248504579024429061090355332719907760152202426150036747570319297063634210773833162377009942796938723626911045396809148477540355750852954371154591167485805866698918978371797534788785150324771903037144971147857569886812288454393024303352795204059899228324725243557428055743406179350272730341347859460630966085954708164039482400317323553534672286191606935921921544157247898582331476032224966129853493968313334479265180349319336996104336237262894777104039697429405165884582657518605590059391044326406315007283265, 27709635026484607702714673731954249072252837478749909826234227568404756013750223271723095793057612876344184592878308957900391349378291502565316237586296556993924498747692583549345497608846373857882931321225664980675349224793285443533272892890422409139691372220461103873890366830018495389456287568838467935998886559231516239338210957829697074891145903339786137232254381118338837670988290020268977788323914460549480842973160769517783469433279242725267480581026201033966224025422086435457439461025185719197600987681083705596747006976111497894939588839293459903542258636595629657950788617388323602165844363145320426180615487520184655916909539584486470724129859977737733366503809490242104027596337735235093596090959300322913729922175173514611102886753788632669878016574123703780089357640161865887231788279804622707695266261848831642861065556744895366297601112197640855542021663993926015226082239944526791491869460369326938683245156364742370435719232759199658587682855007410926150044458986434478391504093617033433500402192921359583678885384410764038617241601304727605507446770551157182418793474936308047058579988479058688276788211280267551457239114602758439609412604369310312549927784218551629024660207283825676387550682181418800583798211176112365499458457908638409784961808897216408314162926469758347632770, 28150648492557072891921554791738175831092817333903627216079419016749844766887101992842524647086610785979732422384952568149375622666839639336395687447372436636529620054088709894150898512924092385931834126981947194071533736929545460020071187779503626136424554951074925226010813060685659324785108294801734437468326086459500012596889773322911244186855934876014741985776536192629532257009735876948076213346385886715032104466689938061311625696420235318056215873170713844670247263848348097387355152143718150160809007506372951792271132462953158337522384222963077861391149949694691823527912633585843619263540698455273306756647952319754787113250025662456562314171272718717119798469205084200779656513003721754808227281481643516021960809700646568801523752337132259620822003702992038869320783140406935846930425985662514485179007715218658602709913133541760211570606434413066369295624522421351934792962826431242904276453774668972586868759738629614685240252289210190072782696145963031389322786187436415990426322005920113326251483786756034797635130289150169314017303227216326578724663163193362887713053544759330518461851973446977134811470645848218667536440575963814917108302796644622164148189225883433959740808992120065315517604404239742118596166380875397062193397627008080863884560483223962141125615262410956605259580, 6708454308790267610844888060682950101927535777902323201318151927759851329877929738623862073981921833894650224853629374192376848569829384685432600884135485813020479738178656944706232962801911457098855885630781747472225236522448283262717426492000771456780552056742285571506477438901871945186600771203535016541963511338668442460889534545191885320686181430321957156904815771485417315603590728948864740420639719091864697500469947081105998216649637713392436126565911357435494889268768170180410572953585406104049740015188204120256714636601076911287229038365564731625456081548440578335021844628223332797512868699272579276126130598090803122423049455799828622616887355901303469414417372882071853416460904693424853442332271853840222474575083240454530308716554184049229415970450311577369214153519042810347881417321225747574072898289016512306616415976502083752945830886955157842482467286841002751237541149120543192094628768510220714531299803101229502770006741510143511183633601636626389389854348601974981447513930221201268482394707095238190198961269281298049041947934128547039014833623407466963246602673161941261490494865129658011413752914160741880484610251087204073544604419801259712452792094038023680306228618167442100338452569683967910380878148580727586881275071146657211654194715495149504803800777830325784575, 7152536658562279616500460880817078340205225551080759517992187779570081308750747490265811434346223512489099708653008794879170932445012076360313355379351112267055294392661362460590963180799114673326544391433096682644191889661013428677502202732067420115876453063309967715488482846745986438427273966723848077078936896479020230976624460707149658004174422258998709229555038455617938879239510013450641313177278738191378961815278586919493919079132420077108094455396291778573221520840741270465560595650625970250956675263358436353834954315925811570645459398340521194362446306881398440967689852597785772730546414732095958383496861021938717409667265476152259050244617600234104884032161326805765093155614005431814447626124284562817469700726343499658635823106252522879595845705696825661809313924579103465275323821677899676325609459419283397596216766633795439652652377243685383536118166640408655842740791560947937970490382948217239696984766618772512339327709846036363828354582743049002668278136448687680003648310680935066563634181182518322122944500232533471680565896623677305342058107763323308855789812167197527797768267886571559121912006096658652563756153455308627507224911027667214159434117356751257493708037859599770883172454039942618714424518048983178043581082996136707217736931432610368163329025623253869262815, 14301799894887941566691020247894063407247794104639969708363116079217180905509096494990284813266930045969092691792099635612474097705342305528534611511723587675937872090768865460093727801917688953741254104135438412345013453700847421056443785735457559333390512490919668222383754052201762138637760094016039452916493999647358072246419115108000653335079581922322924846062856462605571367539208945111371670991375776344680559804699586758609365370824688331203125166024720128377246392154492009731538480071838192317509054700438746784648239315956988941821640410908225688979686804776294261813124254990836277382229821130840661081814353114565427774170186988221760503024722457298544514609252939984397744826129083083096628705845758397980914922783119903283598527783824209328709711104875497898990330618287481353407014220931023874960605314745154015262761821298716761408125294678793358387159593127575967214044051147567803441666151416198628254715559934094207401253525766716106455983032364867224070384184795238688192008795789362883960770256410874316105328206327763753365947110265899237925823427791042618271899193873606838925429353611152305573899778246874968040815113391595837956074997066578048977959804964177265499274350047845351029231031802635395769189145550831922452244049912900152183902516311844887113571591879448821106720], [167799489101319094866641833361584501325531408080356615658703414792236151001597926253612892770591916971937792769892494161158681986166841305909481816949013311898052188679847649484872373931135624190952391362007052704823706720642670853589902644025475664298457177368414874107638348380033700186172946332941846393503671019151826147367499113123167597306023301245047988706087806134023189812094012682977444062396092007549042013401349033473170538094050974577919291271320143177874178564323829414309003131690370975818794140440016565453168782551762105840754911026414202980671870815356548700453529083722746388352764466843961835913866352991887282657340286055114342400, 28156668542663705699395604552789630613945485348486303918133975794772382997068457319277538218538986801890799181444726559921054440242858215289426837061125949703993155640122287103650569452163860248003428393980647356056406236601442194737026157734500757442189014222437547733854218716944696077579900517115740767336748075829462801600894049673019798739802373411917238438853753481770833008808650195564358249270797763429037610333507398829088092171415562040081452217145689364677144519871821526316659792820971250592737872953560627917050766484820673268460671825864404017978173377456046311452297792831009243031392923935136546813713922587953284986481830873779242820529674229900425817883849845813008042465510340892350525783292943390610269333845304981505633336946683140312907143781727438808405653659986581797631461285825905009363592895486427777891386644853522704235945966779277880453342669111474173152541645375786636281442522305349462319310421382623707976120324218218789151324160433593969432521912325319267145620339965726175073922683486506800735207200247590560145308977499322692860705400324340417589126263069708201869840528713968891778544617543705107912521940238490190709830640571058689291961049956389222715099091476392207951292359033424130845905862982732513468737807286429973226669991322560425487604986630061504331775, 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858770825570206753383445714529719433844951017510922560967589448117731553954675476206731943407755031330022461204926749481415185178765267375267793456949175152886732849435759617144096735148056218126404621496460786071000994344025790015168514177173584415329892757369432803381764380355005574645007870146158679045816798375706430856882121637490651514970374259331440709723058317497661363103408220889863497095570302042732201524752025750814840761712472169395833407893128783530873079210724112370562366783986271301149404280939464445188929535483986209334421721373918521196100784551541358989090372740165105526747996069014082289892573960053354025100579984273071040102400, 27709737295954757989881388585123509329565898234601834365924060203106678053658711158377383558288037009873893888901895475711467657102951669384760794353120397177949897933927901691609776116133123024981762375925664482382997371459425248893974358634200773763147839831053204300095221845403517550252667451452338475291035094214882966120837080024870971024804124757809085788772048006416507684460431482426125056478747591884558263385045154206878123585955829710123964904726606734781619455302956135325370942427080519267751922920130194919885234526642050178035816734474430502621926835781240245793801374551593302216927564204569056670623618042739938862775488628287900224191030747397988524031466172071529732844289959548422961689851598005231072172998419228035247217384757372991434151143315396081903026510582958403279427732001831507577216596198400233943409791401694380392364662895084020904028778872740419419419075097266466111266398767277001635119385937151186274902315975104160359122151340375801129024474151476936807645368777375274508484278029935969283553238597494887752885595839215292039687963264533353595160366390518003147294793846235600699495481426850769433377167491268997566040368030143234436052710894797676198119382062827359067627044881672077913916881117276983933295439129200176985153061146676006366382980509863119945790, 447033516179097973421955772353522455187759222869098561607244223608999685663490301506430866909876008312699320168480055843696713663160093249327016133328840745465222843294302396677697932128238546198237666044746814667122128569363341225537169553925079834660081779037364211698484635346564771186370023314892227509583397488014186804172063641975536590362062228344293971763993192506056351464576127028237784061304718951710809382508073031188765457816198038282608602858529534794488967722099112794904306128627736305510556058249918501167874344241769351061914107392056244126492912617574546189049958159559003561012260482865265756543181810998439646080907413189471070853355572975840557264477648786553079320321558821384352521706971501091327123860535241753111105888355778507619325835893492095009485790006731532017824052755231062202830290314468622246730808882019675719746712218863946748908828943713916405223035678670679383204897216335443930975948243547583582095020722950932907619354079891868012479602316233379056408503275368059155926263692915689714260267030945021733389827254049745874921833809682715738317185530233888021295921352341288031662484916223947200808193679623306429720635861038277288440426583176088874129603460923495053407121290608786897438357987739930288453557737665283189217533379183572449801917298949980671745, 25028059454365515462833600047962876840878192338937920770229670266008140975868117102602882469851838167145630784167601156636334145935672296027913947994319445848977434623891821701024785477770713798491040258723709183925017453906152094992553476491072256790704303086507954233423701607125298776595269934927497350711979264905205996244001653321765230577954868900575062266883984565974318408570113314494736665079124171865937449898496083632985982796027363686419822492222424907841350681692851463834155108854958288900874017313998615692134986998670697702518893212092523708172444654165589004005027833560972305190879439404736911610097343632028109352970213665254263136282396859218727831583991634885202033677106220814633120507573029552224511776334197358134095623056650553887890733261178218053304776486155999559158716548891661227871442817000666084349846468665979012403661576748226558364223181842481221609693709446898907236913735271657407951562095880615002208941607867896347725600360345397816184617060669244215860233860701735525755523449322956619864165111947957129460219563349452721722419172055760659613070529583196414519835376018169417323643875394575119470642868019199721092546455560028009012722633345922574639061586010406706409725531107734055245748253180273289025995206802303569665252798667127025168465319830164448722680, 3463705227638334015231884153048695425432948594078292214788536296702294211287655153797986064341391447812752170647749742193283709836365191699571793143729250952856408718821367861540493105165064130751091845912206368372162919232692808811182660302248836185599102354857003932042684959540838306417811655041679123785924629807925332875759037866885520887403321728135759963644777408327142519352738485291287277010932799518524405842866433577237121204736161720084278372348470709429135101258352712863885848546324331507147979733155983598935185414137992440791944619554370505038345282771290632270530972104246673112273198529326974428527451780497470249116429851813787014167382324936231034537555900299756003486156931847741999005201725346346440624661814899667122637325287547217132213619384366994409202468981481426844505660231657530700907139156275490703848838977418275352272541591695506986756395056867829590461621334608172268675048974745933319338465410297084401878936370159959907802771123007656711035601997426105452726189323883056868641217134797157453458566377956479767916446095141158861334353553716499087367811159617801122346654452590300881543638762261482774314619975794820253757549488117302884854286392977434201384800616944072130336081271414247692738679862726324018338570904801949445459368373161954527898595113703307243975, 14183083795597327268479672655644642183601556993499996006911755866240184536789154532257968977054936211568793040348374131199555268533581060712130860266371037310159808488962840423645770497162168579545787587199714408397956215250705453569789251178066354993784072741911986309706358397737888701461547466412513523359237034581752316313436045100177993723036622390632970430181275368796512220523517414744542114037125964940626232079800584842086800781901348705662890507649759948187397954660896466469666609626133452739940399326135068452805859522262235469560258521886179429940532944476178367406818032268105349237275012851365623212399922975519501380526980860786820575555212296110276948874167123264952743088598663212560689012044734710065256762177734902510747404574187617805310100289648802985740418397427017489403587189558572454140655895696819845776234249618949479015780340239729744434604647584647323375766016019529082353193866316284499925528936411611583637550450113687760984978539303094241503474932623764974649506381725998057480986202499805302681021168596137113896041803548715032664629299061335094483363305910355946489462321283387812155114088201315028727554584891147360120026842413577992961708416220017439613338086256426495715954669151739741414860093650080215394578871664739742191732266569719501114667991469689596151840, 13638386338256084388338312444235645607170100661471769834940660528650851527938243709289962719170881560958628340100079118178825825656844334794576099292508877076570694311468627236453185228132272664042365448135900810423977935985530662554813689571943675604431947886836951119448101359449331967902999987826580752954461647064237660694977062355766514256595458475599969926965141563365186339625243172031900754613918001952579282566398908461675627288878447618769041044403700409516129718537240818673698207926484478586766661260149877147538056221618006446368419818659863914659195047661725616643880358600734674146497575403410871884146621268366450171835397964134213017355520066986429992296960147374085573809704445441061204357955368628242516572725612271085477599480551533726327997121688769246432305629455278091006621046537357138302599266487033801476655739075759076545675535023604981375658414332029875369300931380059584064717260773402867811462542421473719405121919079719882199755445285762573845401475029136237313381563990875824587499855690495822088824192899920471444371790815613379119419860527537872046851289296313786290839719500204409104342149238488906158229740543452742336625310073656514440217476046190775406692670856454692721195896467250096745494130896585617154598276063357953388658425050850953985310129345192523593695], [28156668542663705699395604552789630613945485348486303918133975794772382997068457319277538218538986801890799181444726559921054440242858215289426837061125949703993155640122287103650569452163860248003428393980647356056411341467956536682616868577152325724109115893401488035471517601534480024605555506325167151204073689354006153017727647437147255686718819493699047449403740035128574507998873332005609883760384416371312147718371745917350806112914818017399616800260915735009030952734300926430252849636108625493171766713210167739293613636939885165431014769711138957019552458640145460147330380534516880451206358654816032057291548433098808772178227457924928852799897462232287074830610077616229972475487293170439164914770498589863374801587301988340932089924069762666172671519257319130413830966147692290837644145306849565155173872632487822250798140601575717268106944412514869400499429646803625791567463165820998839076958208078115970878381059727371345060949688020589339228101554028615955220206809804619456017121681474782426421616015018640988305213882216918889953093893928945612963018197872650955836207736755140540389918660819126349942439249076651130960768668281825219051793136612793378826121298069472794466593647460312719508603651085396333734824926188916332037785207398047054306249455352550563286556399792186982400, 925523631809047918507808915013174343006990497976890307491533760976942825412157396385031528785372251032030681400901642002477833426767184387343955705795880553555370415324970608869130154498070284494448923578669897222826668401826976211221365596131277796416266571966724828944116673977324537000209332135978721001772645860372045732168904445696021852574128055463209732583264685254075110043462318733537248110491605697582541726845159886716870863563477469107390934928684926673144548067711787356224462785795498844983735250954461768878157245728078490999929162484086687911872416611723696570186808371880486111913611786734895245730397726547297478716470086688522081314419946687008722287282248174296188090835852985156762946524509868946098648423787939936516556668057629610666158499102613831106925504892207665665304479251961200545331797336943345189656413619626285768413112861607749222400, 30422419887462074119071134929958489032043186702245995987957913005836841367216067357323144240859877069545506861679635202642345411084305213453789078664403403059928208689481185220549258184013586200335791339139627558484226201606636463934347727908649520193900630877843276694401765022011544615205503550967713779282527138661579516950283671253463206314672846846606637692828053410669727717058223014832711195154653927501539142641927787722571775, 27709735670132412011326957872133467003833298410777526372275131455449117116832753751287141602996142116207096598868656621986915913203142532278023720715841990158795059417304603385433478551987701705145092477353038646937722464777668360118160162148347629233368127812461315163636664064661899307455369254300055959266974525715960285041142779452694004756638731104483732326363450323096178049212425645443403978348575867950041173074679699369781516557007630007875942295166424218163570631810582188298934203957831600055794877603481795397600686865827055756702999183197839578243384653674678924927144723496077407828520106911448004394232356434804359531605538556384511490871275251004257505525921861313738633574871671364528520602031892524359763486633559782344773472448096515533973552594933781684672023160555502379336634395941594912814567207663139286608764573466973863752708188050028337854073816381556381767891931128923791984280831157308614863194265967642541917989961399779485903495331151526453962955335182056827589370335947032632134185913798308538765524409218062901212836107715344818157858319542314652862781471876043634070044155114276130171250164697917514622925640676970243064262363390946754880596124769778480836336439615494411676907674661942676946836682577203569468973175428071763195331570456703222163609419087213124906880, 27262705326929182802503165330439046396704985595570816351034335266619738855727976999098199137553849570197181141145937014721314893320203030370721467821745023612840496901425567868030191650725725032628217343228206982068977449555348678018326015716907135464520633027453934299352786907136941507790210771623671226601341273355621232301455922460677754152784263138130922610189569997087155127556175208247112511115496508185660366102854293047711995645282774408647866694889091793249921836046251330469842846481025055426340685519831725271759473635517796138511161228579502664086435779314687235050352782858578335230681311638806648193482208200286388424878566751021112518572277450912613280507564925834146605868472911419763293606495266719625427747527649232708594587166389925025786403934698685736291377906525380241977858335136057202891408420517011338972347123486545586030666605330531798380257675663804131962976683769780175343596978301380716665578510792319384368258390881340109875673342968819806732591903317618509277371538719461589153220833118717552748453861881966776477863038153501381621187131482799958266793810003926543826055719176189165980261470454073396408515211656733367347952874414016421405515452760093588489636147199927333070912370127638606711522379776419362137758556771700309127197533813628936965526684411013707862140, 1340884180131222591015838986169465167701086360788532668754316156694476308737033292629242960478786609494454384250019650093567716190127052803156230383992915110607553650812217752889269641021044754442272928510737983992355223716987020915845220942655805938323025525283452665246149945083605835591372010839330280804368516529092358126096918126001034198757648861031672396538743278880026992321359817386484197945613176808412738001204018386214573094597841843944004245009793107367196416019492180543399019052076878659319011312778892044198099274872737223347861582553467356870395918462677213855604397185540264809886006585690670293711598415642983525529337195475977510429783029502929552317997049200155957907459725839044454396611300488734590362052182082466100007822404041676929938870002904221326397763831683359237845430472726576165958344534749060848259144268742765406868100767122793124685678519288274016339901058246503274142846751292627609452265217938969571850566076603092062329183187974230287836209604240961345354291464070324949688921794151766134804474989487718098523221344730700244908794114844398682179790579880103656344119127668952487099493633560278607714472373146091814732349091797831746283960232193669122415663008690370169514378658833517473582745004490017853054850484463090490534581696403238301671000318063025324035, 21117513341353790008049992837481944113769570997072664019834209916440950016359773284879486761193498463386468957799564723977758089057689071951393834606383990289693665432705440013035285839020487928673147941828725352348367044036258175465081135153980784802404424015105514022025392469031296192325954067074127953891574490653068358530057102789828332708527271482078880097486028267437355883599411837072198154187311885420819459223660815492947041259032276175111609373194211625180127812911435275475020433305249997001182063337099777639548392530968240458569699979701176458605055710010001582212151048585023121663491140255079832940077474614747238024616769429722711992302986052540508480288765210139076207395985605004813447819989718859574094259624463847563621895253254928942818738578635655008919748068908992991055884328549109295991980456352590297491015549287014692840891627213705806902628628325039067614567189552072176468356032441274012798564763782416273292509893112524264892998973967297499113781881911423623434719484049617382023565736950074595468799840604581424955406938431542310312050577003629892013735237875907052153907034528167422547512951687966495904320148614406722916882598513611950238768037542456316242458924383684923473603568077620812680289223170590773547559538406129386804730676524512225441913141921370200804400, 6822684799723215078688476772626987004579995568069151360585019726685244048325408864663369058998762177844002982929024860852072413224914361926668786330543371383397879866995696082125991750759730895388363577259644756055489675221689447323542435133246874591024069827962491093629444731471487697172279917438201994751560106121935321974873276872613257023192102561717981362318187704124001257974994347871859022004073713082759468576009672059945056562934013404079502765502713592307248700208730226924242435698457493364597240002556964957113284766904416046008087006213994276135635110421873690706625174050331704247259591095602171009372408034799573481046720070720434474932280532627489558307669147615022832041322221996236690181888924189328578881335560133801345607186075506750037017311575128370063969720217387387227804680432899477302955844153341257602712713966586872496418681369459196911623208663986182117566215351118047190715690590851948865329461918971540553604173642136719839362605218744881438133645388541153944153565293767082526512183609150232308106518684350008399435393433513819835659982175600209040640352052456995779803208767052323035110473929421339323544833418776038603252922097128284733696977628389360997284347279936354629212384122604345599679488458535491369958985953583944202835205686613592564505687613006086863855, 216482309721294606602381859517982155247519113180220981918914862427622645222425765275175134395921468543193479340976808131534295732498596538316471324870558556644811651123336209437490922976890427733190913761588346766322167095917928206895636636318747142687067471937756862524114687218209533481480497700114038296402155686340903079556942609627384220256441333653953555315240534761006213332253139995771787680082097666243238176706739395452237996460813639683680550447257908282056482177905508250242085014967782800757658836070503002247259953482505965197438033813443970618030505589679765557230403069660473685026894389647376731462093809869366675628486380141707051296295551037696511640700432579938929438065644061417920487316324961578670295584898822301366017833569486206168869981262890435525698662570520142874655059443923455628781731632832836973626792145956118901948165986356825640911239078806548290522468096892197156878828077595233771868106625407449806277265017135371511019184983167085850734171383400773548932652321286787569887677100503875659593440071962274910760327823554300110747677953377083697999825482021510104920549739574833974567163536776228897906867860454484051634053919060088019135396550170573244594607776249428078095968521779046498285877707443145437954815258120181044843885008857798175301000216896830568415]]⟩
end TraceSieve.Residual

namespace TraceSieve
theorem full_bit (n i : Nat) : (full n).testBit i = decide (i < 2^n) := by
  simp only [full,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]

theorem bound_vars (n i : Nat) (h : 2^n ≤ i) (x : Nat) (hx : x ∈ vars n) :
    x.testBit i = false := by
  induction n generalizing x i with
  | zero => simp [vars] at hx
  | succ n ih =>
    rw [Nat.pow_succ] at h
    simp only [vars,List.mem_append,List.mem_map,List.mem_singleton] at hx
    have le : 2^n ≤ i - 2^n := by omega
    rcases hx with ⟨y,hy,rfl⟩ | rfl
    · rw [Nat.testBit_or,Nat.testBit_shiftLeft]
      simp only [Nat.shiftLeft_eq,Nat.one_mul, ih i (by omega) y hy, ih _ le y hy]
      simp
    rw [Nat.testBit_shiftLeft,full_bit]
    simp [Nat.shiftLeft_eq,Nat.not_lt.mpr le]

theorem shift_one (n : Nat) : (1 : Nat) <<< n = 2^n := by
  rw [Nat.shiftLeft_eq,Nat.one_mul]
end TraceSieve
namespace TraceSieve
theorem step_len (x p : Nat) (t : List Nat) :
    (step x p t).length = t.length := by
  induction t generalizing p with
  | nil => rfl
  | cons a t ih => simp [step,ih]

theorem step_get (x p : Nat) (t : List Nat) (j : Nat) (h : j < t.length) :
    (step x p t)[j]?.getD 0 = (t[j]?.getD 0 ||| (x &&& (p::t)[j]?.getD 0)) := by
  induction t generalizing p j with
  | nil => simp at h
  | cons a t ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [step,List.getElem?_cons_succ]
      exact ih a j (Nat.lt_of_succ_lt_succ h)

def Inv (i k n : Nat) (t : List Nat) : Prop :=
  t.length = k ∧ ∀ j < k, (t[j]?.getD 0).testBit i = decide (j < n)
theorem inv_step {i k n p : Nat} {t : List Nat} (h : Inv i k n t)
    (hp : p.testBit i = true) (x : Nat) :
    Inv i k (n + (x.testBit i).toNat) (step x p t) := by
  refine ⟨(step_len ..).trans h.1,?_⟩
  intro j hj
  rw [step_get x p t j (by rw [h.1]; exact hj),Nat.testBit_or,Nat.testBit_and,h.2 j hj]
  cases j with
  | zero =>
    change (decide (0 < n) || x.testBit i && p.testBit i) = _
    rw [hp]
    cases x.testBit i <;> simp
  | succ j =>
    rw [List.getElem?_cons_succ,h.2 _ (by omega)]
    cases x.testBit i <;> simp; omega

def num (bs : List Bool) := (bs.filter id).length
theorem inv_fold {i k n p : Nat} {t : List Nat} (h : Inv i k n t)
    (hp : p.testBit i = true) (xs : List Nat) :
    Inv i k (n + num (xs.map (atBit i))) (xs.foldl (fun z x => step x p z) t) := by
  induction xs generalizing n t with
  | nil => exact h
  | cons a xs ih =>
    have w := ih (inv_step h hp a)
    rw [List.foldl_cons]
    have eq : n + num ((a::xs).map (atBit i)) =
        n + (a.testBit i).toNat + num (xs.map (atBit i)) := by
      cases ha : a.testBit i <;> simp [num,atBit,ha]; omega
    rw [eq]; exact w

theorem thresholds_bit {p i : Nat} (hp : p.testBit i = true) (xs : List Nat) {k j : Nat}
    (hj : j < k) :
    ((thresholds p k xs)[j]?.getD 0).testBit i =
      decide (j < num (xs.map (atBit i))) := by
  have z : Inv i k 0 (List.replicate k 0) := by
    refine ⟨by simp,?_⟩
    intro a ha
    rw [List.getElem?_replicate_of_lt ha]
    simp
  have q := (inv_fold z hp xs).2 j hj
  rwa [Nat.zero_add] at q

theorem project (xs : List Nat) (i j : Nat) :
    atBit i (xs[j]?.getD 0) = ((xs.map (atBit i))[j]?.getD false) := by
  rw [List.getElem?_map]
  cases xs[j]? <;> simp [atBit]

def usersCount (bs : List Bool) (s : List Nat) :=
  num (s.map (fun j => bs[j]?.getD false))

theorem slot_bit {p i : Nat} (hp : p.testBit i = true) (xs s : List Nat) {j : Nat}
    (hj : j < 5) :
    atBit i ((slot p xs s)[j]?.getD 0) = decide (j < usersCount (xs.map (atBit i)) s) := by
  unfold slot
  rw [atBit,thresholds_bit hp _ hj]
  simp only [pick,List.map_map,Function.comp_def,usersCount,project]; rfl

theorem col_project {p i : Nat} (hp : p.testBit i = true) (xs : List Nat) (G : List (List Nat))
    {j : Nat} (hj : j < 5) :
    (col (G.map (slot p xs)) j).map (atBit i) =
      G.map (fun s => decide (j < usersCount (xs.map (atBit i)) s)) := by
  simp only [col,List.map_map,Function.comp_def,slot_bit hp xs _ hj]
end TraceSieve
namespace TraceSieve
def tiers (bs : List Bool) (G : List (List Nat)) (j : Nat) :=
  num (G.map (fun s => decide (j < usersCount bs s)))
def triples (bs : List Bool) (G : List (List Nat)) :=
  num (G.map (fun s => decide (usersCount bs s = 3)))
def fourths (bs : List Bool) (G : List (List Nat)) :=
  G.map (fun s => decide (3 < usersCount bs s))

structure Counts (bs : List Bool) (G : List (List Nat)) : Prop where
  ten : num bs = 10
  bound : ∀ s ∈ G, usersCount bs s ≤ 4
  heavy : tiers bs G 2 ≤ 9
  four : tiers bs G 3 ≤ 4
  three : triples bs G ≤ 6
  pairs : 2 * tiers bs G 3 + tiers bs G 2 ≤ 15

def PairOK (bs : List Bool) (G : List (List Nat)) (p : Nat × Nat × List Nat) : Prop :=
  (fourths bs G)[p.1]?.getD false = true →
  (fourths bs G)[p.2.1]?.getD false = true →
  p.2.2 ≠ [] ∧ (usersCount bs p.2.2 = 0 ∨ 3 ≤ usersCount bs p.2.2)

theorem fold_zero (i : Nat) (xs : List Nat) (h : ∀ x ∈ xs, atBit i x = false) :
    (xs.foldr Nat.lor 0).testBit i = false := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    change (a ||| l.foldr Nat.lor 0).testBit i = false
    have ha : a.testBit i = false := h _ (by simp)
    simp [Nat.testBit_or,ha,ih (fun b hb => h b (by simp [hb]))]

theorem project_three {p i : Nat} (hp : p.testBit i = true)
    (xs : List Nat) (G : List (List Nat)) :
    num (((G.map (slot p xs)).map (fun t => t[2]?.getD 0 ^^^ t[3]?.getD 0)).map (atBit i)) =
      triples (xs.map (atBit i)) G := by
  unfold triples
  congr 1
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro s _
  have e : ∀ a b, atBit i (a ^^^ b) = (atBit i a ^^ atBit i b) :=
    fun a b => Nat.testBit_xor a b i
  rw [e,slot_bit hp xs s (by decide : 2 < 5),slot_bit hp xs s (by decide : 3 < 5)]
  generalize usersCount (xs.map (atBit i)) s = n
  by_cases h : n = 3
  · subst n; decide
  rcases (show n ≤ 2 ∨ 3 < n by omega) with t|t
  · simp [h,show ¬2 < n by omega,show ¬3 < n by omega]
  simp [h,t,show 2 < n by omega]

theorem test_bit {p i : Nat} (hp : p.testBit i = true)
    (xs : List Nat) (G : List (List Nat)) (h : Counts (xs.map (atBit i)) G) :
    (test p xs G).testBit i = true := by
  have z : ((col (G.map (slot p xs)) 4).foldr Nat.lor 0).testBit i = false := by
    apply fold_zero
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    rw [slot_bit hp xs s (by decide : 4 < 5)]
    exact decide_eq_false (Nat.not_lt.mpr (h.bound _ hs))
  have high : ∀ j < 5, ∀ k t : Nat, t < k →
      ((thresholds p k (col (G.map (slot p xs)) j))[t]?.getD 0).testBit i =
        decide (t < tiers (xs.map (atBit i)) G j) := by
    intro j hj k t ht
    rw [thresholds_bit hp _ ht,col_project hp xs G hj]
    rfl
  have pair : (decide (3 < tiers (xs.map (atBit i)) G 3) &&
      decide (7 < tiers (xs.map (atBit i)) G 2)) = false := by
    have a := h.pairs
    by_cases t : 3 < tiers (xs.map (atBit i)) G 3
    · simp [show ¬7 < tiers (xs.map (atBit i)) G 2 by omega]
    simp [t]
  unfold test
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,hp,z,
    high 2 (by decide) 10 9 (by decide),high 3 (by decide) 5 4 (by decide),
    high 3 (by decide) 5 3 (by decide),high 2 (by decide) 10 7 (by decide),
    pair,thresholds_bit hp xs (by decide : 9 < 11),thresholds_bit hp xs (by decide : 10 < 11),
    thresholds_bit hp _ (by decide : 6 < 7),project_three hp xs G,h.ten]
  simp [Nat.not_lt.mpr h.heavy,Nat.not_lt.mpr h.four,Nat.not_lt.mpr h.three]

theorem pair_zero {p i : Nat} (hp : p.testBit i = true)
    (xs : List Nat) (G : List (List Nat)) (b : Nat × Nat × List Nat)
    (ok : PairOK (xs.map (atBit i)) G b) :
    atBit i (pairViolation p xs (col (G.map (slot p xs)) 3) b) = false := by
  let t := col (G.map (slot p xs)) 3
  have four (j : Nat) : (t[j]?.getD 0).testBit i =
      (fourths (xs.map (atBit i)) G)[j]?.getD false := by
    change atBit i (t[j]?.getD 0) = _
    rw [project]; unfold t; rw [col_project hp xs G (by decide : 3 < 5)]
    rfl
  obtain ⟨a,b,c⟩ := b
  have both : ((t[a]?.getD 0) &&& (t[b]?.getD 0)).testBit i = true →
      c ≠ [] ∧ (usersCount (xs.map (atBit i)) c = 0 ∨ 3 ≤ usersCount (xs.map (atBit i)) c) := by
    rw [Nat.testBit_and,four,four,Bool.and_eq_true]
    exact fun h => ok h.1 h.2
  cases c with
  | nil =>
    change ((t[a]?.getD 0) &&& (t[b]?.getD 0)).testBit i = false
    exact Bool.eq_false_iff.mpr (fun h => (both h).1 rfl)
  | cons x c =>
    let sel := thresholds p 3 (pick xs (x::c))
    change ((t[a]?.getD 0) &&& (t[b]?.getD 0) &&& ((sel[0]?.getD 0) ^^^ (sel[2]?.getD 0))).testBit i = false
    unfold sel
    rw [Nat.testBit_and,Nat.testBit_xor,thresholds_bit hp _ (by decide : 0 < 3),
      thresholds_bit hp _ (by decide : 2 < 3)]
    simp only [pick,List.map_map,Function.comp_def,project]
    cases h : ((t[a]?.getD 0) &&& (t[b]?.getD 0)).testBit i
    · rfl
    rcases (both h).2 with u|u
    · unfold usersCount at u
      rw [u]; rfl
    unfold usersCount at u
    simp only [show 2 < num ((x::c).map (fun j => (xs.map (atBit i))[j]?.getD false)) by omega,
      show 0 < num ((x::c).map (fun j => (xs.map (atBit i))[j]?.getD false)) by omega,decide_true]
    rfl
end TraceSieve
namespace TraceSieve

def selection (n m hi lo : Nat) :=
  (List.range n).map lo.testBit ++ (List.range m).map hi.testBit

theorem read_vars (n lo : Nat) (h : lo < 2^n) :
    (vars n).map (atBit lo) = (List.range n).map lo.testBit := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [vars,List.range_succ,List.map_append,List.map_append,List.map_map]
    refine congr (congrArg (fun a : List Bool => List.append a) ?_) ?_
    · by_cases h0 : lo < 2^n
      · refine Eq.trans ?_ (ih lo h0)
        apply List.map_congr_left
        intro x _
        simp [Function.comp,atBit,Nat.testBit_or,Nat.testBit_shiftLeft,shift_one,
          Nat.not_le.mpr h0]
      let j := lo - 2^n
      have hj : j < 2^n := by unfold j; omega
      refine Eq.trans ?_ ((ih j hj).trans ?_)
      · apply List.map_congr_left
        intro x hx
        simp [Function.comp,atBit,Nat.testBit_or,Nat.testBit_shiftLeft,shift_one,
          bound_vars n lo (by omega) x hx,show 2^n ≤ lo by omega,j]
      apply List.map_congr_left
      intro k hk
      have eq : lo = 2^n * 1 + j := by unfold j; omega
      exact ((congrArg (fun a : Nat => a.testBit k) eq).trans
        ((Nat.testBit_two_pow_mul_add 1 hj k).trans (if_pos (List.mem_range.mp hk)))).symm
    by_cases h0 : lo < 2^n
    · simp [atBit,Nat.testBit_shiftLeft,shift_one,Nat.not_le.mpr h0,
        Nat.testBit_lt_two_pow h0]
    have v : lo - 2^n < 2^n := by omega
    have eq : lo = 2^n * 1 + (lo - 2^n) := by omega
    have bit : lo.testBit n = true := by
      exact (congrArg (fun a : Nat => a.testBit n) eq).trans
        ((Nat.testBit_two_pow_mul_add 1 v n).trans (by simp))
    simp [atBit,Nat.testBit_shiftLeft,shift_one,full_bit,bit,v,show 2^n ≤ lo by omega]

theorem passes (G : Grid) (n m hi lo : Nat) (h : lo < 2^n)
    (a : Counts (selection n m hi lo) G.supporters)
    (b : ∀ z ∈ G.pairTests, PairOK (selection n m hi lo) G.supporters z) :
    (run G n m hi).testBit lo = true := by
  let xs := vars n ++ (List.range m).map (fun i => if hi.testBit i then full n else 0)
  have hp : (full n).testBit lo = true := (full_bit n lo).trans (decide_eq_true h)
  have proj : xs.map (atBit lo) = selection n m hi lo := by
    unfold xs selection
    rw [List.map_append,read_vars n lo h,List.map_map]
    apply congrArg (List.append ((List.range n).map lo.testBit))
    apply List.map_congr_left
    intro i _
    cases h' : hi.testBit i <;> simp [Function.comp,atBit,h',hp]
  rw [← proj] at a b
  let fours := col (G.supporters.map (slot (full n) xs)) 3
  have clean : ((G.pairTests.map (pairViolation (full n) xs fours)).foldr Nat.lor 0).testBit lo = false := by
    apply fold_zero
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact pair_zero hp xs _ _ (b z hz)
  change (test (full n) xs G.supporters &&&
    (full n ^^^ (G.pairTests.map (pairViolation (full n) xs fours)).foldr Nat.lor 0)).testBit lo = true
  simp [Nat.testBit_and,test_bit hp xs G.supporters a,Nat.testBit_xor,hp,clean]
end TraceSieve

namespace TraceSieve
open Residual

def Admissible (G : Grid) (n m hi lo : Nat) :=
  lo < 2^n ∧ Counts (selection n m hi lo) G.supporters ∧
    ∀ z ∈ G.pairTests, PairOK (selection n m hi lo) G.supporters z

end TraceSieve

namespace TraceCharts

def bits : List Bool → Nat
| [] => 0
| b :: l => 2 * bits l + b.toNat

theorem bits_bound (l : List Bool) : bits l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons b l ih =>
    rw [bits,List.length_cons,Nat.pow_succ]
    cases b <;> simp <;> omega

theorem bits_read (l : List Bool) (i : Nat) :
    (bits l).testBit i = l[i]?.getD false := by
  induction l generalizing i with
  | nil => simp [bits]
  | cons b l ih =>
    have h : b.toNat < 2^1 := by cases b <;> decide
    rw [bits]
    change (2^1 * bits l + b.toNat).testBit i = _
    rw [Nat.testBit_two_pow_mul_add _ h]
    cases i with
    | zero => cases b <;> rfl
    | succ i => simpa using ih i

theorem bits_list (l : List Bool) :
    (List.range l.length).map (bits l).testBit = l := by
  apply List.ext_getElem
  · simp
  intro i hi h
  simp [bits_read,List.getElem?_eq_getElem h]

def blocks (w : Nat) : List Nat → Nat
| [] => 0
| a :: l => 2^w * blocks w l + a

theorem blocks_read (w : Nat) (l : List Nat) (bounded : ∀ a ∈ l, a < 2^w)
    (i j a : Nat) (h : l[i]? = some a) (hj : j < w) :
    (blocks w l).testBit (i*w+j) = a.testBit j := by
  induction l generalizing i with
  | nil => simp at h
  | cons b l ih =>
    rw [blocks,Nat.testBit_two_pow_mul_add _ (bounded b (by simp))]
    cases i with
    | zero =>
      simp at h
      simp [h,hj]
    | succ i =>
      rw [Nat.succ_mul,if_neg (by omega),show i*w+w+j-w=i*w+j by omega]
      exact ih (fun u hu => bounded u (by simp [hu])) i h

def big : List Nat := [14,21,35]
def small : List Nat := [9,18,36,24,40,48]
def part (x k : Nat) (q r : List Nat) : Bool :=
  ((if x < 3 then q[x]?.getD 0 else r[x-3]?.getD 0) : Nat).testBit k

def piece (x k : Nat) (q : List Nat) : Nat :=
  bits (small.permutations'.map (part x k q))
def wire (x k : Nat) : Nat :=
  blocks 720 (big.permutations'.map (piece x k))
def layout : List (List Nat) :=
  (List.range 6).map fun k => (List.range 9).map fun x => wire x k

theorem qlen : big.permutations'.length = 6 :=
  (List.permutations_perm_permutations' big).length_eq.symm.trans
    ((List.length_permutations big).trans (by decide))
theorem rlen : small.permutations'.length = 720 :=
  (List.permutations_perm_permutations' small).length_eq.symm.trans
    ((List.length_permutations small).trans (by decide))

theorem wire_read {i j : Nat} {q r : List Nat}
    (hq : big.permutations'[i]? = some q) (hr : small.permutations'[j]? = some r)
    (x k : Nat) : (wire x k).testBit (i*720+j) = part x k q r := by
  have hj := (List.getElem?_eq_some_iff.mp hr).choose
  rw [rlen] at hj
  unfold wire
  rw [blocks_read _ _ ?_ i j (piece x k q) (by rw [List.getElem?_map,hq]; rfl) hj]
  · simp [piece,bits_read,List.getElem?_map,hr]
  intro a ha
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
  have bound (n : Nat) (l : List Bool) (hl : l.length = n) : bits l < 2 ^ n := by
    subst n
    exact bits_bound l
  exact bound 720 (small.permutations'.map (part x k p)) (by rw [List.length_map,rlen])

theorem extend {l u : List Nat} (dl : l.Nodup) (du : u.Nodup) (sub : l ⊆ u) :
    ∃ v, l ++ v ∈ u.permutations' := by
  let v := u.filter fun x => decide (x ∉ l)
  have nd : (l ++ v).Nodup := by
    refine List.nodup_append'.mpr ⟨dl, du.filter _, ?_⟩
    intro x hx i
    exact (of_decide_eq_true (List.mem_filter.mp i).2) hx
  refine ⟨v,List.mem_permutations'.mpr ((List.perm_ext_iff_of_nodup nd du).mpr ?_)⟩
  intro x
  by_cases h : x ∈ l
  · simp [h,sub h]
  simp [h,v]

theorem chart_position {q r : List Nat} (dq : q.Nodup) (dr : r.Nodup)
    (sq : q ⊆ big) (sr : r ⊆ small) :
    ∃ i < 4320, ∃ q' r' : List Nat, ∀ x k : Nat,
      (wire x k).testBit i = part x k (q ++ q') (r ++ r') := by
  obtain ⟨u,hu⟩ := extend dq (by decide : big.Nodup) sq
  obtain ⟨v,hv⟩ := extend dr (by decide : small.Nodup) sr
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hv
  have a := (List.getElem?_eq_some_iff.mp hi).choose
  have b := (List.getElem?_eq_some_iff.mp hj).choose
  rw [qlen] at a
  rw [rlen] at b
  exact ⟨i*720+j,by omega,u,v,wire_read hi hj⟩

end TraceCharts
namespace TraceCharts
open TraceSieve DisjointRows.Thin Finset

abbrev Rows := List (List Cell)
abbrev Pair := Nat × Nat × List Nat

def line (cs : List Cell) (i : Nat) : Cell := cs[i]?.getD (0,0,0)
def raw (ms : Rows) (i : Nat) : List Cell := ms[i]?.getD []
def supporters (ms : Rows) (p : List Cell → Bool) : List Nat :=
  (List.range ms.length).filter (fun i => p (raw ms i))
def supp (ms : Rows) (z : Cell) := supporters ms (fun l => l.contains z)
def common (ms : Rows) (z w : Cell) := supporters ms (fun l => l.contains z && l.contains w)

def testPair (ms : Rows) (cs : List Cell) (p : Pair) : Bool :=
  let z := line cs p.1
  let w := line cs p.2.1
  p.1 < cs.length && p.2.1 < cs.length &&
    (if p.2.2.isEmpty then
      z != w && (z.1 == w.1 || z.2.1 == w.2.1 || z.2.2 == w.2.2)
     else p.2.2 == common ms z w)

def check (G : Grid) (ms : Rows) (cs : List Cell) : Bool :=
  decide cs.Nodup &&
  decide (ms.Pairwise (fun a b => a.any (fun z => !b.contains z) = true)) &&
  (G.supporters == cs.map (supp ms)) && G.pairTests.all (testPair ms cs)

open scoped Classical
noncomputable section

def row (ms : Rows) (i : Nat) := (raw ms i).toFinset
def selected (ms : Rows) (g : Group) (i : Nat) := decide (row ms i ∈ g)
def bs (ms : Rows) (g : Group) := (List.range ms.length).map (selected ms g)

variable {ms : Rows} {cs : List Cell} {G : Grid} {g : Group} {table : Match}

structure Good (G : Grid) (ms : Rows) (cs : List Cell) (g : Group) : Prop where
  checked : check G ms cs = true
  sub : ∀ l ∈ g, l ∈ ms.map List.toFinset

theorem rows_eq (ms : Rows) :
    (List.range ms.length).map (row ms) = ms.map List.toFinset := by
  apply List.ext_getElem
  · simp
  intro i hi _
  have h : i < ms.length := by simpa using hi
  simp [row,raw,List.getElem?_eq_getElem h]

theorem bs_get (ms : Rows) (g : Group) (i : Nat) (hi : i < ms.length) :
    (bs ms g)[i]?.getD false = selected ms g i := by
  rw [bs,List.getElem?_map,List.getElem?_range hi]
  rfl

theorem number {α β : Type} [DecidableEq β] (l : List α) (f : α → β) (p : α → Bool)
    (s : Finset β) (nd : (l.map f).Nodup)
    (mem : ∀ b, b ∈ s ↔ ∃ a ∈ l, p a = true ∧ f a = b) :
    num (l.map p) = s.card := by
  have eq : s = ((l.filter p).map f).toFinset := by
    ext b
    simp only [mem,List.mem_toFinset,List.mem_map,List.mem_filter,and_assoc]
  have d : ((l.filter p).map f).Nodup := nd.sublist (List.filter_sublist.map f)
  rw [eq,List.toFinset_card_of_nodup d,num,List.filter_map,List.length_map,List.length_map]
  rfl

namespace Good
variable (h : Good G ms cs g)
include h

theorem info :
    cs.Nodup ∧ (ms.map List.toFinset).Nodup ∧
    G.supporters = cs.map (supp ms) ∧ G.pairTests.all (testPair ms cs) = true := by
  have a := h.checked
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  refine ⟨a.1.1.1,?_,a.1.2,a.2⟩
  rw [List.Nodup,List.pairwise_map]
  refine a.1.1.2.imp ?_
  intro l r u eq
  obtain ⟨z,hz,no⟩ := List.any_eq_true.mp u
  have zr : z ∈ r.toFinset := eq ▸ (List.mem_toFinset.mpr hz)
  simp [List.mem_toFinset.mp zr] at no

theorem present {l : Match} (hl : l ∈ g) : ∃ i < ms.length, row ms i = l := by
  have hm := h.sub _ hl
  rw [← rows_eq] at hm
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp hm
  exact ⟨i,List.mem_range.mp hi,eq⟩

theorem population : num (bs ms g) = g.card := by
  refine number _ (row ms) _ g (by rw [rows_eq];exact h.info.2.1) ?_
  intro l
  constructor
  · intro hl
    obtain ⟨i,hi,rfl⟩ := h.present hl
    exact ⟨i,List.mem_range.mpr hi,decide_eq_true hl,rfl⟩
  rintro ⟨i,_,s,rfl⟩
  exact of_decide_eq_true s

theorem count (p : List Cell → Bool) (s : Group)
    (mem : ∀ i, row ms i ∈ s ↔ row ms i ∈ g ∧ p (raw ms i) = true)
    (sub : s ⊆ g) :
    usersCount (bs ms g) (supporters ms p) = s.card := by
  have nd : ((supporters ms p).map (row ms)).Nodup := by
    have d : ((List.range ms.length).map (row ms)).Nodup := by
      rw [rows_eq]; exact h.info.2.1
    exact d.sublist (List.filter_sublist.map _)
  refine number _ (row ms) _ s nd ?_
  intro l
  constructor
  · intro hl
    obtain ⟨i,hi,rfl⟩ := h.present (sub hl)
    refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,((mem i).mp hl).2⟩,?_,rfl⟩
    rw [bs_get _ _ _ hi]
    exact decide_eq_true ((mem i).mp hl).1
  rintro ⟨i,hi,s',rfl⟩
  obtain ⟨hi,u⟩ := List.mem_filter.mp hi
  rw [bs_get _ _ _ (List.mem_range.mp hi)] at s'
  exact (mem i).mpr ⟨of_decide_eq_true s',u⟩

theorem single (z : Cell) :
    usersCount (bs ms g) (supp ms z) = (users g z).card := by
  apply h.count
  · intro i
    simp [users,row]
  exact filter_subset _ _

theorem joint (z w : Cell) :
    usersCount (bs ms g) (common ms z w) = (users g z ∩ users g w).card := by
  apply h.count
  · intro i
    simp [users,row,and_assoc,and_left_comm,and_comm]
  exact fun _ i => (mem_filter.mp (mem_inter.mp i).1).1

end Good

theorem active {z : Cell} (h : 0 < (users g z).card) : z ∈ used g := by
  obtain ⟨l,h⟩ := Finset.card_pos.mp h
  obtain ⟨lg,zl⟩ := mem_filter.mp h
  exact mem_biUnion.mpr ⟨l,lg,zl⟩

theorem bound (p : Packet table g) (z : Cell) : (users g z).card ≤ 4 := by
  by_cases h : 0 < (users g z).card
  · exact p.cap _ (active h)
  omega

namespace Good
variable (h : Good G ms cs g)
include h

theorem multiple (f : Nat → Bool) (hf : f 0 = false) :
    num (G.supporters.map (fun s => f (usersCount (bs ms g) s))) ≤
        ((used g).filter (fun z => f (users g z).card = true)).card := by
  rw [h.info.2.2.1,List.map_map]
  let b := fun z => f (usersCount (bs ms g) (supp ms z))
  have nd := h.info.1.filter b
  unfold num
  rw [List.filter_map,List.length_map]
  change (cs.filter b).length ≤ _
  rw [← List.toFinset_card_of_nodup nd]
  apply card_le_card
  intro z hz
  have u := (List.mem_filter.mp (List.mem_toFinset.mp hz)).2
  unfold b at u
  rw [h.single] at u
  exact mem_filter.mpr ⟨active (by
    have : (users g z).card ≠ 0 := by intro eq;rw [eq,hf] at u; contradiction
    omega),u⟩

theorem counts (p : Packet table g) : Counts (bs ms g) G.supporters := by
  have a : triples (bs ms g) G.supporters ≤ (tier g 3).card := by
    simpa only [decide_eq_true_eq,tier,triples] using h.multiple (fun n => decide (n = 3)) rfl
  have b : tiers (bs ms g) G.supporters 3 ≤ (tier g 4).card := by
    refine le_trans (h.multiple (fun n => decide (3 < n)) rfl) (card_le_card ?_)
    intro z hz
    obtain ⟨u,hz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨u,le_antisymm (p.cap _ u) (of_decide_eq_true hz)⟩
  have c : tiers (bs ms g) G.supporters 2 ≤ (tier g 4).card + (tier g 3).card := by
    refine le_trans (h.multiple (fun n => decide (2 < n)) rfl)
      (le_trans (card_le_card ?_) (card_union_le _ _))
    intro z hz
    obtain ⟨u,hz⟩ := mem_filter.mp hz
    have x := p.cap _ u
    have y : 2 < (users g z).card := of_decide_eq_true hz
    simp only [tier,mem_union,mem_filter,u,true_and]
    omega
  refine ⟨h.population.trans p.ten,?_,c.trans p.heavy,b.trans p.four,a.trans p.three,?_⟩
  · rw [h.info.2.2.1]
    intro s hs
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hs
    rw [h.single];exact bound p z
  have := p.pairs
  omega

theorem four {i : Nat} (hi : i < cs.length)
    (v : (fourths (bs ms g) G.supporters)[i]?.getD false = true) :
    3 < (users g (line cs i)).card := by
  rw [fourths,h.info.2.2.1,List.getElem?_map,List.getElem?_map,
    List.getElem?_eq_getElem hi] at v
  simpa [line,List.getElem?_eq_getElem hi,h.single] using v

theorem pair (p : Packet table g) (u : Pair) (hu : u ∈ G.pairTests) :
    PairOK (bs ms g) G.supporters u := by
  have test := List.all_eq_true.mp h.info.2.2.2 u hu
  simp only [testPair,Bool.and_eq_true,decide_eq_true_eq] at test
  intro a b
  have z := h.four test.1.1 a
  have w := h.four test.1.2 b
  have z' := active (lt_trans (by decide : 0 < 3) z)
  have w' := active (lt_trans (by decide : 0 < 3) w)
  have x : line cs u.1 ∈ tier g 4 := mem_filter.mpr
    ⟨z',le_antisymm (p.cap _ z') z⟩
  have y : line cs u.2.1 ∈ tier g 4 := mem_filter.mpr
    ⟨w',le_antisymm (p.cap _ w') w⟩
  by_cases nil : u.2.2 = []
  · have t := test.2
    simp [nil] at t
    exact False.elim (p.free _ x _ y t.1 (or_assoc.mp t.2))
  refine ⟨nil,?_⟩
  have t := test.2
  simp [nil] at t
  rw [t,h.joint]
  rcases p.pure _ x _ y with e|e
  · exact Or.inl (by rw [disjoint_iff_inter_eq_empty.mp e,card_empty])
  exact Or.inr e

end Good
end
end TraceCharts

namespace TraceCharts
open DisjointRows.Thin TraceSieve TraceSieve.Residual
def cs0 : List Cell := [(0, 3, 6), (0, 4, 5), (0, 5, 4), (0, 6, 3), (1, 2, 6), (1, 3, 5), (1, 4, 4), (1, 5, 3), (1, 6, 2), (2, 1, 6), (2, 2, 5), (2, 3, 4), (2, 4, 3), (2, 5, 2), (2, 6, 1), (3, 0, 6), (3, 1, 5), (3, 2, 4), (3, 3, 3), (3, 4, 2), (3, 5, 1), (3, 6, 0), (4, 0, 5), (4, 1, 4), (4, 2, 3), (4, 3, 2), (4, 4, 1), (4, 5, 0), (5, 0, 4), (5, 1, 3), (5, 2, 2), (5, 3, 1), (5, 4, 0), (6, 0, 3), (6, 1, 2), (6, 2, 1), (6, 3, 0)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check0G : check grid0 ms0 cs0 = true := by decide +kernel
def incompatible (z w : Cell) : Bool := z != w && (z.1 == w.1 || z.2.1 == w.2.1 || z.2.2 == w.2.2)
def supportMasks (ms : Rows) (cs : List Cell) :=
  ms.map fun l => bits (cs.map (fun z => l.contains z))
def clashMasks (cs : List Cell) :=
  cs.map fun z => bits (cs.map (incompatible z))
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem aps : ap.users = grid0.supporters ∧ ap.supports = supportMasks ms0 cs0 ∧
    ap.neighbours = clashMasks cs0 := by decide +kernel
end TraceCharts

namespace TraceCharts
open TraceSieve DisjointRows DisjointRows.Thin Finset
open scoped Classical
noncomputable section

theorem bits_append (a b : List Bool) :
    bits (a ++ b) = bits b * 2^a.length + bits a := by
  induction a with
  | nil => simp [bits]
  | cons v l ih =>
    rw [List.cons_append,bits,ih,List.length_cons,bits,Nat.pow_succ]
    ring

variable {ms : Rows} {cs : List Cell} {G : Grid} {g : Group} {table : Match}

theorem Good.split (h : Good G ms cs g) (p : Packet table g) {n m : Nat}
    (len : ms.length = n+m) :
    ∃ hi lo, hi < 2^m ∧ Admissible G n m hi lo ∧ hi * 2^n + lo = bits (bs ms g) ∧
      ∀ k, hi.testBit k = (bs ms g)[n + k]?.getD false := by
  let l := (bs ms g).take n
  let u := (bs ms g).drop n
  have d : (bs ms g).length = n+m := by simp [bs,len]
  have a : l.length = n := by simp [l,d]
  have b : u.length = m := by simp [u,d]
  have both : l ++ u = bs ms g := List.take_append_drop _ _
  have eq : selection n m (bits u) (bits l) = bs ms g := by
    unfold selection
    rw [← a,← b,bits_list,bits_list,both]
  refine ⟨bits u,bits l,b ▸ bits_bound u,⟨a ▸ bits_bound l,?_,?_⟩,?_,?_⟩
  · rw [eq];exact h.counts p
  · rw [eq];exact h.pair p
  · rw [← a,← bits_append,both]
  · intro k; rw [bits_read, List.getElem?_drop]

theorem Good.short (h : Good G ms cs g) (p : Packet table g) {n : Nat}
    (len : ms.length = n) (e : run G n 0 0 = 0) : False := by
  obtain ⟨hi,lo,b,ok,_,_⟩ := h.split p (m:=0) (n:=n) len
  have hz : hi = 0 := by omega
  subst hi
  have y := passes G n 0 0 lo ok.1 ok.2.1 ok.2.2
  simp [e] at y

open TraceSieve.Residual

structure Chart (G : Grid) (D : Data) (ms : Rows) (cs : List Cell) (g : Group)
    : Prop extends Good G ms cs g where
  size : ms.length = 28
  len : cs.length = 37
  cover : ms.all (fun l => l.all (fun z => cs.contains z)) = true
  suppEq : D.users = G.supporters
  cellsEq : D.supports = supportMasks ms cs
  badEq : D.neighbours = clashMasks cs
  chartEq : D.chart = layout

def countAt (D : Data) (e i : Nat) :=
  ((D.users[i]?.getD []).filter e.testBit).length

def Occupies (cs : List Cell) (g : Group) (f : Cell → N) (x : Pt) (i : Nat) :=
  i < cs.length ∧ line cs i ∈ used g ∧ x ∈ f (line cs i)

theorem index_injective (d : cs.Nodup) {i j : Nat} (a : i < cs.length) (b : j < cs.length)
    (eq : line cs i = line cs j) : i = j := by
  have u : cs[i] = cs[j] := by
    simpa only [line,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,Option.getD_some] using eq
  exact (d.getElem_inj_iff (hi:=a) (hj:=b)).mp u

namespace Chart
variable {D : Data} (h : Chart G D ms cs g)
include h

theorem slot_tier {i t : Nat} (pos : 0 < t) (a : countAt D (bits (bs ms g)) i = t) :
    i < cs.length ∧ line cs i ∈ tier g t := by
  unfold countAt at a
  rw [h.suppEq,h.toGood.info.2.2.1,List.getElem?_map] at a
  cases z : cs[i]? with
  | none => simp [z] at a; omega
  | some w =>
    rw [z] at a
    have u : (users g (line cs i)).card = t := by
      rw [← h.toGood.single]
      have test : (bits (bs ms g)).testBit = fun j => (bs ms g)[j]?.getD false :=
        funext (bits_read (bs ms g))
      rw [test] at a
      simpa only [line,z,Option.map_some,Option.getD_some,usersCount,num,List.filter_map,
        List.length_map,Function.comp_def,id_eq] using a
    exact ⟨(List.getElem?_eq_some_iff.mp z).choose,mem_filter.mpr ⟨active (by omega),u⟩⟩

theorem conflict {f : Cell → N}
    (disj : ∀ z ∈ used g, ∀ w ∈ used g, z ≠ w → clash z w → Disjoint (f z) (f w))
    {x : Pt} {i j : Nat} (a : Occupies cs g f x i) (b : Occupies cs g f x j)
    (bad : (D.neighbours[i]?.getD 0).testBit j = true) : False := by
  rw [h.badEq,clashMasks,List.getElem?_map,List.getElem?_eq_getElem a.1] at bad
  have v : incompatible (line cs i) (line cs j) = true := by
    simpa only [Option.map_some,Option.getD_some,bits_read,List.getElem?_map,
      List.getElem?_eq_getElem b.1,line,List.getElem?_eq_getElem a.1] using bad
  simp [incompatible] at v
  exact Finset.disjoint_left.mp (disj _ a.2.1 _ b.2.1 v.1 (or_assoc.mp v.2)) a.2.2 b.2.2

theorem witness {m : Nat} (hm : m < 28) (selectedBit : (bits (bs ms g)).testBit m = true)
    {f : Cell → N} {x : Pt} (cov : ∀ l ∈ g, ∃ z ∈ l, x ∈ f z) :
    ∃ j, Occupies cs g f x j ∧ (D.supports[m]?.getD 0).testBit j = true := by
  have k : m < ms.length := h.size.symm ▸ hm
  rw [bits_read,bs_get _ _ _ k] at selectedBit
  have rg : row ms m ∈ g := of_decide_eq_true selectedBit
  obtain ⟨z,zr,hit⟩ := cov _ rg
  have zm : z ∈ ms[m] := by simpa [row,raw,List.getElem?_eq_getElem k] using zr
  have zc := List.all_eq_true.mp (List.all_eq_true.mp h.cover _ (List.getElem_mem k)) z zm
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (show z ∈ cs by simpa using zc)
  refine ⟨j,⟨(List.getElem?_eq_some_iff.mp hj).choose,?_,?_⟩,?_⟩
  · rw [line,hj];exact mem_biUnion.mpr ⟨_,rg,zr⟩
  · rw [line,hj];exact hit
  rw [h.cellsEq,supportMasks,List.getElem?_map,List.getElem?_eq_getElem k]
  simp [bits_read,List.getElem?_map,hj,zm]

theorem obstruction {f : Cell → N}
    (disj : ∀ z ∈ used g, ∀ w ∈ used g, z ≠ w → clash z w → Disjoint (f z) (f w))
    {x : Pt} (cov : ∀ l ∈ g, ∃ z ∈ l, x ∈ f z)
    {q r : List Nat} {b : Edge} (ok : justified D (bits (bs ms g)) q r b = true)
    (a : loc q r b.1 < 37 → Occupies cs g f x (loc q r b.1))
    (c : loc q r b.2.1 < 37 → Occupies cs g f x (loc q r b.2.1))
    (d : loc q r b.2.2.1 < 37 → Occupies cs g f x (loc q r b.2.2.1)) : False := by
  simp only [justified,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  specialize a ok.1.1.1
  specialize c ok.1.1.2
  specialize d ok.1.2
  rcases ok.2 with u|⟨⟨hm,sel⟩,eq⟩
  · exact h.conflict disj a c u
  obtain ⟨j,occ,bit⟩ := h.witness hm sel cov
  have y := congrArg (fun t : Nat => t.testBit j) eq
  simp only [Nat.testBit_and,Nat.testBit_or,bit,Bool.and_true,Bool.or_eq_true] at y
  rcases y with (u|u)|u
  · exact h.conflict disj a occ u
  · exact h.conflict disj c occ u
  exact h.conflict disj d occ u
end Chart
end
end TraceCharts

namespace TraceCharts
open DisjointRows DisjointRows.Thin TraceSieve TraceSieve.Residual Finset
open scoped Classical
noncomputable section

variable {ms : Rows} {cs : List Cell} {G : Grid} {D : Data} {g : Group} {table : Match}

def Numeric (g : Group) : Prop :=
  4 ≤ (tier g 3).card → ∃ (f : Cell → N) (pt : Nat → Pt) (mask : Cell → Nat),
    (∀ z ∈ tier g 4, mask z ∈ big) ∧ (∀ z ∈ tier g 3, mask z ∈ small) ∧
    (∀ n ∈ [3,4], ∀ z ∈ tier g n, ∀ w ∈ tier g n, mask z = mask w → z = w) ∧
    (∀ n ∈ [3,4], ∀ z ∈ tier g n, ∀ k < 6, (mask z).testBit k = true → pt k ∈ f z) ∧
    (∀ z ∈ used g, ∀ w ∈ used g, z ≠ w → clash z w → Disjoint (f z) (f w)) ∧
    (∀ k < 6, ∀ l ∈ g, ∃ z ∈ l, pt k ∈ f z)

def Belongs (cs : List Cell) (g : Group) (l : List Nat) (n : Nat) : Prop :=
  ∀ i ∈ l, i < cs.length ∧ line cs i ∈ tier g n

variable {l : List Nat} {n : Nat}

theorem tier_size (d : cs.Nodup) (nd : l.Nodup) (h : Belongs cs g l n) :
    l.length ≤ (tier g n).card := by
  have dist : (l.map (line cs)).Nodup := by
    apply (List.nodup_map_iff_inj_on nd).mpr
    intro i hi j hj
    exact index_injective d (h i hi).1 (h j hj).1
  have c := List.toFinset_card_of_nodup dist
  rw [List.length_map] at c
  rw [← c]
  apply card_le_card
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  exact (h i hi).2

theorem labels (d : cs.Nodup) (nd : l.Nodup) (h : Belongs cs g l n)
    {mask : Cell → Nat} {codes : List Nat}
    (u : ∀ z ∈ tier g n, mask z ∈ codes)
    (inj : ∀ z ∈ tier g n, ∀ w ∈ tier g n, mask z = mask w → z = w) :
    (l.map (mask ∘ line cs)).Nodup ∧ l.map (mask ∘ line cs) ⊆ codes := by
  constructor
  · apply (List.nodup_map_iff_inj_on nd).mpr
    intro i hi j hj eq
    exact index_injective d (h i hi).1 (h j hj).1 (inj _ (h i hi).2 _ (h j hj).2 eq)
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  exact u _ (h i hi).2

theorem lift_hit (h : Belongs cs g l n) {f : Cell → N} {pt : Nat → Pt}
    {mask : Cell → Nat}
    (hit : ∀ z ∈ tier g n, ∀ k < 6, (mask z).testBit k = true → pt k ∈ f z)
    {k : Nat} (hk : k < 6) {x : Nat} (a : l[x]?.getD 99 < 37) {v : List Nat}
    (b : ((l.map (mask ∘ line cs) ++ v)[x]?.getD 0).testBit k = true) :
    Occupies cs g f (pt k) (l[x]?.getD 99) := by
  have hx : x < l.length := by
    by_contra no
    rw [List.getElem?_eq_none (Nat.le_of_not_lt no)] at a
    exact (by decide : ¬ 99 < 37) a
  rw [List.getElem?_append_left (by simpa using hx),List.getElem?_map,
      List.getElem?_eq_getElem hx] at b
  rw [List.getElem?_eq_getElem hx]
  obtain ⟨hi,ht⟩ := h _ (List.getElem_mem hx)
  exact ⟨hi,(mem_filter.mp ht).1,hit _ ht _ hk b⟩

theorem read_wire {k x i : Nat}
    (t : (((List.range 9).map (fun y => wire y k))[x]?.getD 0).testBit i = true) :
    (wire x k).testBit i = true := by
  rw [List.getElem?_map] at t
  by_cases a : x < 9
  · rw [List.getElem?_range a] at t
    exact t
  rw [List.getElem?_eq_none (by simp; omega)] at t
  simp at t

theorem Chart.place (h : Chart G D ms cs g) (res : Numeric g) :
    Placeable D (bits (bs ms g)) := by
  intro q r edges ok
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,rl⟩,_⟩,nd⟩,four⟩,three⟩,good⟩ := ok
  have dq := (List.nodup_append'.mp nd).1
  have dr := (List.nodup_append'.mp nd).2.1
  have cq : Belongs cs g q 4 := fun i hi => h.slot_tier (by decide : 0<4) (four i hi)
  have cr : Belongs cs g r 3 := fun i hi => h.slot_tier (by decide : 0<3) (three i hi)
  have dc := h.toGood.info.1
  obtain ⟨f,pt,mask,bq,br,inj,hit,disj,cov⟩ := res (rl.trans (tier_size dc dr cr))
  obtain ⟨d1,u1⟩ := labels dc dq cq bq (inj 4 (by decide))
  obtain ⟨d2,u2⟩ := labels dc dr cr br (inj 3 (by decide))
  obtain ⟨i,hi,u,v,w⟩ := chart_position d1 d2 u1 u2
  refine ⟨i,hi,?_⟩
  intro b hb
  rw [meet,h.chartEq]
  apply covered
  intro m hm
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hm
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
  have hk6 : k < 6 := List.mem_range.mp hk
  apply Bool.eq_false_iff.mpr
  intro bit
  simp only [Nat.testBit_and,Bool.and_eq_true] at bit
  have lifted : ∀ x : Nat, (wire x k).testBit i = true →
      loc q r x < 37 → Occupies cs g f (pt k) (loc q r x) := by
    intro x lit
    rw [w] at lit
    by_cases lt : x < 3
    · rw [loc,if_pos lt]
      rw [part,if_pos lt] at lit
      exact fun a => lift_hit cq (hit 4 (by decide)) hk6 a lit
    rw [loc,if_neg lt]
    rw [part,if_neg lt] at lit
    exact fun a => lift_hit cr (hit 3 (by decide)) hk6 a lit
  exact h.obstruction disj (cov _ hk6) (good b hb)
    (lifted _ (read_wire bit.1.1)) (lifted _ (read_wire bit.1.2)) (lifted _ (read_wire bit.2))

end
end TraceCharts

namespace DisjointRows.Thin
open Finset
abbrev Fibres_l := Fin 7 → List Cell

def scan_l (rows : Fibres_l) (ms : List (List Cell)) : List (Fin 7) → List Cell → Bool
  | [], a => ms.any (fun m => m == a)
  | i::todoRows, a => (rows i).all fun z =>
    if a.all (fun w => z.2.1 != w.2.1 && z.2.2 != w.2.2)
    then scan_l rows ms todoRows (z::a)
    else true

theorem unique_coord_l {table l : Match} (h : Fits table l) {p : Cell → Fin 7}
    (hp : l.image p = univ) : Set.InjOn p ↑l := by
  apply card_image_iff.mp
  rw [hp, card_univ, Fintype.card_fin, h.seven]

theorem scan_sound_l {table l : Match} {rows : Fibres_l} {ms : List (List Cell)}
    (h : Fits table l)
    (cover : ∀ z ∈ table, z ∈ rows z.1) (todoRows : List (Fin 7)) (a : List Cell)
    (nd : todoRows.Nodup)
    (keep : ∀ z ∈ a, z ∈ l ∧ z.1 ∉ todoRows)
    (missing : ∀ z ∈ l, z ∈ a ∨ z.1 ∈ todoRows)
    (ok : scan_l rows ms todoRows a = true) : l ∈ ms.map List.toFinset := by
  induction todoRows generalizing a with
  | nil =>
    rw [scan_l, List.any_eq_true] at ok
    obtain ⟨m, mm, eq⟩ := ok
    have ma : m = a := eq_of_beq eq
    subst m
    apply List.mem_map.mpr
    refine ⟨a, mm, ?_⟩
    ext z
    rw [List.mem_toFinset]
    exact ⟨fun hz => (keep _ hz).1, fun hz => (missing _ hz).resolve_right (by simp)⟩
  | cons i todoRows ih =>
    have hi : i ∈ l.image Prod.fst := by rw [h.first]; exact mem_univ _
    obtain ⟨z, hz, zi⟩ := mem_image.mp hi
    have adm : a.all (fun w => z.2.1 != w.2.1 && z.2.2 != w.2.2) = true := by
      apply List.all_eq_true.mpr
      intro w hw
      obtain ⟨wl, out⟩ := keep w hw
      have ne : z ≠ w := fun e => out (List.mem_cons.mpr (.inl (e ▸ zi)))
      have second : z.2.1 ≠ w.2.1 := fun e => ne (unique_coord_l h h.second hz wl e)
      have third : z.2.2 ≠ w.2.2 := fun e => ne (unique_coord_l h h.third hz wl e)
      simp [second, third]
    rw [scan_l, List.all_eq_true] at ok
    have goNext := ok z (by rw [← zi]; exact cover _ (h.sub hz))
    rw [if_pos adm] at goNext
    obtain ⟨hd, nd'⟩ := List.nodup_cons.mp nd
    refine ih (z::a) nd' ?_ ?_ goNext
    · intro w hw
      rcases List.mem_cons.mp hw with heq | wa
      · subst w; exact ⟨hz, by rw [zi]; exact hd⟩
      exact ⟨(keep _ wa).1, fun h' => (keep _ wa).2 (List.mem_cons.mpr (.inr h'))⟩
    intro w wl
    rcases missing _ wl with wa | wi
    · exact .inl (List.mem_cons.mpr (.inr wa))
    rcases List.mem_cons.mp wi with eq | wi
    · exact .inl (List.mem_cons.mpr (.inl (unique_coord_l h h.first wl hz (eq.trans zi.symm))))
    exact .inr wi

def order7_l : List (Fin 7) := [6,5,4,3,2,1,0]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem complete_l {table l : Match} {rows : Fibres_l} {ms : List (List Cell)}
    (h : Fits table l)
    (cover : ∀ z ∈ table, z ∈ rows z.1) (ok : scan_l rows ms order7_l [] = true) :
    l ∈ ms.map List.toFinset := by
  refine scan_sound_l h cover order7_l [] (by decide +kernel) ?_ ?_ ok
  · simp
  exact fun z _ => .inr ((by decide +kernel : ∀ i : Fin 7, i ∈ order7_l) _)

def rows0_l : Fibres_l := ![
  [(0,3,6),(0,4,5),(0,5,4),(0,6,3)],
  [(1,2,6),(1,3,5),(1,4,4),(1,5,3),(1,6,2)],
  [(2,1,6),(2,2,5),(2,3,4),(2,4,3),(2,5,2),(2,6,1)],
  [(3,0,6),(3,1,5),(3,2,4),(3,3,3),(3,4,2),(3,5,1),(3,6,0)],
  [(4,0,5),(4,1,4),(4,2,3),(4,3,2),(4,4,1),(4,5,0)],
  [(5,0,4),(5,1,3),(5,2,2),(5,3,1),(5,4,0)],
  [(6,0,3),(6,1,2),(6,2,1),(6,3,0)]]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem cover0_l : ∀ z ∈ ap, z ∈ rows0_l z.1 := by
  rintro ⟨i,j,k⟩ hz
  exact (by decide +kernel : ∀ a b c : Fin 7, a.val + b.val + c.val = 9 →
    (a,b,c) ∈ rows0_l a) i j k (mem_filter.mp hz).2

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem scan0_l : scan_l rows0_l ms0 order7_l [] = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem listed0_l {l : Match} (h : Fits ap l) :
    l ∈ ms0.map List.toFinset :=
  complete_l h cover0_l scan0_l
end DisjointRows.Thin

namespace TraceSieve.Residual
def rows16 : List Record := [(500324, [27, 28, 35], [0, 2, 4, 14, 21, 34], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 6, 8, 2), (3, 7, 8, 5), (4, 6, 8, 15), (4, 7, 8, 16)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check16 : rows16.all (certified ap 16) = true := by decide +kernel
def rows17 : List Record := []
theorem check17 : rows17.all (certified ap 17) = true := rfl
def rows18 : List Record := [(626963, [8, 27, 35], [0, 2, 4, 22, 32, 33], [(3, 5, 3, 0), (6, 8, 6, 0), (3, 6, 7, 0), (3, 7, 8, 8), (5, 6, 7, 15), (5, 7, 8, 16)]), (624149, [8, 27, 35], [0, 1, 15, 23, 32, 33], [(2, 8, 2, 0), (3, 4, 3, 0), (4, 7, 4, 0), (2, 3, 6, 9), (2, 6, 7, 24), (2, 3, 7, 0), (2, 4, 6, 24)]), (230981, [27, 28, 35], [0, 3, 5, 9, 21, 34], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 7, 4, 0), (3, 6, 3, 0), (3, 7, 8, 21)]), (624401, [8, 27, 35], [0, 2, 15, 22, 32, 34], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 8, 19), (3, 6, 8, 16), (4, 5, 8, 16)]), (231012, [27, 28, 35], [0, 3, 4, 14, 32, 34], [(3, 4, 3, 0), (3, 5, 3, 0), (4, 6, 4, 0), (5, 6, 7, 17), (3, 6, 7, 16), (4, 5, 7, 16)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check18 : rows18.all (certified ap 18) = true := by decide +kernel
def rows19 : List Record := []
theorem check19 : rows19.all (certified ap 19) = true := rfl
def rows20 : List Record := [(660070, [4, 27], [1, 3, 14, 28, 33, 34], [(3, 4, 3, 0), (6, 7, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (553542, [1, 34], [4, 14, 15, 21, 27, 28], [(3, 5, 3, 0), (4, 6, 4, 0), (5, 8, 5, 0), (6, 7, 6, 0)]), (402996, [14, 32], [0, 2, 4, 22, 33, 34], [(3, 4, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 6, 8, 17), (4, 6, 8, 17)]), (159252, [14, 32, 34], [1, 2, 4, 9, 22, 28], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (222740, [1, 9, 28], [8, 14, 27, 32, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (451092, [28, 35], [0, 1, 8, 9, 21, 27], [(3, 6, 3, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 5, 8, 13), (5, 6, 8, 13)]), (436772, [2, 4, 14], [22, 27, 28, 32, 34, 35], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (500260, [27, 28, 35], [1, 2, 4, 8, 9, 14], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (420400, [2, 14, 32], [4, 9, 22, 28, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (4, 7, 4, 0)]), (483888, [9, 28, 35], [1, 2, 8, 14, 27, 32], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (4, 7, 4, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check20 : rows20.all (certified ap 20) = true := by decide +kernel
def rows21 : List Record := []
theorem check21 : rows21.all (certified ap 21) = true := rfl
def rows22 : List Record := [(34375, [0], [14, 21, 27, 28, 33, 34], [(3, 4, 3, 0), (6, 7, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (83463, [1, 9], [14, 21, 27, 28, 33, 35], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 8, 3, 0), (7, 8, 7, 0), (4, 6, 8, 9)]), (544843, [1, 9], [8, 21, 27, 28, 33, 35], [(3, 4, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 6, 8, 12), (4, 6, 8, 12)]), (561227, [8, 27], [0, 1, 9, 28, 33, 35], [(3, 4, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 6, 8, 12), (4, 6, 8, 12)]), (528739, [2, 4], [14, 21, 22, 32, 33, 34], [(3, 4, 3, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 5, 8, 19), (4, 5, 8, 21)]), (526947, [2, 14], [4, 15, 27, 32, 33, 34], [(3, 4, 3, 0), (5, 6, 5, 0), (4, 7, 4, 0), (3, 5, 7, 6), (3, 6, 7, 6)]), (529731, [22, 34], [0, 2, 4, 14, 21, 32], [(3, 5, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 6, 8, 19), (5, 6, 8, 19)]), (86595, [9, 28], [1, 3, 21, 27, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 5, 4, 0), (3, 5, 7, 1), (3, 5, 8, 1)]), (563459, [2, 4, 22], [8, 14, 27, 32, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (626947, [8, 27, 35], [1, 2, 4, 9, 22, 28], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (35429, [2, 4], [14, 21, 28, 32, 33, 34], [(3, 4, 3, 0), (5, 6, 5, 0), (5, 7, 5, 0), (4, 6, 4, 0), (3, 6, 7, 9)]), (279193, [1, 9], [8, 21, 27, 28, 33, 35], [(3, 4, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 6, 8, 24), (4, 6, 8, 9)]), (531529, [22, 32, 34], [1, 2, 4, 8, 9, 14], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (595017, [1, 8, 9], [22, 27, 28, 32, 34, 35], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (284169, [9, 22], [1, 3, 21, 32, 34, 35], [(3, 6, 3, 0), (7, 8, 7, 0), (5, 6, 5, 0), (3, 5, 7, 21), (3, 5, 8, 9)]), (263089, [2, 4], [14, 21, 22, 32, 33, 34], [(3, 4, 3, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 5, 8, 22), (4, 5, 8, 21)]), (557873, [2, 8], [4, 15, 27, 32, 33, 35], [(3, 8, 3, 0), (5, 6, 5, 0), (7, 8, 7, 0), (3, 5, 7, 21), (3, 6, 7, 9)]), (83601, [1, 9, 28], [8, 14, 27, 32, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (297633, [2, 4, 14], [22, 27, 28, 32, 34, 35], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (542246, [1, 14], [4, 15, 27, 32, 33, 35], [(4, 7, 4, 0), (5, 6, 5, 0), (7, 8, 7, 0), (4, 5, 8, 5), (4, 6, 8, 1)]), (530762, [4, 22, 34], [1, 2, 8, 14, 27, 32], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (4, 7, 4, 0)]), (594250, [1, 8, 27], [4, 9, 22, 28, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (4, 7, 4, 0)]), (94282, [1, 9, 28], [8, 14, 27, 32, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (657762, [2, 4, 14], [22, 27, 28, 32, 34, 35], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (53860, [4, 28], [1, 3, 21, 32, 34, 35], [(4, 5, 4, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 6, 7, 14), (4, 6, 8, 6)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check22 : rows22.all (certified ap 22) = true := by decide +kernel
def rows23 : List Record := []
theorem check23 : rows23.all (certified ap 23) = true := rfl
def rows24 : List Record := [(542231, [33], [0, 1, 4, 14, 21, 27], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 5, 3, 0), (7, 8, 7, 0)]), (595463, [4, 27], [1, 3, 14, 22, 33, 34], [(4, 5, 4, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 6, 8, 19)]), (543507, [2, 4], [14, 21, 22, 27, 33, 34], [(3, 4, 3, 0), (5, 6, 5, 0), (5, 7, 5, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (594707, [4, 27], [2, 3, 8, 22, 33, 34], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)]), (551443, [2, 14], [4, 15, 27, 32, 33, 34], [(3, 4, 3, 0), (5, 6, 5, 0), (4, 7, 4, 0), (7, 8, 7, 0), (3, 5, 8, 0), (3, 6, 8, 14)]), (624149, [8, 27], [0, 1, 4, 28, 33, 35], [(3, 4, 3, 0), (5, 8, 5, 0), (7, 8, 7, 0), (3, 5, 3, 0), (6, 7, 6, 0)]), (690709, [4, 27], [2, 3, 8, 28, 33, 35], [(4, 5, 4, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 6, 8, 24)]), (575001, [8, 27], [0, 1, 9, 28, 33, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 5, 3, 0), (4, 5, 7, 23), (4, 5, 8, 24)]), (369177, [8, 27], [0, 2, 9, 28, 33, 35], [(3, 4, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 6, 4, 0), (3, 6, 8, 13)]), (827929, [8, 27], [0, 2, 15, 29, 33, 35], [(3, 5, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (5, 7, 5, 0), (3, 6, 8, 13)]), (542513, [2, 4], [14, 21, 22, 32, 33, 34], [(3, 4, 3, 0), (5, 7, 5, 0), (4, 6, 4, 0), (3, 5, 6, 19), (3, 6, 7, 9)]), (475697, [9, 28, 35], [2, 3, 4, 21, 27, 33], [(4, 6, 4, 0), (4, 8, 4, 0), (6, 7, 6, 0), (5, 7, 8, 18), (4, 5, 7, 0), (5, 6, 8, 17)]), (854801, [2, 4, 22], [8, 21, 27, 29, 34, 35], [(3, 4, 3, 0), (6, 7, 6, 0), (4, 5, 4, 0), (3, 7, 3, 0), (3, 5, 6, 0)]), (920337, [2, 4, 22], [3, 21, 27, 29, 34, 35], [(3, 4, 3, 0), (6, 7, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (554513, [32, 34], [2, 3, 4, 14, 15, 22], [(4, 6, 4, 0), (5, 7, 5, 0), (7, 8, 7, 0), (4, 5, 8, 0), (5, 6, 8, 14)]), (476689, [9, 28, 35], [0, 3, 21, 22, 27], [(1, 6, 1, 0), (6, 7, 6, 0), (3, 4, 3, 0), (4, 5, 4, 0), (5, 7, 5, 0), (1, 3, 7, 0)]), (477713, [9, 28, 35], [2, 3, 4, 21, 22, 27], [(4, 6, 4, 0), (7, 8, 7, 0), (6, 8, 6, 0), (4, 5, 7, 0), (4, 5, 8, 0), (5, 6, 7, 4)]), (887313, [8, 27, 35], [0, 2, 4, 22, 28, 29], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 5, 3, 0), (4, 7, 4, 0), (4, 5, 8, 4)]), (889361, [8, 27, 35], [0, 3, 4, 22, 28, 29], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 5, 3, 0), (7, 8, 7, 0)]), (385553, [28, 35], [0, 2, 8, 9, 21, 27], [(3, 6, 3, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 5, 8, 13), (5, 6, 8, 13)]), (483857, [9, 28, 35], [2, 3, 5, 21, 27], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 7, 3, 0), (4, 6, 4, 0)]), (500241, [27, 28, 35], [0, 2, 3, 5, 8, 9], [(3, 5, 3, 0), (6, 7, 6, 0), (3, 6, 3, 0), (5, 7, 5, 0)]), (893457, [8, 27, 35], [0, 2, 15, 28, 29], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (667726, [4, 27], [1, 3, 14, 28, 33, 34], [(3, 4, 3, 0), (6, 7, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (674326, [4, 27], [1, 3, 14, 28, 33, 35], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)]), (451092, [28, 35], [0, 3, 4, 13, 21, 27], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 5, 3, 0), (4, 7, 4, 0), (4, 5, 8, 4)]), (500244, [27, 28, 35], [0, 3, 4, 8, 13], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (288312, [14, 32], [0, 2, 4, 22, 33, 34], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 5, 3, 0), (7, 8, 7, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check24 : rows24.all (certified ap 24) = true := by decide +kernel
def rows25 : List Record := [(624133, [8, 27, 35], [1, 2, 4, 9, 22, 28], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (543506, [2, 4, 22], [8, 14, 27, 32, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check25 : rows25.all (certified ap 25) = true := by decide +kernel
def rows26 : List Record := [(20763, [4, 33], [2, 3, 9, 21, 22, 32], [(1, 4, 1, 0), (1, 7, 1, 0)]), (528667, [4, 33], [2, 3, 8, 22, 27, 32], [(4, 5, 4, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 6, 8, 1), (5, 6, 8, 23)]), (17947, [33], [0, 3, 9, 14, 27, 32], [(4, 6, 4, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 5, 7, 4), (4, 5, 8, 1)]), (542995, [2, 4], [14, 21, 22, 32, 33, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 6, 4, 0), (3, 8, 3, 0), (3, 6, 7, 19)]), (622867, [8, 27, 35], [0, 2, 4, 16, 28, 33], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 5, 3, 0), (4, 7, 4, 0), (4, 5, 8, 16)]), (545299, [3], [4, 15, 27, 32, 33, 35], [(3, 8, 3, 0), (5, 6, 5, 0), (7, 8, 7, 0), (3, 5, 7, 21), (3, 6, 7, 9)]), (558617, [8, 27], [0, 3, 15, 32, 33, 35], [(3, 4, 3, 0), (5, 7, 5, 0), (3, 5, 3, 0), (4, 7, 4, 0)]), (560393, [2, 4, 22], [8, 14, 27, 32, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (623881, [8, 27, 35], [1, 2, 4, 9, 22, 28], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (541489, [2, 4], [3, 15, 21, 32, 33, 35], [(3, 5, 3, 0), (4, 7, 4, 0), (3, 7, 3, 0), (4, 5, 4, 0)]), (330513, [2, 4, 22], [3, 13, 21, 32, 34, 35], [(3, 5, 3, 0), (4, 7, 4, 0), (5, 6, 5, 0), (7, 8, 7, 0)]), (623377, [8, 27, 35], [2, 3, 4, 15, 28], [(2, 5, 2, 0), (5, 6, 5, 0), (3, 4, 3, 0), (3, 7, 3, 0), (6, 7, 6, 0), (2, 4, 6, 8)]), (631057, [2, 8, 35], [4, 5, 15, 27, 28, 32], [(3, 5, 3, 0), (6, 8, 6, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 6, 7, 0)]), (116241, [28, 35], [0, 3, 8, 9, 27, 32], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 6, 3, 0), (4, 5, 4, 0), (4, 6, 7, 4), (5, 6, 7, 24)]), (624145, [8, 27, 35], [0, 3, 15, 28, 32], [(3, 4, 3, 0), (5, 6, 5, 0), (6, 7, 6, 0), (3, 5, 3, 0), (4, 5, 7, 24)]), (625169, [8, 27, 35], [2, 3, 4, 15, 28, 32], [(3, 7, 3, 0), (5, 6, 5, 0), (7, 8, 7, 0), (6, 7, 6, 0), (3, 5, 8, 19)]), (590170, [8, 27], [0, 1, 4, 28, 33, 35], [(3, 4, 3, 0), (5, 8, 5, 0), (7, 8, 7, 0), (3, 5, 3, 0), (6, 7, 6, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check26 : rows26.all (certified ap 26) = true := by decide +kernel
def rows27 : List Record := [(526666, [2, 4, 22], [8, 14, 27, 32, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check27 : rows27.all (certified ap 27) = true := by decide +kernel
def rows28 : List Record := [(83463, [1, 9, 28], [4, 14, 21, 27, 33, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (5, 6, 5, 0), (3, 4, 8, 9)]), (149011, [9, 28], [0, 3, 14, 27, 33, 36], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (4, 7, 4, 0)]), (83477, [1, 9, 28], [4, 8, 21, 33, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (6, 7, 6, 0), (4, 5, 4, 0), (3, 5, 6, 10)]), (149013, [9, 28], [1, 3, 4, 21, 33, 36], [(4, 6, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (6, 8, 6, 0)]), (591381, [1, 8], [4, 9, 27, 28, 33, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (7, 8, 7, 0), (6, 7, 6, 0), (3, 5, 6, 0), (4, 5, 6, 10)]), (90645, [1, 9, 28], [2, 4, 8, 21, 33, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (5, 6, 5, 0), (3, 4, 8, 4), (3, 4, 6, 16), (3, 5, 8, 2)]), (91653, [1, 9, 28], [2, 4, 14, 21, 34, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (6, 8, 6, 0), (3, 5, 7, 14), (3, 5, 8, 14), (3, 6, 7, 16)]), (336409, [8, 9], [1, 2, 27, 28, 33, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (5, 8, 5, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (787249, [2, 4], [8, 21, 22, 29, 33, 36], [(4, 8, 4, 0), (5, 7, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 5, 6, 22)]), (297745, [2, 4, 22], [0, 8, 21, 28, 34, 36], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)]), (330513, [2, 4, 22], [8, 9, 21, 28, 34, 36], [(3, 5, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (5, 8, 5, 0)]), (396049, [2, 4, 22], [3, 9, 21, 28, 34, 36], [(3, 5, 3, 0), (4, 7, 4, 0), (5, 8, 5, 0), (7, 8, 7, 0), (3, 6, 7, 18)]), (789265, [2, 4, 22], [8, 21, 29, 34, 36], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 6, 3, 0), (4, 7, 4, 0)]), (566033, [2, 8], [4, 15, 27, 28, 34, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (411153, [9, 28], [0, 3, 21, 22, 35, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (3, 8, 3, 0), (4, 5, 4, 0)]), (673297, [9, 28], [1, 3, 8, 27, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 10), (4, 6, 7, 4)]), (352785, [9, 28], [1, 2, 8, 21, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 9), (4, 6, 7, 4)]), (418321, [9, 28], [2, 3, 5, 21, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 6, 4, 0), (3, 6, 7, 4)]), (369169, [8, 28], [0, 2, 9, 27, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 8, 3, 0), (4, 6, 4, 0)]), (664646, [14, 28], [0, 1, 4, 27, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 5, 3, 0), (7, 8, 7, 0)]), (91654, [1, 14, 28], [4, 9, 27, 34, 36], [(1, 4, 1, 0), (3, 4, 3, 0), (4, 6, 4, 0)]), (550406, [1, 14], [4, 15, 27, 28, 34, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (418328, [9, 28], [1, 3, 8, 27, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check28 : rows28.all (certified ap 28) = true := by decide +kernel
def rows29 : List Record := []
theorem check29 : rows29.all (certified ap 29) = true := rfl
def rows30 : List Record := [(264459, [2, 4, 22], [9, 13, 14, 21, 33, 36], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 5, 3, 0), (4, 5, 4, 0)]), (21003, [3, 9], [1, 4, 27, 28, 33, 36], [(5, 8, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 5, 7, 21), (1, 3, 5, 12), (1, 6, 8, 1), (1, 3, 7, 21), (1, 5, 7, 12), (1, 3, 8, 9), (3, 6, 8, 9)]), (526611, [2, 4], [8, 14, 22, 32, 33, 36], [(5, 7, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 5, 6, 19), (4, 5, 8, 4), (4, 6, 7, 19)]), (526435, [2, 4, 14], [16, 26, 28, 32, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (529667, [4, 22], [2, 3, 14, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (788739, [2, 4, 22], [13, 14, 21, 29, 35, 36], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)]), (83459, [9, 28], [1, 3, 14, 27, 35, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (5, 7, 5, 0), (7, 8, 7, 0), (4, 6, 7, 10)]), (83461, [1, 9, 28], [3, 4, 13, 21, 35, 36], [(3, 6, 3, 0), (7, 8, 7, 0), (6, 8, 6, 0), (2, 3, 7, 10), (2, 3, 8, 10), (2, 5, 6, 9), (2, 5, 8, 10), (2, 6, 7, 9)]), (525105, [2, 4], [3, 8, 15, 32, 33, 36], [(3, 7, 3, 0), (6, 8, 6, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 5, 6, 22)]), (264977, [2, 4, 22], [3, 13, 21, 32, 34, 36], [(4, 7, 4, 0), (5, 6, 5, 0), (5, 8, 5, 0), (6, 8, 6, 0)]), (83473, [9, 28], [1, 3, 8, 32, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (91142, [1, 14, 28], [4, 9, 13, 32, 35, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 6, 7, 1), (5, 6, 7, 22)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check30 : rows30.all (certified ap 30) = true := by decide +kernel
def rows31 : List Record := []
theorem check31 : rows31.all (certified ap 31) = true := rfl
def rows48 : List Record := [(150118, [2, 4, 14], [10, 21, 27, 28, 33, 34], [(4, 5, 4, 0), (6, 7, 6, 0), (3, 4, 6, 24), (3, 4, 7, 17), (3, 5, 6, 2), (3, 5, 7, 11)]), (258054, [27, 28, 35], [1, 2, 4, 8, 9, 14], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (234084, [4, 27, 28], [2, 3, 8, 10, 34, 35], [(4, 5, 4, 0), (6, 8, 6, 0), (5, 7, 5, 0), (7, 8, 7, 0), (4, 6, 7, 24)]), (183844, [2, 4, 14], [22, 27, 28, 32, 34, 35], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (247332, [27, 28, 35], [1, 2, 4, 8, 9, 14], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check48 : rows48.all (certified ap 48) = true := by decide +kernel
def rows49 : List Record := []
theorem check49 : rows49.all (certified ap 49) = true := rfl
def rows50 : List Record := [(626695, [8, 27, 35], [1, 2, 4, 15, 29, 33], [(5, 6, 5, 0), (7, 8, 7, 0), (6, 8, 6, 0), (4, 5, 7, 15), (4, 5, 8, 16), (4, 6, 7, 2)]), (217155, [9, 28, 35], [2, 3, 5, 21, 26, 27], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 8, 3, 0), (4, 6, 4, 0)]), (626755, [8, 27, 35], [0, 2, 15, 26, 28, 29], [(3, 5, 3, 0), (7, 8, 7, 0), (5, 7, 5, 0), (3, 6, 8, 12), (3, 6, 7, 24), (5, 6, 8, 1)]), (590926, [1, 8, 27], [0, 14, 15, 29, 33, 35], [(4, 8, 4, 0), (5, 7, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 5, 6, 6)]), (102478, [8, 27], [0, 1, 4, 28, 33, 35], [(3, 5, 3, 0), (6, 7, 6, 0), (5, 8, 5, 0), (7, 8, 7, 0), (3, 6, 8, 12)]), (593998, [1, 8, 27], [4, 15, 29, 33, 35], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 7, 3, 0), (4, 6, 4, 0)]), (196966, [2, 4], [14, 21, 27, 28, 33, 35], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 8, 3, 0), (7, 8, 7, 0), (4, 6, 8, 24)]), (19046, [2, 4, 14], [10, 15, 21, 32, 33, 34], [(4, 5, 4, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 7, 4, 0), (4, 6, 8, 2)]), (68198, [2, 4, 14], [10, 15, 27, 32, 33, 34], [(4, 7, 4, 0), (5, 6, 5, 0), (7, 8, 7, 0), (3, 5, 7, 11), (4, 6, 8, 2)]), (84070, [2, 4, 14], [1, 21, 28, 32, 33, 35], [(4, 6, 4, 0), (5, 7, 5, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 5, 8, 11)]), (149606, [2, 4, 14], [21, 28, 32, 33, 35], [(3, 5, 3, 0), (4, 6, 4, 0), (6, 7, 6, 0), (4, 5, 4, 0), (3, 4, 7, 11)]), (198758, [2, 4, 14], [27, 28, 32, 33, 35], [(2, 7, 2, 0), (6, 7, 6, 0), (3, 5, 3, 0), (4, 5, 4, 0), (4, 6, 4, 0), (2, 3, 6, 25)]), (657510, [2, 4, 14], [15, 27, 29, 32, 33, 35], [(4, 6, 4, 0), (5, 7, 5, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 5, 8, 5)]), (51750, [2, 4, 14], [15, 16, 27, 32, 33, 35], [(3, 7, 3, 0), (5, 6, 5, 0), (7, 8, 7, 0), (3, 5, 8, 5), (3, 6, 8, 1)]), (84518, [2, 4, 14], [1, 15, 27, 32, 33, 35], [(4, 7, 4, 0), (5, 6, 5, 0), (7, 8, 7, 0), (4, 5, 8, 5), (4, 6, 8, 1)]), (150054, [2, 4, 14], [3, 15, 27, 32, 33, 35], [(4, 7, 4, 0), (5, 6, 5, 0), (7, 8, 7, 0), (4, 5, 8, 5), (4, 6, 8, 1)]), (229702, [27, 28, 35], [0, 2, 4, 8, 21], [(3, 4, 3, 0), (5, 6, 5, 0), (6, 7, 6, 0), (3, 5, 3, 0), (4, 5, 7, 16)]), (182342, [28, 35], [0, 2, 4, 14, 21, 27], [(3, 5, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 6, 8, 21), (5, 6, 8, 21)]), (231494, [27, 28, 35], [0, 2, 4, 8, 14], [(2, 5, 2, 0), (2, 7, 2, 0)]), (118854, [28, 35], [0, 1, 4, 8, 21, 27], [(3, 5, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (5, 6, 5, 0), (3, 6, 8, 12)]), (184390, [28, 35], [0, 3, 4, 21, 27], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 5, 3, 0), (4, 6, 4, 0), (4, 5, 7, 25)]), (217158, [28, 35], [1, 3, 4, 9, 21, 27], [(4, 7, 4, 0), (5, 6, 5, 0), (7, 8, 7, 0), (4, 5, 8, 25), (4, 6, 8, 25)]), (233542, [27, 28, 35], [0, 3, 4, 8], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (626758, [8, 27, 35], [0, 1, 4, 15, 28, 29], [(3, 5, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 6, 3, 0), (5, 6, 5, 0)]), (237638, [27, 28, 35], [0, 2, 5, 8, 14, 15], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 8, 3, 0), (4, 6, 8, 1), (4, 7, 8, 2)]), (20842, [2, 4], [14, 21, 22, 32, 33, 34], [(3, 4, 3, 0), (5, 7, 5, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (55562, [2, 4, 22], [8, 14, 27, 32, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (229988, [27, 28, 35], [2, 3, 4, 8, 10, 15], [(3, 4, 3, 0), (5, 6, 5, 0), (5, 7, 5, 0), (4, 6, 4, 0), (3, 6, 7, 17)]), (230980, [27, 28, 35], [0, 3, 8, 10, 15, 34], [(3, 4, 3, 0), (5, 8, 5, 0), (3, 7, 3, 0), (4, 5, 4, 0), (4, 7, 8, 24)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check50 : rows50.all (certified ap 50) = true := by decide +kernel
def rows51 : List Record := []
theorem check51 : rows51.all (certified ap 51) = true := rfl
def rows52 : List Record := [(333321, [8, 9, 22], [1, 2, 27, 29, 34, 36], [(5, 8, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 5, 6, 0), (3, 5, 7, 0), (3, 6, 8, 0)]), (133734, [2, 4, 14], [10, 27, 28, 33, 34, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (6, 7, 6, 0), (6, 8, 6, 0), (3, 5, 7, 5), (3, 5, 8, 1)]), (150054, [2, 4, 14], [1, 9, 27, 28, 33, 36], [(5, 8, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 5, 6, 5), (4, 5, 7, 11), (4, 6, 8, 1)]), (395814, [2, 4, 14], [6, 22, 27, 29, 33, 36], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check52 : rows52.all (certified ap 52) = true := by decide +kernel
def rows53 : List Record := []
theorem check53 : rows53.all (certified ap 53) = true := rfl
def rows54 : List Record := [(66637, [1, 8, 9], [2, 21, 26, 28, 33, 36], [(3, 6, 3, 0), (4, 8, 4, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 4, 7, 10)]), (67085, [1, 8, 9], [2, 15, 27, 31, 33, 36], [(4, 7, 4, 0), (5, 8, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 5, 6, 0)]), (70669, [1, 8, 9], [2, 4, 22, 32, 33, 36], [(5, 7, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 5, 6, 3), (4, 5, 8, 3), (4, 6, 7, 16)]), (332809, [8, 9, 22], [1, 2, 29, 32, 35, 36], [(3, 6, 3, 0), (7, 8, 7, 0), (5, 6, 5, 0), (6, 8, 6, 0), (3, 5, 7, 10)]), (69710, [1, 8], [4, 9, 27, 28, 33, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (7, 8, 7, 0), (3, 5, 7, 6), (4, 5, 7, 6)]), (528462, [1, 8], [4, 15, 27, 29, 33, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (4, 7, 4, 0), (7, 8, 7, 0), (3, 5, 7, 6)]), (131430, [2, 4], [14, 21, 28, 33, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (4, 7, 4, 0), (6, 7, 6, 0), (3, 5, 7, 21)]), (2662, [2, 4, 14], [10, 15, 32, 33, 34, 36], [(4, 6, 4, 0), (5, 8, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 5, 7, 2)]), (18534, [2, 4, 14], [1, 21, 28, 32, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (67686, [2, 4, 14], [1, 8, 28, 32, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (133222, [2, 4, 14], [28, 32, 33, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (18982, [2, 4, 14], [1, 15, 32, 33, 36], [(1, 4, 1, 0), (4, 6, 4, 0), (3, 5, 3, 0), (5, 7, 5, 0), (6, 7, 6, 0), (1, 3, 6, 25)]), (133670, [2, 4, 14], [3, 15, 27, 32, 33, 36], [(4, 7, 4, 0), (5, 6, 5, 0), (5, 8, 5, 0), (6, 8, 6, 0)]), (133446, [2, 4], [14, 21, 22, 28, 34, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (3, 5, 7, 17), (3, 5, 8, 21), (3, 6, 7, 25), (3, 6, 8, 21)]), (86086, [1, 28], [4, 8, 9, 21, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 7, 3, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (102470, [8, 28], [0, 1, 4, 27, 35, 36], [(3, 5, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (5, 7, 5, 0)]), (136454, [4, 22], [2, 3, 14, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (395526, [2, 4, 22], [13, 14, 21, 29, 35, 36], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)]), (151626, [9, 28], [1, 3, 8, 27, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (168036, [4, 28], [2, 3, 8, 32, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 2), (4, 6, 7, 6)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check54 : rows54.all (certified ap 54) = true := by decide +kernel
def rows55 : List Record := []
theorem check55 : rows55.all (certified ap 55) = true := rfl
def rows56 : List Record := []
theorem check56 : rows56.all (certified ap 56) = true := rfl
def rows57 : List Record := []
theorem check57 : rows57.all (certified ap 57) = true := rfl
def rows58 : List Record := [(18714, [2, 4], [8, 14, 22, 32, 33, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 5, 8, 1), (4, 5, 8, 4)]), (18538, [2, 4, 14], [16, 26, 28, 32, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (21770, [4, 22], [2, 3, 14, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 3), (4, 6, 7, 1)]), (280842, [2, 4, 22], [13, 14, 21, 29, 35, 36], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check58 : rows58.all (certified ap 58) = true := by decide +kernel
def rows59 : List Record := []
theorem check59 : rows59.all (certified ap 59) = true := rfl
def rows60 : List Record := []
theorem check60 : rows60.all (certified ap 60) = true := rfl
def rows61 : List Record := []
theorem check61 : rows61.all (certified ap 61) = true := rfl
def rows62 : List Record := []
theorem check62 : rows62.all (certified ap 62) = true := rfl
def rows63 : List Record := []
theorem check63 : rows63.all (certified ap 63) = true := rfl
def rows80 : List Record := [(688693, [27, 33], [2, 3, 4, 8, 9, 35], [(4, 6, 4, 0), (5, 7, 5, 0), (5, 8, 5, 0), (5, 6, 5, 0), (4, 7, 8, 2)]), (559893, [2, 4, 22], [8, 21, 27, 31, 33, 34], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 5, 4, 0), (3, 8, 3, 0), (3, 5, 7, 11)]), (690453, [2, 4, 22], [8, 9, 21, 27, 33, 35], [(5, 6, 5, 0), (7, 8, 7, 0), (4, 5, 7, 15), (4, 5, 8, 4), (4, 6, 7, 11), (4, 6, 8, 8)]), (624149, [8, 27], [0, 1, 9, 22, 33, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 5, 3, 0), (4, 5, 7, 24), (4, 5, 8, 24)]), (631317, [8, 27], [1, 2, 9, 15, 33, 35], [(5, 6, 5, 0), (7, 8, 7, 0), (6, 7, 6, 0), (3, 5, 8, 13), (3, 5, 7, 13), (3, 6, 8, 0)]), (559717, [2, 4], [14, 21, 22, 27, 33, 34], [(3, 4, 3, 0), (5, 6, 5, 0), (5, 7, 5, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (598620, [1, 8, 27], [9, 10, 15, 31, 33, 34], [(3, 5, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (5, 7, 5, 0)]), (696412, [8, 27], [0, 1, 9, 28, 33, 35], [(3, 4, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 6, 8, 13), (4, 6, 8, 13)]), (634956, [1, 8, 27], [4, 9, 22, 28, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (4, 7, 4, 0)]), (663924, [2, 4], [14, 21, 22, 32, 33, 34], [(3, 4, 3, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 5, 8, 17), (4, 5, 8, 17)]), (664692, [14, 32], [0, 2, 4, 22, 33, 34], [(3, 4, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 6, 8, 17), (4, 6, 8, 17)]), (58932, [14, 32], [0, 2, 4, 22, 33, 34], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 5, 3, 0), (7, 8, 7, 0)]), (712788, [28, 35], [0, 1, 8, 9, 21, 27], [(3, 6, 3, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 5, 8, 13), (5, 6, 8, 13)]), (698644, [2, 4, 22], [8, 14, 27, 32, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (762132, [8, 27, 35], [1, 2, 4, 9, 22, 28], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (713236, [27, 35], [1, 3, 8, 9, 15, 28], [(3, 4, 3, 0), (6, 7, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (893460, [8, 27, 35], [0, 1, 6, 15, 22, 29], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 6, 3, 0), (4, 7, 4, 0)]), (698468, [2, 4, 14], [22, 27, 28, 32, 34, 35], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (761956, [27, 28, 35], [1, 2, 4, 8, 9, 14], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (682096, [2, 14, 32], [4, 9, 22, 28, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (4, 7, 4, 0)]), (483440, [9, 28, 35], [0, 2, 14, 21, 22, 32], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 7, 16), (3, 6, 7, 5), (4, 5, 7, 14), (4, 6, 7, 4)]), (745584, [9, 28, 35], [1, 2, 8, 14, 27, 32], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (4, 7, 4, 0)]), (576304, [2, 4, 22], [8, 14, 27, 32, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (639792, [8, 27, 35], [1, 2, 4, 9, 22, 28], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check80 : rows80.all (certified ap 80) = true := by decide +kernel
def rows81 : List Record := [(623204, [8, 27, 35], [1, 2, 4, 9, 22, 28], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check81 : rows81.all (certified ap 81) = true := by decide +kernel
def rows82 : List Record := [(559367, [2, 4, 22], [14, 21, 27, 30, 33, 35], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (3, 8, 3, 0), (3, 5, 6, 8)]), (622867, [8, 27, 35], [0, 2, 9, 22, 30, 33], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 5, 3, 0), (3, 6, 7, 16), (4, 6, 7, 4), (5, 6, 7, 15)]), (575747, [2, 22, 35], [4, 9, 14, 21, 27, 30], [(4, 5, 4, 0), (6, 7, 6, 0), (5, 6, 5, 0), (4, 7, 8, 8), (4, 6, 8, 15), (5, 7, 8, 8)]), (559381, [2, 4, 22], [8, 21, 23, 32, 33, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 6, 4, 0), (4, 5, 8, 11), (3, 5, 8, 0), (5, 6, 8, 8)]), (623125, [8, 27, 35], [1, 3, 9, 15, 23, 33], [(3, 4, 3, 0), (5, 6, 5, 0), (4, 8, 4, 0), (6, 8, 6, 0), (3, 5, 8, 21)]), (559205, [2, 4], [14, 21, 22, 32, 33, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 6, 4, 0), (3, 8, 3, 0), (3, 6, 7, 19)]), (563269, [4, 22], [2, 3, 21, 32, 34, 35], [(4, 5, 4, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 6, 7, 15), (4, 6, 8, 6)]), (624133, [27, 35], [1, 3, 8, 9, 15, 22], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 5, 4, 0), (3, 8, 3, 0), (3, 5, 7, 0)]), (578565, [22, 35], [1, 3, 4, 9, 21, 32], [(4, 7, 4, 0), (5, 6, 5, 0), (7, 8, 7, 0), (4, 5, 8, 0), (4, 6, 8, 2)]), (557273, [8, 27], [0, 1, 9, 28, 33, 35], [(3, 4, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 6, 8, 26), (4, 6, 8, 24)]), (559385, [2, 8, 22], [4, 9, 27, 32, 33, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (4, 5, 7, 11), (3, 5, 7, 21), (4, 5, 8, 8)]), (524785, [2, 4], [14, 21, 22, 32, 33, 34], [(3, 4, 3, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 5, 8, 19), (4, 5, 8, 21)]), (622897, [2, 8, 35], [4, 9, 22, 27, 32, 33], [(5, 6, 5, 0), (5, 8, 5, 0), (6, 7, 6, 0), (3, 7, 8, 16), (3, 5, 7, 15), (3, 6, 8, 21)]), (83505, [9, 32], [2, 3, 14, 22, 33, 35], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)]), (623153, [8, 27, 35], [2, 3, 9, 15, 32, 33], [(3, 4, 3, 0), (5, 6, 5, 0), (4, 8, 4, 0), (6, 8, 6, 0), (3, 6, 7, 26)]), (623185, [8, 27, 35], [0, 3, 9, 10, 15, 28], [(3, 5, 3, 0), (7, 8, 7, 0), (5, 6, 5, 0), (3, 7, 3, 0), (3, 6, 8, 21)]), (559505, [2, 4, 22], [8, 14, 27, 32, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (622993, [8, 27, 35], [1, 2, 4, 9, 22, 28], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (623377, [8, 27, 35], [2, 3, 9, 15, 22], [(1, 3, 1, 0), (1, 7, 1, 0)]), (574737, [22, 35], [0, 2, 8, 9, 21, 32], [(3, 4, 3, 0), (5, 7, 5, 0), (3, 6, 3, 0), (7, 8, 7, 0)]), (623889, [8, 22, 35], [0, 2, 9, 27, 32], [(1, 6, 1, 0), (4, 6, 4, 0), (6, 7, 6, 0)]), (575761, [2, 22, 35], [4, 8, 9, 21, 32], [(2, 3, 2, 0), (3, 4, 3, 0), (3, 5, 3, 0)]), (631057, [2, 8, 35], [5, 9, 15, 22, 27, 32], [(3, 6, 3, 0), (4, 5, 4, 0), (6, 7, 6, 0), (5, 6, 5, 0), (3, 4, 7, 8)]), (624145, [8, 27, 35], [0, 3, 9, 15, 22, 32], [(3, 4, 3, 0), (5, 6, 5, 0), (6, 7, 6, 0), (3, 5, 3, 0), (3, 7, 8, 0)]), (625169, [8, 27, 35], [2, 3, 9, 15, 22, 32], [(3, 4, 3, 0), (5, 6, 5, 0), (6, 7, 6, 0), (3, 6, 8, 26), (4, 6, 8, 24)]), (559329, [2, 4, 14], [22, 27, 28, 32, 34, 35], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (623201, [27, 35], [2, 3, 8, 9, 15, 28], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 8, 3, 0), (7, 8, 7, 0), (4, 5, 4, 0)]), (90190, [1, 9], [14, 21, 27, 28, 33, 35], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 8, 3, 0), (7, 8, 7, 0), (4, 6, 8, 24)]), (598094, [1, 27], [8, 9, 14, 15, 33, 35], [(4, 5, 4, 0), (6, 7, 6, 0), (5, 8, 5, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (622870, [8, 27, 35], [0, 1, 4, 22, 23, 33], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 5, 3, 0), (4, 6, 4, 0), (4, 5, 7, 15)]), (561478, [4, 22], [0, 3, 21, 27, 34, 35], [(3, 4, 3, 0), (5, 6, 5, 0), (4, 5, 4, 0), (7, 8, 7, 0), (3, 5, 7, 19), (3, 6, 7, 2)]), (594246, [4, 22], [1, 3, 21, 27, 34, 35], [(5, 6, 5, 0), (7, 8, 7, 0), (3, 5, 7, 1), (3, 5, 8, 1), (3, 6, 7, 26), (3, 6, 8, 8)]), (229702, [27, 28, 35], [0, 3, 4, 9, 21, 22], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (3, 6, 3, 0), (4, 5, 8, 1), (4, 6, 8, 6)]), (688454, [27, 35], [0, 3, 4, 21, 22, 28], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 5, 3, 0), (4, 6, 4, 0), (3, 6, 8, 24), (4, 5, 7, 1)]), (231494, [27, 28, 35], [0, 3, 4, 9, 14, 22], [(4, 7, 4, 0), (5, 6, 5, 0), (6, 7, 6, 0), (4, 5, 8, 1), (4, 6, 8, 6), (5, 7, 8, 15)]), (690246, [27, 35], [0, 3, 4, 14, 22, 28], [(3, 5, 3, 0), (7, 8, 7, 0), (3, 6, 7, 2), (3, 6, 8, 2), (5, 6, 7, 15), (5, 6, 8, 21)]), (122950, [28, 35], [0, 1, 9, 14, 21, 27], [(3, 5, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (5, 6, 5, 0), (3, 6, 8, 21)]), (221254, [9, 28, 35], [1, 3, 5, 14, 21, 27], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 5, 3, 0), (4, 7, 4, 0), (4, 5, 8, 2)]), (614470, [1, 35], [9, 14, 15, 21, 27, 28], [(4, 6, 4, 0), (5, 8, 5, 0), (6, 7, 6, 0), (5, 6, 5, 0), (4, 7, 8, 26)]), (237638, [27, 28, 35], [0, 3, 5, 9, 14], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 6, 3, 0), (4, 7, 4, 0)]), (630854, [27, 35], [0, 1, 8, 14, 15, 28], [(3, 7, 3, 0), (5, 6, 5, 0), (7, 8, 7, 0), (3, 5, 8, 2), (3, 6, 8, 2)]), (696390, [27, 35], [0, 3, 5, 14, 15, 28], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 6, 4, 0), (3, 7, 3, 0), (3, 6, 8, 2)]), (574726, [22, 35], [0, 1, 4, 14, 21, 27], [(3, 5, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 6, 8, 21), (5, 6, 8, 21)]), (590170, [8, 27], [0, 1, 9, 22, 33, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 5, 3, 0), (4, 5, 7, 21), (4, 5, 8, 24)]), (213106, [9, 28, 35], [0, 3, 14, 27, 32, 33], [(3, 4, 3, 0), (6, 7, 6, 0), (4, 8, 4, 0), (3, 6, 8, 14), (3, 7, 8, 14)]), (213330, [9, 28, 35], [0, 3, 21, 22, 27], [(1, 6, 1, 0), (6, 7, 6, 0), (3, 4, 3, 0), (4, 5, 4, 0), (5, 7, 5, 0), (1, 3, 7, 26)]), (721234, [27, 35], [0, 3, 8, 9, 22, 28], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 6, 7, 6), (4, 6, 8, 8), (5, 6, 7, 1), (5, 6, 8, 8)]), (215122, [9, 28, 35], [0, 3, 14, 22, 27, 32], [(4, 5, 4, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 6, 8, 1), (5, 6, 8, 17)]), (221266, [9, 28, 35], [0, 3, 5, 14, 27, 32], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 6, 4, 0), (3, 6, 7, 21), (3, 6, 8, 16)]), (673042, [22, 35], [0, 3, 9, 14, 27, 32], [(4, 6, 4, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 5, 7, 4), (4, 5, 8, 1)]), (631058, [8, 27, 35], [0, 2, 14, 15, 22, 32], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 6, 3, 0), (4, 5, 7, 15), (3, 5, 7, 16), (4, 5, 6, 15)]), (42092, [14, 32], [0, 2, 4, 22, 33, 34], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 5, 3, 0), (7, 8, 7, 0)]), (221268, [9, 28, 35], [1, 3, 5, 21, 23, 32], [(3, 5, 3, 0), (6, 8, 6, 0), (3, 8, 3, 0), (5, 6, 7, 24), (3, 6, 7, 13), (5, 7, 8, 6)]), (623892, [8, 22, 35], [0, 1, 4, 23, 27, 32], [(4, 8, 4, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 5, 6, 15), (4, 5, 7, 21), (5, 6, 8, 15)]), (115300, [28, 35], [1, 3, 4, 9, 21, 27], [(5, 6, 5, 0), (7, 8, 7, 0), (3, 5, 7, 26), (3, 5, 8, 21), (3, 6, 7, 24), (3, 6, 8, 24)]), (623204, [27, 35], [1, 3, 4, 8, 15, 28], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 6, 4, 0), (3, 6, 7, 5), (3, 6, 8, 5)]), (590296, [1, 8, 27], [4, 9, 22, 28, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (4, 7, 4, 0)]), (559464, [2, 4, 22], [8, 14, 27, 32, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (622952, [8, 27, 35], [1, 2, 4, 9, 22, 28], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (59496, [2, 14, 32], [4, 9, 22, 28, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (4, 7, 4, 0)]), (213360, [9, 28, 35], [2, 3, 4, 21, 22, 32], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 6, 4, 0), (3, 5, 8, 17), (3, 5, 6, 16), (4, 5, 8, 16)]), (623216, [8, 27, 35], [0, 3, 10, 15, 28, 32], [(3, 4, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 6, 3, 0), (4, 6, 8, 24)]), (623408, [8, 27, 35], [2, 3, 4, 15, 22, 32], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 8, 19), (3, 6, 8, 26), (4, 5, 8, 16), (4, 6, 8, 24)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check82 : rows82.all (certified ap 82) = true := by decide +kernel
def rows83 : List Record := []
theorem check83 : rows83.all (certified ap 83) = true := rfl
def rows84 : List Record := [(559889, [2, 8, 22], [4, 9, 20, 27, 34, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (6, 8, 6, 0), (3, 5, 7, 0), (3, 5, 8, 0), (3, 6, 7, 0)]), (90694, [1, 9, 28], [6, 14, 21, 27, 34, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 8, 5, 0), (6, 8, 6, 0), (3, 5, 7, 16), (3, 6, 7, 14)]), (90708, [1, 9, 28], [8, 10, 20, 21, 34, 36], [(3, 6, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (6, 8, 6, 0)]), (90724, [1, 9, 28], [2, 4, 14, 21, 34, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (6, 8, 6, 0), (3, 5, 7, 14), (3, 5, 8, 6), (3, 6, 7, 16)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check84 : rows84.all (certified ap 84) = true := by decide +kernel
def rows85 : List Record := []
theorem check85 : rows85.all (certified ap 85) = true := rfl
def rows86 : List Record := [(35079, [2, 4, 22], [9, 14, 21, 30, 33, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (7, 8, 7, 0), (4, 5, 4, 0), (3, 5, 7, 15)]), (35589, [2, 4, 22], [3, 9, 21, 31, 34, 36], [(4, 7, 4, 0), (5, 8, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 5, 6, 15)]), (559365, [2, 4, 22], [1, 8, 9, 21, 35, 36], [(4, 6, 4, 0), (7, 8, 7, 0), (6, 8, 6, 0), (3, 4, 7, 8), (3, 4, 8, 8), (3, 6, 7, 11)]), (559377, [2, 8, 22], [4, 9, 20, 32, 35, 36], [(3, 7, 3, 0), (6, 8, 6, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 5, 6, 15)]), (24654, [1, 9], [14, 21, 28, 33, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (4, 7, 4, 0), (6, 7, 6, 0), (3, 5, 7, 21)]), (73806, [1, 9], [8, 14, 27, 28, 33, 36], [(5, 8, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 5, 6, 13), (3, 5, 7, 13), (3, 6, 8, 21)]), (526438, [4, 14], [1, 2, 22, 32, 33, 36], [(3, 5, 3, 0), (6, 8, 6, 0), (5, 7, 5, 0), (3, 6, 3, 0), (7, 8, 7, 0)]), (82022, [1, 9, 28], [4, 14, 21, 33, 35, 36], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)]), (526662, [4, 22], [1, 2, 14, 21, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 1), (4, 6, 7, 1)]), (528710, [4, 22], [1, 3, 20, 21, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 6, 4, 0), (3, 6, 7, 1)]), (82502, [1, 9, 28], [3, 6, 21, 27, 35, 36], [(3, 5, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (5, 6, 5, 0), (3, 6, 7, 2)]), (527430, [14, 22], [0, 1, 4, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 8, 3, 0), (4, 6, 4, 0)]), (84038, [1, 9, 28], [4, 14, 21, 22, 35, 36], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)]), (90182, [1, 9, 28], [14, 21, 35, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (549894, [1, 14], [9, 15, 22, 32, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 1), (4, 6, 7, 1)]), (532834, [2, 14], [4, 15, 22, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (73820, [1, 8, 9], [20, 23, 28, 32, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (565324, [1, 8], [9, 15, 27, 28, 35, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (82532, [1, 9, 28], [3, 4, 21, 35, 36], [(1, 4, 1, 0), (4, 6, 4, 0), (3, 5, 3, 0), (5, 7, 5, 0), (6, 7, 6, 0), (1, 3, 6, 2)]), (90692, [1, 9, 28], [3, 15, 21, 34, 35, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (5, 8, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check86 : rows86.all (certified ap 86) = true := by decide +kernel
def rows87 : List Record := []
theorem check87 : rows87.all (certified ap 87) = true := rfl
def rows88 : List Record := [(542995, [2, 4, 22], [9, 14, 21, 30, 33, 36], [(2, 7, 2, 0), (7, 8, 7, 0), (4, 5, 4, 0), (2, 6, 8, 19), (5, 8, 5, 0), (2, 4, 8, 4)]), (656917, [3], [4, 9, 22, 27, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (565529, [2, 8], [4, 9, 22, 27, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (558617, [8, 27], [0, 3, 9, 22, 33, 36], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (4, 7, 4, 0)]), (565785, [8, 27], [2, 3, 9, 15, 33, 36], [(4, 7, 4, 0), (5, 6, 5, 0), (7, 8, 7, 0), (6, 7, 6, 0), (4, 5, 8, 13)]), (541489, [2, 4], [3, 9, 21, 22, 33, 36], [(3, 5, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (5, 8, 5, 0)]), (51985, [2, 4, 22], [3, 9, 21, 28, 34, 36], [(4, 7, 4, 0), (5, 8, 5, 0), (7, 8, 7, 0), (4, 5, 6, 4), (4, 6, 8, 8), (5, 6, 7, 26)]), (543505, [2, 4, 22], [3, 9, 21, 34, 36], [(3, 5, 3, 0), (4, 6, 4, 0), (5, 7, 5, 0), (6, 7, 6, 0), (3, 4, 7, 19)]), (559889, [2, 4, 22], [3, 8, 27, 34, 36], [(2, 5, 2, 0), (5, 7, 5, 0), (3, 4, 3, 0), (4, 6, 4, 0), (6, 7, 6, 0), (2, 3, 7, 15)]), (592657, [2, 4, 22], [3, 8, 9, 27, 34, 36], [(4, 7, 4, 0), (6, 8, 6, 0), (5, 7, 5, 0), (7, 8, 7, 0), (4, 5, 6, 24)]), (575761, [2, 4, 22], [8, 9, 21, 28, 35, 36], [(3, 5, 3, 0), (7, 8, 7, 0), (5, 8, 5, 0), (3, 6, 7, 24), (3, 6, 8, 11), (5, 6, 7, 11)]), (549902, [1, 14], [4, 9, 22, 27, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (598108, [1, 8], [4, 9, 27, 28, 33, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (7, 8, 7, 0), (3, 5, 7, 6), (4, 5, 7, 6)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check88 : rows88.all (certified ap 88) = true := by decide +kernel
def rows89 : List Record := []
theorem check89 : rows89.all (certified ap 89) = true := rfl
def rows90 : List Record := [(526611, [2, 4, 22], [3, 14, 30, 32, 33, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 7, 3, 0), (7, 8, 7, 0), (4, 6, 7, 19)]), (35097, [2, 4, 22], [3, 8, 9, 32, 33, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 7, 3, 0), (7, 8, 7, 0), (4, 5, 8, 21)]), (526617, [2, 4, 22], [3, 8, 9, 32, 33, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 7, 3, 0), (7, 8, 7, 0), (4, 5, 8, 21)]), (526665, [2, 4, 22], [3, 9, 21, 26, 34, 36], [(3, 5, 3, 0), (4, 7, 4, 0), (5, 8, 5, 0), (7, 8, 7, 0), (3, 4, 8, 19)]), (559369, [2, 4, 22], [3, 8, 9, 27, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 5, 6, 11), (3, 5, 8, 19), (4, 5, 6, 24), (4, 5, 8, 21)]), (526673, [2, 4, 22], [3, 21, 26, 32, 34, 36], [(4, 6, 4, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 8, 4, 0), (4, 5, 7, 26)]), (542993, [2, 4, 22], [3, 9, 21, 32, 35, 36], [(3, 5, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (5, 6, 5, 0), (3, 4, 8, 19)]), (559377, [2, 4, 22], [3, 8, 32, 35, 36], [(1, 4, 1, 0), (1, 6, 1, 0)]), (592145, [2, 4, 22], [3, 8, 9, 32, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 5, 8, 19), (4, 5, 8, 21)]), (542225, [3], [9, 15, 22, 32, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (526666, [4, 22], [2, 3, 14, 27, 34, 36], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 5, 4, 0), (3, 5, 7, 3), (3, 5, 8, 3)]), (542994, [4, 22], [2, 3, 14, 32, 35, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (7, 8, 7, 0), (4, 5, 4, 0), (3, 5, 8, 4)]), (526680, [4, 22], [2, 3, 8, 32, 34, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (7, 8, 7, 0), (4, 5, 4, 0), (6, 8, 6, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check90 : rows90.all (certified ap 90) = true := by decide +kernel
def rows91 : List Record := []
theorem check91 : rows91.all (certified ap 91) = true := rfl
def rows92 : List Record := []
theorem check92 : rows92.all (certified ap 92) = true := rfl
def rows93 : List Record := []
theorem check93 : rows93.all (certified ap 93) = true := rfl
def rows94 : List Record := []
theorem check94 : rows94.all (certified ap 94) = true := rfl
def rows95 : List Record := []
theorem check95 : rows95.all (certified ap 95) = true := rfl
def rows112 : List Record := [(593998, [1, 8, 27], [4, 9, 22, 29, 33, 36], [(4, 6, 4, 0), (5, 7, 5, 0), (7, 8, 7, 0), (6, 7, 6, 0), (4, 5, 8, 2)]), (51478, [2, 4, 22], [0, 8, 14, 21, 33, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 6, 4, 0), (5, 6, 5, 0)]), (149782, [2, 4, 22], [9, 14, 21, 33, 36], [(2, 6, 2, 0), (6, 7, 6, 0), (3, 4, 3, 0), (4, 5, 4, 0), (5, 7, 5, 0), (2, 3, 7, 2)]), (166166, [2, 4, 22], [0, 8, 14, 27, 33, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 6, 7, 11), (5, 6, 7, 25)]), (198934, [2, 4, 22], [8, 9, 14, 27, 33, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 6, 7, 11), (5, 6, 7, 25)]), (657686, [2, 4, 22], [8, 14, 27, 29, 33, 36], [(5, 8, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 5, 6, 8), (3, 5, 7, 11), (3, 6, 8, 1)]), (157718, [2, 14], [4, 9, 22, 32, 33, 36], [(5, 7, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 5, 6, 14), (3, 5, 8, 14), (3, 6, 7, 17)]), (149606, [2, 4, 14], [9, 21, 22, 28, 33, 36], [(4, 8, 4, 0), (5, 6, 5, 0), (5, 7, 5, 0), (6, 7, 6, 0)]), (542822, [2, 4, 14], [1, 21, 22, 29, 33, 36], [(3, 5, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (5, 7, 5, 0), (3, 6, 8, 6)]), (198758, [2, 4, 14], [9, 22, 27, 28, 33, 36], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)]), (657510, [2, 4, 14], [22, 27, 29, 33, 36], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 6, 3, 0), (4, 7, 4, 0)]), (155750, [2, 14], [4, 9, 21, 28, 33, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (7, 8, 7, 0), (6, 7, 6, 0), (3, 5, 6, 1), (3, 5, 7, 17)]), (204902, [2, 14], [4, 9, 27, 28, 33, 36], [(5, 8, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 5, 6, 5), (4, 5, 7, 6), (4, 6, 8, 1)]), (663654, [2, 14], [4, 15, 27, 29, 33, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (4, 7, 4, 0), (7, 8, 7, 0), (3, 5, 7, 6)]), (51750, [2, 4, 14], [6, 16, 22, 27, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (657734, [2, 4, 22], [14, 21, 27, 29, 34, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (4, 8, 4, 0), (5, 8, 5, 0)]), (155930, [2, 9], [8, 14, 22, 27, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (657748, [2, 4, 22], [8, 10, 21, 29, 34, 36], [(5, 8, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 5, 6, 17), (4, 5, 7, 19), (4, 6, 8, 2)]), (51988, [2, 4, 22], [8, 10, 21, 31, 34, 36], [(3, 5, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (5, 8, 5, 0)]), (182548, [2, 4, 22], [8, 9, 21, 28, 35, 36], [(3, 5, 3, 0), (7, 8, 7, 0), (5, 8, 5, 0), (3, 6, 7, 24), (3, 6, 8, 11), (5, 6, 7, 11)]), (58916, [2, 14], [4, 15, 22, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 14), (4, 6, 7, 2)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check112 : rows112.all (certified ap 112) = true := by decide +kernel
def rows113 : List Record := []
theorem check113 : rows113.all (certified ap 113) = true := rfl
def rows114 : List Record := [(2382, [2, 4, 22], [14, 21, 31, 33, 34, 36], [(4, 8, 4, 0), (6, 7, 6, 0), (5, 8, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0)]), (33870, [0], [8, 14, 22, 27, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (135246, [3], [4, 9, 22, 27, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (589902, [1, 8, 27], [9, 15, 29, 33, 35, 36], [(4, 6, 4, 0), (7, 8, 7, 0), (5, 6, 5, 0), (6, 7, 6, 0), (6, 8, 6, 0)]), (35086, [2, 4, 22], [8, 14, 27, 31, 33, 36], [(4, 6, 4, 0), (5, 8, 5, 0), (7, 8, 7, 0), (6, 8, 6, 0), (4, 5, 7, 25)]), (18710, [2, 4, 22], [14, 21, 23, 32, 33, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 6, 4, 0), (3, 6, 7, 26)]), (67862, [2, 4, 22], [8, 14, 23, 32, 33, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 5, 8, 1), (4, 6, 7, 16)]), (133398, [2, 4, 22], [3, 14, 23, 32, 33, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 7, 3, 0), (7, 8, 7, 0), (4, 6, 7, 26)]), (16614, [4, 14], [1, 2, 21, 28, 33, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (65766, [4, 14], [1, 2, 27, 28, 33, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (5, 8, 5, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (131302, [4, 14], [2, 3, 27, 28, 33, 36], [(3, 5, 3, 0), (6, 7, 6, 0), (5, 8, 5, 0), (3, 6, 3, 0), (7, 8, 7, 0)]), (65894, [2, 4], [14, 21, 22, 33, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (4, 7, 4, 0), (6, 7, 6, 0), (3, 5, 7, 16)]), (131430, [2, 4], [3, 14, 21, 22, 33, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (5, 8, 5, 0), (7, 8, 7, 0), (4, 6, 8, 21)]), (18534, [2, 4, 14], [21, 22, 32, 33, 36], [(3, 5, 3, 0), (4, 6, 4, 0), (3, 7, 3, 0), (5, 7, 5, 0)]), (34918, [2, 4, 14], [0, 16, 22, 32, 33, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (5, 7, 5, 0), (7, 8, 7, 0), (4, 6, 7, 26)]), (67686, [2, 4, 14], [22, 32, 33, 36], [(4, 6, 4, 0), (5, 6, 5, 0), (0, 1, 6, 16), (0, 2, 6, 6), (0, 1, 5, 16), (0, 2, 5, 6), (1, 4, 5, 6), (2, 4, 5, 16)]), (133222, [2, 4, 14], [3, 22, 32, 33, 36], [(3, 6, 3, 0), (5, 7, 5, 0), (4, 6, 4, 0), (6, 7, 6, 0), (3, 4, 5, 1)]), (526438, [2, 4, 14], [15, 22, 29, 32, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (24678, [2, 14], [4, 15, 21, 32, 33, 36], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)]), (73830, [2, 14], [4, 15, 32, 33, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (4, 6, 4, 0), (6, 7, 6, 0), (3, 5, 6, 6)]), (51238, [2, 4, 14], [16, 22, 32, 33, 35, 36], [(3, 4, 3, 0), (6, 7, 6, 0), (6, 8, 6, 0), (7, 8, 7, 0)]), (164038, [27, 28], [0, 3, 4, 14, 35, 36], [(3, 5, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (5, 7, 5, 0)]), (35142, [2, 4, 22], [0, 14, 21, 34, 36], [(3, 7, 3, 0), (4, 5, 4, 0), (6, 7, 6, 0), (5, 7, 5, 0), (3, 4, 6, 2)]), (67910, [2, 4, 22], [14, 21, 34, 36], [(4, 6, 4, 0), (5, 6, 5, 0), (0, 1, 6, 16), (0, 2, 6, 6), (1, 2, 6, 6)]), (133446, [2, 4, 22], [3, 14, 21, 34, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (6, 7, 6, 0), (3, 5, 3, 0), (4, 5, 4, 0)]), (526662, [2, 4, 22], [14, 15, 21, 29, 34, 36], [(3, 5, 3, 0), (6, 7, 6, 0), (5, 8, 5, 0), (7, 8, 7, 0), (3, 6, 8, 6)]), (37190, [4, 22], [0, 2, 3, 21, 34, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 6, 7, 1)]), (69958, [4, 22], [2, 3, 21, 34, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (6, 7, 6, 0), (4, 5, 4, 0), (3, 5, 6, 1)]), (68678, [14, 22], [0, 2, 4, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 5, 3, 0), (7, 8, 7, 0)]), (71750, [4, 22], [2, 3, 14, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (75846, [2, 14], [4, 15, 22, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (180294, [28, 35], [0, 3, 9, 21, 27, 36], [(4, 6, 4, 0), (7, 8, 7, 0), (6, 7, 6, 0), (6, 8, 6, 0), (4, 5, 7, 25), (4, 5, 8, 2)]), (213062, [9, 28, 35], [1, 3, 21, 27, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (5, 7, 5, 0), (6, 7, 6, 0)]), (229446, [27, 28, 35], [0, 3, 8, 9, 36], [(3, 4, 3, 0), (3, 6, 3, 0), (3, 7, 3, 0), (4, 5, 4, 0), (5, 6, 7, 1)]), (622662, [8, 27, 35], [0, 1, 15, 28, 29, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (6, 7, 6, 0), (3, 5, 3, 0), (4, 5, 7, 6)]), (51462, [2, 4, 22], [14, 21, 35, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (84230, [2, 4, 22], [1, 9, 14, 21, 35, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (149766, [2, 4, 22], [3, 9, 14, 21, 35, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (100614, [2, 4, 22], [8, 14, 27, 35, 36], [(2, 5, 2, 0), (5, 7, 5, 0), (3, 4, 3, 0), (4, 6, 4, 0), (6, 7, 6, 0), (2, 3, 7, 1)]), (166150, [2, 4, 22], [3, 14, 27, 35, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (4, 6, 4, 0), (6, 7, 6, 0), (3, 5, 6, 2)]), (198918, [2, 4, 22], [3, 9, 14, 27, 35, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (5, 7, 5, 0), (7, 8, 7, 0), (4, 6, 7, 8)]), (53510, [4, 22], [2, 3, 21, 35, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (6, 7, 6, 0), (4, 5, 4, 0), (3, 5, 6, 1)]), (102662, [4, 22], [2, 3, 8, 27, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 3, 0), (4, 6, 7, 2)]), (52230, [14, 22], [0, 2, 4, 32, 35, 36], [(3, 5, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (5, 7, 5, 0)]), (55302, [4, 22], [2, 3, 14, 32, 35, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (7, 8, 7, 0), (4, 5, 4, 0), (3, 5, 8, 14)]), (59398, [2, 14], [4, 15, 22, 32, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 7, 3, 0), (7, 8, 7, 0), (4, 6, 7, 1)]), (18538, [2, 14], [4, 9, 22, 32, 33, 36], [(5, 7, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 5, 6, 3), (3, 5, 8, 3), (3, 6, 7, 6)]), (24682, [2, 14], [9, 15, 32, 33, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (4, 6, 4, 0), (6, 7, 6, 0), (3, 5, 6, 6)]), (18762, [2, 22], [4, 9, 14, 21, 34, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (4, 7, 4, 0), (5, 6, 5, 0), (7, 8, 7, 0)]), (26698, [2, 14], [9, 15, 22, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 7, 3, 0), (7, 8, 7, 0), (4, 6, 7, 3)]), (213074, [9, 28, 35], [0, 3, 8, 10, 27, 36], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 5, 4, 0), (3, 8, 3, 0), (3, 5, 7, 26)]), (90210, [2, 14], [9, 15, 28, 32, 35, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 6, 7, 1)]), (213090, [9, 28, 35], [2, 3, 14, 27, 36], [(3, 4, 3, 0), (6, 7, 6, 0), (4, 5, 4, 0), (3, 6, 3, 0), (3, 5, 7, 6)]), (213314, [9, 28, 35], [2, 3, 21, 22, 27, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (5, 8, 5, 0), (7, 8, 7, 0), (4, 6, 8, 6)]), (215106, [9, 28, 35], [2, 3, 14, 22, 27, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 6, 8, 6), (5, 6, 8, 16)]), (33132, [2, 4], [8, 21, 22, 31, 33, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (4, 8, 4, 0), (7, 8, 7, 0), (3, 5, 8, 2)]), (34924, [2, 4], [8, 14, 22, 32, 33, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 5, 8, 2), (4, 5, 8, 15)]), (35148, [2, 4, 22], [8, 21, 31, 34, 36], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 6, 3, 0), (4, 7, 4, 0)]), (133452, [2, 4, 22], [3, 9, 21, 31, 34, 36], [(4, 7, 4, 0), (5, 8, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 5, 6, 21)]), (38988, [4, 22], [2, 3, 8, 32, 34, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (5, 7, 5, 0), (7, 8, 7, 0), (4, 6, 7, 15)]), (51476, [2, 4, 22], [8, 21, 23, 32, 35, 36], [(4, 6, 4, 0), (7, 8, 7, 0), (4, 8, 4, 0), (6, 8, 6, 0), (4, 5, 7, 11), (5, 6, 7, 8)]), (166164, [2, 4, 22], [3, 8, 23, 32, 35, 36], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 5, 7, 8), (3, 5, 8, 15), (4, 5, 7, 24), (4, 5, 8, 11)]), (98660, [2, 4], [8, 21, 22, 28, 35, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (3, 5, 7, 2), (3, 5, 8, 2), (3, 6, 7, 24), (3, 6, 8, 21)]), (164196, [2, 4], [3, 21, 22, 28, 35, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (4, 8, 4, 0), (7, 8, 7, 0), (3, 5, 7, 6), (3, 5, 8, 6)]), (180324, [28, 35], [2, 3, 4, 9, 21, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (4, 7, 4, 0), (7, 8, 7, 0), (3, 5, 7, 17), (3, 5, 8, 14)]), (213092, [9, 28, 35], [1, 2, 3, 4, 21, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 5, 3, 0), (4, 5, 4, 0)]), (100676, [2, 4, 22], [8, 21, 28, 34, 35, 36], [(4, 8, 4, 0), (6, 7, 6, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 5, 6, 26), (4, 5, 7, 11)]), (166212, [2, 4, 22], [3, 21, 28, 34, 35, 36], [(4, 8, 4, 0), (6, 7, 6, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 5, 6, 26), (4, 5, 7, 11)]), (214084, [9, 28, 35], [1, 3, 7, 21, 22, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (4, 6, 4, 0), (5, 7, 8, 2), (4, 7, 8, 6), (5, 6, 7, 25)]), (50456, [8, 22], [0, 2, 9, 32, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 5, 3, 0), (7, 8, 7, 0)]), (213104, [9, 28, 35], [2, 3, 8, 10, 32, 36], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 6, 7, 17), (3, 6, 8, 14), (4, 6, 7, 16), (4, 6, 8, 5)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check114 : rows114.all (certified ap 114) = true := by decide +kernel
def rows115 : List Record := [(33094, [2, 22], [0, 4, 8, 21, 35, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (4, 7, 4, 0), (5, 6, 5, 0), (7, 8, 7, 0)]), (65862, [2, 22], [4, 8, 9, 21, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 7, 3, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (131398, [2, 22], [3, 4, 9, 21, 35, 36], [(3, 6, 3, 0), (4, 5, 4, 0), (4, 7, 4, 0), (6, 8, 6, 0)]), (147526, [9, 35], [2, 3, 21, 22, 28, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (3, 7, 3, 0), (4, 5, 4, 0), (6, 7, 6, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check115 : rows115.all (certified ap 115) = true := by decide +kernel
def rows116 : List Record := []
theorem check116 : rows116.all (certified ap 116) = true := rfl
def rows117 : List Record := []
theorem check117 : rows117.all (certified ap 117) = true := rfl
def rows118 : List Record := [(34309, [36], [2, 3, 8, 9, 15, 22], [(3, 4, 3, 0), (6, 7, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (132166, [36], [0, 3, 9, 14, 22, 28], [(4, 6, 4, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 5, 7, 6), (4, 5, 8, 2)]), (41030, [36], [0, 2, 8, 14, 15, 28], [(4, 8, 4, 0), (5, 6, 5, 0), (7, 8, 7, 0), (4, 5, 7, 1), (4, 6, 7, 2)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check118 : rows118.all (certified ap 118) = true := by decide +kernel
def rows119 : List Record := []
theorem check119 : rows119.all (certified ap 119) = true := rfl
def rows120 : List Record := []
theorem check120 : rows120.all (certified ap 120) = true := rfl
def rows121 : List Record := []
theorem check121 : rows121.all (certified ap 121) = true := rfl
def rows122 : List Record := []
theorem check122 : rows122.all (certified ap 122) = true := rfl
def rows123 : List Record := []
theorem check123 : rows123.all (certified ap 123) = true := rfl
def rows124 : List Record := []
theorem check124 : rows124.all (certified ap 124) = true := rfl
def rows125 : List Record := []
theorem check125 : rows125.all (certified ap 125) = true := rfl
def rows126 : List Record := []
theorem check126 : rows126.all (certified ap 126) = true := rfl
def rows127 : List Record := []
theorem check127 : rows127.all (certified ap 127) = true := rfl
def rows144 : List Record := [(100965, [2, 4, 14], [1, 21, 27, 28, 33, 34], [(4, 5, 4, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 4, 7, 15), (3, 5, 7, 6)]), (166501, [2, 4, 14], [21, 27, 28, 33, 34], [(2, 3, 2, 0), (3, 4, 3, 0), (5, 6, 5, 0), (6, 7, 6, 0), (1, 2, 6, 6), (1, 3, 6, 15)]), (559717, [2, 4, 14], [1, 15, 21, 27, 33, 34], [(4, 5, 4, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 7, 4, 0), (3, 6, 7, 6)]), (658021, [2, 4, 14], [1, 15, 21, 27, 33, 34], [(4, 5, 4, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 7, 4, 0), (3, 6, 7, 6)]), (690277, [2, 4, 14], [1, 21, 27, 28, 33, 35], [(4, 5, 4, 0), (7, 8, 7, 0), (3, 4, 7, 15), (3, 4, 8, 11), (3, 5, 7, 6), (3, 5, 8, 5)]), (689701, [14, 27], [1, 2, 4, 15, 33, 35], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 8, 5, 0), (6, 7, 6, 0)]), (363045, [2, 4, 14], [1, 21, 22, 27, 33, 35], [(3, 5, 3, 0), (7, 8, 7, 0), (5, 6, 5, 0), (5, 7, 5, 0), (3, 6, 8, 5)]), (428581, [2, 4, 14], [21, 22, 27, 33, 35], [(2, 3, 2, 0), (2, 7, 2, 0)]), (561753, [8, 27], [0, 1, 10, 15, 33, 34], [(3, 4, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 6, 3, 0), (4, 6, 8, 0)]), (594521, [1, 8, 27], [9, 10, 15, 33, 34], [(3, 5, 3, 0), (6, 7, 6, 0), (3, 7, 3, 0), (5, 6, 5, 0)]), (692313, [8, 27], [0, 1, 9, 28, 33, 35], [(3, 4, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 6, 8, 12), (4, 6, 8, 12)]), (348697, [1, 9], [8, 21, 22, 27, 33, 35], [(3, 4, 3, 0), (5, 6, 5, 0), (5, 7, 5, 0), (4, 6, 4, 0), (3, 6, 7, 24)]), (365081, [8, 27], [0, 1, 9, 22, 33, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 5, 3, 0), (4, 5, 7, 24), (4, 5, 8, 12)]), (463385, [9, 27], [1, 3, 8, 22, 33, 35], [(4, 5, 4, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 6, 8, 9)]), (856601, [1, 8, 27], [9, 15, 22, 29, 33, 35], [(4, 5, 4, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 7, 5, 0)]), (303721, [2, 14], [0, 15, 21, 27, 33, 34], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 5, 4, 0), (4, 7, 4, 0), (3, 5, 8, 3)]), (427561, [14, 27], [0, 2, 9, 22, 33, 35], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 5, 3, 0), (7, 8, 7, 0)]), (659825, [2, 4], [14, 21, 22, 32, 33, 34], [(3, 4, 3, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 5, 8, 17), (4, 5, 8, 17)]), (54065, [2, 4], [14, 21, 22, 32, 33, 34], [(3, 4, 3, 0), (5, 7, 5, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (320049, [2, 14], [0, 15, 21, 32, 33, 35], [(5, 6, 5, 0), (7, 8, 7, 0), (3, 5, 7, 13), (3, 5, 8, 5), (3, 6, 7, 14), (3, 6, 8, 0)]), (694545, [2, 4, 22], [8, 14, 27, 32, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (758033, [8, 27, 35], [1, 2, 4, 9, 22, 28], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 8, 4, 0)]), (709137, [27, 35], [1, 3, 8, 9, 15, 28], [(3, 4, 3, 0), (6, 7, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (479761, [9, 35], [1, 3, 21, 22, 27, 28], [(4, 5, 4, 0), (6, 7, 6, 0), (6, 8, 6, 0), (5, 7, 5, 0), (4, 7, 8, 27)]), (496145, [27, 35], [0, 3, 8, 9, 22, 28], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 5, 4, 0), (3, 5, 7, 0), (3, 5, 8, 24)]), (889361, [8, 27, 35], [0, 1, 15, 22, 29], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (954897, [27, 35], [0, 3, 8, 15, 22, 29], [(3, 4, 3, 0), (6, 7, 6, 0), (4, 5, 4, 0), (3, 6, 3, 0), (3, 5, 7, 0)]), (231009, [14, 27, 28], [0, 2, 7, 9, 34, 35], [(4, 5, 4, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 6, 8, 9), (5, 6, 8, 9)]), (492129, [27, 28, 35], [0, 2, 9, 14, 21], [(2, 6, 2, 0), (5, 6, 5, 0), (6, 7, 6, 0)]), (694369, [2, 4, 14], [22, 27, 28, 32, 34, 35], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (757857, [27, 28, 35], [1, 2, 4, 8, 9, 14], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (496193, [27, 28, 35], [0, 3, 9, 21, 22, 34], [(3, 4, 3, 0), (5, 8, 5, 0), (3, 5, 3, 0), (4, 7, 8, 0), (3, 7, 8, 16), (4, 5, 7, 6)]), (594266, [1, 8, 27], [0, 4, 14, 22, 33, 34], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 5, 6, 16), (3, 5, 7, 8), (4, 5, 6, 3), (4, 5, 7, 6)]), (166508, [4, 14, 27], [1, 2, 28, 31, 33, 34], [(4, 5, 4, 0), (7, 8, 7, 0), (5, 6, 5, 0), (5, 7, 5, 0), (4, 6, 8, 17)]), (428588, [4, 14, 27], [1, 2, 22, 31, 33, 35], [(5, 7, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 5, 6, 27), (4, 5, 8, 9), (4, 6, 7, 27)]), (231012, [14, 27, 28], [0, 1, 4, 7, 34, 35], [(3, 4, 3, 0), (5, 6, 5, 0), (5, 8, 5, 0), (3, 5, 3, 0), (4, 6, 8, 24)]), (690788, [4, 14, 27], [1, 2, 15, 28, 34, 35], [(3, 4, 3, 0), (5, 6, 5, 0), (4, 6, 4, 0), (3, 5, 8, 11), (3, 6, 8, 24), (4, 5, 8, 2)]), (234084, [4, 27, 28], [1, 3, 14, 34, 35], [(0, 7, 0, 0), (5, 7, 5, 0), (6, 7, 6, 0)]), (238180, [14, 27, 28], [1, 2, 4, 15, 34, 35], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 8, 5, 0), (4, 6, 7, 16), (4, 5, 7, 17), (4, 6, 8, 2)]), (492132, [27, 28, 35], [0, 1, 4, 14, 21], [(2, 5, 2, 0), (2, 6, 2, 0)]), (500292, [27, 28, 35], [0, 1, 14, 15, 21, 34], [(3, 4, 3, 0), (5, 7, 5, 0), (3, 6, 3, 0), (6, 7, 6, 0), (3, 5, 8, 2)]), (661848, [4, 22, 34], [1, 2, 8, 14, 27, 32], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (4, 7, 4, 0)]), (725336, [1, 8, 27], [4, 9, 22, 28, 34, 35], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (4, 7, 4, 0)]), (434792, [14, 27], [0, 2, 15, 28, 34, 35], [(4, 6, 4, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 5, 7, 18), (4, 5, 8, 6)]), (183088, [2, 4, 14], [22, 27, 28, 32, 34, 35], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (246576, [27, 28, 35], [1, 2, 4, 8, 9, 14], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (496224, [27, 28, 35], [0, 3, 4, 14, 22, 34], [(3, 4, 3, 0), (3, 5, 3, 0), (4, 6, 4, 0), (5, 6, 7, 15), (3, 6, 7, 16), (4, 5, 7, 15)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check144 : rows144.all (certified ap 144) = true := by decide +kernel
def rows145 : List Record := [(166500, [2, 4, 14], [22, 27, 28, 32, 34, 35], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (229988, [27, 28, 35], [1, 2, 4, 8, 9, 14], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check145 : rows145.all (certified ap 145) = true := by decide +kernel
def rows146 : List Record := [(233539, [27, 28, 35], [0, 3, 5, 9, 14, 30], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 6, 3, 0), (4, 7, 4, 0)]), (35429, [2, 4, 14], [15, 21, 23, 32, 33, 34], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 6, 4, 0), (3, 7, 3, 0), (3, 6, 8, 2)]), (37225, [2, 4], [14, 21, 22, 32, 33, 34], [(3, 4, 3, 0), (5, 7, 5, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (35433, [2, 14], [4, 15, 27, 32, 33, 34], [(5, 6, 5, 0), (7, 8, 7, 0), (3, 5, 7, 6), (3, 5, 8, 0), (3, 6, 7, 6), (3, 6, 8, 3)]), (557921, [2, 15], [4, 14, 21, 27, 34, 35], [(3, 8, 3, 0), (5, 6, 5, 0), (7, 8, 7, 0), (3, 5, 7, 21), (3, 6, 7, 0)]), (229985, [27, 28, 35], [2, 3, 5, 9, 14, 15], [(3, 4, 3, 0), (6, 7, 6, 0), (6, 8, 6, 0), (4, 7, 4, 0), (3, 7, 8, 15)]), (361249, [2, 35], [4, 14, 15, 21, 22, 27], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (229702, [27, 28, 35], [0, 1, 4, 14, 21, 23], [(3, 5, 3, 0), (6, 7, 6, 0), (3, 6, 8, 8), (3, 7, 8, 24), (5, 6, 8, 6), (5, 7, 8, 17)]), (233542, [27, 28, 35], [0, 1, 3, 4, 14, 23], [(3, 5, 3, 0), (3, 6, 3, 0), (5, 7, 5, 0), (6, 7, 8, 6), (3, 7, 8, 16), (5, 6, 8, 1)]), (590170, [1, 8, 27], [0, 14, 15, 23, 33, 35], [(3, 5, 3, 0), (4, 8, 4, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 4, 7, 8)]), (233794, [27, 28, 35], [0, 3, 4, 14, 22, 34], [(3, 4, 3, 0), (3, 5, 3, 0), (4, 6, 4, 0), (5, 6, 7, 15), (3, 6, 7, 16), (4, 5, 7, 1)]), (229988, [27, 28, 35], [1, 3, 4, 14, 15, 23], [(3, 4, 3, 0), (5, 7, 5, 0), (4, 6, 4, 0), (4, 5, 8, 6), (3, 5, 8, 15), (5, 6, 8, 6)]), (166248, [2, 4, 14], [22, 27, 28, 32, 34, 35], [(3, 4, 3, 0), (5, 6, 5, 0), (3, 5, 3, 0), (4, 6, 4, 0)]), (229736, [27, 28, 35], [1, 2, 4, 8, 9, 14], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (230240, [27, 28, 35], [2, 3, 4, 14, 15, 34], [(3, 4, 3, 0), (5, 7, 5, 0), (3, 5, 8, 17), (3, 7, 8, 16), (4, 5, 8, 27), (4, 7, 8, 24)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check146 : rows146.all (certified ap 146) = true := by decide +kernel
def rows147 : List Record := []
theorem check147 : rows147.all (certified ap 147) = true := rfl
def rows148 : List Record := [(35429, [2, 4, 14], [1, 21, 28, 33, 34, 36], [(4, 8, 4, 0), (5, 6, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 4, 6, 15)]), (166437, [2, 4, 14], [1, 9, 27, 28, 33, 36], [(5, 8, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 5, 6, 5), (4, 5, 7, 11), (4, 6, 8, 5)]), (297509, [2, 4, 14], [1, 21, 22, 33, 36], [(3, 5, 3, 0), (4, 7, 4, 0), (5, 6, 5, 0), (6, 7, 6, 0), (3, 4, 6, 15)]), (395813, [2, 4, 14], [1, 9, 21, 22, 33, 36], [(3, 6, 3, 0), (7, 8, 7, 0), (6, 7, 6, 0), (3, 4, 8, 5), (3, 4, 7, 11), (4, 6, 8, 2)]), (303653, [2, 14], [1, 4, 15, 21, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (301573, [4, 22], [1, 2, 14, 21, 34, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 5, 7, 0), (4, 5, 7, 15)]), (329241, [1, 8, 9], [0, 14, 22, 27, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (330265, [1, 8, 9], [2, 14, 22, 27, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (283161, [1, 9], [8, 20, 21, 22, 33, 36], [(3, 5, 3, 0), (6, 7, 6, 0), (5, 8, 5, 0), (7, 8, 7, 0), (3, 6, 8, 9)]), (332313, [1, 8, 9], [20, 22, 27, 33, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (4, 6, 4, 0), (5, 7, 5, 0)]), (336409, [1, 8, 9], [2, 14, 15, 27, 33, 36], [(3, 6, 3, 0), (5, 7, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 4, 7, 9)]), (398857, [9, 22], [1, 3, 14, 27, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (395825, [2, 14], [4, 9, 22, 32, 33, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 9), (4, 6, 7, 9)]), (303665, [2, 14], [0, 8, 15, 32, 33, 36], [(3, 5, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (5, 7, 5, 0)]), (401969, [2, 14], [5, 9, 15, 32, 33, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (5, 7, 5, 0), (7, 8, 7, 0), (4, 6, 7, 9)]), (396049, [2, 22], [4, 9, 14, 21, 34, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (4, 7, 4, 0), (5, 6, 5, 0), (7, 8, 7, 0)]), (396817, [14, 22], [0, 2, 9, 32, 34, 36], [(3, 5, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (5, 7, 5, 0)]), (303713, [2, 14], [0, 15, 21, 28, 34, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (3, 8, 3, 0), (4, 5, 4, 0)]), (307745, [2, 14], [4, 15, 22, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 15), (4, 6, 7, 15)]), (176198, [14, 28], [0, 1, 4, 27, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 5, 3, 0), (7, 8, 7, 0)]), (166500, [4, 14, 28], [1, 2, 27, 34, 36], [(2, 4, 2, 0), (3, 4, 3, 0), (4, 5, 4, 0)]), (168548, [4, 28], [1, 3, 14, 27, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (402224, [2, 14], [4, 15, 22, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check148 : rows148.all (certified ap 148) = true := by decide +kernel
def rows149 : List Record := []
theorem check149 : rows149.all (certified ap 149) = true := rfl
def rows150 : List Record := [(86083, [1, 9, 28], [7, 14, 21, 30, 35, 36], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)]), (35365, [2, 4, 14], [1, 15, 23, 32, 33, 36], [(4, 7, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (2, 4, 6, 15), (2, 4, 8, 15), (2, 5, 7, 9), (2, 5, 8, 15), (2, 6, 7, 9)]), (65881, [1, 8, 9], [2, 21, 23, 28, 33, 36], [(3, 5, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 6, 3, 0), (5, 6, 5, 0)]), (69721, [1, 8, 9], [20, 23, 28, 32, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (328217, [1, 8, 9], [15, 23, 27, 33, 35, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (5, 8, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0)]), (561225, [1, 8], [9, 15, 27, 28, 35, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (331849, [1, 9], [8, 21, 22, 28, 35, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (3, 5, 7, 27), (3, 5, 8, 6), (3, 6, 7, 12), (3, 6, 8, 18)]), (283145, [1, 9], [3, 15, 21, 22, 35, 36], [(3, 5, 3, 0), (7, 8, 7, 0), (4, 5, 4, 0), (5, 8, 5, 0), (3, 4, 7, 22)]), (525153, [2, 15], [1, 4, 14, 21, 34, 36], [(1, 6, 1, 0), (5, 6, 5, 0), (6, 8, 6, 0)]), (35425, [2, 14], [4, 15, 28, 32, 34, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 6, 7, 15)]), (297505, [2, 14], [4, 15, 22, 32, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 7, 3, 0), (7, 8, 7, 0), (4, 5, 4, 0)]), (165988, [4, 14, 28], [1, 2, 23, 32, 35, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 6, 7, 2), (5, 6, 7, 24)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check150 : rows150.all (certified ap 150) = true := by decide +kernel
def rows151 : List Record := []
theorem check151 : rows151.all (certified ap 151) = true := rfl
def rows152 : List Record := [(264985, [2, 4, 22], [14, 21, 31, 33, 34, 36], [(4, 8, 4, 0), (6, 7, 6, 0), (5, 8, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0)]), (297241, [2, 4, 22], [0, 8, 14, 21, 33, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 6, 4, 0), (5, 6, 5, 0)]), (395545, [2, 4, 22], [9, 14, 21, 33, 36], [(1, 3, 1, 0), (3, 4, 3, 0), (4, 5, 4, 0), (6, 7, 6, 0), (5, 7, 5, 0), (1, 4, 6, 18)]), (299289, [4, 22], [0, 2, 8, 21, 33, 36], [(3, 8, 3, 0), (5, 6, 5, 0), (7, 8, 7, 0), (6, 8, 6, 0), (3, 5, 7, 8)]), (397593, [4, 22], [2, 3, 9, 21, 33, 36], [(4, 6, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (6, 8, 6, 0)]), (296473, [0], [8, 14, 22, 27, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (558617, [8, 27], [0, 1, 14, 15, 33, 36], [(3, 6, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (6, 7, 6, 0)]), (591385, [1, 8, 27], [9, 14, 15, 33, 36], [(1, 4, 1, 0), (3, 4, 3, 0), (3, 5, 3, 0), (6, 7, 6, 0), (5, 6, 5, 0), (1, 3, 7, 9)]), (561689, [8, 27], [1, 3, 4, 15, 33, 36], [(4, 7, 4, 0), (5, 6, 5, 0), (7, 8, 7, 0), (6, 7, 6, 0), (4, 5, 8, 3)]), (594457, [1, 8, 27], [3, 4, 9, 15, 33, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 6, 4, 0), (5, 6, 5, 0)]), (397849, [3], [4, 9, 22, 27, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (852505, [1, 8, 27], [9, 15, 29, 33, 35, 36], [(4, 6, 4, 0), (7, 8, 7, 0), (5, 6, 5, 0), (6, 7, 6, 0), (6, 8, 6, 0)]), (264809, [2, 4, 14], [21, 22, 26, 33, 34, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (6, 8, 6, 0), (7, 8, 7, 0)]), (281129, [2, 4, 14], [1, 9, 21, 22, 33, 36], [(3, 6, 3, 0), (5, 8, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (3, 4, 8, 5)]), (297513, [2, 4, 14], [16, 22, 27, 33, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (4, 6, 4, 0), (5, 7, 5, 0)]), (330281, [2, 4, 14], [1, 9, 22, 27, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (395817, [2, 4, 14], [3, 9, 22, 27, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (303657, [2, 14], [4, 15, 16, 27, 33, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 7, 4, 0), (7, 8, 7, 0), (3, 6, 7, 18)]), (297737, [2, 4, 22], [14, 21, 27, 31, 34, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 8, 4, 0), (5, 8, 5, 0)]), (298505, [14, 22], [0, 2, 4, 27, 34, 36], [(3, 5, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 8, 3, 0), (5, 6, 7, 0)]), (301577, [4, 22], [2, 3, 14, 27, 34, 36], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 5, 4, 0), (3, 5, 7, 3), (3, 5, 8, 3)]), (305673, [2, 14], [4, 15, 22, 27, 34, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (6, 8, 6, 0), (4, 5, 4, 0), (3, 5, 8, 3)]), (655729, [2, 4], [14, 21, 26, 28, 33, 36], [(3, 4, 3, 0), (6, 7, 6, 0), (4, 8, 4, 0), (7, 8, 7, 0), (3, 6, 8, 0)]), (657521, [2, 4, 14], [26, 28, 32, 33, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (4, 6, 4, 0), (5, 7, 5, 0)]), (279217, [4, 14], [1, 2, 21, 28, 33, 36], [(3, 4, 3, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 6, 4, 0), (3, 6, 8, 9)]), (328369, [4, 14], [1, 2, 27, 28, 33, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (5, 8, 5, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (393905, [4, 14], [2, 3, 27, 28, 33, 36], [(4, 7, 4, 0), (5, 8, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 5, 6, 27)]), (49969, [2, 4], [14, 16, 21, 28, 33, 36], [(3, 5, 3, 0), (6, 7, 6, 0), (5, 8, 5, 0), (7, 8, 7, 0), (3, 6, 8, 0)]), (541489, [2, 4], [1, 14, 15, 21, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (328497, [2, 4], [14, 21, 22, 33, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (4, 7, 4, 0), (6, 7, 6, 0), (3, 5, 7, 4)]), (394033, [2, 4], [3, 14, 21, 22, 33, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (5, 8, 5, 0), (7, 8, 7, 0), (4, 6, 8, 4)]), (656177, [2, 4], [3, 14, 15, 27, 33, 36], [(3, 7, 3, 0), (6, 8, 6, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 5, 6, 5)]), (51761, [2, 4, 14], [16, 28, 32, 33, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (4, 6, 4, 0), (5, 7, 5, 0)]), (84529, [2, 4, 14], [1, 9, 28, 32, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (150065, [2, 4, 14], [3, 9, 28, 32, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (281137, [2, 4, 14], [21, 22, 32, 33, 36], [(3, 5, 3, 0), (4, 6, 4, 0), (3, 7, 3, 0), (5, 7, 5, 0)]), (543281, [2, 4, 14], [1, 15, 32, 33, 36], [(1, 4, 1, 0), (4, 6, 4, 0), (1, 5, 6, 9), (1, 2, 5, 19), (2, 4, 5, 23)]), (297521, [2, 4, 14], [0, 16, 22, 32, 33, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (5, 7, 5, 0), (7, 8, 7, 0), (4, 6, 7, 9)]), (330289, [2, 4, 14], [22, 32, 33, 36], [(3, 5, 3, 0), (4, 6, 4, 0), (5, 6, 5, 0), (1, 2, 5, 18), (1, 2, 6, 9), (1, 3, 6, 16), (1, 4, 5, 9), (2, 3, 6, 4), (2, 4, 5, 9)]), (395825, [2, 4, 14], [3, 22, 32, 33, 36], [(3, 6, 3, 0), (5, 7, 5, 0), (4, 6, 4, 0), (6, 7, 6, 0), (3, 4, 5, 27)]), (657969, [2, 4, 14], [3, 15, 27, 32, 33, 36], [(4, 7, 4, 0), (5, 6, 5, 0), (5, 8, 5, 0), (6, 8, 6, 0)]), (789041, [2, 4, 14], [15, 22, 29, 32, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (287281, [2, 14], [4, 15, 21, 32, 33, 36], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)]), (336433, [2, 14], [4, 15, 32, 33, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (4, 6, 4, 0), (6, 7, 6, 0), (3, 5, 6, 9)]), (919601, [2, 4, 14], [22, 29, 32, 33, 35, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (4, 6, 4, 0), (5, 8, 5, 0)]), (426641, [27, 28], [0, 3, 4, 14, 35, 36], [(3, 5, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (5, 7, 5, 0)]), (51985, [2, 4], [14, 21, 22, 28, 34, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (4, 8, 4, 0), (3, 5, 8, 4), (3, 6, 8, 0)]), (297745, [2, 4, 22], [0, 14, 21, 34, 36], [(3, 7, 3, 0), (4, 5, 4, 0), (6, 7, 6, 0), (5, 7, 5, 0), (3, 4, 6, 0)]), (330513, [2, 4, 22], [14, 21, 34, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (4, 6, 4, 0), (1, 2, 4, 4), (1, 2, 6, 16), (1, 3, 6, 9), (1, 4, 5, 4), (2, 3, 6, 4), (2, 4, 5, 16)]), (396049, [2, 4, 22], [3, 14, 21, 34, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (6, 7, 6, 0), (3, 5, 3, 0), (4, 5, 4, 0)]), (789265, [2, 4, 22], [14, 15, 21, 29, 34, 36], [(3, 5, 3, 0), (6, 7, 6, 0), (5, 8, 5, 0), (7, 8, 7, 0), (3, 6, 8, 4)]), (299793, [4, 22], [0, 2, 3, 21, 34, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 6, 7, 27)]), (332561, [4, 22], [2, 3, 21, 34, 36], [(3, 4, 3, 0), (5, 7, 5, 0), (6, 7, 6, 0), (4, 5, 4, 0), (3, 5, 6, 16)]), (660753, [4, 22], [2, 3, 14, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (428305, [2, 4, 22], [0, 14, 21, 28, 35, 36], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)]), (461073, [2, 4, 22], [9, 14, 21, 28, 35, 36], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 7, 4, 0), (5, 8, 5, 0)]), (919825, [2, 4, 22], [14, 21, 29, 35, 36], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 6, 3, 0), (4, 7, 4, 0)]), (921873, [4, 22], [2, 3, 21, 29, 35, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (7, 8, 7, 0), (4, 5, 4, 0), (3, 5, 7, 4)]), (331281, [14, 22], [0, 2, 4, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 5, 3, 0), (7, 8, 7, 0)]), (334353, [4, 22], [2, 3, 14, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (59921, [2, 14], [4, 15, 28, 32, 34, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 6, 7, 15)]), (338449, [2, 14], [4, 15, 22, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (442897, [28, 35], [0, 3, 9, 21, 27, 36], [(3, 5, 3, 0), (6, 7, 6, 0), (3, 8, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0)]), (475665, [9, 28, 35], [1, 3, 21, 27, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (5, 7, 5, 0), (6, 7, 6, 0)]), (492049, [27, 28, 35], [0, 3, 8, 9, 36], [(3, 4, 3, 0), (3, 6, 3, 0), (3, 7, 3, 0), (4, 5, 4, 0), (5, 6, 7, 9)]), (885265, [8, 27, 35], [0, 1, 15, 28, 29, 36], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 8, 3, 0), (4, 6, 8, 9), (4, 7, 8, 0)]), (479249, [9, 28, 35], [1, 3, 4, 21, 22, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (3, 7, 3, 0), (4, 6, 4, 0), (3, 5, 8, 0)]), (483345, [9, 28, 35], [1, 2, 5, 14, 21, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (7, 8, 7, 0), (3, 5, 3, 0), (6, 7, 6, 0)]), (330337, [2, 4, 14], [21, 22, 26, 28, 34, 36], [(3, 8, 3, 0), (4, 5, 4, 0), (4, 6, 4, 0), (7, 8, 7, 0)]), (313889, [2, 4, 14], [16, 21, 22, 28, 35, 36], [(3, 4, 3, 0), (5, 6, 5, 0), (4, 8, 4, 0), (3, 5, 3, 0), (7, 8, 7, 0)]), (363041, [2, 4, 14], [16, 22, 27, 28, 35, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (7, 8, 7, 0), (4, 5, 4, 0), (3, 5, 7, 0)]), (493057, [27, 28, 35], [0, 3, 9, 14, 22, 36], [(3, 4, 3, 0), (3, 8, 3, 0), (4, 6, 4, 0), (6, 7, 8, 15), (3, 6, 7, 16), (4, 7, 8, 15)]), (590170, [1, 8, 27], [0, 4, 14, 28, 33, 36], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 8, 3, 0), (7, 8, 7, 0), (4, 5, 7, 6)]), (594010, [1, 8, 27], [0, 4, 14, 28, 33, 36], [(3, 4, 3, 0), (6, 7, 6, 0), (3, 8, 3, 0), (7, 8, 7, 0), (4, 5, 7, 6)]), (282906, [4, 22], [0, 1, 14, 21, 33, 36], [(3, 8, 3, 0), (5, 6, 5, 0), (7, 8, 7, 0), (6, 8, 6, 0), (3, 5, 7, 8)]), (545050, [1, 4], [8, 14, 22, 27, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (397594, [4, 22], [0, 3, 14, 27, 33, 36], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 8, 3, 0), (4, 7, 4, 0)]), (594250, [1, 4, 27], [8, 14, 22, 28, 34, 36], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 7, 3, 0), (4, 5, 8, 16), (3, 5, 8, 1), (4, 5, 7, 19)]), (205138, [14, 28], [0, 2, 4, 27, 34, 36], [(4, 6, 4, 0), (7, 8, 7, 0), (6, 8, 6, 0), (4, 5, 7, 17), (4, 5, 8, 4), (5, 6, 7, 4)]), (281144, [4, 14], [1, 2, 22, 32, 33, 36], [(3, 5, 3, 0), (6, 8, 6, 0), (5, 7, 5, 0), (3, 6, 3, 0), (7, 8, 7, 0)]), (397656, [4, 22], [0, 3, 21, 28, 34, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (3, 8, 3, 0), (4, 5, 4, 0)]), (283416, [4, 22], [1, 3, 21, 31, 34, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (5, 8, 5, 0), (4, 6, 7, 14)]), (405784, [4, 22], [2, 3, 14, 32, 34, 36], [(3, 4, 3, 0), (7, 8, 7, 0), (4, 5, 4, 0), (3, 5, 7, 3), (3, 5, 8, 3)]), (285208, [4, 22], [1, 3, 14, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 3, 0), (4, 6, 7, 14)]), (467056, [14, 28], [0, 2, 4, 32, 35, 36], [(5, 7, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 5, 6, 17), (4, 5, 8, 4), (4, 6, 7, 6)]), (492304, [27, 28, 35], [0, 3, 4, 8, 22, 36], [(3, 5, 3, 0), (3, 8, 3, 0), (5, 6, 5, 0), (6, 7, 8, 9), (3, 6, 7, 9), (5, 7, 8, 16)]), (451088, [28, 35], [0, 3, 14, 15, 27, 36], [(4, 5, 4, 0), (7, 8, 7, 0), (4, 6, 7, 24), (4, 6, 8, 14), (5, 6, 7, 4), (5, 6, 8, 15)]), (500240, [27, 28, 35], [0, 3, 8, 14, 15, 36], [(4, 5, 4, 0), (4, 6, 4, 0), (5, 6, 5, 0), (4, 7, 8, 15), (5, 7, 8, 17), (6, 7, 8, 15)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check152 : rows152.all (certified ap 152) = true := by decide +kernel
def rows153 : List Record := [(295697, [2, 22], [0, 4, 8, 21, 35, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (4, 7, 4, 0), (5, 6, 5, 0), (7, 8, 7, 0)]), (328465, [2, 22], [4, 8, 9, 21, 35, 36], [(3, 5, 3, 0), (6, 8, 6, 0), (3, 7, 3, 0), (7, 8, 7, 0), (5, 6, 7, 4)]), (394001, [2, 22], [3, 4, 9, 21, 35, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (4, 7, 4, 0), (7, 8, 7, 0), (5, 6, 7, 4)]), (410129, [9, 35], [2, 3, 21, 22, 28, 36], [(3, 7, 3, 0), (5, 8, 5, 0), (6, 7, 6, 0), (3, 5, 6, 4), (3, 6, 8, 9)]), (21266, [4, 22], [2, 3, 14, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 14), (4, 6, 7, 1)]), (270952, [2, 14], [4, 15, 22, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 3), (4, 6, 7, 3)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check153 : rows153.all (certified ap 153) = true := by decide +kernel
def rows154 : List Record := [(34921, [2, 4, 14], [16, 26, 28, 32, 33, 36], [(5, 6, 5, 0), (7, 8, 7, 0), (5, 7, 5, 0), (6, 8, 6, 0)]), (526441, [2, 4, 14], [1, 15, 26, 32, 33, 36], [(3, 5, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 3, 0), (5, 6, 5, 0)]), (38153, [4, 22], [2, 3, 14, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 3), (4, 6, 7, 15)]), (297225, [2, 4, 22], [13, 14, 21, 35, 36], [(4, 5, 4, 0), (6, 7, 6, 0), (4, 6, 4, 0), (5, 7, 5, 0)]), (299273, [4, 22], [2, 3, 13, 21, 35, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 6, 4, 0), (3, 6, 7, 23)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check154 : rows154.all (certified ap 154) = true := by decide +kernel
def rows155 : List Record := [(4426, [4, 22], [2, 3, 14, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 3), (4, 6, 7, 1)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check155 : rows155.all (certified ap 155) = true := by decide +kernel
def rows156 : List Record := [(394769, [36], [0, 3, 9, 14, 22, 28], [(3, 5, 3, 0), (7, 8, 7, 0), (5, 6, 5, 0), (3, 6, 7, 22), (3, 6, 8, 0)]), (303633, [36], [0, 2, 8, 14, 15, 28], [(3, 7, 3, 0), (5, 6, 5, 0), (7, 8, 7, 0), (3, 5, 8, 24), (3, 6, 8, 0)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check156 : rows156.all (certified ap 156) = true := by decide +kernel
def rows157 : List Record := []
theorem check157 : rows157.all (certified ap 157) = true := rfl
def rows158 : List Record := []
theorem check158 : rows158.all (certified ap 158) = true := rfl
def rows159 : List Record := []
theorem check159 : rows159.all (certified ap 159) = true := rfl
def rows176 : List Record := [(165996, [2, 4, 14], [1, 8, 27, 28, 33, 36], [(5, 8, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 5, 6, 24), (4, 5, 7, 11), (4, 6, 8, 11)]), (395372, [2, 4, 14], [1, 21, 22, 29, 33, 36], [(4, 8, 4, 0), (5, 7, 5, 0), (6, 7, 6, 0), (7, 8, 7, 0), (4, 5, 6, 3)]), (166500, [2, 4, 14], [10, 15, 27, 28, 34, 36], [(4, 6, 4, 0), (5, 8, 5, 0), (7, 8, 7, 0), (3, 6, 8, 2), (3, 5, 6, 2), (3, 6, 7, 5)]), (182820, [2, 4, 14], [1, 15, 27, 28, 35, 36], [(4, 6, 4, 0), (7, 8, 7, 0), (3, 4, 7, 11), (3, 4, 8, 17), (3, 6, 7, 24), (3, 6, 8, 9)]), (428580, [2, 4, 14], [15, 22, 27, 29, 35, 36], [(3, 4, 3, 0), (5, 8, 5, 0), (7, 8, 7, 0), (4, 5, 4, 0), (3, 5, 7, 5)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check176 : rows176.all (certified ap 176) = true := by decide +kernel
def rows177 : List Record := []
theorem check177 : rows177.all (certified ap 177) = true := rfl
def rows178 : List Record := [(229698, [27, 28, 35], [0, 2, 8, 14, 15, 36], [(3, 7, 3, 0), (5, 6, 5, 0), (3, 8, 3, 0), (5, 7, 8, 1), (6, 7, 8, 15)]), (233538, [27, 28, 35], [0, 3, 8, 14, 15, 36], [(4, 5, 4, 0), (4, 6, 4, 0), (5, 6, 5, 0), (4, 7, 8, 15), (5, 7, 8, 1), (6, 7, 8, 12)]), (133228, [2, 4, 14], [1, 15, 23, 32, 33, 36], [(3, 6, 3, 0), (4, 7, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 4, 8, 17)]), (165988, [2, 4, 14], [15, 23, 28, 32, 35, 36], [(4, 5, 4, 0), (6, 8, 6, 0), (7, 8, 7, 0), (5, 6, 5, 0), (4, 6, 7, 24)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check178 : rows178.all (certified ap 178) = true := by decide +kernel
def rows179 : List Record := []
theorem check179 : rows179.all (certified ap 179) = true := rfl
def rows180 : List Record := []
theorem check180 : rows180.all (certified ap 180) = true := rfl
def rows181 : List Record := []
theorem check181 : rows181.all (certified ap 181) = true := rfl
def rows182 : List Record := []
theorem check182 : rows182.all (certified ap 182) = true := rfl
def rows183 : List Record := []
theorem check183 : rows183.all (certified ap 183) = true := rfl
def rows184 : List Record := []
theorem check184 : rows184.all (certified ap 184) = true := rfl
def rows185 : List Record := []
theorem check185 : rows185.all (certified ap 185) = true := rfl
def rows186 : List Record := []
theorem check186 : rows186.all (certified ap 186) = true := rfl
def rows187 : List Record := []
theorem check187 : rows187.all (certified ap 187) = true := rfl
def rows188 : List Record := []
theorem check188 : rows188.all (certified ap 188) = true := rfl
def rows189 : List Record := []
theorem check189 : rows189.all (certified ap 189) = true := rfl
def rows190 : List Record := []
theorem check190 : rows190.all (certified ap 190) = true := rfl
def rows191 : List Record := []
theorem check191 : rows191.all (certified ap 191) = true := rfl
def rows208 : List Record := [(35429, [2, 4, 14], [21, 22, 30, 33, 34, 36], [(4, 6, 4, 0), (5, 7, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0), (4, 5, 8, 2)]), (559205, [2, 4, 14], [1, 21, 22, 30, 33, 36], [(3, 5, 3, 0), (4, 8, 4, 0), (5, 7, 5, 0), (7, 8, 7, 0), (3, 4, 7, 15)]), (57905, [2, 14], [9, 15, 30, 32, 33, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 7, 4, 0), (7, 8, 7, 0), (3, 6, 7, 9)]), (590456, [1, 8, 27], [9, 10, 14, 15, 33, 36], [(3, 4, 3, 0), (7, 8, 7, 0), (3, 5, 3, 0), (4, 5, 4, 0)]), (303224, [0, 14], [2, 8, 22, 32, 33, 36], [(5, 7, 5, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 5, 8, 6), (1, 3, 5, 3), (1, 6, 7, 26), (1, 3, 8, 3), (1, 5, 8, 4), (1, 3, 7, 6), (3, 6, 7, 18)]), (663920, [2, 14], [4, 15, 22, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (4, 5, 4, 0), (7, 8, 7, 0)]), (434288, [0, 14], [2, 22, 28, 32, 35, 36], [(3, 5, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (5, 6, 5, 0), (3, 6, 7, 6)]), (58160, [2, 14], [4, 15, 22, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 14), (4, 6, 7, 15)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check208 : rows208.all (certified ap 208) = true := by decide +kernel
def rows209 : List Record := [(41572, [2, 14], [4, 15, 22, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 15), (4, 6, 7, 2)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check209 : rows209.all (certified ap 209) = true := by decide +kernel
def rows210 : List Record := [(37224, [4, 22], [2, 3, 14, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 3), (4, 6, 7, 15)]), (41320, [2, 14], [4, 15, 22, 32, 34, 36], [(3, 4, 3, 0), (6, 8, 6, 0), (7, 8, 7, 0), (3, 6, 7, 3), (4, 6, 7, 3)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check210 : rows210.all (certified ap 210) = true := by decide +kernel
def rows211 : List Record := []
theorem check211 : rows211.all (certified ap 211) = true := rfl
def rows212 : List Record := []
theorem check212 : rows212.all (certified ap 212) = true := rfl
def rows213 : List Record := []
theorem check213 : rows213.all (certified ap 213) = true := rfl
def rows214 : List Record := []
theorem check214 : rows214.all (certified ap 214) = true := rfl
def rows215 : List Record := []
theorem check215 : rows215.all (certified ap 215) = true := rfl
def rows216 : List Record := [(557400, [8, 36], [0, 1, 4, 22, 27, 28], [(3, 5, 3, 0), (6, 7, 6, 0), (6, 8, 6, 0), (3, 7, 8, 26), (5, 7, 8, 4)]), (565336, [8, 36], [0, 1, 14, 15, 27, 28], [(1, 3, 1, 0), (1, 7, 1, 0)]), (401496, [36], [0, 3, 9, 14, 22, 28], [(3, 5, 3, 0), (7, 8, 7, 0), (5, 6, 5, 0), (3, 6, 7, 23), (3, 6, 8, 26)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem check216 : rows216.all (certified ap 216) = true := by decide +kernel
def rows217 : List Record := []
theorem check217 : rows217.all (certified ap 217) = true := rfl
def rows218 : List Record := []
theorem check218 : rows218.all (certified ap 218) = true := rfl
def rows219 : List Record := []
theorem check219 : rows219.all (certified ap 219) = true := rfl
def rows220 : List Record := []
theorem check220 : rows220.all (certified ap 220) = true := rfl
def rows221 : List Record := []
theorem check221 : rows221.all (certified ap 221) = true := rfl
def rows222 : List Record := []
theorem check222 : rows222.all (certified ap 222) = true := rfl
def rows223 : List Record := []
theorem check223 : rows223.all (certified ap 223) = true := rfl
def rows240 : List Record := []
theorem check240 : rows240.all (certified ap 240) = true := rfl
def rows241 : List Record := []
theorem check241 : rows241.all (certified ap 241) = true := rfl
def rows242 : List Record := []
theorem check242 : rows242.all (certified ap 242) = true := rfl
def rows243 : List Record := []
theorem check243 : rows243.all (certified ap 243) = true := rfl
def rows244 : List Record := []
theorem check244 : rows244.all (certified ap 244) = true := rfl
def rows245 : List Record := []
theorem check245 : rows245.all (certified ap 245) = true := rfl
def rows246 : List Record := []
theorem check246 : rows246.all (certified ap 246) = true := rfl
def rows247 : List Record := []
theorem check247 : rows247.all (certified ap 247) = true := rfl
def rows248 : List Record := []
theorem check248 : rows248.all (certified ap 248) = true := rfl
def rows249 : List Record := []
theorem check249 : rows249.all (certified ap 249) = true := rfl
def rows250 : List Record := []
theorem check250 : rows250.all (certified ap 250) = true := rfl
def rows251 : List Record := []
theorem check251 : rows251.all (certified ap 251) = true := rfl
def rows252 : List Record := []
theorem check252 : rows252.all (certified ap 252) = true := rfl
def rows253 : List Record := []
theorem check253 : rows253.all (certified ap 253) = true := rfl
def rows254 : List Record := []
theorem check254 : rows254.all (certified ap 254) = true := rfl
def rows255 : List Record := []
theorem check255 : rows255.all (certified ap 255) = true := rfl
end TraceSieve.Residual

namespace TraceSieve
theorem in_mark {results : List Nat} {i : Nat} (h : (mark results).testBit i = true) : i ∈ results := by
  induction results with
  | nil => simp [mark] at h
  | cons x xs ih =>
    change ((1 <<< x) ||| mark xs).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with a|a
    · simp [Nat.shiftLeft_eq,Nat.testBit_two_pow] at a
      simp [a]
    exact List.mem_cons_of_mem _ (ih a)
end TraceSieve

namespace TraceSieve
open Residual
def ClearOn (hs : List Nat) : Prop :=
  ∀ hi ∈ hs, ∀ lo, (run grid0 20 8 hi).testBit lo = true →
    ¬ Placeable ap (hi * 1048576 + lo)
theorem cons_clear {n : Nat} {hs : List Nat} {es : List Nat} {zs : List Record}
    (rest : ClearOn hs)
    (eq : run grid0 20 8 n = mark es)
    (check : zs.all (certified ap n) = true)
    (link : es = zs.map Prod.fst) : ClearOn (n :: hs) := by
  intro hi h lo pos
  rcases List.mem_cons.mp h with rfl | h'
  · rw [eq, link] at pos
    exact reject check (in_mark pos)
  · exact rest hi h' lo pos
theorem done_nil : ClearOn [] := by intro _ h; cases h
theorem done_s0 : ClearOn [255] := cons_clear done_nil block255 check255 rfl
theorem done_s1 : ClearOn [254,255] := cons_clear done_s0 block254 check254 rfl
theorem done_s2 : ClearOn [253,254,255] := cons_clear done_s1 block253 check253 rfl
theorem done_s3 : ClearOn [252,253,254,255] := cons_clear done_s2 block252 check252 rfl
theorem done_s4 : ClearOn [251,252,253,254,255] := cons_clear done_s3 block251 check251 rfl
theorem done_s5 : ClearOn [250,251,252,253,254,255] := cons_clear done_s4 block250 check250 rfl
theorem done_s6 : ClearOn [249,250,251,252,253,254,255] := cons_clear done_s5 block249 check249 rfl
theorem done_s7 : ClearOn [248,249,250,251,252,253,254,255] := cons_clear done_s6 block248 check248 rfl
theorem done_s8 : ClearOn [247,248,249,250,251,252,253,254,255] := cons_clear done_s7 block247 check247 rfl
theorem done_s9 : ClearOn [246,247,248,249,250,251,252,253,254,255] := cons_clear done_s8 block246 check246 rfl
theorem done_s10 : ClearOn [245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s9 block245 check245 rfl
theorem done_s11 : ClearOn [244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s10 block244 check244 rfl
theorem done_s12 : ClearOn [243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s11 block243 check243 rfl
theorem done_s13 : ClearOn [242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s12 block242 check242 rfl
theorem done_s14 : ClearOn [241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s13 block241 check241 rfl
theorem done_s15 : ClearOn [240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s14 block240 check240 rfl
theorem done_s16 : ClearOn [223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s15 block223 check223 rfl
theorem done_s17 : ClearOn [222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s16 block222 check222 rfl
theorem done_s18 : ClearOn [221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s17 block221 check221 rfl
theorem done_s19 : ClearOn [220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s18 block220 check220 rfl
theorem done_s20 : ClearOn [219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s19 block219 check219 rfl
theorem done_s21 : ClearOn [218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s20 block218 check218 rfl
theorem done_s22 : ClearOn [217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s21 block217 check217 rfl
theorem done_s23 : ClearOn [216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s22 block216 check216 rfl
theorem done_s24 : ClearOn [215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s23 block215 check215 rfl
theorem done_s25 : ClearOn [214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s24 block214 check214 rfl
theorem done_s26 : ClearOn [213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s25 block213 check213 rfl
theorem done_s27 : ClearOn [212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s26 block212 check212 rfl
theorem done_s28 : ClearOn [211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s27 block211 check211 rfl
theorem done_s29 : ClearOn [210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s28 block210 check210 rfl
theorem done_s30 : ClearOn [209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s29 block209 check209 rfl
theorem done_s31 : ClearOn [208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s30 block208 check208 rfl
theorem done_s32 : ClearOn [191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s31 block191 check191 rfl
theorem done_s33 : ClearOn [190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s32 block190 check190 rfl
theorem done_s34 : ClearOn [189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s33 block189 check189 rfl
theorem done_s35 : ClearOn [188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s34 block188 check188 rfl
theorem done_s36 : ClearOn [187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s35 block187 check187 rfl
theorem done_s37 : ClearOn [186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s36 block186 check186 rfl
theorem done_s38 : ClearOn [185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s37 block185 check185 rfl
theorem done_s39 : ClearOn [184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s38 block184 check184 rfl
theorem done_s40 : ClearOn [183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s39 block183 check183 rfl
theorem done_s41 : ClearOn [182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s40 block182 check182 rfl
theorem done_s42 : ClearOn [181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s41 block181 check181 rfl
theorem done_s43 : ClearOn [180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s42 block180 check180 rfl
theorem done_s44 : ClearOn [179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s43 block179 check179 rfl
theorem done_s45 : ClearOn [178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s44 block178 check178 rfl
theorem done_s46 : ClearOn [177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s45 block177 check177 rfl
theorem done_s47 : ClearOn [176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s46 block176 check176 rfl
theorem done_s48 : ClearOn [159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s47 block159 check159 rfl
theorem done_s49 : ClearOn [158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s48 block158 check158 rfl
theorem done_s50 : ClearOn [157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s49 block157 check157 rfl
theorem done_s51 : ClearOn [156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s50 block156 check156 rfl
theorem done_s52 : ClearOn [155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s51 block155 check155 rfl
theorem done_s53 : ClearOn [154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s52 block154 check154 rfl
theorem done_s54 : ClearOn [153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s53 block153 check153 rfl
theorem done_s55 : ClearOn [152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s54 block152 check152 rfl
theorem done_s56 : ClearOn [151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s55 block151 check151 rfl
theorem done_s57 : ClearOn [150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s56 block150 check150 rfl
theorem done_s58 : ClearOn [149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s57 block149 check149 rfl
theorem done_s59 : ClearOn [148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s58 block148 check148 rfl
theorem done_s60 : ClearOn [147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s59 block147 check147 rfl
theorem done_s61 : ClearOn [146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s60 block146 check146 rfl
theorem done_s62 : ClearOn [145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s61 block145 check145 rfl
theorem done_s63 : ClearOn [144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s62 block144 check144 rfl
theorem done_s64 : ClearOn [127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s63 block127 check127 rfl
theorem done_s65 : ClearOn [126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s64 block126 check126 rfl
theorem done_s66 : ClearOn [125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s65 block125 check125 rfl
theorem done_s67 : ClearOn [124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s66 block124 check124 rfl
theorem done_s68 : ClearOn [123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s67 block123 check123 rfl
theorem done_s69 : ClearOn [122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s68 block122 check122 rfl
theorem done_s70 : ClearOn [121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s69 block121 check121 rfl
theorem done_s71 : ClearOn [120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s70 block120 check120 rfl
theorem done_s72 : ClearOn [119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s71 block119 check119 rfl
theorem done_s73 : ClearOn [118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s72 block118 check118 rfl
theorem done_s74 : ClearOn [117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s73 block117 check117 rfl
theorem done_s75 : ClearOn [116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s74 block116 check116 rfl
theorem done_s76 : ClearOn [115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s75 block115 check115 rfl
theorem done_s77 : ClearOn [114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s76 block114 check114 rfl
theorem done_s78 : ClearOn [113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s77 block113 check113 rfl
theorem done_s79 : ClearOn [112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s78 block112 check112 rfl
theorem done_s80 : ClearOn [95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s79 block95 check95 rfl
theorem done_s81 : ClearOn [94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s80 block94 check94 rfl
theorem done_s82 : ClearOn [93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s81 block93 check93 rfl
theorem done_s83 : ClearOn [92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s82 block92 check92 rfl
theorem done_s84 : ClearOn [91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s83 block91 check91 rfl
theorem done_s85 : ClearOn [90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s84 block90 check90 rfl
theorem done_s86 : ClearOn [89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s85 block89 check89 rfl
theorem done_s87 : ClearOn [88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s86 block88 check88 rfl
theorem done_s88 : ClearOn [87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s87 block87 check87 rfl
theorem done_s89 : ClearOn [86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s88 block86 check86 rfl
theorem done_s90 : ClearOn [85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s89 block85 check85 rfl
theorem done_s91 : ClearOn [84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s90 block84 check84 rfl
theorem done_s92 : ClearOn [83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s91 block83 check83 rfl
theorem done_s93 : ClearOn [82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s92 block82 check82 rfl
theorem done_s94 : ClearOn [81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s93 block81 check81 rfl
theorem done_s95 : ClearOn [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s94 block80 check80 rfl
theorem done_s96 : ClearOn [63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s95 block63 check63 rfl
theorem done_s97 : ClearOn [62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s96 block62 check62 rfl
theorem done_s98 : ClearOn [61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s97 block61 check61 rfl
theorem done_s99 : ClearOn [60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s98 block60 check60 rfl
theorem done_s100 : ClearOn [59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s99 block59 check59 rfl
theorem done_s101 : ClearOn [58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s100 block58 check58 rfl
theorem done_s102 : ClearOn [57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s101 block57 check57 rfl
theorem done_s103 : ClearOn [56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s102 block56 check56 rfl
theorem done_s104 : ClearOn [55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s103 block55 check55 rfl
theorem done_s105 : ClearOn [54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s104 block54 check54 rfl
theorem done_s106 : ClearOn [53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s105 block53 check53 rfl
theorem done_s107 : ClearOn [52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s106 block52 check52 rfl
theorem done_s108 : ClearOn [51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s107 block51 check51 rfl
theorem done_s109 : ClearOn [50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s108 block50 check50 rfl
theorem done_s110 : ClearOn [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s109 block49 check49 rfl
theorem done_s111 : ClearOn [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s110 block48 check48 rfl
theorem done_s112 : ClearOn [31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s111 block31 check31 rfl
theorem done_s113 : ClearOn [30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s112 block30 check30 rfl
theorem done_s114 : ClearOn [29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s113 block29 check29 rfl
theorem done_s115 : ClearOn [28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s114 block28 check28 rfl
theorem done_s116 : ClearOn [27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s115 block27 check27 rfl
theorem done_s117 : ClearOn [26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s116 block26 check26 rfl
theorem done_s118 : ClearOn [25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s117 block25 check25 rfl
theorem done_s119 : ClearOn [24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s118 block24 check24 rfl
theorem done_s120 : ClearOn [23,24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s119 block23 check23 rfl
theorem done_s121 : ClearOn [22,23,24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s120 block22 check22 rfl
theorem done_s122 : ClearOn [21,22,23,24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s121 block21 check21 rfl
theorem done_s123 : ClearOn [20,21,22,23,24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s122 block20 check20 rfl
theorem done_s124 : ClearOn [19,20,21,22,23,24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s123 block19 check19 rfl
theorem done_s125 : ClearOn [18,19,20,21,22,23,24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s124 block18 check18 rfl
theorem done_s126 : ClearOn [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s125 block17 check17 rfl
theorem done_s127 : ClearOn [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] := cons_clear done_s126 block16 check16 rfl
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem mem_bucket (hi : Nat) (h : hi < 256) (b4 : hi.testBit 4 = true) : hi ∈ ([16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] : List Nat) := by decide +kernel +revert
theorem no_ap_bucket (hi lo : Nat) (limit : hi < 256)
    (b4 : hi.testBit 4 = true)
    (survives : (run grid0 20 8 hi).testBit lo = true)
    (place : Placeable ap (hi * 1048576 + lo)) : False :=
  done_s127 hi (mem_bucket hi limit b4) lo survives place
theorem no_ap_counts_bucket (hi lo : Nat) (limit : hi < 256)
    (b4 : hi.testBit 4 = true)
    (ok : Admissible grid0 20 8 hi lo)
    (place : Placeable ap (hi * 1048576 + lo)) : False :=
  no_ap_bucket hi lo limit b4 (passes grid0 20 8 hi lo ok.1 ok.2.1 ok.2.2) place
end TraceSieve

namespace TraceCharts
open DisjointRows.Thin TraceSieve TraceSieve.Residual
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem exact_layout : ap.chart = layout := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem all_lines : ms0.all (fun l => l.all (fun z => cs0.contains z)) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32000 in
theorem total_cells : cs0.length = 37 := by decide +kernel
theorem close_ap_bucket {g : Group} {table : Match} (p : Packet table g) (r : Numeric g)
    (sub : ∀ l ∈ g, l ∈ ms0.map List.toFinset)
    (hm24 : ([(0,5,4),(1,2,6),(2,6,1),(3,4,2),(4,0,5),(5,1,3),(6,3,0)] : List Cell).toFinset ∈ g) : False := by
  have c : Chart grid0 ap ms0 cs0 g :=
    ⟨⟨check0G,sub⟩,size_ms0,total_cells,all_lines,aps.1,aps.2.1,aps.2.2,exact_layout⟩
  obtain ⟨hi,lo,h,ok,eq,hbit⟩ := c.toGood.split p (n:=20) (m:=8) size_ms0
  have hb4 : hi.testBit 4 = true := by
    rw [hbit 4, bs_get ms0 g 24 (by rw [size_ms0]; decide)]
    change decide ((raw ms0 24).toFinset ∈ g) = true
    exact decide_eq_true (by simpa [raw, ms0] using hm24)
  have no_pl := TraceSieve.no_ap_counts_bucket hi lo h hb4 ok
  change hi * 1048576 + lo = bits (bs ms0 g) at eq
  rw [eq] at no_pl
  exact no_pl (c.place r)
end TraceCharts

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro g clash used users tier ten fit cap slots four three heavy pairs pure free chart hm24
  have p : DisjointRows.Thin.Packet DisjointRows.Thin.ap g :=
    ⟨ten, fun l hl =>
      ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, (fit l hl).1 z hz⟩,
       (fit l hl).2.1, (fit l hl).2.2.1, (fit l hl).2.2.2.1, (fit l hl).2.2.2.2⟩,
     cap, slots, four, three, heavy, pairs, pure, free⟩
  have r : DisjointRows.Thin.Residual g := ⟨chart⟩
  have sub : ∀ l ∈ g, l ∈ DisjointRows.Thin.ms0.map List.toFinset :=
    fun l hl =>
      DisjointRows.Thin.listed0_l (p.fit l hl)
  exact TraceCharts.close_ap_bucket p (DisjointRows.Thin.numericChart r) sub hm24
