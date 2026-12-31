import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Leaf proof `H3` for `H2.R1` (121 `packet*` boards, heavy: `chart345`)

Original degree-seven problem by @thatoneguy006.
-/

section
namespace ManyTest

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
structure Row where
  x : Int
  y : Int
  z : Int
  r : Int
  c : Int
  deriving Repr, DecidableEq

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def O : Row := ⟨0,0,0,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def V : Row := ⟨1,0,0,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def W : Row := ⟨0,1,0,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def A : Row := ⟨0,0,1,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def B : Row := ⟨0,0,0,1,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def P : Row := ⟨0,0,0,0,1⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
instance : Add Row where
  add a b := ⟨a.x+b.x,a.y+b.y,a.z+b.z,a.r+b.r,a.c+b.c⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
instance : Neg Row where
  neg a := ⟨-a.x,-a.y,-a.z,-a.r,-a.c⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
instance : Sub Row where
  sub a b := ⟨a.x-b.x,a.y-b.y,a.z-b.z,a.r-b.r,a.c-b.c⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def mul (n : Int) (a : Row) : Row := ⟨n*a.x,n*a.y,n*a.z,n*a.r,n*a.c⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pr (i : Nat) (a : Row) : Int :=
  match i with | 0 => a.x | 1 => a.y | 2 => a.z | _ => a.r
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pivot (q : Row) : Nat :=
  if q.x != 0 then 0 else if q.y != 0 then 1 else if q.z != 0 then 2 else 3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def lead (q : Row) : Int := pr (pivot q) q
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def cut (q a : Row) : Row :=
  if lead q < 0 then mul (pr (pivot q) a) q - mul (lead q) a
  else mul (lead q) a - mul (pr (pivot q) a) q

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
structure Board where
  triple : Bool
  v : Row
  w : Row
  a : Row
  b : Row
  p : Row
  t : Row
  deriving Repr, DecidableEq

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def base (h : Bool) (t : Row) : Board := ⟨h,V,W,A,B,P,t⟩

namespace Board
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def step (u : Board) (q : Row) : Board :=
  ⟨u.triple,cut q u.v,cut q u.w,cut q u.a,cut q u.b,cut q u.p,cut q u.t⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def core (u : Board) : List Row :=
  if u.triple then [O,u.p,u.p+u.p,u.v,u.v+u.p,u.w]
  else [O,u.p,u.v,u.v+u.p,u.w,u.w+u.p]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def low (u : Board) : List Row :=
  if u.triple then [O,u.p,u.v] else [O,u.v,u.w]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def gaps (s t : List Row) : List Row := s.flatMap fun a => t.map fun b => b-a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def arrows (u : Board) : List Row := gaps (u.a :: u.core) (u.b :: u.core)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def nine (u : Board) : List Row :=
  [u.v,u.w,u.w-u.v,u.a,u.a-u.v,u.a-u.w,u.b,u.b-u.v,u.b-u.w]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def ten (u : Board) : List Row := (u.b-u.a) :: u.nine
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def key (u : Board) (q : Row) : Row :=
  if lead q == 0 then
    ⟨0,0,0,0,min (q.c % u.p.c) ((-q.c) % u.p.c)⟩
  else
    let l := if lead q < 0 then -q else q
    { l with c := l.c % u.p.c }
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def mass (u : Board) (rs : List Row) : Nat := (rs.map u.key).eraseDups.length

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def viable (u : Board) : Bool :=
  !(u.ten.map u.key).contains O &&
    !(gaps u.low u.low).contains u.t && decide (6 ≤ u.mass u.ten)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def exception (u : Board) (L : List Row) : Bool :=
  decide (u.mass u.nine < 6) &&
    L.any fun h => (mul 2 h == u.p || mul 2 h == -u.p) &&
      decide (u.mass (u.ten.filter fun q => u.key q != u.key h) < 6) &&
      L.any fun x => mul 3 x + h == u.b-u.a &&
        L.any fun d => mul 2 d == mul 2 x + u.p

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def more (u : Board) : List Row :=
  (gaps u.core u.core).eraseDups.filter fun q => u.key q != O
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def rich (u : Board) (q : Row) : Bool := decide (3 ≤ u.arrows.count q)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def rest (u : Board) : List Row :=
  u.more.filter fun q => u.rich q && q != u.t && q != -u.t
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def apart (x y : Row) : Bool := x != y && x != -y

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def finish (u : Board) (next : Row → Bool) : Bool :=
  u.rest.all fun x => u.rest.all fun y =>
    !apart x y || u.rest.all fun z =>
      !apart x z || !apart y z ||
        let q := u.t+x+y+z-(u.b-u.a)
        if q == O then u.exception [u.t,x,y,z]
        else next q

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def extras (u : Board) (next : Row → Bool) : Bool :=
  let js := u.arrows.eraseDups
  if u.rich u.t then
    u.finish next && u.more.all fun r =>
      u.rich r || js.all fun j => next (r-j)
  else js.all fun j => next (u.t-j)

end Board

end ManyTest
end

section
namespace ManyTest
namespace Board
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def points (u : Board) : List Row := [O,u.v,u.w,u.a,u.b,u.p]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def roots (u : Board) : List Row := [O,u.v,u.w]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def col (u : Board) : Nat :=
  pivot ⟨u.v.x.natAbs+u.w.x.natAbs+u.a.x.natAbs+u.b.x.natAbs,
    u.v.y.natAbs+u.w.y.natAbs+u.a.y.natAbs+u.b.y.natAbs,
    u.v.z.natAbs+u.w.z.natAbs+u.a.z.natAbs+u.b.z.natAbs,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def ax (i : Nat) : Row :=
  match i with | 0 => V | 1 => W | 2 => A | _ => B
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def det (i : Nat) (q s : Row) : Int := pr i q * s.c - pr i s * q.c
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def dc (i : Nat) (q : Row) : List Row → Nat
  | [] => 0
  | s::ss => Nat.gcd (det i q s).natAbs (dc i q ss)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def common (i : Nat) (s : List Row) : List Row → Nat
  | [] => 0
  | q::qs => Nat.gcd (dc i q s) (common i s qs)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def width (i : Nat) (rs : List Row) : Int :=
  (rs.foldr (fun q n => max (pr i q) n) 0) - (rs.foldr (fun q n => min (pr i q) n) 0)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def linear (i : Nat) (q : Row) : Bool :=
  q == mul (pr i q) (ax i) + mul q.c P
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def grid (u : Board) : Bool :=
  let i := u.col
  let g := common i u.points u.points
  u.points.all (linear i) && decide (0 < g) && decide (0 < u.p.c) &&
    decide (u.p.c * (width i u.points + width i u.roots) ≤ 11 * (g:Int))

end Board
end ManyTest
end

section
namespace ManyTest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def centre : Nat := 576601524159907840
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pack (q : Row) : Nat :=
  (576601524159907840 + q.x + 4096*q.y + 16777216*q.z +
    68719476736*q.r + 281474976710656*q.c).toNat
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def unpack (n : Nat) : Row :=
  ⟨((n%4096:Nat):Int)-2048, (((n/4096)%4096:Nat):Int)-2048, (((n/16777216)%4096:Nat):Int)-2048,
    (((n/68719476736)%4096:Nat):Int)-2048, (((n/281474976710656)%4096:Nat):Int)-2048⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def snug (q : Row) : Bool :=
  q.x.natAbs < 512 && q.y.natAbs < 512 && q.z.natAbs < 512 &&
    q.r.natAbs < 512 && q.c.natAbs < 512

namespace Board
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def packed (s t : List Nat) : List Nat :=
  s.flatMap fun x => t.map fun y => centre+y-x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def cores (u : Board) : List Nat := u.core.map pack
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def shots (u : Board) : List Nat :=
  packed (pack u.a :: u.cores) (pack u.b :: u.cores)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def slots (u : Board) : List Nat :=
  (packed u.cores u.cores).eraseDups.filter fun k => u.key (unpack k) != O
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def targets (u : Board) : List Row :=
  ((u.slots.filter fun k => 3 ≤ u.shots.count k).map unpack).filter fun q => apart q u.t
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def close (u : Board) (next : Row → Bool) : Bool :=
  let L := u.targets
  L.all fun x => L.all fun y =>
    !apart x y || L.all fun z =>
      !apart x z || !apart y z ||
        let q := u.t+x+y+z-(u.b-u.a)
        if q == O then u.exception [u.t,x,y,z]
        else next q
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def spread (u : Board) : List Nat :=
  let js := u.shots.eraseDups
  let rs := u.slots.filter fun k => u.shots.count k < 3
  (rs.flatMap fun x => js.map fun y => centre + (max x y - min x y)).eraseDups
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def tight (u : Board) : Bool := (u.a::u.b::u.core).all snug
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def run : Nat → Board → Bool
  | 0,u => !u.viable
  | n+1,u => !u.viable ||
    let next := fun q => lead q == 0 || run n (u.step q)
    if u.rich u.t && u.tight then
      u.close next && (u.grid || u.spread.all fun k => next (unpack k))
    else u.extras next
end Board
end ManyTest
end

section
namespace ManyTest
namespace Board

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def scaled (n : Int) (u : Board) : Board :=
  ⟨u.triple,mul n u.v,mul n u.w,mul n u.a,mul n u.b,mul n u.p,mul n u.t⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def like (u v : Board) : Bool :=
  let d := u.p.c / v.p.c
  decide (0 < d) && u == scaled d v

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def enter (pool : List Board) : Nat → Board → Bool
  | 0,u => !u.viable || pool.any (u.like ·)
  | n+1,u => !u.viable ||
    if u.rich u.t then pool.any (u.like ·)
    else u.arrows.eraseDups.all fun j =>
      let q := u.t-j
      lead q == 0 || enter pool n (u.step q)
end Board
end ManyTest
end

section
namespace ManyTest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row0 : Row := ⟨0,0,0,1,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row1 : Row := ⟨0,0,0,0,1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row2 : Row := ⟨0,0,1,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row3 : Row := ⟨0,0,0,0,2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row4 : Row := ⟨0,0,0,2,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row5 : Row := ⟨0,0,2,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row6 : Row := ⟨0,1,0,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row7 : Row := ⟨0,0,0,0,3⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row8 : Row := ⟨0,0,-1,0,1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row9 : Row := ⟨0,0,-1,1,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row10 : Row := ⟨0,0,-1,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row11 : Row := ⟨0,0,-1,0,2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row12 : Row := ⟨0,0,0,1,-2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row13 : Row := ⟨0,0,3,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row14 : Row := ⟨0,0,0,3,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row15 : Row := ⟨0,2,0,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row16 : Row := ⟨0,0,0,1,-1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row17 : Row := ⟨0,0,0,1,1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row18 : Row := ⟨0,0,0,0,-1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row19 : Row := ⟨0,0,1,1,-1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row20 : Row := ⟨0,0,1,1,-2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row21 : Row := ⟨0,0,0,-1,2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row22 : Row := ⟨0,0,-1,0,3⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row23 : Row := ⟨0,0,0,1,2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row24 : Row := ⟨2,0,0,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row26 : Row := ⟨0,0,-1,1,-1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row27 : Row := ⟨0,0,-1,1,1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row28 : Row := ⟨0,0,-1,0,-1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row29 : Row := ⟨0,0,1,1,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row30 : Row := ⟨0,0,-1,1,2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row31 : Row := ⟨0,0,0,-1,3⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row32 : Row := ⟨0,0,0,-1,1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row33 : Row := ⟨0,0,0,1,-3⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row34 : Row := ⟨0,0,-1,0,4⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row35 : Row := ⟨0,0,0,-1,4⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row36 : Row := ⟨0,1,0,0,-2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row37 : Row := ⟨0,0,0,0,-2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row38 : Row := ⟨1,0,0,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row39 : Row := ⟨0,0,0,2,-1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row40 : Row := ⟨0,0,0,-1,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row41 : Row := ⟨0,0,0,0,4⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row43 : Row := ⟨0,0,1,0,1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row44 : Row := ⟨0,-1,0,1,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row45 : Row := ⟨0,0,-2,0,2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row46 : Row := ⟨0,-1,0,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row47 : Row := ⟨0,-1,0,0,1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row48 : Row := ⟨0,0,0,0,5⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row51 : Row := ⟨0,0,2,1,-2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row52 : Row := ⟨0,1,-1,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row53 : Row := ⟨0,-1,0,0,2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row54 : Row := ⟨0,0,1,0,2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row55 : Row := ⟨0,0,1,-1,2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row56 : Row := ⟨0,0,2,0,-1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row57 : Row := ⟨0,0,0,2,1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row58 : Row := ⟨0,0,1,0,-1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row59 : Row := ⟨0,0,-2,0,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row60 : Row := ⟨0,0,1,-1,1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row61 : Row := ⟨0,0,-2,0,4⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row63 : Row := ⟨0,0,1,0,-2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row64 : Row := ⟨0,0,-2,2,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row65 : Row := ⟨0,0,1,-1,-1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row66 : Row := ⟨0,0,0,2,-2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row67 : Row := ⟨0,0,2,1,0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row68 : Row := ⟨0,0,2,1,-1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row69 : Row := ⟨0,0,0,-1,-1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row70 : Row := ⟨0,0,2,1,-3⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row71 : Row := ⟨0,-1,0,1,-1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row72 : Row := ⟨0,0,-2,0,3⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row74 : Row := ⟨0,0,1,1,-3⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row75 : Row := ⟨0,1,1,0,-2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row76 : Row := ⟨0,0,0,1,3⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row77 : Row := ⟨0,-1,0,0,-1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row78 : Row := ⟨0,1,-1,0,1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row79 : Row := ⟨0,0,-2,0,1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row82 : Row := ⟨0,0,2,0,-3⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row84 : Row := ⟨0,0,0,-1,6⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row89 : Row := ⟨0,2,0,0,-2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row90 : Row := ⟨0,0,-1,1,-2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row91 : Row := ⟨0,0,-2,2,2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row92 : Row := ⟨0,0,-1,1,3⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row93 : Row := ⟨0,0,2,1,-4⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row94 : Row := ⟨0,0,0,2,2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row95 : Row := ⟨0,1,-1,0,-1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row96 : Row := ⟨0,1,0,0,2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row97 : Row := ⟨0,-1,0,1,1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row98 : Row := ⟨0,0,-2,0,5⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row99 : Row := ⟨0,0,-1,1,4⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row101 : Row := ⟨0,0,0,1,4⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def row106 : Row := ⟨0,0,1,2,-1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart0 : Board := ⟨false,⟨0,0,-1,0,-3⟩,row58,row5,row4,row3,row28⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart1 : Board := ⟨false,⟨0,0,-1,0,-2⟩,row63,row5,row4,row3,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart2 : Board := ⟨false,row28,⟨0,0,-2,0,-2⟩,row2,row0,row1,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart3 : Board := ⟨false,row28,row59,row2,row0,row1,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart4 : Board := ⟨false,row28,row43,row5,row4,row3,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart5 : Board := ⟨false,row28,row19,row2,row0,row1,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart6 : Board := ⟨false,row28,row29,row2,row0,row1,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart7 : Board := ⟨false,row10,row59,row2,row0,row1,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart8 : Board := ⟨false,row10,row45,row2,row0,row1,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart9 : Board := ⟨false,row10,row2,row5,row4,row3,row11⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart10 : Board := ⟨false,row10,row20,row2,row0,row1,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart11 : Board := ⟨false,row10,row19,row2,row0,row1,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart12 : Board := ⟨false,⟨0,0,-1,1,-3⟩,row19,row5,row4,row3,row26⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart13 : Board := ⟨false,row90,row20,row5,row4,row3,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart14 : Board := ⟨false,row90,row29,row5,row4,row3,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart15 : Board := ⟨false,row26,⟨0,0,-2,2,-2⟩,row2,row0,row1,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart16 : Board := ⟨false,row26,row64,row2,row0,row1,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart17 : Board := ⟨false,row26,row65,row2,row0,row1,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart18 : Board := ⟨false,row26,row60,row2,row0,row1,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart19 : Board := ⟨false,row26,row19,row5,row4,row3,row27⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart20 : Board := ⟨false,⟨0,0,0,0,-4⟩,row37,row13,row14,row7,row18⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart21 : Board := ⟨false,row37,⟨0,0,0,0,-4⟩,row13,row14,row7,row1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart22 : Board := ⟨false,row37,row3,row13,row14,row7,row1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart23 : Board := ⟨false,⟨0,0,0,1,-4⟩,row66,row13,row14,row7,row16⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart24 : Board := ⟨false,row33,row4,row13,row14,row7,row0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart25 : Board := ⟨false,row12,⟨0,0,0,-1,-2⟩,row5,row4,row3,row0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart26 : Board := ⟨false,row12,row21,row5,row4,row3,row0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart27 : Board := ⟨false,row12,⟨0,0,0,2,-4⟩,row13,row14,row7,row17⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart28 : Board := ⟨false,row12,row51,row5,row4,row3,row0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart29 : Board := ⟨false,row12,row67,row5,row4,row3,row0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart30 : Board := ⟨false,row12,row15,row40,row4,row3,row0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart31 : Board := ⟨false,row12,row15,row21,row4,row3,row0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart32 : Board := ⟨false,row16,⟨0,0,0,-1,-3⟩,row5,row4,row3,row17⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart33 : Board := ⟨false,row16,row32,row5,row4,row3,row17⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart34 : Board := ⟨false,row16,row66,row13,row14,row7,row23⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart35 : Board := ⟨false,row16,row68,row5,row4,row3,row17⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart36 : Board := ⟨false,row16,⟨0,0,2,1,1⟩,row5,row4,row3,row17⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart37 : Board := ⟨false,row16,row15,row69,row4,row3,row17⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart38 : Board := ⟨false,row16,row15,row32,row4,row3,row17⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart39 : Board := ⟨false,row8,row59,row2,row0,row1,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart40 : Board := ⟨false,row8,row45,row2,row0,row1,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart41 : Board := ⟨false,row8,row58,row5,row4,row3,row28⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart42 : Board := ⟨false,row8,row19,row2,row0,row1,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart43 : Board := ⟨false,row8,row29,row2,row0,row1,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart44 : Board := ⟨false,row11,row45,row2,row0,row1,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart45 : Board := ⟨false,row11,row61,row2,row0,row1,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart46 : Board := ⟨false,row11,row63,row5,row4,row3,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart47 : Board := ⟨false,row11,row20,row2,row0,row1,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart48 : Board := ⟨false,row11,row19,row2,row0,row1,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart49 : Board := ⟨false,row22,row43,row5,row4,row3,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart50 : Board := ⟨false,row34,row2,row5,row4,row3,row11⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart51 : Board := ⟨false,row27,row64,row2,row0,row1,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart52 : Board := ⟨false,row27,row91,row2,row0,row1,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart53 : Board := ⟨false,row27,row65,row2,row0,row1,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart54 : Board := ⟨false,row27,row60,row2,row0,row1,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart55 : Board := ⟨false,row27,row19,row5,row4,row3,row26⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart56 : Board := ⟨false,row30,row20,row5,row4,row3,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart57 : Board := ⟨false,row30,row29,row5,row4,row3,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart58 : Board := ⟨false,row92,row19,row5,row4,row3,row27⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart59 : Board := ⟨false,row3,row37,row13,row14,row7,row18⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart60 : Board := ⟨false,row3,row41,row13,row14,row7,row18⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart61 : Board := ⟨false,row41,row3,row13,row14,row7,row1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart62 : Board := ⟨false,row0,row40,row5,row4,row3,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart63 : Board := ⟨false,row0,row35,row5,row4,row3,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart64 : Board := ⟨false,row0,row4,row13,row14,row7,row33⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart65 : Board := ⟨false,row0,row93,row5,row4,row3,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart66 : Board := ⟨false,row0,row51,row5,row4,row3,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart67 : Board := ⟨false,row0,row15,row21,row4,row3,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart68 : Board := ⟨false,row0,row15,row35,row4,row3,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart69 : Board := ⟨false,row17,row69,row5,row4,row3,row16⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart70 : Board := ⟨false,row17,row31,row5,row4,row3,row16⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart71 : Board := ⟨false,row17,row94,row13,row14,row7,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart72 : Board := ⟨false,row17,row70,row5,row4,row3,row16⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart73 : Board := ⟨false,row17,row68,row5,row4,row3,row16⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart74 : Board := ⟨false,row17,row15,row32,row4,row3,row16⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart75 : Board := ⟨false,row17,row15,row31,row4,row3,row16⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart76 : Board := ⟨false,row23,row66,row13,row14,row7,row16⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart77 : Board := ⟨false,row76,row4,row13,row14,row7,row0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart78 : Board := ⟨false,⟨0,-1,0,0,-2⟩,row6,row2,row0,row1,row77⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart79 : Board := ⟨false,row46,row6,row2,row0,row1,row47⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart80 : Board := ⟨false,⟨0,-1,0,1,-2⟩,row6,row2,row0,row1,row71⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart81 : Board := ⟨false,row71,row6,row2,row0,row1,row44⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart82 : Board := ⟨false,row28,row6,row2,row0,row1,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart83 : Board := ⟨false,row10,row6,row2,row0,row1,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart84 : Board := ⟨false,row26,row6,row2,row0,row1,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart85 : Board := ⟨false,row12,row15,row5,row4,row3,row0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart86 : Board := ⟨false,row16,row15,row5,row4,row3,row17⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart87 : Board := ⟨false,row95,row6,row2,row0,row1,row52⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart88 : Board := ⟨false,row52,row6,row2,row0,row1,row78⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart89 : Board := ⟨false,row36,row15,row5,row4,row3,row6⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart90 : Board := ⟨false,row6,row15,row5,row4,row3,row96⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart91 : Board := ⟨false,row46,row6,row2,row0,row1,row77⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart92 : Board := ⟨false,row53,row6,row2,row0,row1,row47⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart93 : Board := ⟨false,row44,row6,row2,row0,row1,row71⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart94 : Board := ⟨false,row97,row6,row2,row0,row1,row44⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart95 : Board := ⟨false,row8,row6,row2,row0,row1,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart96 : Board := ⟨false,row11,row6,row2,row0,row1,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart97 : Board := ⟨false,row27,row6,row2,row0,row1,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart98 : Board := ⟨false,row0,row15,row5,row4,row3,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart99 : Board := ⟨false,row17,row15,row5,row4,row3,row16⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart100 : Board := ⟨false,row78,row6,row2,row0,row1,row52⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart101 : Board := ⟨false,⟨0,1,-1,0,2⟩,row6,row2,row0,row1,row78⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart102 : Board := ⟨false,row6,row15,row5,row4,row3,row36⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart103 : Board := ⟨false,row96,row15,row5,row4,row3,row6⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart277 : Board := ⟨true,row79,row11,row2,row0,row1,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart278 : Board := ⟨true,row45,row11,row2,row0,row1,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart279 : Board := ⟨true,row72,row22,row2,row0,row1,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart280 : Board := ⟨true,row61,row22,row2,row0,row1,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart281 : Board := ⟨true,row98,row34,row2,row0,row1,row11⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart282 : Board := ⟨true,⟨0,0,-2,0,6⟩,row34,row2,row0,row1,row11⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart283 : Board := ⟨true,⟨0,0,-2,2,1⟩,row30,row2,row0,row1,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart284 : Board := ⟨true,row91,row30,row2,row0,row1,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart285 : Board := ⟨true,row40,row23,row5,row4,row3,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart286 : Board := ⟨true,row84,row23,row5,row4,row3,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart287 : Board := ⟨true,row18,row41,row13,row14,row7,row37⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart288 : Board := ⟨true,row48,⟨0,0,0,0,7⟩,row13,row14,row7,row1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart289 : Board := ⟨true,row39,row7,row5,row4,row3,row18⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart290 : Board := ⟨true,row39,row101,row13,row14,row7,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart291 : Board := ⟨true,row4,row76,row13,row14,row7,row33⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart292 : Board := ⟨true,row57,row7,row5,row4,row3,row18⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart293 : Board := ⟨true,row57,⟨0,0,0,1,5⟩,row13,row14,row7,row16⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart294 : Board := ⟨true,row94,row101,row13,row14,row7,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart295 : Board := ⟨true,row65,row30,row2,row0,row1,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart296 : Board := ⟨true,row55,row30,row2,row0,row1,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart297 : Board := ⟨true,row63,row34,row5,row4,row3,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart298 : Board := ⟨true,row58,row22,row5,row4,row3,row28⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart299 : Board := ⟨true,row43,⟨0,0,-1,0,7⟩,row5,row4,row3,row22⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart300 : Board := ⟨true,row54,⟨0,0,-1,0,6⟩,row5,row4,row3,row11⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart301 : Board := ⟨true,row74,row34,row2,row0,row1,row11⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart302 : Board := ⟨true,row20,row22,row2,row0,row1,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart303 : Board := ⟨true,row20,row34,row2,row0,row1,row11⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart304 : Board := ⟨true,row20,row99,row5,row4,row3,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart305 : Board := ⟨true,row19,row11,row2,row0,row1,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart306 : Board := ⟨true,row19,row22,row2,row0,row1,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart307 : Board := ⟨true,row19,row92,row5,row4,row3,row26⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart308 : Board := ⟨true,row19,⟨0,0,-1,1,5⟩,row5,row4,row3,row27⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart309 : Board := ⟨true,row29,row11,row2,row0,row1,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart310 : Board := ⟨true,row29,row99,row5,row4,row3,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart311 : Board := ⟨true,row82,row7,row5,row4,row3,row18⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart312 : Board := ⟨true,row56,row7,row5,row4,row3,row18⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart313 : Board := ⟨true,row93,row23,row5,row4,row3,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart314 : Board := ⟨true,row51,row23,row5,row4,row3,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart315 : Board := ⟨true,row24,row7,row57,row4,row3,row18⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart316 : Board := ⟨true,row24,row23,row21,row4,row3,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart317 : Board := ⟨true,row24,row23,row35,row4,row3,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart318 : Board := ⟨true,row24,row23,row84,row4,row3,row12⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart345 : Board := ⟨true,row51,row106,row13,row14,row7,row27⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart466 : Board := ⟨true,row47,row6,row2,row0,row1,row36⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart467 : Board := ⟨true,⟨0,-1,0,0,4⟩,row6,row2,row0,row1,row36⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart468 : Board := ⟨true,row97,row6,row2,row0,row1,row36⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart469 : Board := ⟨true,⟨0,-1,0,1,2⟩,row6,row2,row0,row1,row36⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart470 : Board := ⟨true,⟨0,1,1,0,-3⟩,row6,row2,row0,row1,row36⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart471 : Board := ⟨true,row75,row6,row2,row0,row1,row36⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart472 : Board := ⟨true,⟨0,2,0,0,-3⟩,row6,row2,row0,row1,row36⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart473 : Board := ⟨true,row89,row6,row2,row0,row1,row36⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart474 : Board := ⟨true,row38,row11,row2,row0,row1,row10⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart475 : Board := ⟨true,row38,row22,row2,row0,row1,row8⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart476 : Board := ⟨true,row38,row34,row2,row0,row1,row11⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart477 : Board := ⟨true,row38,row30,row2,row0,row1,row9⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart478 : Board := ⟨true,row24,row7,row5,row4,row3,row18⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def chart479 : Board := ⟨true,row24,row23,row5,row4,row3,row12⟩
end ManyTest
end

section
namespace ManyTest
namespace Fast

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem bOr {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem bAnd {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

def joinRuns : List (List Nat) → List Nat
  | [] => []
  | xs :: xss => xs ++ joinRuns xss

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem mem_joinRuns {x : Nat} :
    ∀ {xss : List (List Nat)}, (∃ xs ∈ xss, x ∈ xs) → x ∈ joinRuns xss
  | [], ⟨_, h, _⟩ => by cases h
  | xs :: xss, ⟨ys, hy, hx⟩ => by
    rcases List.mem_cons.mp hy with rfl | h'
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (mem_joinRuns ⟨ys, h', hx⟩)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def mergeNatAux : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
    if x == y then x :: mergeNatAux k xs ys
    else if x < y then x :: mergeNatAux k xs (y :: ys)
    else y :: mergeNatAux k (x :: xs) ys

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem mem_mergeNatAux {z : Nat} :
    ∀ (k : Nat) (xs ys : List Nat), z ∈ xs ∨ z ∈ ys → z ∈ mergeNatAux k xs ys
  | 0, xs, ys, h => List.mem_append.mpr h
  | _ + 1, [], ys, h => h.elim (fun hx => by cases hx) id
  | _ + 1, _ :: _, [], h => h.elim id (fun hy => by cases hy)
  | k + 1, x :: xs, y :: ys, h => by
    unfold mergeNatAux
    by_cases hxy : (x == y) = true
    · rw [if_pos hxy]
      have eq : x = y := beq_iff_eq.mp hxy
      rcases h with hx | hy
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_mergeNatAux k xs ys (Or.inl hx'))
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rw [← eq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_mergeNatAux k xs ys (Or.inr hy'))
    · rw [if_neg hxy]
      by_cases hlt : x < y
      · rw [if_pos hlt]
        rcases h with hx | hy
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (mem_mergeNatAux k xs (y :: ys) (Or.inl hx'))
        · exact List.mem_cons_of_mem _ (mem_mergeNatAux k xs (y :: ys) (Or.inr hy))
      · rw [if_neg hlt]
        rcases h with hx | hy
        · exact List.mem_cons_of_mem _ (mem_mergeNatAux k (x :: xs) ys (Or.inl hx))
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (mem_mergeNatAux k (x :: xs) ys (Or.inr hy'))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def mergeNat (xs ys : List Nat) : List Nat :=
  mergeNatAux (xs.length + ys.length) xs ys

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def mergePairs : List (List Nat) → List (List Nat)
  | a :: b :: rest => mergeNat a b :: mergePairs rest
  | xs => xs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem mem_mergePairs {z : Nat} :
    ∀ {xss : List (List Nat)}, (∃ xs ∈ xss, z ∈ xs) → ∃ ys ∈ mergePairs xss, z ∈ ys
  | [], ⟨_, h, _⟩ => by cases h
  | [a], ⟨xs, h, hz⟩ => ⟨xs, h, hz⟩
  | a :: b :: rest, ⟨xs, h, hz⟩ => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨mergeNat xs b, List.mem_cons_self,
        mem_mergeNatAux _ xs b (Or.inl hz)⟩
    · rcases List.mem_cons.mp h' with rfl | h''
      · exact ⟨mergeNat a xs, List.mem_cons_self,
          mem_mergeNatAux _ a xs (Or.inr hz)⟩
      · obtain ⟨ys, hy, hzy⟩ := mem_mergePairs ⟨xs, h'', hz⟩
        exact ⟨ys, List.mem_cons_of_mem _ hy, hzy⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def sortFromRuns : Nat → List (List Nat) → List Nat
  | _, [] => []
  | _, [xs] => xs
  | 0, xss => joinRuns xss
  | k + 1, xss => sortFromRuns k (mergePairs xss)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem mem_sortFromRuns {z : Nat} :
    ∀ (k : Nat) {xss : List (List Nat)}, (∃ xs ∈ xss, z ∈ xs) → z ∈ sortFromRuns k xss
  | _, [], ⟨_, h, _⟩ => by cases h
  | 0, [xs], ⟨ys, hy, hz⟩ => by
    rcases List.mem_cons.mp hy with rfl | h'
    · exact hz
    · cases h'
  | _ + 1, [xs], ⟨ys, hy, hz⟩ => by
    rcases List.mem_cons.mp hy with rfl | h'
    · exact hz
    · cases h'
  | 0, _ :: _ :: _, h => mem_joinRuns h
  | k + 1, _ :: _ :: _, h => mem_sortFromRuns k (mem_mergePairs h)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def sortDedup (xs : List Nat) : List Nat :=
  sortFromRuns 16 (xs.map fun x => [x])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem mem_sortDedup {z : Nat} {xs : List Nat} (h : z ∈ xs) : z ∈ sortDedup xs :=
  mem_sortFromRuns 16 ⟨[z], List.mem_map.mpr ⟨z, h, rfl⟩, List.mem_cons_self⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem all_of_sub {α : Type} {p : α → Bool} {xs ys : List α}
    (sub : ∀ x, x ∈ xs → x ∈ ys) (h : ys.all p = true) : xs.all p = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (sub x hx)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def isKeyZero (pc : Int) (q : Row) : Bool :=
  q.x == 0 && q.y == 0 && q.z == 0 && q.r == 0 && q.c % pc == 0 && (-q.c) % pc == 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem isKeyZero_sound (u : Board) (q : Row) (h : isKeyZero u.p.c q = true) :
    u.key q = O := by
  unfold isKeyZero at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, hr⟩, hc1⟩, hc2⟩
  simp [Board.key, lead, pivot, pr, hx, hy, hz, hr, hc1, hc2, O]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def viableFast (u : Board) : Bool :=
  if u.ten.any (isKeyZero u.p.c) then false
  else if (Board.gaps u.low u.low).contains u.t then false
  else decide (6 ≤ (u.ten.map u.key).eraseDups.length)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem viableFast_false (u : Board) (h : viableFast u = false) :
    Board.viable u = false := by
  unfold viableFast at h
  by_cases h1 : u.ten.any (isKeyZero u.p.c) = true
  · obtain ⟨q, hq, hz⟩ := List.any_eq_true.mp h1
    have hmem : O ∈ u.ten.map u.key := List.mem_map.mpr ⟨q, hq, isKeyZero_sound u q hz⟩
    simp [Board.viable, hmem]
  · rw [if_neg h1] at h
    by_cases h2 : (Board.gaps u.low u.low).contains u.t = true
    · have ht : u.t ∈ Board.gaps u.low u.low := List.contains_iff_mem.mp h2
      simp [Board.viable, ht]
    · rw [if_neg h2] at h
      simp [Board.viable, Board.mass]
      intro _ _; exact h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def run0Fast (u : Board) : Bool := !viableFast u

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem run0Fast_sound (u : Board) (h : run0Fast u = true) : Board.run 0 u = true := by
  unfold run0Fast at h
  have hv : viableFast u = false := by
    cases hb : viableFast u
    · rfl
    · rw [hb] at h; cases h
  simp [Board.run, viableFast_false u hv]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def slotsFrom (u : Board) (cores : List Nat) : List Nat :=
  (sortDedup (Board.packed cores cores)).filter fun k => u.key (unpack k) != O

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem mem_slotsFrom {u : Board} {k : Nat} (hk : k ∈ u.slots) :
    k ∈ slotsFrom u u.cores := by
  unfold Board.slots at hk
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hk
  exact List.mem_filter.mpr ⟨mem_sortDedup (List.mem_eraseDups.mp h1), h2⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def targetsFrom (u : Board) (shots slots : List Nat) : List Row :=
  ((slots.filter fun k => 3 ≤ shots.count k).map unpack).filter fun q => Board.apart q u.t

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem mem_targetsFrom {u : Board} {q : Row} (hq : q ∈ u.targets) :
    q ∈ targetsFrom u u.shots (slotsFrom u u.cores) := by
  unfold Board.targets at hq
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h1
  obtain ⟨hk1, hk2⟩ := List.mem_filter.mp hk
  exact List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨mem_slotsFrom hk1, hk2⟩, rfl⟩, h2⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def closeFrom (u : Board) (shots slots : List Nat) (next : Row → Bool) : Bool :=
  let L := targetsFrom u shots slots
  L.all fun x => L.all fun y =>
    !Board.apart x y || L.all fun z =>
      !Board.apart x z || !Board.apart y z ||
        let q := u.t + x + y + z - (u.b - u.a)
        if q == O then u.exception [u.t, x, y, z]
        else next q

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem closeFrom_sound {u : Board} {next1 next2 : Row → Bool}
    (hn : ∀ q, next1 q = true → next2 q = true)
    (h : closeFrom u u.shots (slotsFrom u u.cores) next1 = true) :
    u.close next2 = true := by
  unfold closeFrom at h
  unfold Board.close
  apply List.all_eq_true.mpr; intro x hx
  have h1 := List.all_eq_true.mp h x (mem_targetsFrom hx)
  apply List.all_eq_true.mpr; intro y hy
  have h2 := List.all_eq_true.mp h1 y (mem_targetsFrom hy)
  rcases bOr.mp h2 with hxy | h2'
  · exact bOr.mpr (Or.inl hxy)
  · refine bOr.mpr (Or.inr ?_)
    apply List.all_eq_true.mpr; intro z hz
    have h3 := List.all_eq_true.mp h2' z (mem_targetsFrom hz)
    rcases bOr.mp h3 with hxyz | h3'
    · exact bOr.mpr (Or.inl hxyz)
    · refine bOr.mpr (Or.inr ?_)
      let q := u.t + x + y + z - (u.b - u.a)
      change (if (q == O) = true then u.exception [u.t, x, y, z] else next1 q) = true at h3'
      change (if (q == O) = true then u.exception [u.t, x, y, z] else next2 q) = true
      by_cases hq : (q == O) = true
      · rw [if_pos hq] at h3' ⊢; exact h3'
      · rw [if_neg hq] at h3' ⊢; exact hn q h3'

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def spreadFrom (shots slots : List Nat) : List Nat :=
  let js := sortDedup shots
  let rs := slots.filter fun k => shots.count k < 3
  sortDedup (rs.flatMap fun x => js.map fun y => centre + (max x y - min x y))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem mem_spreadFrom {u : Board} {k : Nat} (hk : k ∈ u.spread) :
    k ∈ spreadFrom u.shots (slotsFrom u u.cores) := by
  unfold Board.spread at hk
  have hk' := List.mem_eraseDups.mp hk
  obtain ⟨x, hx, hk''⟩ := List.mem_flatMap.mp hk'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk''
  obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
  apply mem_sortDedup
  refine List.mem_flatMap.mpr ⟨x, List.mem_filter.mpr ⟨mem_slotsFrom hx1, hx2⟩, ?_⟩
  exact List.mem_map.mpr ⟨y, mem_sortDedup (List.mem_eraseDups.mp hy), rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def run1Fast (u : Board) : Bool :=
  if !viableFast u then true
  else
    let next := fun q => lead q == 0 || run0Fast (u.step q)
    if u.rich u.t && u.tight then
      let cores := u.cores
      let shots := Board.packed (pack u.a :: cores) (pack u.b :: cores)
      let slots := slotsFrom u cores
      closeFrom u shots slots next &&
        (u.grid || (spreadFrom shots slots).all fun k => next (unpack k))
    else u.extras next

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem extras_mono {u : Board} {next1 next2 : Row → Bool}
    (hn : ∀ q, next1 q = true → next2 q = true)
    (h : u.extras next1 = true) : u.extras next2 = true := by
  unfold Board.extras at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hrt
    rw [if_pos hrt]
    obtain ⟨hf, hm⟩ := bAnd.mp h
    refine bAnd.mpr ⟨?_, ?_⟩
    · unfold Board.finish at hf ⊢
      apply List.all_eq_true.mpr; intro x hx
      have h1 := List.all_eq_true.mp hf x hx
      apply List.all_eq_true.mpr; intro y hy
      have h2 := List.all_eq_true.mp h1 y hy
      rcases bOr.mp h2 with hxy | h2'
      · exact bOr.mpr (Or.inl hxy)
      · refine bOr.mpr (Or.inr ?_)
        apply List.all_eq_true.mpr; intro z hz
        have h3 := List.all_eq_true.mp h2' z hz
        rcases bOr.mp h3 with hxyz | h3'
        · exact bOr.mpr (Or.inl hxyz)
        · refine bOr.mpr (Or.inr ?_)
          let q := u.t + x + y + z - (u.b - u.a)
          change (if (q == O) = true then u.exception [u.t, x, y, z] else next1 q) = true at h3'
          change (if (q == O) = true then u.exception [u.t, x, y, z] else next2 q) = true
          by_cases hq : (q == O) = true
          · rw [if_pos hq] at h3' ⊢; exact h3'
          · rw [if_neg hq] at h3' ⊢; exact hn q h3'
    · apply List.all_eq_true.mpr; intro r hr
      have h1 := List.all_eq_true.mp hm r hr
      rcases bOr.mp h1 with hrr | h1'
      · exact bOr.mpr (Or.inl hrr)
      · exact bOr.mpr (Or.inr (List.all_eq_true.mpr fun j hj =>
          hn _ (List.all_eq_true.mp h1' j hj)))
  · rename_i hrt
    rw [if_neg hrt]
    exact List.all_eq_true.mpr fun j hj => hn _ (List.all_eq_true.mp h j hj)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem run1Fast_sound (u : Board) (h : run1Fast u = true) : Board.run 1 u = true := by
  unfold run1Fast at h
  by_cases hv : (!viableFast u) = true
  · have hvf : viableFast u = false := by
      cases hb : viableFast u
      · rfl
      · rw [hb] at hv; cases hv
    simp [Board.run, viableFast_false u hvf]
  · rw [if_neg hv] at h
    have hn : ∀ q, (lead q == 0 || run0Fast (u.step q)) = true →
        (lead q == 0 || Board.run 0 (u.step q)) = true := fun q hq => by
      rcases bOr.mp hq with h1 | h2
      · exact bOr.mpr (Or.inl h1)
      · exact bOr.mpr (Or.inr (run0Fast_sound _ h2))
    rw [Board.run]
    apply bOr.mpr; right
    dsimp only
    by_cases hrt : (u.rich u.t && u.tight) = true
    · rw [if_pos hrt] at h ⊢
      obtain ⟨hc, hsp⟩ := bAnd.mp h
      refine bAnd.mpr ⟨closeFrom_sound hn hc, ?_⟩
      rcases bOr.mp hsp with hg | ha
      · exact bOr.mpr (Or.inl hg)
      · exact bOr.mpr (Or.inr (all_of_sub (fun k hk => mem_spreadFrom hk)
          (List.all_eq_true.mpr fun k hk => hn _ (List.all_eq_true.mp ha k hk))))
    · rw [if_neg hrt] at h ⊢
      exact extras_mono hn h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def run2Fast (u : Board) : Bool :=
  if !viableFast u then true
  else
    let next := fun q => lead q == 0 || run1Fast (u.step q)
    if u.rich u.t && u.tight then
      let cores := u.cores
      let shots := Board.packed (pack u.a :: cores) (pack u.b :: cores)
      let slots := slotsFrom u cores
      closeFrom u shots slots next &&
        (u.grid || (spreadFrom shots slots).all fun k => next (unpack k))
    else u.extras next

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem run2Fast_sound {u : Board} (h : run2Fast u = true) : Board.run 2 u = true := by
  unfold run2Fast at h
  by_cases hv : (!viableFast u) = true
  · have hvf : viableFast u = false := by
      cases hb : viableFast u
      · rfl
      · rw [hb] at hv; cases hv
    simp [Board.run, viableFast_false u hvf]
  · rw [if_neg hv] at h
    have hn : ∀ q, (lead q == 0 || run1Fast (u.step q)) = true →
        (lead q == 0 || Board.run 1 (u.step q)) = true := fun q hq => by
      rcases bOr.mp hq with h1 | h2
      · exact bOr.mpr (Or.inl h1)
      · exact bOr.mpr (Or.inr (run1Fast_sound _ h2))
    rw [Board.run]
    apply bOr.mpr; right
    dsimp only
    by_cases hrt : (u.rich u.t && u.tight) = true
    · rw [if_pos hrt] at h ⊢
      obtain ⟨hc, hsp⟩ := bAnd.mp h
      refine bAnd.mpr ⟨closeFrom_sound hn hc, ?_⟩
      rcases bOr.mp hsp with hg | ha
      · exact bOr.mpr (Or.inl hg)
      · exact bOr.mpr (Or.inr (all_of_sub (fun k hk => mem_spreadFrom hk)
          (List.all_eq_true.mpr fun k hk => hn _ (List.all_eq_true.mp ha k hk))))
    · rw [if_neg hrt] at h ⊢
      exact extras_mono hn h

end Fast
end ManyTest
end

section
namespace ManyTest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def next1 (u : Board) (q : Row) : Bool :=
  lead q == 0 || Board.run 1 (u.step q)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def job (u : Board) (k : Nat) : Bool := next1 u (unpack k)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def ready (u : Board) : Bool := (u.rich u.t && u.tight) && u.close (next1 u)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem finish (u : Board) (hc : ready u=true)
    (all : u.spread.all (job u)=true) : Board.run 2 u=true := by
  unfold ready at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨h1,h2⟩ := hc
  rw [Board.run]
  rw [Bool.or_eq_true]
  right
  change (if u.rich u.t && u.tight then
    u.close (next1 u) && (u.grid || u.spread.all (job u))
    else u.extras (next1 u)) = true
  simp only [h1,if_true,h2,all,Bool.or_true,Bool.and_true]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q0r0 : List Board := [chart0,chart1,chart17,chart20,chart21,chart25,chart32]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q0r1 : List Board := [chart4,chart9,chart18,chart22,chart26,chart33]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q0r2 : List Board := [chart5,chart10,chart12,chart13,chart23,chart27]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q0r3 : List Board := [chart6,chart11,chart14,chart19,chart24,chart34]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q0r4 : List Board := [chart2,chart3,chart5,chart6,chart30,chart37]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q0r5 : List Board := [chart7,chart8,chart10,chart11,chart31,chart38]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q0r6 : List Board := [chart15,chart16,chart17,chart18]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q0r7 : List Board := [chart25,chart26,chart28,chart29,chart30,chart31]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q0r8 : List Board := [chart32,chart33,chart35,chart36,chart37,chart38]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q0r9 : List Board := [chart0,chart4,chart12,chart14,chart29,chart36]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q0r10 : List Board := [chart1,chart9,chart13,chart19,chart28,chart35]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q0r11 : List Board := [chart3,chart8,chart16,chart20,chart22,chart23,chart24]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q0r12 : List Board := [chart2,chart7,chart15,chart21,chart27,chart34]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q0 : List Board := [chart78,chart79,chart80,chart81,chart82,chart83,chart84,chart85,chart86,chart87,chart88,chart89,chart90]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q1r0 : List Board := [chart41,chart46,chart53,chart59,chart62,chart69]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q1r1 : List Board := [chart49,chart50,chart54,chart60,chart61,chart63,chart70]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q1r2 : List Board := [chart42,chart47,chart55,chart56,chart64,chart76]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q1r3 : List Board := [chart43,chart48,chart57,chart58,chart71,chart77]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q1r4 : List Board := [chart39,chart40,chart42,chart43,chart67,chart74]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q1r5 : List Board := [chart44,chart45,chart47,chart48,chart68,chart75]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q1r6 : List Board := [chart51,chart52,chart53,chart54]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q1r7 : List Board := [chart62,chart63,chart65,chart66,chart67,chart68]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q1r8 : List Board := [chart69,chart70,chart72,chart73,chart74,chart75]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q1r9 : List Board := [chart41,chart49,chart55,chart57,chart66,chart73]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q1r10 : List Board := [chart46,chart50,chart56,chart58,chart65,chart72]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q1r11 : List Board := [chart40,chart45,chart52,chart60,chart64,chart71]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q1r12 : List Board := [chart39,chart44,chart51,chart59,chart61,chart76,chart77]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool2q1 : List Board := [chart91,chart92,chart93,chart94,chart95,chart96,chart97,chart98,chart99,chart100,chart101,chart102,chart103]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool3q4r0 : List Board := [chart285,chart287,chart295,chart297,chart298]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool3q4r1 : List Board := [chart286,chart288,chart296,chart299,chart300]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool3q4r2 : List Board := [chart289,chart290,chart291,chart301,chart302,chart304,chart305,chart307]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool3q4r3 : List Board := [chart292,chart293,chart294,chart303,chart306,chart308,chart309,chart310]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool3q4r4 : List Board := [chart297,chart299,chart304,chart308,chart311,chart313]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool3q4r5 : List Board := [chart298,chart300,chart307,chart310,chart312,chart314]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool3q4r6 : List Board := [chart277,chart279,chart281,chart283,chart287,chart288,chart290,chart293]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool3q4r7 : List Board := [chart278,chart280,chart282,chart284,chart291,chart294]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool3q4r8 : List Board := [chart277,chart278,chart305,chart309,chart316]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool3q4r9 : List Board := [chart279,chart280,chart302,chart306,chart317]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool3q4r10 : List Board := [chart281,chart282,chart301,chart303,chart318]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool3q4r11 : List Board := [chart283,chart284,chart295,chart296,chart315]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool3q4r12 : List Board := [chart289,chart292,chart311,chart312,chart315]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool3q4r13 : List Board := [chart285,chart286,chart313,chart314,chart316,chart317,chart318]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def pool3q4 : List Board := [chart466,chart467,chart468,chart469,chart470,chart471,chart472,chart473,chart474,chart475,chart476,chart477,chart478,chart479]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n0_0 : Board.run 2 chart0 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n0_1 : Board.run 2 chart1 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n0_2 : Board.run 2 chart2 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n0_3 : Board.run 2 chart3 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n0_4 : Board.run 2 chart4 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n5_0 : Board.run 2 chart5 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n5_1 : Board.run 2 chart6 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n5_2 : Board.run 2 chart7 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n5_3 : Board.run 2 chart8 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n5_4 : Board.run 2 chart9 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n10_0 : Board.run 2 chart10 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n10_1 : Board.run 2 chart11 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n10_2 : Board.run 2 chart12 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n10_3 : Board.run 2 chart13 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n10_4 : Board.run 2 chart14 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n15_0 : Board.run 2 chart15 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n15_1 : Board.run 2 chart16 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n15_2 : Board.run 2 chart17 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n15_3 : Board.run 2 chart18 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n15_4 : Board.run 2 chart19 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n20_0 : Board.run 2 chart20 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n20_1 : Board.run 2 chart21 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n20_2 : Board.run 2 chart22 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n20_3 : Board.run 2 chart23 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n20_4 : Board.run 2 chart24 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n25_0 : Board.run 2 chart25 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n25_1 : Board.run 2 chart26 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n25_2 : Board.run 2 chart27 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n25_3 : Board.run 2 chart28 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n25_4 : Board.run 2 chart29 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n30_0 : Board.run 2 chart30 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n30_1 : Board.run 2 chart31 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n30_2 : Board.run 2 chart32 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n30_3 : Board.run 2 chart33 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n30_4 : Board.run 2 chart34 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n35_0 : Board.run 2 chart35 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n35_1 : Board.run 2 chart36 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n35_2 : Board.run 2 chart37 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n35_3 : Board.run 2 chart38 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n35_4 : Board.run 2 chart39 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n40_0 : Board.run 2 chart40 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n40_1 : Board.run 2 chart41 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n40_2 : Board.run 2 chart42 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n40_3 : Board.run 2 chart43 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n40_4 : Board.run 2 chart44 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n45_0 : Board.run 2 chart45 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n45_1 : Board.run 2 chart46 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n45_2 : Board.run 2 chart47 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n45_3 : Board.run 2 chart48 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n45_4 : Board.run 2 chart49 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n50_0 : Board.run 2 chart50 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n50_1 : Board.run 2 chart51 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n50_2 : Board.run 2 chart52 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n50_3 : Board.run 2 chart53 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n50_4 : Board.run 2 chart54 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n55_0 : Board.run 2 chart55 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n55_1 : Board.run 2 chart56 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n55_2 : Board.run 2 chart57 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n55_3 : Board.run 2 chart58 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n55_4 : Board.run 2 chart59 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n60_0 : Board.run 2 chart60 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n60_1 : Board.run 2 chart61 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n60_2 : Board.run 2 chart62 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n60_3 : Board.run 2 chart63 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n60_4 : Board.run 2 chart64 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n65_0 : Board.run 2 chart65 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n65_1 : Board.run 2 chart66 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n65_2 : Board.run 2 chart67 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n65_3 : Board.run 2 chart68 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n65_4 : Board.run 2 chart69 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n70_0 : Board.run 2 chart70 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n70_1 : Board.run 2 chart71 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n70_2 : Board.run 2 chart72 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n70_3 : Board.run 2 chart73 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n70_4 : Board.run 2 chart74 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n75_0 : Board.run 2 chart75 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n75_1 : Board.run 2 chart76 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet2n75_2 : Board.run 2 chart77 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n170_3 : Board.run 2 chart277 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n170_4 : Board.run 2 chart278 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n175_0 : Board.run 2 chart279 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n175_1 : Board.run 2 chart280 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n175_2 : Board.run 2 chart281 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n175_3 : Board.run 2 chart282 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n175_4 : Board.run 2 chart283 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n180_0 : Board.run 2 chart284 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n180_1 : Board.run 2 chart285 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n180_2 : Board.run 2 chart286 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n180_3 : Board.run 2 chart287 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n180_4 : Board.run 2 chart288 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n185_0 : Board.run 2 chart289 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n185_1 : Board.run 2 chart290 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n185_2 : Board.run 2 chart291 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n185_3 : Board.run 2 chart292 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n185_4 : Board.run 2 chart293 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n190_0 : Board.run 2 chart294 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n190_1 : Board.run 2 chart295 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n190_2 : Board.run 2 chart296 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n190_3 : Board.run 2 chart297 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n190_4 : Board.run 2 chart298 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n195_0 : Board.run 2 chart299 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n195_1 : Board.run 2 chart300 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n195_2 : Board.run 2 chart301 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n195_3 : Board.run 2 chart302 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n195_4 : Board.run 2 chart303 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n200_0 : Board.run 2 chart304 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n200_1 : Board.run 2 chart305 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n200_2 : Board.run 2 chart306 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n200_3 : Board.run 2 chart307 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n200_4 : Board.run 2 chart308 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n205_0 : Board.run 2 chart309 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n205_1 : Board.run 2 chart310 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n205_2 : Board.run 2 chart311 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n205_3 : Board.run 2 chart312 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n205_4 : Board.run 2 chart313 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n210_0 : Board.run 2 chart314 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n210_1 : Board.run 2 chart315 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n210_2 : Board.run 2 chart316 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n210_3 : Board.run 2 chart317 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n210_4 : Board.run 2 chart318 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packet3n240_1 : Board.run 2 chart345 = true := Fast.run2Fast_sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q0r0 : Board.enter pool2q0r0 1 chart78 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q0r1 : Board.enter pool2q0r1 1 chart79 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q0r2 : Board.enter pool2q0r2 1 chart80 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q0r3 : Board.enter pool2q0r3 1 chart81 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q0r4 : Board.enter pool2q0r4 1 chart82 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q0r5 : Board.enter pool2q0r5 1 chart83 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q0r6 : Board.enter pool2q0r6 1 chart84 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q0r7 : Board.enter pool2q0r7 1 chart85 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q0r8 : Board.enter pool2q0r8 1 chart86 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q0r9 : Board.enter pool2q0r9 1 chart87 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q0r10 : Board.enter pool2q0r10 1 chart88 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q0r11 : Board.enter pool2q0r11 1 chart89 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q0r12 : Board.enter pool2q0r12 1 chart90 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q0 : Board.enter pool2q0 1 (base false ⟨1,0,0,0,1⟩) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q1r0 : Board.enter pool2q1r0 1 chart91 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q1r1 : Board.enter pool2q1r1 1 chart92 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q1r2 : Board.enter pool2q1r2 1 chart93 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q1r3 : Board.enter pool2q1r3 1 chart94 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q1r4 : Board.enter pool2q1r4 1 chart95 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q1r5 : Board.enter pool2q1r5 1 chart96 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q1r6 : Board.enter pool2q1r6 1 chart97 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q1r7 : Board.enter pool2q1r7 1 chart98 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q1r8 : Board.enter pool2q1r8 1 chart99 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q1r9 : Board.enter pool2q1r9 1 chart100 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q1r10 : Board.enter pool2q1r10 1 chart101 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q1r11 : Board.enter pool2q1r11 1 chart102 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q1r12 : Board.enter pool2q1r12 1 chart103 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter2q1 : Board.enter pool2q1 1 (base false ⟨1,0,0,0,-1⟩) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter3q4r0 : Board.enter pool3q4r0 1 chart466 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter3q4r1 : Board.enter pool3q4r1 1 chart467 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter3q4r2 : Board.enter pool3q4r2 1 chart468 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter3q4r3 : Board.enter pool3q4r3 1 chart469 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter3q4r4 : Board.enter pool3q4r4 1 chart470 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter3q4r5 : Board.enter pool3q4r5 1 chart471 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter3q4r6 : Board.enter pool3q4r6 1 chart472 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter3q4r7 : Board.enter pool3q4r7 1 chart473 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter3q4r8 : Board.enter pool3q4r8 1 chart474 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter3q4r9 : Board.enter pool3q4r9 1 chart475 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter3q4r10 : Board.enter pool3q4r10 1 chart476 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter3q4r11 : Board.enter pool3q4r11 1 chart477 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter3q4r12 : Board.enter pool3q4r12 1 chart478 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter3q4r13 : Board.enter pool3q4r13 1 chart479 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter3q4 : Board.enter pool3q4 1 (base true row36) = true := by decide +kernel
end ManyTest
end

section
namespace ManyTest.Tree
variable {Covered : Board → Prop}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def Book (Covered : Board → Prop) (L : List Board) : Prop := ∀ u ∈ L, Covered u
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem emptyBook : Book Covered [] := by intro _ h; contradiction
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem consBook {u : Board} {L : List Board} (c : Covered u) (r : Book Covered L) :
    Book Covered (u::L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact c
  exact r x h
variable (checked : ∀ {u : Board}, Board.run 2 u = true → Covered u)
variable (enter : ∀ {pool : List Board}, Book Covered pool →
  ∀ {u : Board} {n : Nat}, Board.enter pool n u = true → Covered u)
include checked enter
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem holds2q0 : Covered (base false ⟨1,0,0,0,1⟩) :=
  enter (consBook (enter (consBook (checked packet2n0_0) (consBook (checked packet2n0_1) (consBook (checked packet2n15_2) (consBook (checked packet2n20_0) (consBook (checked packet2n20_1) (consBook (checked packet2n25_0) (consBook (checked packet2n30_2) emptyBook))))))) enter2q0r0) (consBook (enter (consBook (checked packet2n0_4) (consBook (checked packet2n5_4) (consBook (checked packet2n15_3) (consBook (checked packet2n20_2) (consBook (checked packet2n25_1) (consBook (checked packet2n30_3) emptyBook)))))) enter2q0r1) (consBook (enter (consBook (checked packet2n5_0) (consBook (checked packet2n10_0) (consBook (checked packet2n10_2) (consBook (checked packet2n10_3) (consBook (checked packet2n20_3) (consBook (checked packet2n25_2) emptyBook)))))) enter2q0r2) (consBook (enter (consBook (checked packet2n5_1) (consBook (checked packet2n10_1) (consBook (checked packet2n10_4) (consBook (checked packet2n15_4) (consBook (checked packet2n20_4) (consBook (checked packet2n30_4) emptyBook)))))) enter2q0r3) (consBook (enter (consBook (checked packet2n0_2) (consBook (checked packet2n0_3) (consBook (checked packet2n5_0) (consBook (checked packet2n5_1) (consBook (checked packet2n30_0) (consBook (checked packet2n35_2) emptyBook)))))) enter2q0r4) (consBook (enter (consBook (checked packet2n5_2) (consBook (checked packet2n5_3) (consBook (checked packet2n10_0) (consBook (checked packet2n10_1) (consBook (checked packet2n30_1) (consBook (checked packet2n35_3) emptyBook)))))) enter2q0r5) (consBook (enter (consBook (checked packet2n15_0) (consBook (checked packet2n15_1) (consBook (checked packet2n15_2) (consBook (checked packet2n15_3) emptyBook)))) enter2q0r6) (consBook (enter (consBook (checked packet2n25_0) (consBook (checked packet2n25_1) (consBook (checked packet2n25_3) (consBook (checked packet2n25_4) (consBook (checked packet2n30_0) (consBook (checked packet2n30_1) emptyBook)))))) enter2q0r7) (consBook (enter (consBook (checked packet2n30_2) (consBook (checked packet2n30_3) (consBook (checked packet2n35_0) (consBook (checked packet2n35_1) (consBook (checked packet2n35_2) (consBook (checked packet2n35_3) emptyBook)))))) enter2q0r8) (consBook (enter (consBook (checked packet2n0_0) (consBook (checked packet2n0_4) (consBook (checked packet2n10_2) (consBook (checked packet2n10_4) (consBook (checked packet2n25_4) (consBook (checked packet2n35_1) emptyBook)))))) enter2q0r9) (consBook (enter (consBook (checked packet2n0_1) (consBook (checked packet2n5_4) (consBook (checked packet2n10_3) (consBook (checked packet2n15_4) (consBook (checked packet2n25_3) (consBook (checked packet2n35_0) emptyBook)))))) enter2q0r10) (consBook (enter (consBook (checked packet2n0_3) (consBook (checked packet2n5_3) (consBook (checked packet2n15_1) (consBook (checked packet2n20_0) (consBook (checked packet2n20_2) (consBook (checked packet2n20_3) (consBook (checked packet2n20_4) emptyBook))))))) enter2q0r11) (consBook (enter (consBook (checked packet2n0_2) (consBook (checked packet2n5_2) (consBook (checked packet2n15_0) (consBook (checked packet2n20_1) (consBook (checked packet2n25_2) (consBook (checked packet2n30_4) emptyBook)))))) enter2q0r12) emptyBook))))))))))))) enter2q0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem holds2q1 : Covered (base false ⟨1,0,0,0,-1⟩) :=
  enter (consBook (enter (consBook (checked packet2n40_1) (consBook (checked packet2n45_1) (consBook (checked packet2n50_3) (consBook (checked packet2n55_4) (consBook (checked packet2n60_2) (consBook (checked packet2n65_4) emptyBook)))))) enter2q1r0) (consBook (enter (consBook (checked packet2n45_4) (consBook (checked packet2n50_0) (consBook (checked packet2n50_4) (consBook (checked packet2n60_0) (consBook (checked packet2n60_1) (consBook (checked packet2n60_3) (consBook (checked packet2n70_0) emptyBook))))))) enter2q1r1) (consBook (enter (consBook (checked packet2n40_2) (consBook (checked packet2n45_2) (consBook (checked packet2n55_0) (consBook (checked packet2n55_1) (consBook (checked packet2n60_4) (consBook (checked packet2n75_1) emptyBook)))))) enter2q1r2) (consBook (enter (consBook (checked packet2n40_3) (consBook (checked packet2n45_3) (consBook (checked packet2n55_2) (consBook (checked packet2n55_3) (consBook (checked packet2n70_1) (consBook (checked packet2n75_2) emptyBook)))))) enter2q1r3) (consBook (enter (consBook (checked packet2n35_4) (consBook (checked packet2n40_0) (consBook (checked packet2n40_2) (consBook (checked packet2n40_3) (consBook (checked packet2n65_2) (consBook (checked packet2n70_4) emptyBook)))))) enter2q1r4) (consBook (enter (consBook (checked packet2n40_4) (consBook (checked packet2n45_0) (consBook (checked packet2n45_2) (consBook (checked packet2n45_3) (consBook (checked packet2n65_3) (consBook (checked packet2n75_0) emptyBook)))))) enter2q1r5) (consBook (enter (consBook (checked packet2n50_1) (consBook (checked packet2n50_2) (consBook (checked packet2n50_3) (consBook (checked packet2n50_4) emptyBook)))) enter2q1r6) (consBook (enter (consBook (checked packet2n60_2) (consBook (checked packet2n60_3) (consBook (checked packet2n65_0) (consBook (checked packet2n65_1) (consBook (checked packet2n65_2) (consBook (checked packet2n65_3) emptyBook)))))) enter2q1r7) (consBook (enter (consBook (checked packet2n65_4) (consBook (checked packet2n70_0) (consBook (checked packet2n70_2) (consBook (checked packet2n70_3) (consBook (checked packet2n70_4) (consBook (checked packet2n75_0) emptyBook)))))) enter2q1r8) (consBook (enter (consBook (checked packet2n40_1) (consBook (checked packet2n45_4) (consBook (checked packet2n55_0) (consBook (checked packet2n55_2) (consBook (checked packet2n65_1) (consBook (checked packet2n70_3) emptyBook)))))) enter2q1r9) (consBook (enter (consBook (checked packet2n45_1) (consBook (checked packet2n50_0) (consBook (checked packet2n55_1) (consBook (checked packet2n55_3) (consBook (checked packet2n65_0) (consBook (checked packet2n70_2) emptyBook)))))) enter2q1r10) (consBook (enter (consBook (checked packet2n40_0) (consBook (checked packet2n45_0) (consBook (checked packet2n50_2) (consBook (checked packet2n60_0) (consBook (checked packet2n60_4) (consBook (checked packet2n70_1) emptyBook)))))) enter2q1r11) (consBook (enter (consBook (checked packet2n35_4) (consBook (checked packet2n40_4) (consBook (checked packet2n50_1) (consBook (checked packet2n55_4) (consBook (checked packet2n60_1) (consBook (checked packet2n75_1) (consBook (checked packet2n75_2) emptyBook))))))) enter2q1r12) emptyBook))))))))))))) enter2q1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem holds3q4 : Covered (base true ⟨0,1,0,0,-2⟩) :=
  enter (consBook (enter (consBook (checked packet3n180_1) (consBook (checked packet3n180_3) (consBook (checked packet3n190_1) (consBook (checked packet3n190_3) (consBook (checked packet3n190_4) emptyBook))))) enter3q4r0) (consBook (enter (consBook (checked packet3n180_2) (consBook (checked packet3n180_4) (consBook (checked packet3n190_2) (consBook (checked packet3n195_0) (consBook (checked packet3n195_1) emptyBook))))) enter3q4r1) (consBook (enter (consBook (checked packet3n185_0) (consBook (checked packet3n185_1) (consBook (checked packet3n185_2) (consBook (checked packet3n195_2) (consBook (checked packet3n195_3) (consBook (checked packet3n200_0) (consBook (checked packet3n200_1) (consBook (checked packet3n200_3) emptyBook)))))))) enter3q4r2) (consBook (enter (consBook (checked packet3n185_3) (consBook (checked packet3n185_4) (consBook (checked packet3n190_0) (consBook (checked packet3n195_4) (consBook (checked packet3n200_2) (consBook (checked packet3n200_4) (consBook (checked packet3n205_0) (consBook (checked packet3n205_1) emptyBook)))))))) enter3q4r3) (consBook (enter (consBook (checked packet3n190_3) (consBook (checked packet3n195_0) (consBook (checked packet3n200_0) (consBook (checked packet3n200_4) (consBook (checked packet3n205_2) (consBook (checked packet3n205_4) emptyBook)))))) enter3q4r4) (consBook (enter (consBook (checked packet3n190_4) (consBook (checked packet3n195_1) (consBook (checked packet3n200_3) (consBook (checked packet3n205_1) (consBook (checked packet3n205_3) (consBook (checked packet3n210_0) emptyBook)))))) enter3q4r5) (consBook (enter (consBook (checked packet3n170_3) (consBook (checked packet3n175_0) (consBook (checked packet3n175_2) (consBook (checked packet3n175_4) (consBook (checked packet3n180_3) (consBook (checked packet3n180_4) (consBook (checked packet3n185_1) (consBook (checked packet3n185_4) emptyBook)))))))) enter3q4r6) (consBook (enter (consBook (checked packet3n170_4) (consBook (checked packet3n175_1) (consBook (checked packet3n175_3) (consBook (checked packet3n180_0) (consBook (checked packet3n185_2) (consBook (checked packet3n190_0) emptyBook)))))) enter3q4r7) (consBook (enter (consBook (checked packet3n170_3) (consBook (checked packet3n170_4) (consBook (checked packet3n200_1) (consBook (checked packet3n205_0) (consBook (checked packet3n210_2) emptyBook))))) enter3q4r8) (consBook (enter (consBook (checked packet3n175_0) (consBook (checked packet3n175_1) (consBook (checked packet3n195_3) (consBook (checked packet3n200_2) (consBook (checked packet3n210_3) emptyBook))))) enter3q4r9) (consBook (enter (consBook (checked packet3n175_2) (consBook (checked packet3n175_3) (consBook (checked packet3n195_2) (consBook (checked packet3n195_4) (consBook (checked packet3n210_4) emptyBook))))) enter3q4r10) (consBook (enter (consBook (checked packet3n175_4) (consBook (checked packet3n180_0) (consBook (checked packet3n190_1) (consBook (checked packet3n190_2) (consBook (checked packet3n210_1) emptyBook))))) enter3q4r11) (consBook (enter (consBook (checked packet3n185_0) (consBook (checked packet3n185_3) (consBook (checked packet3n205_2) (consBook (checked packet3n205_3) (consBook (checked packet3n210_1) emptyBook))))) enter3q4r12) (consBook (enter (consBook (checked packet3n180_1) (consBook (checked packet3n180_2) (consBook (checked packet3n205_4) (consBook (checked packet3n210_0) (consBook (checked packet3n210_2) (consBook (checked packet3n210_3) (consBook (checked packet3n210_4) emptyBook))))))) enter3q4r13) emptyBook)))))))))))))) enter3q4
end ManyTest.Tree
end

section
namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def small (A B : Finset ℝ) : Finset ℝ :=
  ((B ×ˢ A).image fun t => t.1 - t.2).filter fun d => 0 < d ∧ d ≤ 2

end
end OMA.S_g_gasca_maeztu_7.Audit
end

section
namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical
noncomputable section

variable {A : Finset ℝ} {x : ℝ}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def res (x : ℝ) (a : ℝ) : AddCircle x := a

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem short_unique (xl : 4 ≤ x) {d e : ℝ}
    (d0 : 0 < d) (d2 : d ≤ 2) (e0 : 0 < e) (e2 : e ≤ 2)
    (h : res x d = res x e ∨ res x d = -res x e) : d = e := by
  let _ : Fact (0 < x) := ⟨by linarith⟩
  have eq {a b : ℝ} (ha : 0 < a) (ax : a ≤ x) (hb : 0 < b) (bx : b ≤ x)
      (t : res x a = res x b) : a = b :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := x) (a := (0 : ℝ))
      (x := a) (y := b) ⟨ha,by linarith⟩ ⟨hb,by linarith⟩).mp t
  rcases h with h|h
  · exact eq d0 (by linarith) e0 (by linarith) h
  have t : res x (d+e) = res x x := by
    change res x d + res x e = (x : AddCircle x)
    rw [h,neg_add_cancel,AddCircle.coe_period]
  have : d+e = x := eq (by linarith) (by linarith) (by linarith) le_rfl t
  linarith
end
end OMA.S_g_gasca_maeztu_7.Audit
end

section
namespace ManyTest
open Finset OMA.S_g_gasca_maeztu_7.Audit
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
structure M where
  triple : Bool
  v : ℝ
  w : ℝ
  a : ℝ
  b : ℝ
  p : ℝ
  t : ℝ

namespace M
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def core (m : M) : List ℝ :=
  if m.triple then [0,m.p,m.p+m.p,m.v,m.v+m.p,m.w]
  else [0,m.p,m.v,m.v+m.p,m.w,m.w+m.p]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def low (m : M) : List ℝ :=
  if m.triple then [0,m.p,m.v] else [0,m.v,m.w]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def gaps (s t : List ℝ) : List ℝ := s.flatMap fun a => t.map fun b => b-a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def arrows (m : M) : List ℝ := gaps (m.a :: m.core) (m.b :: m.core)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def nine (m : M) : List ℝ :=
  [m.v,m.w,m.w-m.v,m.a,m.a-m.v,m.a-m.w,m.b,m.b-m.v,m.b-m.w]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def ten (m : M) : List ℝ := (m.b-m.a) :: m.nine

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def equivalent (p x y : ℝ) : Prop := res p x = res p y ∨ res p x = -res p y

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
structure Valid (m : M) : Prop where
  period : 4 ≤ m.p
  different : ∀ x ∈ m.ten, res m.p x ≠ 0
  outside : m.t ∉ gaps m.low m.low
  shorts : ∃ s : Finset ℝ, 6 ≤ s.card ∧ ∀ x ∈ s, 0 < x ∧ x ≤ 2 ∧
    (x = m.b-m.a ∨ ∃ y ∈ m.nine, equivalent m.p x y)
  labels : ∃ x y z : ℝ, let L := [m.t,x,y,z]
    (L.map (fun r => |r|)).Nodup ∧
    m.t+x+y+z=m.b-m.a ∧
    ∀ d ∈ L, res m.p d ≠ 0 ∧ d ∈ gaps m.core m.core ∧
      3 ≤ m.arrows.count d ∧ (0 < d → 4 ≤ d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem eqv_trans {p x y z : ℝ} (h1 : equivalent p x y) (h2 : equivalent p y z) :
    equivalent p x z := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h1.trans h2)
  · exact Or.inr (h1.trans h2)
  · exact Or.inr (h1.trans (congrArg Neg.neg h2))
  · exact Or.inl (h1.trans ((congrArg Neg.neg h2).trans (neg_neg _)))
end M
end
end ManyTest
end

section
namespace ManyTest
open Finset OMA.S_g_gasca_maeztu_7.Audit
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem boolAnd {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem boolOr {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
structure Point where
  x : ℝ
  y : ℝ
  z : ℝ
  r : ℝ
  c : ℝ

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def ev (f : Point) (a : Row) : ℝ :=
  a.x*f.x + a.y*f.y + a.z*f.z + a.r*f.r + a.c*f.c

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
@[simp] theorem ev_0 (f : Point) : ev f O = 0 := by simp [ev, O]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
@[simp] theorem ev_sub (f : Point) (a b : Row) : ev f (a-b) = ev f a - ev f b := by
  change ev f ⟨a.x-b.x,a.y-b.y,a.z-b.z,a.r-b.r,a.c-b.c⟩ = _
  simp only [ev,Int.cast_sub]
  ring
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
@[simp] theorem ev_add (f : Point) (a b : Row) : ev f (a+b) = ev f a + ev f b := by
  change ev f ⟨a.x+b.x,a.y+b.y,a.z+b.z,a.r+b.r,a.c+b.c⟩ = _
  simp only [ev,Int.cast_add]
  ring
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
@[simp] theorem ev_neg (f : Point) (a : Row) : ev f (-a) = -ev f a := by
  change ev f ⟨-a.x,-a.y,-a.z,-a.r,-a.c⟩ = _
  simp only [ev,Int.cast_neg]
  ring
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
@[simp] theorem ev_mul (f : Point) (n : ℤ) (a : Row) : ev f (mul n a) = (n:ℝ)*ev f a := by
  simp only [ev,mul,Int.cast_mul]
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def constant (a : Row) : Prop := a.x = 0 ∧ a.y = 0 ∧ a.z = 0 ∧ a.r = 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem lead_iff {q : Row} : lead q = 0 ↔ constant q := by
  unfold lead pivot
  simp only [bne_iff_ne]
  split_ifs <;> simp_all [pr,constant]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem value_const {p : Row} (f : Point) (h : constant p) :
    ev f p = (p.c:ℝ)*f.c := by
  rcases h with ⟨h1,h2,h3,h4⟩
  simp [ev,h1,h2,h3,h4]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def newPoint (f : Point) (q : Row) : Point :=
  let n : ℝ := |(lead q:ℝ)|
  ⟨f.x / n,f.y / n,f.z / n,f.r / n,f.c / n⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem ev_new (f : Point) (q a : Row) :
    ev (newPoint f q) a = ev f a / |(lead q:ℝ)| := by
  dsimp [ev,newPoint]
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem ev_cut (f : Point) (q a : Row) (nz : lead q ≠ 0) (eq : ev f q = 0) :
    ev (newPoint f q) (cut q a) = ev f a := by
  have t : (lead q:ℝ) ≠ 0 := by exact_mod_cast nz
  rw [ev_new]
  unfold cut
  split
  · rename_i h
    rw [ev_sub,ev_mul,ev_mul,eq,abs_of_neg (show (lead q:ℝ) < 0 by exact_mod_cast h)]
    field_simp
    ring
  rename_i h
  rw [ev_sub,ev_mul,ev_mul,eq,abs_of_nonneg (show (0:ℝ) ≤ lead q by exact_mod_cast le_of_not_gt h)]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem const_cut (q p : Row) (h : constant p) : constant (cut q p) := by
  rcases h with ⟨h1,h2,h3,h4⟩
  have pr0 : ∀ i, pr i p = 0 := by
    intro i
    unfold pr
    split <;> assumption
  unfold cut
  split <;> simp [constant,mul,pr0,h1,h2,h3,h4, HSub.hSub, Sub.sub] <;> rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
structure Matches (m : M) (u : Board) (f : Point) : Prop where
  k : constant u.p
  triple : u.triple=m.triple
  v : ev f u.v=m.v
  w : ev f u.w=m.w
  a : ev f u.a=m.a
  b : ev f u.b=m.b
  p : ev f u.p=m.p
  t : ev f u.t=m.t

namespace Matches
variable {m : M} {u : Board} {f : Point}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem refine_eq (e : Matches m u f) (q : Row) (nz : lead q ≠ 0) (eq : ev f q = 0) :
    Matches m (u.step q) (newPoint f q) := by
  refine ⟨const_cut q u.p e.k,e.triple,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [Board.step,ev_cut f q _ nz eq,e.v,e.w,e.a,e.b,e.p,e.t]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem core (e : Matches m u f) : u.core.map (ev f) = m.core := by
  unfold Board.core M.core
  rw [e.triple]
  split <;> simp [e.v,e.w,e.p]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem low (e : Matches m u f) : u.low.map (ev f) = m.low := by
  unfold Board.low M.low
  rw [e.triple]
  split <;> simp [e.v,e.w,e.p]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem nine (e : Matches m u f) : u.nine.map (ev f) = m.nine := by
  simp [Board.nine,M.nine,e.v,e.w,e.a,e.b]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem ten (e : Matches m u f) : u.ten.map (ev f) = m.ten := by
  simp [Board.ten,M.ten,e.a,e.b,e.nine]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem gaps (f : Point) (s t : List Row) : (Board.gaps s t).map (ev f) =
    M.gaps (s.map (ev f)) (t.map (ev f)) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [Board.gaps,M.gaps,List.flatMap_cons,List.map_cons,List.map_append,
      List.map_map,Function.comp_def,ev_sub] at *
    rw [ih]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem arrows (e : Matches m u f) : u.arrows.map (ev f) = m.arrows := by
  rw [Board.arrows,gaps,List.map_cons,List.map_cons,e.a,e.b,e.core]
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem nonzero (e : Matches m u f) (h : m.Valid) (q : Row) (eq : ev f q = 0)
    (ne : q ≠ O) : lead q ≠ 0 := by
  have pos : 4 ≤ ev f u.p := by rw [e.p]; exact h.period
  rw [value_const f e.k] at pos
  have fc : f.c ≠ 0 := by intro e0; rw [e0] at pos; linarith
  intro zero
  obtain ⟨a,b,c,d⟩ := lead_iff.mp zero
  rw [value_const f (lead_iff.mp zero)] at eq
  have qc : q.c = 0 := by exact_mod_cast (mul_eq_zero.mp eq).resolve_right fc
  apply ne
  cases q
  simp_all [O]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem mod_c (e : Matches m u f) (q : Row) :
    res m.p (ev f q) = res m.p (ev f { q with c := q.c % u.p.c }) := by
  apply sub_eq_zero.mp
  change res m.p (ev f q - ev f {q with c := q.c % u.p.c}) = 0
  apply (AddCircle.coe_eq_zero_iff _).mpr
  refine ⟨q.c / u.p.c,?_⟩
  rw [zsmul_eq_mul,← e.p,value_const f e.k]
  simp only [ev,Int.emod_def,Int.cast_sub,Int.cast_mul]
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem key (e : Matches m u f) (q : Row) :
    M.equivalent m.p (ev f q) (ev f (u.key q)) := by
  unfold Board.key M.equivalent
  split
  · rename_i h
    obtain ⟨a,b,c,d⟩ := lead_iff.mp (eq_of_beq h)
    rcases le_total (q.c % u.p.c) ((-q.c) % u.p.c) with hl|hl
    · rw [min_eq_left hl]
      left
      simpa only [a,b,c,d] using e.mod_c q
    rw [min_eq_right hl]
    right
    have r := e.mod_c (-q)
    rw [ev_neg] at r
    change -res m.p (ev f q) = _ at r
    rw [← neg_eq_iff_eq_neg]
    change -res m.p (ev f q) = res m.p (ev f
      ⟨-q.x,-q.y,-q.z,-q.r,(-q.c) % u.p.c⟩) at r
    simpa only [a,b,c,d,neg_zero] using r
  split
  · right
    rw [← neg_eq_iff_eq_neg]
    have r := e.mod_c (-q)
    rw [ev_neg] at r
    exact r
  left
  exact e.mod_c q

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem key_ne (e : Matches m u f) (q : Row) (nz : res m.p (ev f q) ≠ 0) :
    u.key q ≠ O := by
  intro eq
  have h := e.key q
  rw [eq,ev_0] at h
  exact nz (by simpa [M.equivalent,res] using h)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem cover (e : Matches m u f) (h : m.Valid)
    (L : List Row) (s : Finset ℝ) (size : 6 ≤ s.card)
    (covers : ∀ x ∈ s, 0 < x ∧ x ≤ 2 ∧ ∃ q ∈ L, M.equivalent m.p x (ev f q)) :
    6 ≤ u.mass L := by
  have links (x : ℝ) (hx : x ∈ s) : ∃ q ∈ (L.map u.key).eraseDups,
      M.equivalent m.p x (ev f q) := by
    obtain ⟨q,hq,eq⟩ := (covers x hx).2.2
    exact ⟨_,List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,hq,rfl⟩),M.eqv_trans eq (e.key q)⟩
  let _ : Nonempty Row := ⟨O⟩
  choose! z hz eq using links
  apply size.trans
  refine le_trans (b := (L.map u.key).eraseDups.toFinset.card) ?_ (List.toFinset_card_le _)
  apply card_le_card_of_injOn z
  · exact fun x hx => List.mem_toFinset.mpr (hz x hx)
  intro x hx y hy same
  have ex := eq x hx
  rw [same] at ex
  apply short_unique h.period (covers x hx).1 (covers x hx).2.1 (covers y hy).1 (covers y hy).2.1
  rcases ex with ex|ex <;> rcases eq y hy with ey|ey <;> simp [ex,ey]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem nine_short (e : Matches m u f) {x : ℝ}
    (h : ∃ y ∈ m.nine, M.equivalent m.p x y) :
    ∃ q ∈ u.nine, M.equivalent m.p x (ev f q) := by
  rw [← e.nine] at h
  obtain ⟨y,hy,eq⟩ := h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
  exact ⟨_,hq,eq⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem ten_short (e : Matches m u f) {x : ℝ}
    (h : x = m.b-m.a ∨ ∃ y ∈ m.nine, M.equivalent m.p x y) :
    ∃ q ∈ u.ten, M.equivalent m.p x (ev f q) := by
  rcases h with h|h
  · exact ⟨u.b-u.a,List.mem_cons_self, Or.inl (by rw [ev_sub,e.b,e.a,h])⟩
  obtain ⟨q,hq,eq⟩ := e.nine_short h
  exact ⟨q,List.mem_cons_of_mem _ hq,eq⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem viable (e : Matches m u f) (h : m.Valid) : u.viable = true := by
  have n : O ∉ u.ten.map u.key := by
    intro k
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp k
    exact e.key_ne q (h.different _ (by rw [← e.ten]; exact List.mem_map_of_mem hq)) eq
  have no : u.t ∉ Board.gaps u.low u.low := by
    intro k
    apply h.outside
    rw [← e.t,← e.low,← gaps]
    exact List.mem_map_of_mem k
  obtain ⟨s,hs,spec⟩ := h.shorts
  have ok := e.cover h u.ten s hs fun x hx =>
    ⟨(spec x hx).1,(spec x hx).2.1,e.ten_short (spec x hx).2.2⟩
  simp [Board.viable,n,no,ok]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem short_direct (e : Matches m u f) (h : m.Valid) (test : u.mass u.nine < 6) :
    0 < m.b-m.a ∧ m.b-m.a ≤ 2 := by
  obtain ⟨s,hs,spec⟩ := h.shorts
  by_contra bad
  apply (not_le.mpr test)
  refine e.cover h _ s hs ?_
  intro x hx
  obtain ⟨a,b,g⟩ := spec x hx
  refine ⟨a,b,e.nine_short (g.resolve_left ?_)⟩
  intro eq
  rw [eq] at a b
  exact bad ⟨a,b⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem half_small (e : Matches m u f) (h : m.Valid) (r : Row)
    (half : 2*ev f r=m.p ∨ 2*ev f r= -m.p)
    (test : u.mass (u.ten.filter fun q => u.key q != u.key r) < 6) :
    m.p ≤ 4 := by
  obtain ⟨s,hs,spec⟩ := h.shorts
  by_contra! gt
  apply (not_le.mpr test)
  refine e.cover h _ s hs ?_
  intro x hx
  obtain ⟨a,b,g⟩ := spec x hx
  obtain ⟨q,hq,rel⟩ := e.ten_short g
  refine ⟨a,b,q,List.mem_filter.mpr ⟨hq,?_⟩,rel⟩
  apply bne_iff_ne.mpr
  intro eq
  have ex := M.eqv_trans rel (e.key q)
  rw [eq] at ex
  have er := e.key r
  have eh : res m.p (ev f r) + res m.p (ev f r) = 0 := by
    change res m.p (ev f r + ev f r) = 0
    rw [← two_mul]
    rcases half with k|k
    · rw [k]; exact AddCircle.coe_period _
    rw [k]
    change -res m.p m.p = 0
    rw [show res m.p m.p = 0 from AddCircle.coe_period _,neg_zero]
  have zero : res m.p (x+x) = 0 := by
    change res m.p x + res m.p x = 0
    rcases er with er|er <;> rcases ex with ex|ex <;>
      rw [ex] <;> rw [er] at eh <;> simpa only [← neg_add,neg_eq_zero] using eh
  let _ : Fact (0 < m.p) := ⟨by linarith⟩
  have same := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := m.p) (a := (0:ℝ))
    (x := x+x) (y := 0) ⟨by linarith,by linarith⟩ ⟨le_rfl,by linarith⟩).mp zero
  linarith

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem no_exception (e : Matches m u f) (h : m.Valid) (L : List Row)
    (pos : ∀ d ∈ L, 0 < ev f d → 4 ≤ ev f d) (ok : u.exception L = true) : False := by
  simp only [Board.exception,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.any_eq_true,beq_iff_eq] at ok
  obtain ⟨test,r,hr,⟨half,lo⟩,x,_,et,d,hd,ed⟩ := ok
  have hh : 2*ev f r=m.p ∨ 2*ev f r= -m.p := by
    rcases half with k|k
    · left; simpa [e.p] using congrArg (ev f) k
    right; simpa [e.p] using congrArg (ev f) k
  have hp := e.half_small h r hh lo
  have hl := h.period
  have t := congrArg (ev f) et
  have de := congrArg (ev f) ed
  norm_num [e.p,e.a,e.b] at t de
  obtain ⟨p0,p2⟩ := e.short_direct h test
  have dd := pos d hd
  rcases hh with hh|hh <;> linarith [dd (by linarith)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem count_map_eq (L : List Row) (q : Row) (d : ℝ) (v : ev f q = d)
    (only : ∀ j ∈ L, ev f j = d → q = j) :
    (L.map (ev f)).count d = L.count q := by
  induction L with
  | nil => rfl
  | cons j js ih =>
    have tail := ih (fun k hk => only _ (List.mem_cons_of_mem _ hk))
    rw [List.map_cons]
    by_cases h : ev f j = d
    · have eq := only _ List.mem_cons_self h
      rw [h,eq,List.count_cons_self,List.count_cons_self]
      rw [tail,eq]
    have n : j ≠ q := fun k => h (k.symm ▸ v)
    rw [List.count_cons_of_ne h,List.count_cons_of_ne n,tail]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem isrich (e : Matches m u f) (q : Row)
    (count : 3 ≤ m.arrows.count (ev f q))
    (only : ∀ j ∈ u.arrows, ev f j = ev f q → q = j) :
    u.rich q = true := by
  rw [← e.arrows,count_map_eq _ _ _ rfl only] at count
  exact decide_eq_true count

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem diff_stays {x y : Row} (h : |ev f x| ≠ |ev f y|) :
    Board.apart x y = true := by
  unfold Board.apart
  rw [Bool.and_eq_true,bne_iff_ne,bne_iff_ne]
  exact ⟨fun e => h (by rw [e]),fun e => h (by rw [e,ev_neg,abs_neg])⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem found (e : Matches m u f) (z : ℝ) (n : res m.p z ≠ 0)
    (k : z ∈ M.gaps m.core m.core) : ∃ q ∈ u.more, ev f q = z := by
  rw [← e.core,← gaps] at k
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp k
  exact ⟨q,List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hq,
    bne_iff_ne.mpr (e.key_ne q (by rw [eq]; exact n))⟩,eq⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def Exact (f : Point) (u : Board) : Prop :=
    ∀ r ∈ u.more, 3 ≤ (u.arrows.map (ev f)).count (ev f r) → u.rich r = true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem finish_bad (e : Matches m u f) (h : m.Valid)
    (next : Row → Bool) (hn : ∀ q, next q=true → ev f q=0 → q=O)
    (good : Exact f u) (ok : u.finish next = true) : False := by
  obtain ⟨x,y,z,nd,s,hit⟩ := h.labels
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,
    or_false,not_or,List.nodup_nil,and_true] at nd
  obtain ⟨⟨xt,yt,zt⟩,⟨xy,xz⟩,yz⟩ := nd
  have pick (d : ℝ) (hd : d ∈ [m.t,x,y,z]) (ne : |m.t| ≠ |d|) :
      ∃ r ∈ u.rest, ev f r=d := by
    obtain ⟨n,l,k,_⟩ := hit _ hd
    obtain ⟨r,hr,eq⟩ := e.found d n l
    refine ⟨r,List.mem_filter.mpr ⟨hr,?_⟩,eq⟩
    have a := good _ hr (by rw [eq,e.arrows]; exact k)
    have b : r ≠ u.t := by intro b; apply ne; rw [← eq,b,e.t]
    have c : r ≠ -u.t := by intro c; apply ne; rw [← eq,c,ev_neg,e.t,abs_neg]
    simp [a,b,c]
  obtain ⟨i,hi,ei⟩ := pick x (by simp) xt
  obtain ⟨j,hj,ej⟩ := pick y (by simp) yt
  obtain ⟨k,hk,ek⟩ := pick z (by simp) zt
  have ij := diff_stays (f := f) (x := i) (y := j) (by rw [ei,ej]; exact xy)
  have ik := diff_stays (f := f) (x := i) (y := k) (by rw [ei,ek]; exact xz)
  have jk := diff_stays (f := f) (x := j) (y := k) (by rw [ej,ek]; exact yz.1)
  have r := List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  simp only [ij,Bool.not_true,Bool.false_or] at r
  have t := List.all_eq_true.mp r k hk
  simp only [ik,jk,Bool.not_true,Bool.false_or] at t
  let q := u.t+i+j+k-(u.b-u.a)
  change (if q == O then u.exception [u.t,i,j,k] else next q) = true at t
  split at t
  · refine e.no_exception h _ ?_ t
    intro l hl
    apply (hit (ev f l) ?_).2.2.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl <;> simp [e.t,ei,ej,ek]
  rename_i nq
  apply nq
  apply beq_iff_eq.mpr
  exact hn q t (by simp only [q,ev_sub,ev_add,e.t,e.b,e.a,ei,ej,ek,s,sub_self])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem sub_zero {x y : Row} (h : x-y=O) : x=y := by
  rcases x with ⟨a,b,c,d,e⟩
  rcases y with ⟨i,j,k,l,n⟩
  change (⟨a-i,b-j,c-k,d-l,e-n⟩ : Row) = ⟨0,0,0,0,0⟩ at h
  simp only [Row.mk.injEq,sub_eq_zero] at h
  simpa only [Row.mk.injEq] using h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem extra_bad (e : Matches m u f) (h : m.Valid)
    (next : Row → Bool) (hn : ∀ q, next q=true → ev f q=0 → q=O)
    (ok : u.extras next = true) : False := by
  have got (r : Row) (cnt : 3 ≤ m.arrows.count (ev f r))
      (ii : u.arrows.eraseDups.all (fun j => next (r-j))=true) : u.rich r = true := by
    apply e.isrich r cnt
    intro j hj eq
    apply sub_zero
    exact hn _ (List.all_eq_true.mp ii _ (List.mem_eraseDups.mpr hj))
      (by rw [ev_sub,eq,sub_self])
  unfold Board.extras at ok
  dsimp only at ok
  split at ok
  · obtain ⟨done,all⟩ := boolAnd.mp ok
    refine e.finish_bad h next hn ?_ done
    intro r hr cnt
    rw [e.arrows] at cnt
    rcases boolOr.mp (List.all_eq_true.mp all r hr) with k|k
    · exact k
    exact got r cnt k
  rename_i bad
  obtain ⟨x,y,z,_,_,lbl⟩ := h.labels
  exact bad (got u.t (by rw [e.t]; exact (lbl m.t List.mem_cons_self).2.2.1) ok)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def Locked : Prop := ∀ (m : M) (u : Board) (f : Point),
  Matches m u f → m.Valid → u.grid = true → Exact f u

namespace Lattice
open Board

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def Linear (i : ℕ) (q : Row) : Prop := ∀ f : Point,
  ev f q = (pr i q : ℝ) * ev f (ax i) + (q.c : ℝ)*f.c

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem pr_add (i : ℕ) (q s : Row) : pr i (q+s) = pr i q + pr i s := by
  unfold pr
  split <;> rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem pr_sub (i : ℕ) (q s : Row) : pr i (q-s) = pr i q - pr i s := by
  unfold pr
  split <;> rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem pr_const (i : ℕ) {q : Row} (h : constant q) : pr i q = 0 := by
  obtain ⟨a,b,c,d⟩ := h
  unfold pr
  split <;> assumption

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem const_of_linear {i : ℕ} {q : Row} (h : Linear i q) (k : pr i q = 0) :
    constant q := by
  exact ⟨by simpa [ev,k] using h ⟨1,0,0,0,0⟩,
         by simpa [ev,k] using h ⟨0,1,0,0,0⟩,
         by simpa [ev,k] using h ⟨0,0,1,0,0⟩,
         by simpa [ev,k] using h ⟨0,0,0,1,0⟩⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem dc_dvd (i : ℕ) (q s : Row) (U : List Row) (hs : s ∈ U) :
    dc i q U ∣ (det i q s).natAbs := by
  induction U with
  | nil => contradiction
  | cons t ts ih =>
    rw [dc]
    rcases List.mem_cons.mp hs with rfl|hs
    · exact Nat.gcd_dvd_left _ _
    exact dvd_trans (Nat.gcd_dvd_right _ _) (ih hs)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem common_dvd (i : ℕ) (q s : Row) (U V : List Row) (hs : s ∈ U) (hq : q ∈ V) :
    common i U V ∣ (det i q s).natAbs := by
  induction V with
  | nil => contradiction
  | cons t ts ih =>
    rw [common]
    rcases List.mem_cons.mp hq with rfl|hq
    · exact dvd_trans (Nat.gcd_dvd_left _ _) (dc_dvd i _ s U hs)
    exact dvd_trans (Nat.gcd_dvd_right _ _) (ih hq)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def goodRow (i : ℕ) (g : ℤ) (U : List Row) (q : Row) : Prop :=
  Linear i q ∧ ∀ s ∈ U, g ∣ det i q s

variable {i : ℕ} {g : ℤ} {U : List Row} {x y : Row}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem base_good (ok : U.all (linear i) = true) (hx : x ∈ U) :
    goodRow i (common i U U : ℤ) U x := by
  constructor
  · have eq : x=mul (pr i x) (ax i) + mul x.c P := eq_of_beq (List.all_eq_true.mp ok x hx)
    intro f
    have h := congrArg (ev f) eq
    rw [ev_add,ev_mul,ev_mul,show ev f P = f.c by simp [P,ev]] at h
    exact h
  intro s hs
  obtain ⟨k,hk⟩ := common_dvd i x s U U hs hx
  have z : |det i x s| = (common i U U:ℤ)*(k:ℤ) := by
    rw [← Int.natCast_natAbs, hk, Nat.cast_mul]
  rcases le_total 0 (det i x s) with h|h
  · exact ⟨(k:ℤ),by rwa [abs_of_nonneg h] at z⟩
  exact ⟨-(k:ℤ),by rw [abs_of_nonpos h] at z; rw [mul_neg,← z,neg_neg]⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem good_add (a : goodRow i g U x) (b : goodRow i g U y) :
    goodRow i g U (x+y) := by
  constructor
  · intro f
    rw [ev_add,a.1,b.1,pr_add,show (x+y).c=x.c+y.c by rfl]
    push_cast
    ring
  intro s hs
  have eq : det i (x+y) s = det i x s + det i y s := by
    unfold det
    rw [pr_add,show (x+y).c=x.c+y.c by rfl]
    ring
  rw [eq]
  exact dvd_add (a.2 s hs) (b.2 s hs)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem good_sub (a : goodRow i g U x) (b : goodRow i g U y) :
    goodRow i g U (x-y) := by
  constructor
  · intro f
    rw [ev_sub,a.1,b.1,pr_sub,show (x-y).c=x.c-y.c by rfl]
    push_cast
    ring
  intro s hs
  have eq : det i (x-y) s = det i x s - det i y s := by
    unfold det
    rw [pr_sub,show (x-y).c=x.c-y.c by rfl]
    ring
  rw [eq]
  exact dvd_sub (a.2 s hs) (b.2 s hs)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem det_sub (a : goodRow i g U x) {j k : Row} (hj : j ∈ U) (hk : k ∈ U) :
    g ∣ det i x (j-k) := by
  have eq : det i x (j-k) = det i x j - det i x k := by
    unfold det
    rw [pr_sub,show (j-k).c=j.c-k.c by rfl]
    ring
  rw [eq]
  exact dvd_sub (a.2 _ hj) (a.2 _ hk)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def span (i : ℕ) (U : List Row) (q : Row) : Prop :=
  U.foldr (fun z n => min (pr i z) n) 0 ≤ pr i q ∧
  pr i q ≤ U.foldr (fun z n => max (pr i z) n) 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem span_mem (i : ℕ) (h : x ∈ U) : span i U x := by
  induction U with
  | nil => contradiction
  | cons z zs ih =>
    unfold span
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨min_le_left _ _,le_max_left _ _⟩
    exact ⟨le_trans (min_le_right _ _) (ih h).1, le_trans (ih h).2 (le_max_right _ _)⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem span_abs (a : span i U x) (b : span i U y) :
    |pr i (x-y)| ≤ width i U := by
  rw [pr_sub,abs_le]
  unfold width
  unfold span at a b
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem rows (u : Board) (ok : u.points.all (linear i)=true)
    (pc : constant u.p) (x : Row) (h : x ∈ u.core) :
    goodRow i (common i u.points u.points : ℤ) u.points x ∧
    span i u.roots x ∧ span i u.points x := by
  have bp := base_good ok (x := u.p) (by simp [points])
  have hp := pr_const i pc
  let K (q : Row) := goodRow i (common i u.points u.points : ℤ) u.points q ∧
    span i u.roots q ∧ span i u.points q
  have root (q : Row) (hq : q ∈ u.roots) : K q := by
    have m : q ∈ u.points := by
      simp [roots] at hq
      simp [points]
      tauto
    exact ⟨base_good ok m,span_mem _ hq,span_mem _ m⟩
  have lift (q : Row) (hq : K q) : K (q+u.p) := by
    refine ⟨good_add hq.1 bp,?_⟩
    simpa only [span,pr_add,hp,add_zero] using hq.2
  have kp : K u.p := by
    refine ⟨bp,?_,span_mem _ (by simp [points])⟩
    have t := (root O (by simp [roots])).2.1
    have z : pr i O = 0 := pr_const i (by exact ⟨rfl,rfl,rfl,rfl⟩)
    simpa only [span,z,hp] using t
  change K x
  have a := root O (by simp [roots])
  have b := root u.v (by simp [roots])
  have c := root u.w (by simp [roots])
  unfold Board.core at h
  split at h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [a,kp,lift _ kp,b,lift _ b,c]
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  exacts [a,kp,b,lift _ b,c,lift _ c]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem gap (L T : List Row) {x : Row} (h : x ∈ Board.gaps L T) :
    ∃ u ∈ L, ∃ v ∈ T, x=v-u := by
  obtain ⟨u,hu,m⟩ := List.mem_flatMap.mp h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
  exact ⟨u,hu,v,hv,rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem diff_bound (u : Board) (ok : u.points.all (linear i)=true)
    (pc : constant u.p) (r t : Row) (hr : r ∈ u.more) (ht : t ∈ u.arrows) :
    goodRow i (common i u.points u.points : ℤ) u.points (r-t) ∧
      |pr i (r-t)| ≤ width i u.points + width i u.roots := by
  obtain ⟨x,hx,y,hy,rfl⟩ := gap u.core u.core
    (List.mem_eraseDups.mp (List.mem_filter.mp hr).1)
  obtain ⟨j,hj,k,hk,rfl⟩ := gap (u.a :: u.core) (u.b :: u.core) ht
  have prereq (z b : Row) (hb : b ∈ u.points) (hz : z ∈ b :: u.core) :
      goodRow i (common i u.points u.points : ℤ) u.points z ∧ span i u.points z := by
    rcases List.mem_cons.mp hz with rfl|hc
    · exact ⟨base_good ok hb, span_mem _ hb⟩
    exact ⟨(rows u ok pc _ hc).1,(rows u ok pc _ hc).2.2⟩
  obtain ⟨cx,mx,_⟩ := rows u ok pc _ hx
  obtain ⟨cy,my,_⟩ := rows u ok pc _ hy
  obtain ⟨cj,mj⟩ := prereq j u.a (by simp [points]) hj
  obtain ⟨ck,mk⟩ := prereq k u.b (by simp [points]) hk
  refine ⟨good_sub (good_sub cy cx) (good_sub ck cj),?_⟩
  rw [pr_sub,abs_le]
  have lhs := abs_le.mp (span_abs my mx)
  have rhs := abs_le.mp (span_abs mk mj)
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem small_grid {m : M} (h : m.Valid) (n g : ℤ)
    (gp : 0 < g) (nz : n ≠ 0) (bound : |n| ≤ 11*g) (gd : g ∣ n)
    (r : ∀ y ∈ m.ten, ∃ j : ℤ, (n:ℝ) * y = (g:ℝ) * (j:ℝ) * m.p) : False := by
  obtain ⟨s,hs,spec⟩ := h.shorts
  have mp : 0 < m.p := by linarith [h.period]
  have gr : (0:ℝ) < g := by exact_mod_cast gp
  have nr : (n:ℝ) ≠ 0 := by exact_mod_cast nz
  have br : |(n:ℝ)| ≤ 11*g := by exact_mod_cast bound
  have scaled (x : ℝ) (hx : x ∈ s) : ∃ j : ℤ, (n:ℝ) * x = (g:ℝ) * (j:ℝ) * m.p := by
    rcases (spec x hx).2.2 with rfl|⟨y,hy,rel⟩
    · exact r _ List.mem_cons_self
    obtain ⟨j,hj⟩ := r y (List.mem_cons_of_mem _ hy)
    obtain ⟨a,ha⟩ := gd
    have cast : (n:ℝ) = (g:ℝ)*a := by exact_mod_cast ha
    rcases rel with eq|eq
    · have v : res m.p (x-y)=0 := sub_eq_zero.mpr eq
      obtain ⟨b,hb⟩ := (AddCircle.coe_eq_zero_iff _).mp v
      rw [zsmul_eq_mul] at hb
      refine ⟨j+a*b,?_⟩
      push_cast
      linear_combination hj - (n:ℝ)*hb + ((b:ℝ)*m.p)*cast
    have v : res m.p (x+y) = 0 := eq_neg_iff_add_eq_zero.mp eq
    obtain ⟨b,hb⟩ := (AddCircle.coe_eq_zero_iff _).mp v
    rw [zsmul_eq_mul] at hb
    refine ⟨a*b-j,?_⟩
    push_cast
    linear_combination -hj - (n:ℝ)*hb + ((b:ℝ)*m.p)*cast
  have choices (x : ℝ) (hx : x ∈ s) :
      ∃ k ∈ Icc (1:ℤ) 5, |(n:ℝ)| * x = (g:ℝ) * (k:ℝ) * m.p := by
    obtain ⟨j,hj⟩ := scaled _ hx
    obtain ⟨a,b,_⟩ := spec _ hx
    have eq : |(n:ℝ)| * x = (g:ℝ) * ((|j|:ℤ):ℝ) * m.p := by
      simpa only [abs_mul,Int.cast_abs,abs_of_pos a,abs_of_pos gr,abs_of_pos mp] using
        congrArg abs hj
    refine ⟨|j|,mem_Icc.mpr ⟨?_,?_⟩,eq⟩
    · have pos : (0:ℝ) < ((|j|:ℤ):ℝ) := by
        by_contra! bad
        have low : (g:ℝ) * ((|j|:ℤ):ℝ)*m.p ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos gr.le bad) mp.le
        linarith [mul_pos (abs_pos.mpr nr) a]
      have : (0:ℤ) < |j| := by exact_mod_cast pos
      omega
    by_contra! bad
    have hi : (6:ℝ) ≤ ((|j|:ℤ):ℝ) := by exact_mod_cast (show (6:ℤ) ≤ |j| by omega)
    have large := mul_le_mul (mul_le_mul_of_nonneg_left hi gr.le) h.period
      (by norm_num) (by positivity)
    have low := mul_le_mul br b a.le (by positivity)
    linarith
  choose! k hk eq using choices
  have sz : s.card ≤ (Icc (1:ℤ) 5).card := by
    apply card_le_card_of_injOn k hk
    intro x hx y hy same
    apply mul_left_cancel₀ (abs_pos.mpr nr).ne'
    rw [eq x hx,eq y hy,same]
  have five : (Icc (1:ℤ) 5).card = 5 := by norm_num; rfl
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem ten_grid (e : Matches m u f) (ok : u.points.all (linear i)=true)
    {q : Row} (d : goodRow i g u.points q) (eq : ev f q = 0)
    (w : ℝ) (hw : w ∈ m.ten) :
    ∃ j : ℤ, ((pr i q * u.p.c:ℤ):ℝ) * w = (g:ℝ)*(j:ℝ)*m.p := by
  rw [← e.ten] at hw
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
  have both : Linear i r ∧ g ∣ det i q r := by
    have one (x : Row) (hx : x ∈ u.points) : Linear i x ∧ g ∣ det i q x :=
      ⟨(base_good ok hx).1,d.2 _ hx⟩
    have two (x y : Row) (hx : x ∈ u.points) (hy : y ∈ u.points) :
        Linear i (x-y) ∧ g ∣ det i q (x-y) :=
      ⟨(good_sub (base_good ok hx) (base_good ok hy)).1, det_sub d hx hy⟩
    simp only [Board.ten,Board.nine,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact two _ _ (by simp [points]) (by simp [points])
    · exact one _ (by simp [points])
    · exact one _ (by simp [points])
    · exact two _ _ (by simp [points]) (by simp [points])
    · exact one _ (by simp [points])
    · exact two _ _ (by simp [points]) (by simp [points])
    · exact two _ _ (by simp [points]) (by simp [points])
    · exact one _ (by simp [points])
    · exact two _ _ (by simp [points]) (by simp [points])
    exact two _ _ (by simp [points]) (by simp [points])
  obtain ⟨j,hj⟩ := both.2
  have tt : (pr i q:ℝ) * r.c - (pr i r:ℝ) * q.c = (g:ℝ) * j := by
    unfold det at hj
    exact_mod_cast hj
  refine ⟨j,?_⟩
  rw [both.1,← tt,← e.p,value_const f e.k,Int.cast_mul]
  rw [d.1] at eq
  linear_combination ((pr i r:ℝ)*u.p.c)*eq

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem unlocked (e : Matches m u f) (h : m.Valid) (ok : u.grid = true)
    (r t : Row) (hr : r ∈ u.more) (ht : t ∈ u.arrows)
    (eq : ev f t = ev f r) : r=t := by
  by_contra ne
  let q := r-t
  let i := u.col
  let g : ℤ := common i u.points u.points
  unfold Board.grid at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ok,gp⟩,pp⟩,bound⟩ := ok
  have gp' : 0 < g := by
    change (0:ℤ) < (common u.col u.points u.points : ℤ)
    exact_mod_cast gp
  have eq' : ev f q = 0 := by rw [show q=r-t from rfl,ev_sub,eq,sub_self]
  obtain ⟨d,sd⟩ := diff_bound u ok e.k r t hr ht
  change goodRow i g u.points q at d
  have nz : pr i q ≠ 0 := by
    intro z
    exact e.nonzero h q eq' (fun e0 => ne (Matches.sub_zero e0))
      (lead_iff.mpr (const_of_linear d.1 z))
  have dv : g ∣ pr i q * u.p.c := by
    have dk := d.2 u.p (by simp [points])
    rwa [det,pr_const _ e.k,zero_mul,_root_.sub_zero] at dk
  apply small_grid h (pr i q * u.p.c) g gp' (mul_ne_zero nz pp.ne') _ dv
    (ten_grid e ok d eq')
  rw [abs_mul,abs_of_pos pp,mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left sd pp.le) bound

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem locked : Locked := by
  intro m u f e h ok r hr cnt
  rw [e.arrows] at cnt
  exact e.isrich r cnt (fun j hj => unlocked e h ok r j hr hj)

end Lattice

namespace Codec
open Board

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def bounded (B : ℕ) (q : Row) : Prop :=
  |q.x| < (B:ℤ) ∧ |q.y| < (B:ℤ) ∧ |q.z| < (B:ℤ) ∧ |q.r| < (B:ℤ) ∧ |q.c| < (B:ℤ)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem b0 {q : Row} (h : snug q = true) : bounded 512 q := by
  simp only [snug,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold bounded
  simp only [abs_lt]
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem bsub {a b : Row} {k : ℕ} (ha : bounded k a) (hb : bounded k b) :
    bounded (k+k) (a-b) := by
  unfold bounded at *
  change |a.x-b.x| < ((k+k:ℕ):ℤ) ∧ |a.y-b.y| < ((k+k:ℕ):ℤ) ∧
    |a.z-b.z| < ((k+k:ℕ):ℤ) ∧ |a.r-b.r| < ((k+k:ℕ):ℤ) ∧ |a.c-b.c| < ((k+k:ℕ):ℤ)
  simp only [abs_lt] at *
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem unpack_ok {q : Row} {n : ℕ} (k : n ≤ 2048) (h : bounded n q) : unpack (pack q) = q := by
  cases q
  simp only [bounded,abs_lt] at h
  simp only [pack,unpack,Row.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem pack_sub {a b : Row} {n : ℕ} (k : n ≤ 1024) (ha : bounded n a) (hb : bounded n b) :
    pack (a-b) = centre + pack a - pack b := by
  simp only [bounded,abs_lt] at ha hb
  change pack ⟨a.x-b.x,a.y-b.y,a.z-b.z,a.r-b.r,a.c-b.c⟩ = _
  simp only [pack,centre]
  omega

variable {m : M} {u : Board} {f : Point}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem packed_map (L T : List Row) (hL : ∀ x ∈ L, bounded 512 x)
    (hT : ∀ y ∈ T, bounded 512 y) :
    packed (L.map pack) (T.map pack) = (Board.gaps L T).map pack := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [packed,Board.gaps,List.map_cons,List.flatMap_cons,List.map_append] at *
    rw [ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
    apply congrArg (· ++ _)
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro x hx
    exact (pack_sub (by decide : 512 ≤ 1024) (hT _ hx) (hL _ List.mem_cons_self)).symm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem tight_core (ok : u.tight=true) : ∀ x ∈ u.core, bounded 512 x :=
  fun _ h => b0 (List.all_eq_true.mp ok _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem tight_left (ok : u.tight=true) : ∀ x ∈ u.a :: u.core, bounded 512 x := by
  intro x h
  rcases List.mem_cons.mp h with rfl|k
  · exact b0 (List.all_eq_true.mp ok _ List.mem_cons_self)
  exact tight_core ok _ k
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem tight_right (ok : u.tight=true) : ∀ x ∈ u.b :: u.core, bounded 512 x :=
  fun _ h => b0 (List.all_eq_true.mp ok _ (List.mem_cons_of_mem _ h))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem bound_left (ok : u.tight=true) {q : Row} (hq : q ∈ u.more) : bounded 1024 q := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Lattice.gap u.core u.core
    (List.mem_eraseDups.mp (List.mem_filter.mp hq).1)
  exact bsub (tight_core ok _ hy) (tight_core ok _ hx)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem bound_right (ok : u.tight=true) {q : Row} (hq : q ∈ u.arrows) : bounded 1024 q := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Lattice.gap (u.a :: u.core) (u.b :: u.core) hq
  exact bsub (tight_right ok _ hy) (tight_left ok _ hx)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem shots_eq (ok : u.tight=true) : u.shots = u.arrows.map pack :=
  packed_map _ _ (tight_left ok) (tight_right ok)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem slot_mem (ok : u.tight=true) {q : Row} (hq : q ∈ u.more) :
    pack q ∈ u.slots := by
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_eraseDups.mpr
    unfold cores
    rw [packed_map _ _ (tight_core ok) (tight_core ok)]
    exact List.mem_map_of_mem (List.mem_eraseDups.mp (List.mem_filter.mp hq).1)
  rw [unpack_ok (by decide) (bound_left ok hq)]
  exact (List.mem_filter.mp hq).2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem shot_count (ok : u.tight=true) {q : Row} (hq : q ∈ u.more) :
    u.shots.count (pack q) = u.arrows.count q := by
  rw [shots_eq ok]
  have l := bound_left ok hq
  have b : ∀ j ∈ u.arrows, bounded 1024 j := fun _ => bound_right ok
  generalize u.arrows = L at b ⊢
  induction L with
  | nil => rfl
  | cons a t ih =>
    have c := b _ List.mem_cons_self
    have tail := ih (fun i hi => b _ (List.mem_cons_of_mem _ hi))
    rw [List.map_cons]
    by_cases h : a=q
    · rw [h,List.count_cons_self,List.count_cons_self,tail]
    have ne : pack a ≠ pack q := by
      intro eq
      exact h ((unpack_ok (by decide) c).symm.trans
        ((congrArg unpack eq).trans (unpack_ok (by decide) l)))
    rw [List.count_cons_of_ne h,List.count_cons_of_ne ne,tail]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem subset (ok : u.tight=true) : ∀ r ∈ u.rest, r ∈ u.targets := by
  intro r hr
  obtain ⟨h,hg⟩ := List.mem_filter.mp hr
  obtain ⟨⟨rich,nt⟩,mt⟩ := (show (u.rich r = true ∧ (r != u.t)=true) ∧
      (r != -u.t)=true by simpa only [Bool.and_eq_true] using hg)
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨pack r,List.mem_filter.mpr
    ⟨slot_mem ok h,?_⟩,unpack_ok (by decide) (bound_left ok h)⟩,boolAnd.mpr ⟨nt,mt⟩⟩
  rw [shot_count ok h]
  exact rich

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem finish_mono (ok : u.tight=true) {next : Row → Bool} (d : u.close next = true) :
    u.finish next = true := by
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  have xy := List.all_eq_true.mp (List.all_eq_true.mp d _ (subset ok x hx)) _ (subset ok y hy)
  rcases boolOr.mp xy with a|b
  · exact boolOr.mpr (.inl a)
  exact boolOr.mpr (.inr (List.all_eq_true.mpr fun z hz =>
    List.all_eq_true.mp b z (subset ok z hz)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem fully (e : Matches m u f) (ok : u.tight=true) (next : Row → Bool)
    (hn : ∀ q, next q=true → ev f q=0 → q=O)
    (wk : u.spread.all (fun k => next (unpack k)) = true) : Exact f u := by
  intro r hr cnt
  by_contra bad
  have count : u.shots.count (pack r) < 3 := by
    rw [shot_count ok hr]
    exact lt_of_not_ge (fun h => bad (decide_eq_true h))
  rw [e.arrows] at cnt
  apply bad
  apply e.isrich _ cnt
  intro j hj eq
  have l := bound_left ok hr
  have a := bound_right ok hj
  let n := centre+(max (pack r) (pack j)-min (pack r) (pack j))
  have i : n ∈ u.spread := by
    apply List.mem_eraseDups.mpr
    apply List.mem_flatMap.mpr
    refine ⟨pack r,List.mem_filter.mpr ⟨slot_mem ok hr,decide_eq_true count⟩,
      List.mem_map.mpr ⟨pack j,List.mem_eraseDups.mpr ?_,rfl⟩⟩
    rw [shots_eq ok]
    exact List.mem_map_of_mem hj
  have h := List.all_eq_true.mp wk _ i
  rcases le_total (pack r) (pack j) with lo|lo
  · have y : n = pack (j-r) := by
      rw [pack_sub (le_refl 1024) a l]
      dsimp [n]
      omega
    rw [y,unpack_ok (le_refl 2048) (bsub a l)] at h
    exact (Matches.sub_zero (hn _ h (by rw [ev_sub,eq,sub_self]))).symm
  have y : n = pack (r-j) := by
    rw [pack_sub (le_refl 1024) l a]
    dsimp [n]
    omega
  rw [y,unpack_ok (le_refl 2048) (bsub l a)] at h
  exact Matches.sub_zero (hn _ h (by rw [ev_sub,eq,sub_self]))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem run_bad (h : m.Valid) (e : Matches m u f)
    (n : ℕ) (ok : Board.run n u = true) : False := by
  induction n generalizing u f with
  | zero => simp [Board.run,e.viable h] at ok
  | succ n ih =>
    rw [Board.run,e.viable h,Bool.not_true,Bool.false_or] at ok
    let next := fun q => lead q == 0 || Board.run n (u.step q)
    have hn (q : Row) (yes : next q = true) (eq : ev f q = 0) : q = O := by
      by_contra ne
      have nz := e.nonzero h q eq ne
      exact ih (e.refine_eq q nz eq) ((boolOr.mp yes).resolve_left
        (fun r => nz (eq_of_beq r)))
    change (if u.rich u.t && u.tight then
      u.close next && (u.grid || u.spread.all fun k => next (unpack k))
      else u.extras next) = true at ok
    split at ok
    · rename_i d
      have t := (boolAnd.mp d).2
      obtain ⟨done,work⟩ := boolAnd.mp ok
      refine e.finish_bad h next hn ?_ (finish_mono t done)
      rcases boolOr.mp work with grid|w
      · exact Lattice.locked _ _ _ e h grid
      exact fully e t next hn w
    exact e.extra_bad h next hn ok

end Codec

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def Covered (u : Board) : Prop := ∀ (m : M) (f : Point), m.Valid → Matches m u f → False
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
def Book (L : List Board) : Prop := ∀ u ∈ L, Covered u

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem emptyBook : Book [] := by intro v hv; contradiction
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem consBook {u : Board} {L : List Board} (c : Covered u) (r : Book L) :
    Book (u::L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact c
  exact r x h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem checked {u : Board} (ok : Board.run 2 u=true) : Covered u :=
  fun _ _ h e => Codec.run_bad h e 2 ok

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem similar {u v : Board} (ok : u.like v = true) (good : Covered v) : Covered u := by
  unfold Board.like at ok
  let d := u.p.c / v.p.c
  have hi : 0 < d := of_decide_eq_true (boolAnd.mp ok).1
  have eq : u = Board.scaled d v := eq_of_beq (boolAnd.mp ok).2
  intro m f h e
  let g : Point := ⟨d*f.x,d*f.y,d*f.z,d*f.r,d*f.c⟩
  have sc (q : Row) : ev g q = ev f (mul d q) := by
    rw [ev_mul]
    dsimp [ev,g]
    ring
  have p0 : constant (mul d v.p) := by rw [eq] at e; exact e.k
  have dn : d ≠ 0 := hi.ne'
  apply good m g h
  constructor
  · simp only [constant,mul,mul_eq_zero,dn,false_or] at p0
    exact p0
  · rw [eq] at e; exact e.triple
  · rw [sc]; rw [eq] at e; exact e.v
  · rw [sc]; rw [eq] at e; exact e.w
  · rw [sc]; rw [eq] at e; exact e.a
  · rw [sc]; rw [eq] at e; exact e.b
  · rw [sc]; rw [eq] at e; exact e.p
  · rw [sc]; rw [eq] at e; exact e.t

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem enter {pool : List Board} (good : Book pool)
    {u : Board} {n : ℕ} (ok : Board.enter pool n u = true) : Covered u := by
  induction n generalizing u with
  | zero =>
    intro m f h e
    rw [Board.enter,e.viable h,Bool.not_true,Bool.false_or] at ok
    obtain ⟨v,hv,g⟩ := List.any_eq_true.mp ok
    exact similar g (good v hv) m f h e
  | succ n ih =>
    intro m f h e
    rw [Board.enter,e.viable h,Bool.not_true,Bool.false_or] at ok
    split at ok
    · obtain ⟨v,hv,g⟩ := List.any_eq_true.mp ok
      exact similar g (good v hv) m f h e
    rename_i bad
    apply bad
    apply e.isrich
    · obtain ⟨x,y,z,_,_,lbl⟩ := h.labels
      rw [e.t]
      exact (lbl m.t List.mem_cons_self).2.2.1
    intro j hj eq
    have yes := List.all_eq_true.mp ok j (List.mem_eraseDups.mpr hj)
    have ez : ev f (u.t-j)=0 := by rw [ev_sub,eq,sub_self]
    by_contra ne
    have nz := e.nonzero h _ ez (fun q => ne (Matches.sub_zero q))
    have next := (boolOr.mp yes).resolve_left (fun r => nz (eq_of_beq r))
    exact ih next m _ h (e.refine_eq _ nz ez)

end Matches

end
end ManyTest
end

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro triple v w a b p t _ _ _ _ _ _ _ hper hdiff hout hshorts hlabels hcase
  let m : ManyTest.M := ⟨triple, v, w, a, b, p, t⟩
  have ok : m.Valid := ⟨hper, hdiff, hout, hshorts, hlabels⟩
  let f : ManyTest.Point := ⟨m.v, m.w, m.a, m.b, m.p⟩
  rcases hcase with ⟨hk, ht | ht⟩ | ⟨hk, ht⟩ | ⟨hk, ht, h345v, h345w⟩
  · have holds := @ManyTest.Tree.holds2q0 ManyTest.Matches.Covered @ManyTest.Matches.checked @ManyTest.Matches.enter
    refine holds m f ok ⟨⟨rfl,rfl,rfl,rfl⟩,hk.symm,?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [ManyTest.base,ManyTest.ev,ManyTest.V,ManyTest.W,ManyTest.A,ManyTest.B,ManyTest.P,f]
    linarith
  · have holds := @ManyTest.Tree.holds2q1 ManyTest.Matches.Covered @ManyTest.Matches.checked @ManyTest.Matches.enter
    refine holds m f ok ⟨⟨rfl,rfl,rfl,rfl⟩,hk.symm,?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [ManyTest.base,ManyTest.ev,ManyTest.V,ManyTest.W,ManyTest.A,ManyTest.B,ManyTest.P,f]
    linarith
  · have holds := @ManyTest.Tree.holds3q4 ManyTest.Matches.Covered @ManyTest.Matches.checked @ManyTest.Matches.enter
    refine holds m f ok ⟨⟨rfl,rfl,rfl,rfl⟩,hk.symm,?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [ManyTest.base,ManyTest.ev,ManyTest.V,ManyTest.W,ManyTest.A,ManyTest.B,ManyTest.P,f]
    linarith
  ·
    have hm : ManyTest.Matches m ManyTest.chart345 ⟨0, 0, m.a / 3, m.b / 3, m.p / 3⟩ := by
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, hk.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        norm_num [ManyTest.ev, ManyTest.chart345, ManyTest.row106, ManyTest.row13, ManyTest.row14, ManyTest.row27, ManyTest.row51, ManyTest.row7] <;> linarith
    exact ManyTest.Matches.checked ManyTest.packet3n240_1 m _ ok hm
