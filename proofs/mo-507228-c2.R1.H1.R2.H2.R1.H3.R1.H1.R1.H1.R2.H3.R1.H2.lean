import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H1_R2_H3_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

-- Two-pair seed for lengths 17–18. The definitions mix, good, Allowed and
-- the two lemmas splitBit and valid are from Scott Patterson with OpenAI
-- Codex, SunPatch, 15–16 checkpoint 016. Other code is independent.
namespace SunTiny

def mix : List ℕ → ℕ → ℕ
 | [], _ => 0
 | x::xs, m => (m <<< x) ||| mix xs m

def good (G A : ℕ) (xs : List ℕ) : Bool :=
  xs.all fun x => (0 < x) && x < A && G % x == 0 && G % (A-x) == 0

def Allowed (G x : ℕ) := 0 < x ∧ x ∣ G

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem splitBit {xs : List ℕ} {m z : ℕ} (h : (mix xs m).testBit z = true) :
    ∃ x ∈ xs, ∃ y : ℕ, x+y = z ∧ m.testBit y = true := by
  induction xs with
  | nil => simp [mix] at h
  | cons x xs ih =>
    simp only [mix,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨l,h⟩|h
    · exact ⟨x,by simp,z-x,by omega,h⟩
    · obtain ⟨y,hy,z,e,k⟩ := ih h
      exact ⟨y,by simp [hy],z,e,k⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem valid {G A : ℕ} {xs : List ℕ} (h : good G A xs = true)
    {x : ℕ} (hx : x ∈ xs) : ∃ w, Allowed G w ∧ Allowed G x ∧ w+x=A := by
  have u := List.all_eq_true.mp h _ hx
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at u
  exact ⟨A-x,⟨by omega,Nat.dvd_of_mod_eq_zero u.2⟩,
    ⟨u.1.1.1,Nat.dvd_of_mod_eq_zero u.1.2⟩,by omega⟩

structure Row where
  a : ℕ
  m : ℕ
  xs : List ℕ

def chk (r : Row) : Bool :=
  good 3326400 r.a r.xs && mix r.xs 1 == r.m

def need (a b : ℕ) : ℕ :=
  let l := (a+b-16)/2
  (2^((a+b+17)/2+1-l)-1) <<< l

def pair (r s : Row) : Bool :=
  (mix r.xs s.m &&& need r.a s.a) == need r.a s.a

def ok (rs : List Row) : Bool :=
  (rs.all chk && (List.range 63).all (fun k => rs.any fun r => r.a == k+10)) &&
  rs.all (fun r => rs.all (pair r))

theorem andTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem pick {rs : List Row} (h : ok rs = true) {a : ℕ} (ha : 10 ≤ a) (ha' : a ≤ 72) :
    ∃ r ∈ rs, r.a = a := by
  obtain ⟨r,hr,hr'⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (andTrue (andTrue h).1).2 (a-10)
       (List.mem_range.mpr (by omega)))
  exact ⟨r,hr,(eq_of_beq hr').trans (by omega)⟩

theorem realize {rs : List Row} (h : ok rs = true) {a b z : ℕ}
    (ha : 10 ≤ a) (ha' : a ≤ 72) (hb : 10 ≤ b) (hb' : b ≤ 72)
    (hl : a+b ≤ 2*z+17) (hu : 2*z ≤ a+b+17) :
    ∃ w x y t, Allowed 3326400 w ∧ Allowed 3326400 x ∧
      Allowed 3326400 y ∧ Allowed 3326400 t ∧ w+x=a ∧ y+t=b ∧ x+t=z := by
  obtain ⟨r,hr,rfl⟩ := pick h ha ha'
  obtain ⟨s,hs,rfl⟩ := pick h hb hb'
  have check := List.all_eq_true.mp (andTrue (andTrue h).1).1
  have hpair := List.all_eq_true.mp (List.all_eq_true.mp (andTrue h).2 _ hr) _ hs
  have bits : (need r.a s.a).testBit z = true := by
    unfold need
    dsimp only
    rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩
  unfold pair at hpair
  have e := congrArg (fun n : ℕ => n.testBit z) (eq_of_beq hpair)
  rw [Nat.testBit_and,bits,Bool.and_true] at e
  obtain ⟨x,hx,t,hxt,ht⟩ := splitBit e
  rw [← eq_of_beq (andTrue (check _ hs)).2] at ht
  obtain ⟨t',ht',u,htu,hu⟩ := splitBit ht
  have h1 : ((2:ℕ)^0).testBit u = true := by simpa using hu
  rw [Nat.testBit_two_pow] at h1
  have h0 : u = 0 := by simpa [eq_comm] using h1
  obtain ⟨w,hw,hx',hwx⟩ := valid (andTrue (check _ hr)).1 hx
  obtain ⟨y,hy,ht'',hyt⟩ := valid (andTrue (check _ hs)).1 ht'
  exact ⟨w,x,y,t',hw,hx',hy,ht'',hwx,hyt,by omega⟩

def rows : List Row := [
  ⟨10,1022,[1,2,3,4,5,6,7,8,9]⟩,
  ⟨11,2046,[1,2,3,4,5,6,7,8,9,10]⟩,
  ⟨12,4094,[1,2,3,4,5,6,7,8,9,10,11]⟩,
  ⟨13,8190,[1,2,3,4,5,6,7,8,9,10,11,12]⟩,
  ⟨14,8188,[2,3,4,5,6,7,8,9,10,11,12]⟩,
  ⟨15,24570,[1,3,4,5,6,7,8,9,10,11,12,14]⟩,
  ⟨16,57334,[1,2,4,5,6,7,8,9,10,11,12,14,15]⟩,
  ⟨17,122862,[1,2,3,5,6,7,8,9,10,11,12,14,15,16]⟩,
  ⟨18,122844,[2,3,4,6,7,8,9,10,11,12,14,15,16]⟩,
  ⟨19,384954,[1,3,4,5,7,8,9,10,11,12,14,15,16,18]⟩,
  ⟨20,384884,[2,4,5,6,8,9,10,11,12,14,15,16,18]⟩,
  ⟨21,1433322,[1,3,5,6,7,9,10,11,12,14,15,16,18,20]⟩,
  ⟨22,3530198,[1,2,4,6,7,8,10,11,12,14,15,16,18,20,21]⟩,
  ⟨23,7723950,[1,2,3,5,7,8,9,11,12,14,15,16,18,20,21,22]⟩,
  ⟨24,7722844,[2,3,4,6,8,9,10,12,14,15,16,18,20,21,22]⟩,
  ⟨25,24497850,[1,3,4,5,7,9,10,11,14,15,16,18,20,21,22,24]⟩,
  ⟨26,58056054,[1,2,4,5,6,8,10,11,12,14,15,16,18,20,21,22,24,25]⟩,
  ⟨27,58039020,[2,3,5,6,7,9,11,12,15,16,18,20,21,22,24,25]⟩,
  ⟨28,192239066,[1,3,4,6,7,8,10,12,14,16,18,20,21,22,24,25,27]⟩,
  ⟨29,460639158,[1,2,4,5,7,8,9,11,14,15,18,20,21,22,24,25,27,28]⟩,
  ⟨30,460707692,[2,3,5,6,8,9,10,12,14,15,16,18,20,21,22,24,25,27,28]⟩,
  ⟨31,1534168794,[1,3,4,6,7,9,10,11,15,16,20,21,22,24,25,27,28,30]⟩,
  ⟨32,1534418356,[2,4,5,7,8,10,11,12,14,16,18,20,21,22,24,25,27,28,30]⟩,
  ⟨33,5828287338,[1,3,5,6,8,9,11,12,15,18,21,22,24,25,27,28,30,32]⟩,
  ⟨34,14417221334,[1,2,4,6,7,9,10,12,14,16,18,20,22,24,25,27,28,30,32,33]⟩,
  ⟨35,14414826924,[2,3,5,7,8,10,11,14,15,20,21,24,25,27,28,30,32,33]⟩,
  ⟨36,48779090778,[1,3,4,6,8,9,11,12,14,15,16,18,20,21,22,24,25,27,28,30,32,33,35]⟩,
  ⟨37,117480462006,[1,2,4,5,7,9,10,12,15,16,21,22,25,27,28,30,32,33,35,36]⟩,
  ⟨38,117462879596,[2,3,5,6,8,10,11,14,16,18,20,22,24,27,28,30,32,33,35,36]⟩,
  ⟨39,117493258968,[3,4,6,7,9,11,12,14,15,18,21,24,25,27,28,30,32,33,35,36]⟩,
  ⟨40,117362234800,[4,5,7,8,10,12,15,16,18,20,22,24,25,28,30,32,33,35,36]⟩,
  ⟨41,1216720489314,[1,5,6,8,9,11,14,16,20,21,25,27,30,32,33,35,36,40]⟩,
  ⟨42,1216976574148,[2,6,7,9,10,12,14,15,18,20,21,22,24,27,28,30,32,33,35,36,40]⟩,
  ⟨43,5613965118858,[1,3,7,8,10,11,15,16,18,21,22,25,27,28,32,33,35,36,40,42]⟩,
  ⟨44,5614886542100,[2,4,8,9,11,12,14,16,20,22,24,28,30,32,33,35,36,40,42]⟩,
  ⟨45,23202675070506,[1,3,5,9,10,12,15,18,20,21,24,25,27,30,33,35,36,40,42,44]⟩,
  ⟨46,58382889602134,[1,2,4,6,10,11,14,16,18,21,22,24,25,28,30,32,35,36,40,42,44,45]⟩,
  ⟨47,58390253459628,[2,3,5,7,11,12,14,15,20,22,25,27,32,33,35,36,40,42,44,45]⟩,
  ⟨48,58357217333592,[3,4,6,8,12,15,16,18,20,21,24,27,28,30,32,33,36,40,42,44,45]⟩,
  ⟨49,339792502014642,[1,4,5,7,9,14,16,21,22,24,25,27,28,33,35,40,42,44,45,48]⟩,
  ⟨50,339857848452452,[2,5,6,8,10,14,15,18,20,22,25,28,30,32,35,36,40,42,44,45,48]⟩,
  ⟨51,1465761896172234,[1,3,6,7,9,11,15,16,18,21,24,27,30,33,35,36,40,42,44,45,48,50]⟩,
  ⟨52,1465723546310036,[2,4,7,8,10,12,16,20,22,24,25,27,28,30,32,36,40,42,44,45,48,50]⟩,
  ⟨53,1464597038238504,[3,5,8,9,11,18,20,21,25,28,32,33,35,42,44,45,48,50]⟩,
  ⟨54,1465731835516496,[4,6,9,10,12,14,18,21,22,24,27,30,32,33,36,40,42,44,45,48,50]⟩,
  ⟨55,19475693927697570,[1,5,7,10,11,15,20,22,25,27,28,30,33,35,40,44,45,48,50,54]⟩,
  ⟨56,55508952190900550,[1,2,6,8,11,12,14,16,20,21,24,28,32,35,36,40,42,44,45,48,50,54,55]⟩,
  ⟨57,127547864097264270,[1,2,3,7,9,12,15,21,22,24,25,27,30,32,33,35,36,42,45,48,50,54,55,56]⟩,
  ⟨58,127531332883793180,[2,3,4,8,10,14,16,18,22,25,28,30,33,36,40,42,44,48,50,54,55,56]⟩,
  ⟨59,127560979813812792,[3,4,5,9,11,14,15,24,27,32,35,44,45,48,50,54,55,56]⟩,
  ⟨60,127566556058457200,[4,5,6,10,12,15,16,18,20,24,25,27,28,30,32,33,35,36,40,42,44,45,48,50,54,55,56]⟩,
  ⟨61,1280184555577346274,[1,5,6,7,11,16,21,25,28,33,36,40,45,50,54,55,56,60]⟩,
  ⟨62,1280452798669148612,[2,6,7,8,12,14,18,20,22,27,30,32,35,40,42,44,48,50,54,55,56,60]⟩,
  ⟨63,1279343464716469128,[3,7,8,9,15,18,21,27,28,30,33,35,36,42,45,48,54,55,56,60]⟩,
  ⟨64,10503824868960716562,[1,4,8,9,10,14,16,20,22,24,28,32,36,40,42,44,48,50,54,55,56,60,63]⟩,
  ⟨65,28950318229069270566,[1,2,5,9,10,11,15,20,21,25,30,32,33,35,40,44,45,50,54,55,56,60,63,64]⟩,
  ⟨66,28950603032632302668,[2,3,6,10,11,12,16,18,21,22,24,30,33,36,42,44,45,48,50,54,55,56,60,63,64]⟩,
  ⟨67,102718141021823178906,[1,3,4,7,11,12,22,25,27,32,35,40,42,45,55,56,60,63,64,66]⟩,
  ⟨68,102701512085388677428,[2,4,5,8,12,14,18,20,24,28,32,33,35,36,40,44,48,50,54,56,60,63,64,66]⟩,
  ⟨69,102664395832615289448,[3,5,6,9,14,15,21,24,25,27,33,36,42,44,45,48,54,55,60,63,64,66]⟩,
  ⟨70,102737562792130364624,[4,6,7,10,14,15,16,20,22,25,28,30,35,40,42,45,48,50,54,55,56,60,63,64,66]⟩,
  ⟨71,1283310864613786093986,[1,5,7,8,11,15,16,21,27,35,36,44,50,55,56,60,63,64,66,70]⟩,
  ⟨72,1283293172343480062788,[2,6,8,9,12,16,18,22,24,27,28,30,32,36,40,42,44,45,48,50,54,56,60,63,64,66,70]⟩]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem ok_rows : ok rows = true := by decide +kernel

theorem seed {G : ℕ} (hG : 3326400 ∣ G) {a b z : ℕ}
    (ha : 10 ≤ a) (ha' : a ≤ 72) (hb : 10 ≤ b) (hb' : b ≤ 72)
    (hl : a+b ≤ 2*z+17) (hu : 2*z ≤ a+b+17) :
    ∃ w x y t, Allowed G w ∧ Allowed G x ∧ Allowed G y ∧ Allowed G t ∧
      w+x=a ∧ y+t=b ∧ x+t=z := by
  obtain ⟨w,x,y,t,hw,hx,hy,ht,eq⟩ := realize ok_rows ha ha' hb hb' hl hu
  have f : ∀ v, Allowed 3326400 v → Allowed G v :=
    fun _ h => ⟨h.1,dvd_trans h.2 hG⟩
  exact ⟨w,x,y,t,f _ hw,f _ hx,f _ hy,f _ ht,eq⟩
end SunTiny

-- Generic coprime strides. Uses an explicit Bézout pair u,v.
namespace SunTiny

theorem centered {Z H : ℤ} (hp : 0 < H) :
    ∃ k : ℤ, -(H) ≤ Z-2*H*k ∧ Z-2*H*k ≤ H := by
  refine ⟨(Z+H)/(2*H), ?_⟩
  have a := Int.emod_add_mul_ediv (Z+H) (2*H)
  have b := Int.emod_nonneg (Z+H) (show 2*H ≠ 0 by omega)
  have c := Int.emod_lt_of_pos (Z+H) (show 0 < 2*H by omega)
  omega

theorem narrow {D c b N : ℤ} (hd : 0 < D)
    (lo : (19+c)*D ≤ N) (hi : N ≤ (145-c)*D)
    (lf : -(D*c) ≤ N-2*D*b) (uf : N-2*D*b ≤ D*c) :
    10 ≤ b ∧ b ≤ 72 := by
  have lb : 19 ≤ 2*b :=
    Int.le_of_mul_le_mul_left (a:=D) (by linarith only [lo,uf]) hd
  have ub : 2*b ≤ 145 :=
    Int.le_of_mul_le_mul_left (a:=D) (by linarith only [hi,lf]) hd
  omega

set_option maxHeartbeats 3000000 in
theorem strideSplit {D c R Z u v : ℤ} (hd : 0 < D) (hmax : D ≤ 17)
    (hc : 0 < c) (huv : D*u+c*v=1)
    (hx : (19+c)*D ≤ (2*D+c)*R-2*Z)
    (hX : (2*D+c)*R-2*Z ≤ (145-c)*D)
    (hy : (19+c)*D ≤ 2*Z-c*R)
    (hY : 2*Z-c*R ≤ (145-c)*D) :
    ∃ a b z : ℤ, 10 ≤ a ∧ a ≤ 72 ∧ 10 ≤ b ∧ b ≤ 72 ∧
      a+b ≤ 2*z+17 ∧ 2*z ≤ a+b+17 ∧ a+b=R ∧ D*b+c*z=Z := by
  obtain ⟨k,lk,uk⟩ := centered (Z:=2*Z-c*R-2*D*(u*Z)) (Int.mul_pos hd hc)
  let b := u*Z+c*k
  let z := v*Z-D*k
  have eq : D*b+c*z=Z := by
    dsimp only [b,z]
    calc
      _ = (D*u+c*v)*Z := by ring
      _ = Z := by rw [huv,one_mul]
  have l : -(D*c) ≤ 2*Z-c*R-2*D*b := by
    dsimp only [b]
    linarith only [lk]
  have h : 2*Z-c*R-2*D*b ≤ D*c := by
    dsimp only [b]
    linarith only [uk]
  have ha := narrow (b:=R-b) hd hx hX (by linarith only [h]) (by linarith only [l])
  have hb := narrow hd hy hY l h
  have lz : -D ≤ 2*z-R :=
    Int.le_of_mul_le_mul_left (a:=c) (by linarith only [l,eq]) hc
  have hz : 2*z-R ≤ D :=
    Int.le_of_mul_le_mul_left (a:=c) (by linarith only [h,eq]) hc
  exact ⟨R-b,b,z,ha.1,ha.2,hb.1,hb.2,by omega,by omega,by omega,eq⟩

set_option maxHeartbeats 3000000 in
theorem strideBox {G : ℕ} (hG : 3326400 ∣ G)
    {i j c R B u v : ℤ} (hd : i < j) (hmax : j-i ≤ 17)
    (hc : 0 < c) (huv : (j-i)*u+c*v=1)
    (hx : (19+c)*(j-i) ≤ (2*j+c)*R-2*B)
    (hX : (2*j+c)*R-2*B ≤ (145-c)*(j-i))
    (hy : (19+c)*(j-i) ≤ 2*B-(2*i+c)*R)
    (hY : 2*B-(2*i+c)*R ≤ (145-c)*(j-i)) :
    ∃ w x y t : ℕ, Allowed G w ∧ Allowed G x ∧ Allowed G y ∧ Allowed G t ∧
      (w:ℤ)+x+y+t=R ∧ i*w+(i+c)*x+j*y+(j+c)*t=B := by
  obtain ⟨a,b,z,la,ua,lb,ub,lz,uz,e,f⟩ :=
    strideSplit (R:=R) (Z:=B-i*R) (by omega) hmax hc huv
      (by linarith only [hx]) (by linarith only [hX]) (by linarith only [hy]) (by linarith only [hY])
  obtain ⟨w,x,y,t,hw,hx',hy',ht,ew,ey,ex⟩ :=
    seed (a:=a.toNat) (b:=b.toNat) (z:=z.toNat) hG (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have er : (w:ℤ)+x+y+t=R := by omega
  have eb : (y:ℤ)+t=b := by omega
  have ez : (x:ℤ)+t=z := by omega
  refine ⟨w,x,y,t,hw,hx',hy',ht,er,?_⟩
  calc
    _ = i*((w:ℤ)+x+y+t)+(j-i)*((y:ℤ)+t)+c*((x:ℤ)+t) := by ring
    _ = B := by rw [er,eb,ez]; linarith only [f]
end SunTiny

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- Adapted from CP016 SunRectangle for a new SunTiny seed with stride 1 or 2.
-- New schedule decoding supports arbitrary changes of orientation, five-bit
-- sites, and numeric reflection representatives. The endpoint/gap table
-- now has two 40-bit fields per level.
-- From a seed rectangle on four sites, add the remaining positions
-- one at a time. The two coordinates are masses in a moving basis.
-- The first coordinate absorbs a divisor gap and the second pays only
-- its projection. Reflection swaps the two roles. Each schedule thus
-- covers a whole band, with neither a period nor individual residues.
--
-- Arithmetic checks use kernel reduction. In the divisor table each
-- successive 40-bit field is the endpoint or the gap. In the schedule
-- each move consists of a site index and a divisor-table index.

open Finset
namespace SunGrid

inductive Idx : ℕ → ℕ → ℕ → Prop where
| nil : Idx 0 0 0
| skip {n c m} : Idx n c m → Idx (n+1) c m
| take {n c m} : Idx n c m → Idx (n+1) (c+1) (2^n ||| m)

def Made (k G m : ℕ) (R B : ℤ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i, m.testBit i.val = true → 0 < f i ∧ f i ∣ G) ∧
    (∀ i, m.testBit i.val = false → f i = 0) ∧
    ((∑ i, f i : ℕ) : ℤ) = R ∧ ((∑ i, i.val * f i : ℕ) : ℤ) = B

theorem encode (n : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, i < n) :
    ∃ m, Idx n s.card m ∧ ∀ i : ℕ, m.testBit i = true ↔ i ∈ s := by
  induction n generalizing s with
  | zero =>
    have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by have := hs i hi; omega)
    subst s
    exact ⟨0, Idx.nil, by simp⟩
  | succ n ih =>
    by_cases h : n ∈ s
    · obtain ⟨m,hm,em⟩ := ih (s.erase n) (by
        intro i hi
        obtain ⟨hne,mem⟩ := mem_erase.mp hi
        have := hs i mem
        omega)
      have e : (s.erase n).card + 1 = s.card := card_erase_add_one h
      refine ⟨2^n ||| m,e ▸ Idx.take hm,?_⟩
      intro i
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, em,mem_erase]
      by_cases hin : i = n
      · subst i
        simp [h]
      · simp [hin,Ne.symm hin]
    · obtain ⟨m,hm,em⟩ := ih s (by
        intro i hi
        have hne : i ≠ n := by rintro rfl; exact h hi
        have := hs i hi
        omega)
      exact ⟨m,Idx.skip hm,em⟩

theorem mask {k : ℕ} (s : Finset (Fin k)) :
    ∃ m, Idx k s.card m ∧ ∀ i : Fin k, m.testBit i.val = true ↔ i ∈ s := by
  obtain ⟨m,hm,em⟩ := encode k (s.image Fin.val) (by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact i.isLt)
  rw [card_image_of_injective s Fin.val_injective] at hm
  exact ⟨m,hm,fun i => by rw [em, mem_image]; simp only [Fin.val_inj, exists_eq_right]⟩

end SunGrid

namespace SunGrid

/-- The mass and first moment are integers. Basis directions are doubled positions,
so an initial pair may be centered at a half-integer. -/
def Box (A : ℤ → ℤ → Prop) (p q l h a b : ℤ) : Prop :=
  ∀ R B : ℤ, (q-p)*l ≤ q*R-2*B → q*R-2*B ≤ (q-p)*h →
    (q-p)*a ≤ 2*B-p*R → 2*B-p*R ≤ (q-p)*b → A R B

/-- Every integer from 1 through t lies less than d above some legal coefficient. -/
def Net (F : ℕ) (t d : ℤ) : Prop :=
  ∀ X : ℤ, 1 ≤ X → X ≤ t →
    ∃ c : ℕ, 0 < c ∧ c ∣ F ∧ (c : ℤ) ≤ X ∧ X < c+d

theorem takeCoeff {F : ℕ} {t d W u X : ℤ}
    (net : Net F t d) (td : 0 < t) (last : ∃ c : ℕ, 0 < c ∧ c ∣ F ∧ (c : ℤ) = t)
    (hw : 0 < W) (lo : W*(1+u) ≤ X) (hi : X ≤ W*(t+u+d)) :
    ∃ c : ℕ, 0 < c ∧ c ∣ F ∧ W*u ≤ X-W*c ∧ X-W*c ≤ W*(u+d) := by
  by_cases big : W*(t+u) ≤ X
  · obtain ⟨c,hc,dc,rfl⟩ := last
    exact ⟨c,hc,dc,by linarith, by linarith⟩
  let z := X - W*u
  have h1 : 1 ≤ z / W := (Int.le_ediv_iff_mul_le hw).mpr (by dsimp [z]; linarith)
  have h2 : z / W < t := (Int.ediv_lt_iff_lt_mul hw).mpr (by dsimp [z]; linarith)
  obtain ⟨c,hc,dc,x,y⟩ := net _ h1 h2.le
  have xc := (Int.le_ediv_iff_mul_le hw).mp x
  have yc := (Int.ediv_lt_iff_lt_mul hw).mp y
  dsimp [z] at xc yc
  exact ⟨c,hc,dc,by linarith, by linarith⟩

theorem squeeze {W l h X e a b : ℤ}
    (lo : W*l ≤ X) (hi : X ≤ W*h) (hw : 0 < W)
    (l₀ : a ≤ e*l) (l₁ : a ≤ e*h) (h₀ : e*l ≤ b) (h₁ : e*h ≤ b) :
    W*a ≤ e*X ∧ e*X ≤ W*b := by
  rcases Int.le_total 0 e with he | he
  · constructor
    · linarith only [Int.mul_le_mul_of_nonneg_left l₀ hw.le,
        Int.mul_le_mul_of_nonneg_left lo he]
    · linarith only [Int.mul_le_mul_of_nonneg_left h₁ hw.le,
        Int.mul_le_mul_of_nonneg_left hi he]
  · constructor
    · linarith only [Int.mul_le_mul_of_nonneg_left l₁ hw.le,
        Int.mul_le_mul_of_nonpos_left he hi]
    · linarith only [Int.mul_le_mul_of_nonneg_left h₀ hw.le,
        Int.mul_le_mul_of_nonpos_left he lo]

def Add (A : ℤ → ℤ → Prop) (j : ℤ) (F : ℕ) : ℤ → ℤ → Prop :=
  fun R B => ∃ c : ℕ, 0 < c ∧ c ∣ F ∧ A (R-c) (B-j*c)

/-- Replace the left direction p by twice the new site j. -/
theorem extend {A : ℤ → ℤ → Prop} {p q l h a b j u v w d t : ℤ} {F : ℕ}
    (old : Box A p q l h a b)
    (net : Net F t d) (td : 0 < t) (last : ∃ c : ℕ, 0 < c ∧ c ∣ F ∧ (c : ℤ) = t)
    (pq : p < q) (jq : 2*j < q)
    (left : (q-p)*l ≤ (q-2*j)*u)
    (right : (q-2*j)*(u+d) ≤ (q-p)*h)
    (a₀ : (q-p)*(a-v) ≤ (2*j-p)*u)
    (a₁ : (q-p)*(a-v) ≤ (2*j-p)*(u+d))
    (b₀ : (2*j-p)*u ≤ (q-p)*(b-w))
    (b₁ : (2*j-p)*(u+d) ≤ (q-p)*(b-w)) :
    Box (Add A j F) (2*j) q (1+u) (t+u+d) v w := by
  intro R B x₀ x₁ y₀ y₁
  have hw : 0 < q-2*j := by omega
  have hp : 0 ≤ q-p := by omega
  obtain ⟨c,hc,dc,lo,hi⟩ := takeCoeff net td last hw x₀ x₁
  obtain ⟨s₀,s₁⟩ := squeeze lo hi hw a₀ a₁ b₀ b₁
  refine ⟨c,hc,dc,old _ _ ?_ ?_ ?_ ?_⟩
  · linarith only [left,lo]
  · linarith only [right,hi]
  · apply Int.le_of_mul_le_mul_left _ hw
    linarith only [s₀,Int.mul_le_mul_of_nonneg_left y₀ hp]
  · apply Int.le_of_mul_le_mul_left _ hw
    linarith only [s₁,Int.mul_le_mul_of_nonneg_left y₁ hp]

theorem reverse {A : ℤ → ℤ → Prop} {p q l h a b : ℤ} (old : Box A p q l h a b) :
    Box (fun R B => A R (-B)) (-q) (-p) a b l h := by
  intro R B x₀ x₁ y₀ y₁
  exact old _ _ (by linarith) (by linarith) (by linarith) (by linarith)

theorem none {k G : ℕ} : Made k G 0 0 0 := by
  refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩ <;> simp

theorem put {k G m j : ℕ} {R B : ℤ}
    (hj : j < k) (free : m.testBit j = false)
    (add : Add (Made k G m) j G R B) : Made k G (2^j ||| m) R B := by
  obtain ⟨c,hc,dc,f,hf,hz,e,t⟩ := add
  let y : Fin k := ⟨j,hj⟩
  have fy : f y = 0 := hz _ free
  refine ⟨fun i => f i + if i = y then c else 0, ?_, ?_, ?_, ?_⟩
  · intro i h
    by_cases he : i = y
    · subst i
      simp [fy,hc,dc]
    · have ne : j ≠ i.val := fun hx => he (Fin.ext hx.symm)
      simp [Nat.testBit_or,ne] at h
      simpa [he] using hf i h
  · intro i h
    simp [Nat.testBit_or,Nat.testBit_two_pow] at h
    have ne : i ≠ y := fun he => h.1 (congrArg Fin.val he.symm)
    simp [ne,hz _ h.2]
  · rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ y),Int.natCast_add,e]
    omega
  · simp only [Nat.mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',
      if_pos (mem_univ y),Int.natCast_add,Int.natCast_mul,t]
    change B-j*c+j*c=B
    ring

theorem mono {A C : ℤ → ℤ → Prop} {p q l h a b : ℤ}
    (w : Box A p q l h a b) (u : ∀ R B, A R B → C R B) :
    Box C p q l h a b :=
  fun R B h₁ h₂ h₃ h₄ => u R B (w R B h₁ h₂ h₃ h₄)


def startMask (s t c : ℕ) :=
  2^(t+c) ||| (2^t ||| (2^(s+c) ||| (2^s ||| 0)))

theorem initial {k G s t c : ℕ} {L H u v : ℤ}
    (hs : s+c < t) (ht : t+c < k) (hc : 0 < c)
    (hm : t ≤ s+17) (huv : ((t:ℤ)-s)*u+c*v=1)
    (hl : 19+(c:ℤ) ≤ 2*L) (hh : 2*H ≤ 145-(c:ℤ))
    (p : 3326400 ∣ G) :
    Box (Made k G (startMask s t c)) (2*s+c) (2*t+c) L H L H := by
  intro R B x X y Y
  have hd : 0 ≤ (t:ℤ)-s := by omega
  have left := Int.mul_le_mul_of_nonneg_right hl hd
  have right := Int.mul_le_mul_of_nonneg_right hh hd
  obtain ⟨a,b,d,f,ha,hb,hd',hf,e,g⟩ :=
    SunTiny.strideBox (B:=B) (R:=R) p (by omega) (by omega) (by omega) huv
      (by linarith only [left,x]) (by linarith only [right,X])
      (by linarith only [left,y]) (by linarith only [right,Y])
  refine put ht ?_ ⟨f,hf.1,hf.2,?_⟩
  · simp [Nat.testBit_or, Nat.testBit_two_pow]; omega
  refine put (j := t) (by omega) ?_ ⟨d,hd'.1,hd'.2,?_⟩
  · simp [Nat.testBit_or, Nat.testBit_two_pow]; omega
  refine put (j := s+c) (by omega) ?_ ⟨b,hb.1,hb.2,?_⟩
  · simp [Nat.testBit_two_pow]; omega
  refine put (j := s) (by omega) (by simp) ⟨a,ha.1,ha.2,?_⟩
  simp only [Int.natCast_add]
  rw [show R-f-d-b-a=0 by omega,
    show B-((t:ℤ)+c)*f-t*d-((s:ℤ)+c)*b-s*a=0 by linarith only [g]]
  exact none

end SunGrid

namespace SunGrid

def radix : ℕ := 1099511627776
def Code (T i : ℕ) : ℕ := T >>> (80*i)
def top (T i : ℕ) : ℕ := Code T i % radix
def gap (T i : ℕ) : ℕ := Code T i / radix % radix

def chain (G d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, v, _ => v == 1 && decide (0 < d)
  | n+1, v, z =>
    let w := z % radix
    decide (0 < v) && (G % v == 0) && decide (v ≤ w+d) &&
      chain G d n w (z / radix)

def Good (G t d : ℕ) := 0 < t ∧ t ∣ G ∧ Net G t d

theorem chain_sound {G d n v z : ℕ} (ok : chain G d n v z = true) : Good G v d := by
  induction n generalizing v z with
  | zero =>
    simp [chain] at ok
    obtain ⟨rfl,h⟩ := ok
    refine ⟨by decide,one_dvd _,?_⟩
    intro X lo hi
    exact ⟨1,by decide,one_dvd _,by omega,by omega⟩
  | succ n ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨a,b⟩,c⟩,r⟩ := ok
    obtain ⟨x,y,w⟩ := ih r
    refine ⟨a,Nat.dvd_of_mod_eq_zero b,?_⟩
    intro X lo hi
    by_cases h : X ≤ (↑(z % radix) : ℤ)
    · exact w X lo h
    by_cases h' : X = (v:ℤ)
    · obtain ⟨_,_,_,_,e⟩ := w _ (by omega) le_rfl
      obtain ⟨i,_,_,p,q⟩ := w _ (by omega) le_rfl
      exact ⟨v,a,Nat.dvd_of_mod_eq_zero b,by omega,by omega⟩
    exact ⟨z%radix,x,y,by omega,by omega⟩

def Nets (G T n : ℕ) : Prop := ∀ i : ℕ, i < n → Good G (top T i) (gap T i)

def chains (G T : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => true
  | _i+1, [] => false
  | i+1, (n,z)::xs =>
    chain G (gap T i) n (top T i) z && chains G T i xs

theorem chains_sound {G T n : ℕ} {xs : List (ℕ × ℕ)}
    (ok : chains G T n xs = true) : Nets G T n := by
  induction n generalizing xs with
  | zero => exact fun i h => False.elim (by omega)
  | succ n ih =>
    cases xs with
    | nil => simp [chains] at ok
    | cons c xs =>
      obtain ⟨l,z⟩ := c
      simp only [chains,Bool.and_eq_true] at ok
      intro i hi
      by_cases e : i = n
      · subst i
        exact chain_sound ok.1
      exact ih ok.2 i (by omega)

end SunGrid
namespace SunGrid

structure Rect where
  p : ℤ
  q : ℤ
  l : ℤ
  h : ℤ
  a : ℤ
  b : ℤ
  m : ℕ
  neg : Bool
  ok : Bool

def Rect.turn (r : Rect) : Rect := ⟨-r.q,-r.p,r.a,r.b,r.l,r.h,r.m,!r.neg,r.ok⟩

def flip (n : Bool) (B : ℤ) := if n then -B else B

def Realizes (k G m : ℕ) (n : Bool) (R B : ℤ) := Made k G m R (flip n B)

def Fits (k G : ℕ) (r : Rect) : Prop := r.ok = true →
  Box (Realizes k G r.m r.neg) r.p r.q r.l r.h r.a r.b

theorem turned {k G : ℕ} {r : Rect} (fit : Fits k G r) : Fits k G r.turn := by
  intro ok
  refine mono (reverse (fit ok)) ?_
  intro R B h
  change Made k G r.m R (flip (!r.neg) B)
  change Made _ _ _ _ (flip r.neg (-B)) at h
  have : flip (!r.neg) B = flip r.neg (-B) := by cases r.neg <;> simp [flip]
  rwa [this]


def seed (k s t c : ℕ) (L U u v : ℤ) : Rect :=
  ⟨2*s+c,2*t+c,L,U,L,U,startMask s t c,false,
    decide (s+c < t) && decide (t+c < k) && decide (0 < c) &&
    decide (t ≤ s+17) && (((t:ℤ)-s)*u+c*v == 1) &&
    decide (19+(c:ℤ) ≤ 2*L) && decide (2*U ≤ 145-(c:ℤ))⟩

theorem seed_fit {k G s t c : ℕ} {L U u v : ℤ} (p : 3326400 ∣ G) :
    Fits k G (seed k s t c L U u v) := by
  intro ok
  simp only [seed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,h⟩,e⟩,f⟩,l⟩,r⟩ := ok
  exact initial a b h e f l r p
def bump (k N : ℕ) (r : Rect) (i z : ℕ) (t d u v w : ℤ) : Rect :=
  let j := flip r.neg i
  let D := r.q-r.p
  let W := r.q-2*j
  let e := 2*j-r.p
  ⟨2*j,r.q,1+u,t+u+d,v,w,2^i ||| r.m,r.neg,
   r.ok && decide (i < k) && !(r.m.testBit i) && decide (z < N) &&
   decide (r.p < r.q) && decide (2*j < r.q) &&
   decide (D*r.l ≤ W*u) && decide (W*(u+d) ≤ D*r.h) &&
   decide (D*(r.a-v) ≤ e*u) && decide (D*(r.a-v) ≤ e*(u+d)) &&
   decide (e*u ≤ D*(r.b-w)) && decide (e*(u+d) ≤ D*(r.b-w))⟩

theorem put_flip {k G m i : ℕ} {n : Bool} {R B : ℤ} (hi : i < k)
    (free : m.testBit i = false)
    (h : Add (Realizes k G m n) (flip n i) G R B) :
    Realizes k G (2^i ||| m) n R B := by
  obtain ⟨c,hc,dc,h⟩ := h
  refine put hi free ⟨c,hc,dc,?_⟩
  change Made _ _ _ _ (flip n (B-flip n i*c)) at h
  have : flip n (B-flip n i*c) = flip n B-i*c := by cases n <;> simp [flip]; ring
  rwa [this] at h

theorem bump_fit {k G T N i z : ℕ} {r : Rect} {u v w : ℤ}
    (nets : Nets G T N) (old : Fits k G r) :
    Fits k G (bump k N r i z (top T z) (gap T z) u v w) := by
  intro ok
  simp only [bump,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h,e⟩,f⟩,zz⟩,pq⟩,jq⟩,l⟩,a⟩,b⟩,c⟩,d⟩,x⟩ := ok
  obtain ⟨t,dt,nt⟩ := nets z zz
  have hs := extend (old h) nt (by omega) ⟨_,t,dt,rfl⟩ pq jq l a b c d x
  exact mono hs (fun _ _ => put_flip e f)

def grow (k N T : ℕ) (r : Rect) (i z : ℕ) : Rect :=
  let j := flip r.neg i
  let D := r.q-r.p
  let W := r.q-2*j
  let e := 2*j-r.p
  let d : ℤ := gap T z
  let u := -((-r.l*D)/W)
  let v := r.a - (min (e*u) (e*(u+d)))/D
  let w := r.b + (min (-e*u) (-e*(u+d)))/D
  (bump k N r i z (top T z) d u v w).turn


def root (k c : ℕ) : Rect :=
  let s := c%32
  let t := c/32%32
  if c.testBit 10 then seed k s t 2 11 71 1 ((1-((t:ℤ)-s))/2)
  else seed k s t 1 10 72 0 1

def orient (r : Rect) (c : ℕ) := if c.testBit 12 then r.turn else r

theorem orient_fit {k G : ℕ} {r : Rect} (h : Fits k G r) (c : ℕ) :
    Fits k G (orient r c) := by
  unfold orient
  split
  · exact turned h
  · exact h

def walk (k N T : ℕ) : ℕ → ℕ → Rect
  | 0,c => root k c
  | n+1,c => grow k N T (orient (walk k N T n (c/8192)) c) (c%32) (c/32%128)

theorem walk_fit {k G T N : ℕ} (nets : Nets G T N) (p : 3326400 ∣ G) (n c : ℕ) :
    Fits k G (walk k N T n c) := by
  induction n generalizing c with
  | zero =>
    simp only [walk,root]
    split <;> exact seed_fit p
  | succ n ih =>
    exact turned (bump_fit nets (orient_fit (ih (c/8192)) c))
def normal (r : Rect) : Rect := if r.neg then r.turn else r

theorem normal_box {k G : ℕ} {r : Rect} (fit : Fits k G r) (ok : (normal r).ok = true) :
    Box (Made k G (normal r).m) (normal r).p (normal r).q (normal r).l
      (normal r).h (normal r).a (normal r).b := by
  have f : Fits k G (normal r) := by unfold normal; split; exact turned fit; exact fit
  have n : (normal r).neg = false := by unfold normal; split <;> simp_all [Rect.turn]
  have a := f ok
  rw [n] at a
  exact a

end SunGrid

namespace SunGrid

structure Plan where
  k : ℕ
  T : ℕ
  N : ℕ
  n : ℕ
  left : ℤ
  right : ℤ

def Plan.goal (s : Plan) (G m : ℕ) (L U : ℤ) : Prop :=
  ∀ R B : ℤ, L ≤ R → R ≤ U → s.left*R ≤ 2000*B → 2000*B ≤ s.right*R → Made s.k G m R B

def covers (r : Rect) (s : Plan) (m : ℕ) (L U : ℤ) : Bool :=
  let q := 1000*r.q
  let p := 1000*r.p
  let D := q-p
  r.ok && (r.m == m) && decide (p ≤ s.left) && decide (s.right ≤ q) &&
  decide (D*r.l ≤ (q-s.right)*L) && decide ((q-s.left)*U ≤ D*r.h) &&
  decide (D*r.a ≤ (s.left-p)*L) && decide ((s.right-p)*U ≤ D*r.b)

theorem box_sound {r : Rect} {s : Plan} {G m : ℕ} {L U : ℤ}
    (fit : Fits s.k G r) (valid : covers (normal r) s m L U = true)
    (lr : s.left ≤ s.right) : s.goal G m L U := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨o,e⟩,pl⟩,sq⟩,al⟩,au⟩,bl⟩,bu⟩ := valid
  subst m
  intro R B x y h j
  refine normal_box fit o R B ?_ ?_ ?_ ?_
  · have z := Int.mul_le_mul_of_nonneg_left x
      (show 0 ≤ 1000*(normal r).q-s.right by omega)
    linarith only [z,al,j]
  · have z := Int.mul_le_mul_of_nonneg_left y
      (show 0 ≤ 1000*(normal r).q-s.left by omega)
    linarith only [z,au,h]
  · have z := Int.mul_le_mul_of_nonneg_left x
      (show 0 ≤ s.left-1000*(normal r).p by omega)
    linarith only [z,bl,h]
  · have z := Int.mul_le_mul_of_nonneg_left y
      (show 0 ≤ s.right-1000*(normal r).p by omega)
    linarith only [z,bu,j]

def schedules (s : Plan) (m : ℕ) (U : ℤ) : ℕ → ℤ → ℕ → Bool
 | 0,L,z => covers (normal (walk s.k s.N s.T s.n z)) s m L U
 | n+1,L,z =>
   let H : ℤ := z % 4294967296
   let c := (z >>> 32) % (2^120)
   covers (normal (walk s.k s.N s.T s.n c)) s m L H &&
     schedules s m U n (H+1) (z >>> 152)

theorem schedules_sound {s : Plan} {G m n z : ℕ} {L U : ℤ}
    (nets : Nets G s.T s.N) (p : 3326400 ∣ G) (lr : s.left ≤ s.right)
    (ok : schedules s m U n L z = true) : s.goal G m L U := by
  induction n generalizing L z with
  | zero => exact box_sound (walk_fit nets p s.n z) ok lr
  | succ n ih =>
    simp only [schedules,Bool.and_eq_true] at ok
    have h₁ := box_sound (walk_fit nets p _ _) ok.1 lr
    have h₂ := ih ok.2
    intro R B a b c d
    by_cases e : R ≤ (↑(z % 4294967296) : ℤ)
    · exact h₁ R B a e c d
    exact h₂ R B (by omega) b c d

def AllMasks (Q : ℕ → Prop) (n c m : ℕ) : Prop :=
  ∀ u : ℕ, Idx n c u → Q (m ||| u)

theorem split_masks {Q : ℕ → Prop} {n c m : ℕ} (h : AllMasks Q n (c+1) m)
    (t : AllMasks Q n c (m ||| 2^n)) : AllMasks Q (n+1) (c+1) m := by
  intro u i
  cases i with
  | skip a => exact h _ a
  | take a => rw [← Nat.or_assoc]; exact t _ a

theorem count_le {n c m : ℕ} (h : Idx n c m) : c ≤ n := by
  induction h <;> omega

theorem no_masks {Q : ℕ → Prop} {n c m : ℕ} (h : n < c) : AllMasks Q n c m :=
  fun _ i => False.elim ((count_le i).not_gt h)

def scan (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,c,m,z => c != 0 || f m z
  | n+1,0,m,z => scan f n 0 m z
  | n+1,c+1,m,z =>
    if n < c+1 then scan f n c (m ||| 2^n) z
    else scan f n (c+1) m ((z >>> 16) % (2^(z%65536))) &&
      scan f n c (m ||| 2^n) (z >>> (16 + z%65536))

theorem scan_sound {Q : ℕ → Prop} {f : ℕ → ℕ → Bool}
    (valid : ∀ m z, f m z = true → Q m) {n c m z : ℕ}
    (ok : scan f n c m z = true) : AllMasks Q n c m := by
  induction n generalizing c m z with
  | zero =>
    intro u i
    cases i with
    | nil => simp [scan] at ok; simpa using valid m z ok
  | succ n ih =>
    cases c with
    | zero =>
      intro u i
      cases i with
      | skip a => exact ih (c := 0) (z := z) (m:=m) ok _ a
    | succ c =>
      simp only [scan] at ok
      split at ok
      · exact split_masks (no_masks (by omega)) (ih ok)
      · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
        exact split_masks (ih a) (ih b)

def checker (s : Plan) (L U : ℤ) (m z : ℕ) := schedules s m U (z%4) L (z >>> 2)

theorem block {s : Plan} {G n c m z : ℕ} {L U : ℤ}
    (nets : Nets G s.T s.N) (p : 3326400 ∣ G) (lr : s.left ≤ s.right)
    (ok : scan (checker s L U) n c m z = true) :
    AllMasks (fun w => s.goal G w L U) n c m :=
  scan_sound (f := checker s L U) (fun _ _ h => schedules_sound nets p lr h) ok

end SunGrid

open Finset
namespace SunGrid

def canonical (k m : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    if m.testBit n = m.testBit (k-1-n) then canonical k m n else m.testBit (k-1-n)

theorem cardinality {k c m : ℕ} (h : Idx k c m) :
    ((range k).filter (fun i => m.testBit i = true)).card = c ∧
      ∀ i, k ≤ i → m.testBit i = false := by
  induction h with
  | nil => simp
  | @skip n c m _ ih =>
    constructor
    · rw [range_add_one,filter_insert,if_neg (by simp [ih.2 n le_rfl])]
      exact ih.1
    · exact fun i e => ih.2 _ (by omega)
  | @take n c m _ ih =>
    constructor
    · have e : (range n).filter (fun i => (2^n ||| m).testBit i = true) =
          (range n).filter (fun i => m.testBit i = true) := by
        apply filter_congr
        intro i hi
        have ne : n ≠ i := (mem_range.mp hi).ne'
        simp [Nat.testBit_or,ne]
      rw [range_add_one,filter_insert,if_pos (by simp [Nat.testBit_or]),e,
        card_insert_of_notMem (by simp),ih.1]
    · intro i e
      have ne : n ≠ i := by omega
      simp [Nat.testBit_or,ne,ih.2 i (by omega)]

def Reversed (k m v : ℕ) : Prop :=
  ∀ i, i < k → v.testBit i = m.testBit (k-1-i)

theorem other {k c m : ℕ} (h : Idx k c m) : ∃ v, Idx k c v ∧ Reversed k m v := by
  let s := (range k).filter (fun i => m.testBit i = true)
  let rev := fun i : ℕ => k-1-i
  have lt (i : ℕ) (hi : i ∈ s) : i < k := mem_range.mp (mem_filter.mp hi).1
  have ec : (s.image rev).card = c := by
    rw [card_image_of_injOn]
    · exact (cardinality h).1
    intro i hi j hj he
    have a := lt i hi
    have b := lt j hj
    dsimp [rev] at he
    omega
  obtain ⟨v,hv,ev⟩ := encode k (s.image rev) (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := lt j hj
    dsimp [rev]
    omega)
  rw [ec] at hv
  refine ⟨v,hv,?_⟩
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [ev,mem_image]
  constructor
  · rintro ⟨j,hj,e⟩
    have := lt j hj
    dsimp [rev] at e
    rw [show k-1-i=j by omega]
    exact (mem_filter.mp hj).2
  · exact fun he => ⟨k-1-i,mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩,by dsimp [rev]; omega⟩

theorem preference {k m v : ℕ} (h : Reversed k m v) {n : ℕ} (l : n ≤ k) :
    canonical k m n = true ∨ canonical k v n = true := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    have e := h n (by omega)
    have f := h (k-1-n) (by omega)
    rw [show k-1-(k-1-n)=n by omega] at f
    rw [canonical,canonical,e,f]
    by_cases q : m.testBit n = m.testBit (k-1-n)
    · rw [if_pos q,if_pos q.symm]
      exact ih (by omega)
    rw [if_neg q,if_neg (Ne.symm q)]
    cases a : m.testBit n <;> cases b : m.testBit (k-1-n) <;> simp_all

theorem reverse_sums {k : ℕ} (f : Fin k → ℕ) :
    (∑ i : Fin k, f i.rev) = ∑ i : Fin k, f i ∧
    (∑ i : Fin k, i.val * f i.rev) + (∑ i : Fin k, i.val * f i) = (k-1) * ∑ i : Fin k, f i := by
  refine ⟨Equiv.sum_comp Fin.revPerm f,?_⟩
  have e := Equiv.sum_comp Fin.revPerm (fun i : Fin k => i.rev.val * f i)
  change (∑ i : Fin k, i.rev.rev.val * f i.rev) = ∑ i : Fin k, i.rev.val * f i at e
  simp only [Fin.rev_rev] at e
  rw [e,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← Nat.add_mul,show i.rev.val+i.val=k-1 by rw [Fin.val_rev];omega]

theorem reverse_made {k G m v : ℕ} {R B : ℤ} (h : Reversed k m v)
    (a : Made k G v R ((↑(k-1:ℕ):ℤ)*R-B)) : Made k G m R B := by
  obtain ⟨f,hf,hz,ef,ez⟩ := a
  have rev (i : Fin k) : v.testBit i.rev.val = m.testBit i.val := by
    rw [h _ i.rev.isLt,show k-1-i.rev.val=i.val by rw [Fin.val_rev]; omega]
  have e := reverse_sums f
  refine ⟨fun i => f i.rev,fun i hi => hf _ ((rev i).trans hi),
    fun i hi => hz _ ((rev i).trans hi),by rw [e.1,ef],?_⟩
  have u := congrArg (fun n : ℕ => (n:ℤ)) e.2
  simp only [Int.natCast_add,Int.natCast_mul] at u
  rw [ef,ez] at u
  change ((∑ i : Fin k, i.val * f i.rev : ℕ):ℤ) = B
  omega

def closeHalf (k : ℕ) (Q : ℕ → Prop) (m : ℕ) := canonical k m k = true → Q m

theorem use_half {k c : ℕ} {Q : ℕ → Prop} (hk : k ≤ k)
    (rest : ∀ m v, Reversed k m v → Q v → Q m)
    (cert : AllMasks (closeHalf k Q) k c 0) : ∀ m, Idx k c m → Q m := by
  intro m h
  obtain ⟨v,hv,rv⟩ := other h
  rcases preference rv hk with p | p
  · have z := cert m h
    rw [Nat.zero_or] at z
    exact z p
  apply rest m v rv
  have z := cert v hv
  rw [Nat.zero_or] at z
  exact z p

def pair0 (m : ℕ) : Bool := m.testBit 0 == m.testBit 16

theorem pair0_rev {m v : ℕ} (h : Reversed 17 m v) : pair0 v = pair0 m := by
  have x : v.testBit 0 = m.testBit 16 := h 0 (by decide)
  have y : v.testBit 16 = m.testBit 0 := h 16 (by decide)
  unfold pair0
  rw [x,y]
  cases m.testBit 0 <;> cases m.testBit 16 <;> rfl

def pair1 (m : ℕ) : Bool := m.testBit 1 == m.testBit 15

theorem pair1_rev {m v : ℕ} (h : Reversed 17 m v) : pair1 v = pair1 m := by
  have x : v.testBit 1 = m.testBit 15 := h 1 (by decide)
  have y : v.testBit 15 = m.testBit 1 := h 15 (by decide)
  unfold pair1
  rw [x,y]
  cases m.testBit 1 <;> cases m.testBit 15 <;> rfl

def qualifies (m : ℕ) : Bool := (pair0 m == true) && (pair1 m == false)

def Selected (Q : ℕ → Prop) (m : ℕ) : Prop := qualifies m = true → Q m

theorem qualifies_rev {m v : ℕ} (h : Reversed 17 m v) : qualifies v = qualifies m := by
  unfold qualifies
  rw [pair0_rev h,pair1_rev h]

theorem use_selected {c : ℕ} {Q : ℕ → Prop}
    (rest : ∀ m v, Reversed 17 m v → Q v → Q m)
    (cert : AllMasks (closeHalf 17 (Selected Q)) 17 c 0) :
    ∀ m, Idx 17 c m → Selected Q m := by
  refine use_half (by decide) ?_ cert
  intro m v h f x
  exact rest m v h (f ((qualifies_rev h).trans x))

def filterHalf (k : ℕ) (f : ℕ → ℕ → Bool) (m z : ℕ) :=
  if canonical k m k then (if qualifies m = true then f m z else true) else true

theorem reduced_block {s : Plan} {G n c m z : ℕ} {L U : ℤ}
    (nets : Nets G s.T s.N) (p : 3326400 ∣ G) (lr : s.left ≤ s.right)
    (ok : scan (filterHalf s.k (checker s L U)) n c m z = true) :
    AllMasks (closeHalf s.k (Selected (fun w => s.goal G w L U))) n c m := by
  refine scan_sound (f:=filterHalf s.k (checker s L U)) ?_ ok
  intro u a good canon hit
  rw [filterHalf,if_pos canon,if_pos hit] at good
  exact schedules_sound nets p lr good

end SunGrid

open Finset
namespace SunGrid

theorem project {k G m R B : ℕ} {A : Finset (Fin k)}
    (h : ∀ i : Fin k, m.testBit i.val = true ↔ i ∈ A)
    (proof : Made k G m R B) :
    ∃ c : Fin k → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ G) ∧
      (∑ i ∈ A, c i) = R ∧ (∑ i ∈ A, i.val * c i) = B := by
  obtain ⟨f,hf,hz,x,y⟩ := proof
  have zero (i : Fin k) (hi : i ∉ A) : f i = 0 := by
    apply hz i
    cases e : m.testBit i.val
    · rfl
    exact False.elim (hi ((h i).mp e))
  refine ⟨f,fun i hi => hf i ((h i).mpr hi),?_,?_⟩
  · rw [sum_subset (subset_univ A) (fun i _ hi => zero i hi)]
    omega
  · rw [sum_subset (subset_univ A) (fun i _ hi => by rw [zero i hi,mul_zero])]
    omega

end SunGrid

namespace SunGrid

def table : ℕ := 1448690875518865211968134836478448022302276985253007305432991381049829300937821426018515868342347861456439375831083000714998364006260898059600581879282962593556336685925271021470818226742004153871988988404987905819947591308145690759891334997225002722592334440547666886771918875158040091121072670790576892894720036976875245456034542506519364537400547020680611612231878406792303174785893446847123140392276984554895312125955172483762670019032252305427129648784192548500381833891190148633753869069332008200643785578257524213838734698664208980185063062869229101614366758283315186569475717786985127898044402487462121510938720849195768578146660274047495642313841007495493303797231862785100961630464673321097154320679664379091109228366700381253288407733817915686938154291648390828833655855577621205597648256426033251050880954787899018644957803524357849444717082286022467287973912660817181955961071332947229676238071939437998339021977569196707857320322818478582029021523606811686272601726931065726764068726025545459129105854280693968678659390422934370900666469627891272189858507869789975826734130263183366116744753744356760102208256769283314375805821759607026699102812866413274257189579078615879049781648191870437870878634004205245926593485989738348867017905801695013988881604925186838020028490577379007277957877088743423546214542769442095205193673422437373630899341175117415786051935091100712094476905456105589739960045394740678005548697509914177951083702962225099456095906331094805460381196991411212220814581356848802563645668590580078608708236983155439409085819661131827916189239040458323058217867376004311990716334029885244065768903362286248831380172204032948590732804924550058824851891930499044877910991552017332418872208580240469335174124748156401082338337982020983304751711814195215280753699272659742997695664517667740068273038434239023074179690932108123350767906134245048613450242390696763647903151976460235990123402943339515739953961119893771266062220491936153108196016502773021916143252168894855432094785427602588720623822706578153751625751802000717542645505158996478145285553697969908700686554855609514899477801398931637561948906569890853411310745857221456647964998675545670733954652422457459235204389353786405661961363278970541310680
def samples : List (ℕ × ℕ) := [
(22,7331790080154969616021749405583362459801336992604953033664966538277178095298881936158704262509082353719975998970009949841679124124745846837650927905645228240664315609418585359391152009273356552877203229189397470752928751450281708318130519926974724288000),
(21,6668194261050485792301346934634490209442549216705681731391036315660871352931241269359809185648574918004311767901498860177285771934911598455695587926704612046120424802589936419272775380913274343555825094936832624738070977612320473359148210176),
(23,8061210903092954316872507429623006950868578918403155499822167747317859309420232590343247725791743547065124412446595164584608933153561734106658914225317430554355711304059068561329742526568884243767704888541809259849245967329145851164334563846059547910135676379648000),
(30,15660121375766528860073077775456626392876766240672010933060836933794643254344166972819182589869472792340243236538729487112883321322918831928058094564814469211764565697759800071592918564409649133678236266561705602205008391704768551589212444124990977085552239840435639379182123159450409934188357956971077631732291362177515468557524897599456860608312832),
(31,17218634243476313894641744563245928221392679443618637297527603475681806622808935779671544887096537055891297953320368083123980491425430750720911406611315371516176814006213955419082052498136470892191751551525375577388591876845326614443787728761771995921610889172332252702002917078156617897135337778457586480120875912477158684478928506906384086429557036052740247552),
(33,20815935236353740966440379642862597235716613865626989896403674518349346670677902760590150408722776573170483540785452737517451182822446869857433641126523763863198020401355716778903208403277625697477104204197895186450003890023275908466202762255884595253084733650510403267404186809572964739962943956456031774543753546714601293070518244091916198569215843720038854806668842639886485302253568),
(32,18931968013728367622784127285005462965608688335992364977419426022051440763326698132215251420719528508213431521204142494406912407718073123798996382524401185587778861642825527597850851209551275918699364417379116647479864961928708493275190008589893922305396489495005952485323662495584708275858601977883024851592811993849611856230179451221628574360405376973476391766920003844096),
(33,20815874312683133657302242153959625222090170552180202515628268900097695220561214233064750264732719556395183301738538377386868564766765990336473362031185682303547406998919808464086942012437805542475628012207478461573085916607273327536463184285124729263495385320838604312160980359080433595297656366658213814408014044250029453160753103888798823488532357320299574284308589187587681007139840),
(31,17218543951006818659358566475393102457193027863415671943394677557641213670168813359350913625862300262574119120613303583004753022147190362721112427794590318919014641958735865824864637279505012740949888499045798679940097378095182878810795125353996724700828613536825269470961024576318748498450729179918226121908902303734410367990515578841535247978347188030566895616),
(39,36778537063302154931374175543549225157682343567180719359471986894600581687817988937497772568743891308591741605143747574127005834572487532264305211194010497749086627729001260598012371219724302971488991805557529888988386999661351949118878090114105014989926023327407615422241883438011065411595196716564609093815272114452701925529228780010915859648297101776624525435187005154454949492431742108426636172013935598150341084265443200246767629122166819235961475553280),
(39,36778548084076113936213033019352061848672827793007029067900735673875055064399131192813374147518167339430979205974341765537866496595994122158876957906217927335338378988854811358561802655687034111684976121945207947635385156932857724134628427864735135313770577598150375731468134002442722175680933320925150465980250974081252785786056040772655405001222205778546032225108384761293472990253270683165818889378636726701499306593310242581049198387539752996367271502640),
(64,394084436280554899431855012253825400526026595023731237591470280318256333912369048378960428455881491525736158454532402659946834843414652357019696563666434103131425487527040596624539302774279944802409494731340147941972592191007139393151942450470987092989562476389199841978681411336716192116775514502332150089574707326235291707277286911421744980518110010437535305572495060285071106568015896111346530790176379371125601236882600591371080274346996861143030303530830264639671574114255361840359429685167296547547960124917497323337621304169897809347763744330734623677730140065767010885742300031989930211157873531647996668685417620970978323659588413509496221575441598140689560031489119226719262204297800433189709495558362028303685121315910354548383898921099183707232256),
(65,433300391868947116256350174942576736999256268865055190179893482200173057316956195878139134816135926138191214452995597054193334430686689338104180905445866121015750805948156113414033522801902196391883503357959784369143127844008416778860690937368531486548524872706537838014008712756152462464551647636198416462003368928626517901379969731764763049126798166110989256361375649004005973599880381876927562127374844479019725185502291444892440309546133865439581960134189111792204829524210995178436871460164400942441389021003164228358073099313390708598987071442538596289071750983944745256771626497576825242737076325852822587909552356413079719940395092894378002564259878019511490650935375012994418677285396608773265655122735788294457425860839442140104286901363040228770498444705391744),
(68,575954976590800076871039037890595790623135293857148916172394555565955220414661219373353690175906053484087313587160173882049014087993199264427999291835776532742274586929087868029836253153743358678949487972277180302165729544470652461935303692933513859868906865517121908777768508637180612068859610399937931326903685509877305303327615951196032767997686684386151599243008124642432196120224801670189901139290321357029308124332651748149368870548813305469473682527340275912788650363740365237596048259995675498676680429160029296848918248219413026590330468147680721007537944012480876028809229376813240607524955531647713163106988667646077579119134674472497344258115158048640540532784261092651391796624920496212466786807892095965784525831973932327735603747218403146180768710178942342221301705049127919325987891853396992),
(78,1487259476657504789073733531904104671655102193998886013650581856949956935745345209081970368670678675861223670839452908644712709216100158014743407085119183921721852257377526894261543455390389029212254042399947865209229655751553103514193050746681277072859419145751577028599713085998639313297896231777232439873201966002018123597777936744300487895034270358995576829770253689581147461573816233726611668769653263827486522715918054457306108206794825388096195127591467858924566283660059998488853093155186336286911629033827747412394299494956925463656084149049714246554234026434728786085082482726295837761962447501158641834138711644540760248946689123585310459488776240058368817529291812265487251960076118409569070293182647242204113248487471941798929332799646247095531494220883486938247866895095537173782959025349449280550191401612493502069654812591038329758481083392158198428696217444618440560830091630010910940233468866091537271568148480),
(64,394084361133301186017046421480360302835963733295190242059753806060145697275949719301738534042617620773627492688149086802682697466104071475540896549874867296902391163579333083361825353481405665768752697393959499865781764855119863602575840401368210238692563464132321688825509985446025524475204166625108016994802549787469204564336283761293837760414384876111787141318264734175758430830552908153640441695152792729367159354280869870430396037150795695093095837713579291354398944262708528598913342505389048490809242223021331169511649919625574434465884399194169418671327558281057661476060456451817967142466143150941187141725943332281917963553432806182572896943230136326929414858500553519778344180767394827847668627354459135538661977305063278642068858921939539552792576),
(66,476418716851627059954829694001429992365791982722934302299619471019535191365727665105056658409199229380659629805122512086721731417806516201923068234451508611113898113322674916412754744664268811000553537789163336688652701373724506202806074914648133499400597106021642017730776796327006862640970271690621803379027566243824908837115170721211817694751029131264069414265305492789338750612242803643731265305117626218952429195269347016366296609624902747637052672206816684949927537886341679627663644927390525506352153668019707397631411154938373014714466008734548637415158191888603402820353493104098137275321242280797897165252643674207376145773981143125930470955076919397550558176365130629574921855068243422085530838581617949849671458863712307887199491628970208672013782337022307646050552995328),
(77,1352654326897820180745492370320206781079119307450940463100958476348547250769050448316035563622601477930447937696676390021149248464167946718684521934860839575844847385650782639130792615866008502692085058141694584291941601134530527682152348283201946829153873060499437121626458697152929806302912881663923050620359700272874857141959075490686779885305514514135826107181156598449288937351062775902564977620547427472268537806159368265330425743941731138308068365985749056957302050398626281644906808778421529704482548402665737693876795000188901778282536017522116255069723493173263392313994235434201834501703015734585285066935464445911988407131023993036133223532001017020333596620496916778455153857777637437344812010928142425617432169864047212549445490332665677344233712471628365620432008152943955353538185711548115722843232513266881117628356175450499814097458248305232568080148429098044872434745860447906357243985486836887688),
(91,5104867356740476870974734250476971947694314417585295114552570915002178669900490630204483842194662421506441053680072850827981676777002224017747421010517787669294055948690184984415055683267320347946117374663561569791124115103142480327383479756496057604462146559425760828571335020116740280983786057124153479237264406361318205990961701010043826834380558529943446434907448820814099840666931885248818102908785373415979877064355141821065218454993941480087693162531781370645565295382634146976307269474984812186602588747216090981708485783765109004679556670425205898350539301417578646494066318101852312108405335585908153402216064673425779788104420752229554557256537901794552823750874440692714553538916901917476545944231749859427801379112515739773270669406164022366993534542920409524337822988447774839255705355186777621617984157586459989908229434665592827537123457269030711403363095729887510463310498126104139377044600567700296874908262567840601765933253621387413219509674822803952823690959316045180429402650358314639069376360831376610179413626548844319978635588292481648400528954451420071250944),
(82,2173631968115535281005651288736624242894064859758004447935668091849765167566818918921158006451133135442112086621776335380046695481557765555902336875012905405160099010675631263841126750483670137809546345203597273999410122760369923962771217783655479121439008204920117047571617821556467903706238903408641727325142276851108801480046180228738718943314502987412780178589577782255645099846453531165535334897895196289718883353366044092994268322510978821245842874717289982009291691529092476418249248585395004777060569751943053690306610886944397693924004998813948708193429365797965340226473443791982553236881668713373495588082488098003827912125390803260868667249863927229610435617519887939730092906966495647542979757009107466025533019120902773009951688450649467709014766311118270200747645322269887112001030085841083435825237515765137062985103475054555501978506211593104083240020131625023815744421553377238976492526282150606136051869006528447690595649750498938168354761796716215829787264),
(78,1487259388031594838098815291038566952009691997758224610093981765523310030108918735181396533034078159821690819895080999489523920234564806332191976946645393614819053835106295537590743056540608568571317412383874225284284923395945519145906868621743345599712398341782684447428676768637932582286411000916944624880252849710549370463023814530188434688884190434461933572192510163220908020107347086486384674706804316760178184142237772973717892897382522060819504604750145645342463443096695462958023262098717228450578193728565615718432954367707313080512354380107255563190154924305910386245220597373570110317787904829838942449785609723664160853267273809141343924358987323697800943106801037207645934250596495284911750272104707446886493997464410655507745868179564111063146088750297377109076866748145557804244525915730448258628389100396708136078174878197711501429897937967119322496846283653230135352193276276025811840040141519579797215488182016),
(76,1230232142716598693176579030978298015056892724414154774923514252409635082432523158941419096857225473831430520441066144852397959671581779061354657737712466533194267811208569909213309826701358267203661864069003598191338100621812119747110427267679548493750189841984930053367143797769716153661502935046055977524083269664052008417076918069775440391967643518299342360885856771738098849995755438179023316579439841722008714676815188271633841136859051922271594540029708003526811325751438963989976616039898090228253144574275611316362281075918579714196995259413202087683596184016814396522839166482698715479369752622200927052727892713312366447376926529549181950304152126455964611856510519206773663853754257006278024296557578493990508345249163349690580741053346313275956292703710143223141024609277509065776467153650567564721007014725424989294359593819645175742156668510332457700038184610933920425982678314753621944320),
(82,2173631706214964945074525034882689860951030750767101042560112437476548303716573723030499922083089096078509139694854071523324923327884120528132511827787139356206214935236605466949174963566617156494763171785960417008586138137156802953920045640444066397497935629367875871547572168423274486153451722085583969158183239713915644819197600934908029964154662198074535910946667713917367871287854849349845065440802464438375055259294576806314248914812562610278149565636903494825571374613871668969181462404384661914377276682367824980749468416137137568157759094725680280240638036375022108517226481537522642202725587733974494415264492606724367099562101907659425533795902714227536474741609925376821959469957614583814256385747612912709895313798477726125366774845548996622719565349317139804204324875337056904654901500359894362953418099089829747055756564242601013125123473762813675039386504300903456731374864924680773258620586393895777560488189286768369170697691153575597039021904808573514781696),
(81,1976906609473193646436987790804672207043340947370943483255905042589167812865789932495986082259485698452454072947749794324140925283185577050458949031508002738283919415435065525389867134158960035017263009853820282183969918512715757810857108370697502929689616032344454380393635678845921230077471518103239542706265214661421267931811984866694490328679424245172518166795442199070415333338243058253572739970759183377655609661653651038570080292646792454783632105718826028226004084496882731590471793613616695375202213989466024708346757628834287799119568343037668119041568451028064515431331526617434535168149884051740819532833376275437440320049946126354409635055291754847318174722406873967771422178795115184817671389880051543557486252359538264935583139548353246846082138199256026922323527891701867639111339460171298129418678607809206687418839426790878736412829799194922139758108642074527822935311015137322040326268549117425863261498364736192663308440658874397074539931393152),
(81,1976906739963823298952717935096163476617912631543112974873487675633638627970645022474599411951432797116958020320504786946218427316629126599505047338752841003123872935272042740163752005422421378501399361850505882408373957012584975289400139036546979039319215467995510196517850451612244584380498431284462587453930225917801578906343102468816419182384890609971305743228699860666317539176566236362723535383907188264727118849794565875346437580928495232872083821628331039274912062537375068626166425036077898277702114019823429737218761788594369652638871517389853947965913378958915353406626543239385916240681666070115964397645299607676195512246977706650630756923669133834851021183887425493904042903705814823891447700682732592889386108943603488203600664487926147955644150095647801560361471221848888590939708500780468202776277633503179808734862822972686889941584739804645235636029777153315150504702654343575267677035360531740189660051457575448767657489907121418462084329546112),
(82,2173631698244078021768151936328580464238745067706922368187394508582400271886454056906918986432558879676425933494330287611744737043644796664352647317172264236847101811669477599729197291404667496347751047196604153201187982418399575590834587332366247096039466677856272163290369270314509533517810671968577624903274022095082913124976106651037443413634479098046633160355062785548746090590920120696329850052201893250983089839631831485819072474248289394263107404066242022726273644715698406712352269214656018810209088776812123305813448961006772971633976925065453761476458201091813701058273942966555757674639470013744166427839598239708257134194851019959264894367451158464238200646451450726826672461763360933201313513193898998562980121678634677181493724847265406817505902237412879439679251051837005431198595582517064475321497598751945293057330347429420840508551722484403218239524127939898799419896258704095127733124646974466146712836231470063336335905261896086295508797295686841522860032),
(84,2627759456786893653574249622430900325477409421590410082842598819540741570888796211224192217250897406820851417016743247466219303865429765724678147369446081393372861618513462100583545965928955574955325734018053048904740127839321930145934705021767940569316766909628369302283182329090473904986109659726203326839802287231478833684472116391724143991090459334645774600421135523582996561363272935249792921297729736335878587691112094964787858985378204946934132303877140889859377844613000907809811737546997049615296297194839136771005169016371812902732055044887200466868163266491428524533455155733987005813724721086961008028917651903990167200544638490067876753557052965957616427132463867767298874752478764639190476373758558997526064957394941697269362905599579151917185884478420805853713086039635503891924574522214609515051779734568848586016278131424881600584186774804349145725704712500083468709597619291010493385244217790221587779780074340641419219416951083090799584135795098323466706334737726996104994468878848),
(95,7460770886320436757282316120015125173907089066345599803991658985287575101949401250209279855832107054318422244915982150712557769612088115961191881546268311144472696746553145781681225092372126888725309944650647219375832694503160497917410005607969266122379697174040887338521868825382683295060920670794871331849900920463654281217955066781087540558351547314053381722366890745070572200987442488473781267707339570114256824290295035333785255549183692693841073967120097583117092447217279980552475229125907579986349308449826431547633441850600137859894242397209219587275760909894574031441399761811119747281465968982752570975005060560893693090566655062366022637603845641519651832998675541129995049678532892851281674758414186237855527533068224082288015023778832877049342300841851118386132573358829729767430094044194267046609638289785168713479869103570445173404401598075408329165889566802138715359517783531022560901167160440977453996278217091087917179612614028831703391883922143372047424540842188188711610581938634169214810019640304121055948617159607429035329276217362890685385197037921009069041931126144402110542618803064174582107180486528558592),
(78,1487259232303210210113393009635971410823933546162788389951406686440701268091827378631363717097032506929943520319023574336174927725510408390663411895106014840529517014206596674197620592350960262886035622008226738634755254192662746918951462731013765470709991225287968649879852700830630593454246924879395295386354971716976371785427157945207281559967355939756237728272277024461307001722480719728664294586602433909975612069356221106853603559160157954577822990457870211303829712799070979085559029061296207584049505308276897287571426313894933506372576041988787008793795410988728840731652619023061278009064995089535051872459440471909602310411936224038323363868419006875328809381674127292143381423537775548671241890209821259990091419447746820743440270684444564184838888467515071662227732123628087277259438360656285442019319135739220076154098134936561724088271564506042246865288207179011204792627317894313309706439127034835969866853614464),
(80,1797986126775931731741870047102047554153982960303740819249542577207229701960762871660182606888907884341342737675153999605764194537591195612154922209625973867847261101567040059894116939277480961156074084716841638077490607128999680470873133778200945266315051530907367527162530404896830626670784307972742284605958280772972106555270806756035762225467781778153326338732003618458592915140053108581535285997666180980771960730506036832799996018204992915354756903662819924271550232654345591718416433120364372400639148015539039683085254892548675754801278093298760113574906303636906155582770795417604897606716582980119469166305049765119874302000932411989501379315883427873592631362598822365665888654655466104716006670499026275061608147067519544107537768128432011896360546106192109887796376367425291731840033808682019279117066693973175999816757523722878281295457817286944888272606652088612197990529987424614029453501295770797408767374874877642025218485107636158720),
(83,2389933398086532149657856306934975516913230810746816903096365329717974631827654216475039390091160859414385310792904890261349399726361181185450036509365704335531642128305828804373549174936034685091469231806093615633572729824311202888744655569900213682867908271397591764651139643756693062320837715408823312154047141614418669477671487870293422809977262681336394954744391960220885869409647743429166268450635954040576786006129176193541600424471119501879559812002560637794648310567916888757521923448434221502314317916430183127864403074037195741929923298721420547324224922142328834802222140621338480195578528145312705372927390140938426083498577182525518609992729395735781311819783734791988230029422451481726455484703825013352178320797681582147060922378205463849766383521397632972368441786229456216861943302101043854250680698958264811018865222087009061338445815845422555142655297162723116658116315394022679698281359919543208940428730923919399450354500749737732905033851025157636030764173928360960),
(92,5612860276008703918884325146523411259263678858405400599545274412846168998285419577868049522631199674531208932016978494145832031750345234296953899887286327398389335171948767523675699768127381003622136395384347578057965657913137043157768766308366476454096523016135666218052669440391515725393643612421902100297693224603649412878363591114913483970572225142440915448225266801358970417313200866907545739977425758033732441113178429288534442637066416785855580393840660952106553750129984513687581441991608099316717933069956545158897845276542938521357271380650839657903151411535649953711900223753008736477887305068654250565420036732026180203218753185793418761758598042374236196163142791499127865957931527623707715222362145987630465603238707832820050167439964516673966466384917107029664605425698811499053173507525609658982242726763138214236669228331346960725733135201872891582965183085029629151348560281508215277541682456011720216910596573630936883137768051988581795734210147263648520614841856901883658048617687984711209060091207781038391110602274412895596774837761805935776059783778362924455195689554016896),
(83,2389933435646887245975761551003861054544703071148214632793051081935097841038056291442328277964432586889684383661249827095524755164657300060334901363231646544505413799673538526987156240374900371747781152872543841696728370230928785528680596613646352679046776193052084359169422529251930667373037078055127164078442864120097597222720677081755069643490076831141642719289512319036958728640006769938767277291868201545605458219560484976653778408822031186503389162131790384426280793426610909050155494860619905544258108979803783331731994953496085318565033482006187784159515738072742572404376862331659758694459239830809790949849563502234653787916270162166179535089207566772499366990816902264899085571566733385035438861963460067407347833877676729260423642432735369661151986083569477769797693936901913458770144029445695754629104105039950487742246508280622622819988261216533079815757230407878621125938171789523312130277517225911880368489027994056047091642706638169339249998767962787529449712788924092608),
(82,2173631788201230441339997547594396769225443222691724600147707694309363918367358135250988487889394711243827684850672428824370117532378567349320757937718838427551662667614418301438968812008647778464977437386305087773832831925973978510798346051441344279204101550104942115264199204478672176244203333599330232023253251148603379196869931175734620005728861439645940262974865126347047608912252128419501280132008366193227417815338500590313796273084418540126338537806045572586010040257695730153109074733989969524024853379846600694056596162802203145947763750020170541594828221174946833911165283771923776915267991561271973846449570703351928003877075215061297974486760901263920890842026550604630497314154076786412603958355581075712250894293063082369201947627348960036807830865968749932553995179156023739674522504135622858538103640116569714650225013218547286863914105923550981452521534117574611469727424059355613955822197231717713798666892752664973155748231929255344962904877494626249059584),
(99,10903929019624222111638604955563050882474219745878844902999366205072408918878167992229736707511655053188208369275080906715706751883347293169996372259350165269128252212138299261437505599011063611445176226496137850941434262584263364599056285468529283738573375109494486137552728040226761998564071036242329207396039445788400045343269032683480321641246260870139037709167844721787722433851395743261515701604771208779120604490890768926120451395117989103465749440073382451005228102651876408477746637273517846867859702991747510823380067491098501365909327426059360028889847980624991074709502612366000412271819277316653271779587009605486899111021869131186626846814104014148595234567486396412608046565934439008355605041942914973410329183487541912485441189428268741073538616262879201929805443562467450799149590238990260086356654049587429030623136760578736253744705074505558398627096884119550868166336247085413003547805245641970754150150207067186060507195854332564257828360978952172749028254701272539521682328284778074263596091925559550869603907214155906337387036062699633130869224339311136586219121921803742211531671552336783001692276911576072575514587177487602951032046071136840074947102459904),
(79,1635258784204392394115804569501957417353629960357149436183551753676465616449382041899418993975003805372487041636012838996934240740876585107265182832641629813489193740942491896063936013484625999542198034751339074786480893205878744162089080235876666524074460375245409512095523986233730181300332524629586568805852057781332212170143131816153191750724601228784746346002405209304586281456540117148812644095697304427229260948183542549607417302857109466677263579718937134684780563362077986289920756307229960650793635519010668047073925495347663594522371624021487108494933602398599877327093231085714240210501420919435328155478699959863221291745672562949035394855081672953543514577671599506564682279926769243933339626029694518360310950988035525964927886753957246521908121575084515966359431682864607266958990472381559293157850763199995858828327780002966145341228709002229754785954290037862967137304267631972526122691598212417309608683483400482294128768),
(83,2389933360526177053186226815060127331068398791262945201993484094960337899126921476149985530172540221124123254074417496731456351289104345936931534499697046802527701983411037869422775193184198923994515885880665977959312386779070170462867011047485394634827218189848462371901374492107922032865468592436244187130459675608602654722968482618188537797589555537408807968905719303016454622291424149976683516211762721606433831629676323968694639099630184258011810319787276418204531118657056293212448376644807797718061682210807680113366314131381235473801723046397530748044167298289276955838718596025030712192131602609623274698906773600328193984651705059135927183010288481586658190821537589787274685088514345744521906844059363492458632675635247833819648893487363000233657030026829248291631303687110980748022675361329953935422231965517512111192653573938196307448238598408366759638267310186754840417167314505721927141554714834482286890037122185789381052086962062178899443573721265738263688568808703043680),
(98,9917065538890569162253737050633826820709334282391343592314924342561713672702564816673762539413746008720528147673932045078922901236088329395396102683731479635657880923475362757531262572003652208279590409734908896417262061882614500867850531512966878375354383581007268918224132208907383159019635140266803070345378215269100763943425522899117880490498436173413517252135937774461166398290918664895614179468444228316458474558581094508567018702950531892882427277934710806044163858989259234570133149622531495180827391374512555646467235583649468957748901807251874603430723934213580432645366366191454154851771880232560576304138192670336637629853687968658610189468483618585216606310365499377851701478676876447266463755783285135060925066806563808388450662753022894809650294520530714077088426204274209199546000525921447563834024816249782739387701151418689562362055180880924240506507867169117647207869968868333936758777985266319747982196984194517167916245069579284816377385540804172828792011756813867354137928970027186345087891668917018214378745710195964724852734030168230880683446589771342078062749423742028872789875384284407659348734831011847477981789762541140261899044886260196352),
(92,5612860158719290884987043911195369687341298556822445151472856799695171377400909970871572832680101386363493992034413558726594142239793746356296014683902160878012687028376409729324801374838401800924669113127921049679203971087299150994018790122965465618246836940991085579463187231426285632543733418691473614433340541884288331306279515152654150268645294629998730878259742068680625862166949109928278178065794313589274398687469179917721225637525250084833341600570317564122430545305385460279042344638805996240099288420195735155360226494817823884345213480545368015545626856744153322722822543072237159542996454415339976760554315863641010182200575873992582453675470027131984702410288014497077558111739417012453739286982130517106717898281339769760213361712244571046555023832709268824954516899148996749064896586223657592943968401558920549080921468882004274425285601187751773628153664420107556571138407165457047289483915565727595235485396524528058983339876412904355908566909361420240977485792582589721413320612543329148351627176443380048969566395405676544871016543421470596288598738454407719130562771360849792),
(90,4642849099129168895221640692237482023333624591645764915497465962740212752750197725815471556695242107012903508136756899722981338715488025140112915287366566315931868495847822946710893232728193064803839617716169298710980940173152111935609909253867347975175283388899596577381750254119392779742975729449940205313633089667488318248563776500513575256652850660774272262995168028753412993154480519249069497089077819558624057912654542319494554565055888305743166483804787303167359080411462455736069698710697746550633811072223971207900589175101792634870240942201974479890485642560135939861007529264417024245847713521033866815864990100087949488798817389806011061015815247996009701343245023711830120538675886754985926508274080809687237267020066243637374840294517544344134879758795696435743592190012025182538489296914041354877172661202633687441231546212826996669085362928367513949319009185585368874409942698500066826246234480395371447746864081440328679212368026459079740098787029527541477074808804311761707736345565176761497879385972596628151406607675332000114064051628526095072943559728),
(98,9917065457633727743767267288240228995230661521946245897892707366478313022632233874714386680777917671911123569258842902140122784708281650181349589440220818601081250112741589941475279710402143024798674295074298740851103315147777176610610569794399734606063114968967741381940043937599055019500653364971752960732256612137685688890200752522130899855444896128027500771993112476172036570440428619725237837811393445285072795138235652182395237579499585406986329928017447917521015566833744787927925304558303172659536285054682032738354695974503531201533351838844737279798398938108699407542339389566415824701408365248969862557442253097099528124100017738713939828196695143226611413803090670278571883833840339443319404481170647085365307204052081356189548667897970387123848712708273359132569626022185334738308514428437663862491801456636056742635401674930475277686298402131462613049055378515065140098066602335374863796737584861701928713103082911276908968149611330299233284788503045390476709889467729905550359067477125361244030955542817378675004341678739824908054529368891666636120067726301304577635705367784610433269112677024634174461649721885477643834557496196823339394427911966544384),
(80,1797985987373397030039631118353528370463198064224869561295869084350308679373485852335268269944276866626651394409046333071343263877648118985342283773897721617457940108792952163658733379659031373154741042234624029718474731948045040021811386337779188884702974137211406253007402095646534656921748707812860676651382443138770161773949751714202425215631027649507722473505782777326469423016447856512507303382236947794611879858555892895355082398535892736665607016629964302259395055373684495763103932573330718757781661519266052689688555812665203147564049641811527533787649776515570854257356903276443239588160750785098000965307354220783797668697649257922220594718047445310418963699286827315675580142454542311465827380307902802796444762419188298031441024783620920060461120409488308100310512607672229607710106201442050723398924126463129698229512253072184731824773100737744894975476151358055396963614763759227042668429305099509528426176645539312338363105671270643744),
(91,5104866549999026279822935880549636358492007466436541020635721429034437125485148853502898165983998328267926992534895973320747913470493243763522914193021596692919423386051533670398274274366092363511106399227343128316988721224777305197149222397262501941262175172425392169922955617372753653713149247922372535901962733054965078073654537788971761684241184121047584753384452534543316133390399290282800360637734450327994688364076195591375329009380330693833567957316661715067080267178587250560412345411294332129847834742976292959125966271687934385950670263365665123098776832806256308739144252735981797424167521909431194290371686525311397752139336146251921870841478855071336241533959602671177967708457623531015644484758848474912103796788085119858618118921192696980500613805452473596150001414529346171860083326755019471815278860431042723476586483903308576682652972841662329127883597664064322460948494335973662069587193439695492468967982620008528032965822236977374372697292704149545551311837221734657398215519949769209485163591035675820428221456692033329741697514306927743378535263798143685971904),
(89,4222646633562000893891888334625389531789248991433053360465479379942622369233823059754946133316815615970598578187109018191433817175162941628376077922440365263586844369837587082309304580605154638350907163905650486223398765864042678815451385657675614615466361287636156907984503582728090974009920142353803729814144084635073245996651148612137460453777501188371849157865558309671184051691763543050637244627808715614063585959687389677597186297687518515490530967738006353961948236130695133348947459502889646099996949107819002611197519244563947788869800485784844488176199951081760880247464172633024212249613745655610093715981065571725661204173946053977497872819720287321609194597940561808878939125748591891274391441153808040515688126436275821370223580352678666851536095266335874981058802341629543636936963017954215720534593912952008444471193388394961658341656175755186296437865390774722552608108979744488515205714372445661879720124937627697354851469883291081337553995185955459122441374223999805456139782528972600590951965604031492429388483962263136703962264651162003992),
(100,11988996407150277045842403221104125461973680448822752140795526633014955060976587733046845292517495858419681574814944758322761804631316663298869983240787976983564942373142358296669971081284856054014738054823196216675002658901677214876373373756849073265137545515998063995880103683596313294714370366427763518493763361159837059259248546271339133171534856056643509807819168861117326709609294141078527977714454519149142829655753553416356532168428222403838189952363906983252251178604418340459551729497217923660205557022033796193954502659988196816032702333778330641132667633515726930551739159761559908692770744384567031931682728541410791678425769163129387688949856850647155071111821675205348422581816305287692422409401191870560198799458959990079026152826436344335660074035688122124899573904782677513435621013620797180044736920775273413302231423930118407218051605082838013507463899063561226695259236701792001019017490795016370446055665685195005646831900620984899141305553845135640657896941297888490194201469545097898937845462646353210490747706748604800493852215878748440758581333536620898519590334038285223481938555596605432233021797682933977964560266699052024862718476082584883879160191127264025897216),
(80,1797985977954306847492182542086736533727334219895216097920620875373489591111116820735675644461793261843551849521625330309709380190958034116657965183257945341200962689267707418412997936543086097954811572348701213439987257891417237146542552400520682794870527087560661286898894743512150816163199472120777663072521893857587100476628073534235067018456330233834381727332636849033278606536437560497174311483170372883606749035870744093671174723944610131258155141698326881848438291033250153266689472793307010354247168604246799277853136216300874773403465587582720815130910948918080336104129082722070307941316313201900211379087369610768731656983045977932839773396445039952488390537551067529831645105694432046634323080724367236044390242121912328798279458647775514075701388932873848163088680114733112442837501688301592211669548236856478610242604469253367830601982194984372621195392006791643120812138899484642193010870526293131256188345687531340718843951543367375888),
(104,17521937912661505866129589616913278855682507179994113218603193208614156390372478329454687771658970467618953083153833329195847635595471935121566263920029200357016463885318647010792526047297770240276746342655942551295004649726709830998951855591728274591494320019880256693062130563444044783820883132781956220910044938395487869232815700879313565878921549112640314885765993602056382253756001227737011265855859349908290071621525983766234944234127972392616116819471368116904247729102666776720361097642629411492719893226058917955105612747223726485061685453431626542994249416791955102807265960401027879921660432183918009291778167762565032012928180198058523705768177708274028396802621261332126343637881497748587672306766247300872474592363864713734177856578744082356804487534077392806745428501092139552516802205775118237341827002056860433730629051045902591766499351714676013908383653716988164275329140619408295914820710607022073647616954284870473473422670933466141860751881233672700374327022652018063941222080826664259993134526878187901629428806096793388216854289670328210624660444313475420646273363240890352564544866147686207808444887735625247571876401389896915623231819068087038084613365461607479720736747072227648371244427804978412062267862476498912),
(100,11988996433668631631455444035877976077056849934165348935873443671202093017830717869675470143544776689374473739641471701242979528617496373624465547984528321752631710389237821151392488723898195344837749363061431978825734142802033239842617413447209986523597224047220372152519415088962985880712772454951427050423953309211040206141554572161727600899644417386373463621831607525711338700066299275061090280181914715595642473962647896866491590385052360331490462087842030132484131074124106860468638677519318744588292483235957828950098027144102510090442278253798699025487309598273718956860969830114360917997267119349605357003316812475831631053843226212762942687326540338525830733210034489176175833061022279344577440342528921634986671189086100235666566472333793849990672703593623798275814573856408700862460476459916702287408151302030550104608071760235926140752588528856031376356062777748120387245215628808804225418549641122289977341311493757188333030496958067639643071101380116149526340566424208205294445233208191161815170452819788351075646218351821540265629383386529117298657970431357556934080939240444554314424430017124100948835187120080884702503639942742284063801290489958522116918914096558924441667072),
(98,9917065404517783786224919067600517769564062047539250371425245124487030024670064011937347097326985588314016475909513230266363001795936528559621904894624311981891894033829349684726849881683244773656598041477986273550337843328143467277188273474897935359535606260435934694321415613469795057995769806461928786785494083504274635500774825557055947281662632396634588032643876337065703521548102231596479335695125633252793915106580579551782018331883204217096263733288506103152440790298039987874936825906196000464755412571935523706628939944080999132420265271050308460140229077101328495920590911728375394087964456881568234846508052216356880246370294339765010661332704323024011547041630579353664476604863444631541604078569687952565120728582197072571137260089977632231592659806901427653890185768021934223263829032844121269253060503329126252653718062743099104234657932480832302371408985588666104037356087725947888401854380263785249616437893761647298157947385773935672965767386924081464937994379423318375209002999056103455896455662265743098698781149845036451574174504631036123383936231708831679603292495301120069577314574738683455355148476879611623045763527857269750594983676449457920),
(100,11988996412122468530617417771043114061691610151941767610611270168417339052496615072155970244758842238546070900334767045596142282317253109382949217688930010570566002968636100909364991324063931183331663499372175371253276863379072652269071820674591071611360093816066875890415378726396445547411265165832815093803553327998596385486755797571292252386785707101480390983504048147829593942726630085089404809270845621076463042656189923556033692529236474901764905125429762328931028671959342991489050154483304901042003789315007290150705277819321905796934696084699063078079019215169535220000417794171288899925091054562893555053863702491233660360110789515746049194384067538736921610143720799087976177472348677470692757632258021736351562826160642955601228339071838806937141127324319168303848033258218527171895531382691372649845034660495502795771256652819442189420574574069764978602256496806102029011868193799657977245803565462762079961038868856952718531917787293569872075201090576736332491234565727578431764721427230965750958030284748298798861630446982153287418349878620109154982175882916986872126961859852427201390530290995094261504991128469777830806633881401741440734564887812227271131168450645153187886208),
(80,1797985973244761756218458253953340615359402297730389366232996770885080046979932304935879331720551459452002077077914828928892438347612991682315805887938057203072473979505085045790130214985113460354846837405739805300743520863103335708908135431891429749954303562735288803844641067444958895783924854274736156283091619216995569827967234444251387919868981525997711354246063884886683198296432412489507815533637085428104183624528169692829220886648968828554429204232508171642959908863032982018482242903295156152479922146737172571935426418118710586323173560468317455802541535119335077027515172444883842117894094410301316585977377305761198651125744337938149362735643837277075270913838487301698485467694883066201890269145113598535281651979719246438067017142559914722760210303596738789724764655100669415453332720271392382702957540605543727464045086518718979958282476977295095625755624429837463595550800116010248406227407007668871106780660061827643768375661738266120),
(104,17521937882064175355919285131595800456546602329269932568503020676050720219227709819709067271041901231688334017882515580354769080241888821301020372312453265760007910203749701547154206981542897454660530994853986161009652524090077283819524839907634611351973822807372902944933071223255771277276940560570290805364748578994726314691904350584315847387861931556022367860066120971024007608599186815178012043134706917482483271055224052998046006896606877573626719656732930652224746663982237572507115234224514303669794606358520183122932702960498441006123285451376360964046286788034963980339263191351339338721886865067769624347811923327238415443401710779153347807272329666518668771122820498793109040038538996579605114794004054510491001481904246737859784244652400129838676080727971202484720670441798603451603729191789595356800381937663000016392923944675659020656950636467258545918904122250691909138274254127844057389474487940210450617899014837707413580129467099574916244252756765314914177830906312748823130769101028655372789798018262331814482199181344518170036261868001494453845140409682559220609721824063146773721047433485115114861846376916870046840874693792002081561255683592246784954036729627082648689153191619210495126140186014321376913413579456304112),
(101,13182040942941508400651396490811026022757187606981690171167055004455861420964704763920137080114729329871137278006713536073203332861621389723014251594256709273042843302983529176294017121896334009328445321513634917178043562765197528642526789212025212475584843136768403956193803935664258693838502701697137260682141259129484437566868460549559765777100665435157122764376445906648783544676742349987446278017871627292184523121392221019674829596771557904359212588654779514539303427190181445169271771340380847794724224022086661087375266829741808274621706024738679496217293826477579813791171159837562295385338279361393117238625647114994637097293205063569334316987698255919936835771749018394445204132014511530678292098897508333832192347519984082046209651692166323610509578514114005438218251924065435876661859330533317873183470943415912998739718968263236260156457753168488536509457241727065734749492242991547040649659767961457026555141472590249095860316739014880211267577948927791062155090981346385900063214214362500071138457764130554970367082019621394426870721777217700925727357218902354621417125368308039702338919495747080331929899192169085502561530519982931297796696463237968666289387677961824803017914831325012736),
(98,9917065390447335055752858296723574469658025404520199287447867757440971198615983472346178959734537461707867733376633494733842834988205749763462490545667235976127111915282980948181863971772079974789136428500962520622734104568952682419648127188833761661014685751291434185882559931189742087146382167275492889895035656963550892737737988767533019691982868712299958456559815435407493896489848988848512722243613294166567627535798875191584436321911289164917870512115672603424105445149267298756815667094568357107218524004790857596138690437611360098025003449534330177359432200318109744783052007959665384442538658204293761267565647973887541670605936003513066506370066252635590640244174514485279557407337973579766436400349091478835065762976722952565766965161700576400983869272514812236760381806921162188871535591200344321122636645959530469660969434950565656263867024549348230586680267922012957559373137963700002032266879917466832851310751265862091930056729119279545518004968686768333525199725393575651924751961994974040839086633102852427377604799461244745474057981440446219618858214195688243125900106454962586562105099704448173992086297302273122762954401437287047060957259421090688),
(79,1635258715028995515488217964145089374404194379653584847855432499835042783621807764154269944251818417078432578090727130359864264550683802688769228985288888717063427106195539880944589213170058566764097033806054588475429627242406728309680337420356627984837179335638029540909044333684564344037964747822894656465279477438957230670169371516790233219039333890866461704672106049090157601110689833678286701513064709613744767521641025718731373606847808467383824545324882680683819056412087620037073649253284695542466278003166277855707840911326509980261259752960291973401291890753356382192839157540048044187967951318362847395961178034764611237996211112959043459297369146950514730048308085399801321622263445772793761082579403873434658849996989417037544358421913906039428886146619110574652180785835743608503513963770797746250444095495750804085900822443301710401511210839832437235538399594461991585922691140168008087050911278443019755579627617166832040512),
(97,9019518427450629950726460108913259815308450050800215818846131448781744224198094986676743137261559767056034885731671316356179574102821982042749816841514540467572033150163890411828337940221463224974444056618263900641632156042281755621504712812667656534764101588864912007975179412414481573427519638183407783833839903271669974316752812583504954428651393910353212847655651858885394633525337925945629916900025836559269203450418448282106102202319178097546712211691906654857024466221793106489299313753789585893693799844648600425084627104158746119948545306524824233968470765267797259201289316364451474510337601925228832306696355615137182018218849306037510638349716998389894617389759436907054442976260730022431737217713060259701403721878244429195440530839151544936850645171604104639306214259293382783501593781990393941212434716376885352162277700090322137224881600395129787050822579834277352472625443912857435500817686061471582243840965397679691893751143401350326076970776680074761815554048104218527478005161049071308746090456309424793991582725178644454564495364655935893489423356168128678977858158629072730539852072844007924426848560660030155237435585456659216061440),
(93,6171404942956630242712592946013045211346310411350490681230422034992812175196800775875516740493884174471770301865821489181663256020257043186086407773200707593496234536268388808154075756202931442676957788024267457526339884661834777802206414044311041892101270167700337550757212303597980928663826443893159408968256506658817344265136307338242737080254451363281000684786317102402821665510352987755565471500959368414801818871418190862395887134252009776042809999708989607036921022544552079053653065211434667598440478251820631326473312876228628566095740202314249969246328826204614073972875216084809510407531522418322541146517587430250942042802424438556012662591766011658755676367179186345463154235734545427903417106951435249932342543264434748153278900359242485902237985797482230187304981850649000763692335830266773275774761066056547578036480284457202643386394206182573239328065665160252517206995734835257962061695736676328038501838038416490513256792210624133261858209456412481031598428004948891463460735681997352340783903636641951602049132039769322188603504345517805084035382475081881770779758812517172125322518315520),
(104,17521937866765510100814140135840703822964894515689900596952646304336402799607163523251870469841322144689516071878491204339830628778474907149046188384739909919964152520604564849724727474003999341577766330445485790735859436471458401304197566307287925066042755343531040180331561070563117548133016509818821822939667905485697449208463076871946243425166233755694243429363725276240492366326160053227759188839151334926528911951568518154519758939691895923957051553862326551136614406121418268909667407609207056419386496026017978321464713437621320718216505912202922008838597962097196740812701237240010785780470285164445840645468190067210231227004511695054755697065275083149397631936543965943338978544960184191259756754488611517214044594470328396398889107636574043955442483071960199909866129556010294160821032472875804604677580785240240742856483351763781888027793212773272418203291654314517888735220293370642399839671034514012142282986557417876551079721458089690631212500293724982169872889130572232696503179418978401856533423554208638697835307162520597320733568788923900625155270252682338811147866971674668699705092828564475482389895920924561101398154823577666747318063661984048713065930287814709898809259290529924914482705622970415798511892801003809272),
(101,13182040944595989902228017695751251925064193582967488557950128835727098662198590512648049481624959840149835879388185620367497393236663378464699367244874983979013685867330520580859993870388126017100981314048168031260905169658777457673712847095887940556646254347592451356887723836400542105821836780034341937110577958631910020250497380262766035236728009910229035406448315681028662064784880726503172674773460935836558974581939960112453529360484840670436707350894466729710122413678933880639511401662902949532983227785990370280738959579083097777855547468167240498493729959054375716910503608214958533381941317004154169807256458265785569147558230193113467954401566162306017125320149236586958370528058815336625634405304797547677277068358378061280834046817687974667720541580970243439147966432117288475453624688727287990624448034862058956505590188516315301390775294280112333202897419932979341828824997021148710810269709667842207477363156655015985891622286131363732732424574420294979595773874101333659615957513856432907980081021889587337677956728528883729730412640108919639386809817877528757768830761126674654835464934405077675139647195176676298239032668977767263617182657613323944306222771203118851825445302379303296),
(98,9917065383412110690516827911285102819705007083010673745459179073917941785588943202742027385226136358056449961544004198971395412732101671014090955488086711435306816209499191604619878187192175706615321776792086153525660302007195185615373804961107894445121842043655477291162617425344867534134704157534082454808098432421304931011521451856375550383794615967272155321700816537949355925503586153276008400271253029265732149297784973414593552005759398106120806320274872489822749551262453778951679197784227721441246343911507736734740503257537932460303974657061980076348194563865906327126328119366069705710986705734162878417069117642682518659427364295311368276395169899074870768932342689151259318765242450402368791514719979184430324085402671678279992335848227141311912940780726528740847597085603313657340347336644499995264929869440832720333801720206098818426042084581192588623829589943054396096851998591881541552250699048016795724566024372017506022347048132047247377188329673760907892111673418384309940322526732118251975261975533433450205530291825600391462975055237311139148287470332565585763789321902414834262015108997898339296070646508156360305172002083896448929613707502240192),
(79,1635258713275516995538827051817877023629248751393438275725270503811555463156099798052118422514130234855782307128134035841117912574999308966855629947987374644903597729450405132109452213964305486191435298605936735345920386052738115055934940088017221186592988358928932949348159919965080678310883083085007633283020015669569106547632346511578387983387942851473043754261355245372963805982373079903648687530517954315495558462722562918958932710755934761938186064611366372858287617265009447965278181309839011134312301241196185186374681194110597461156017349573444375660326477720487104591063949581057816638480747044807927476994018526793208678404915804784172839018285809497913879041331716595278494071932057126766151967067195804360264324471019833129895528918910960341262269691700023384782801085303426340891585963439850661790507486142128289212480317217956265053967515068801039705196855068982310792161213364138659854920086442876873506119091895329632615712),
(98,9917065382149378112140333176956089857836095900192041694911052558862696568331218319917110850857391956825105643729412922502557162349415591619140784465624835686517540054103572199761566457399217594172924148108467407470375234266617772283367833118940603175969763056145010497751751229229589486745722156511151124521255640190821695690789075184162940236755141050263530448351345738466357339306269284564006022267514604947923236195610654903081295669567568117140502889959499247075626743586538092533169923079459292582788664209940189785065149352399590101863325396267867261176323349325032642820220171442325952940290677724974791897547475163821328170175961530559552267452693335347838757302336293940353262087860867115514101283209379704879746657080122891516137504476811113420868557900957818545197281421093837020054660135088201704629141080270116392498284441034555161949888483100576041840936920888255026096952551245106270270145609258762614836775175008414558095076572722666719439037218445345991830146957103023949703700468008593348331905242343547385201795714256534267399067808481029135057166864051217823900508226843411560885184510559110424671381070222583059965993580240385926982073116788845056),
(94,6785531490051685391219230080634704544570094414960854980183294203036050930623597411326216989733767642732807026627571185057987997398511625308553578841366971434362650100698861038730499261182331233716378868346741262359871696942193858712935697090573204788153505766418656277010042076291203624493431602567422501331056704222174956396206212062396527520966814291290490886003369699511797613329118535371562656039179884314157232536904015706854975198339542341139289429307748037075620341083188909103702963865751119452202906853924319510587418493810709326260136676011500019419479210239566330826020739513493296370778221822660010812766876396813345860140026642555785948640023936165668592932570499219746098580630256544166343534452234694431316517983333312019666002944429232927121290312794832094406219126611302678356035772401945263777434251329832923785156546858623090853396216800176959242944187827791187798763833706982291436582752743125749291548393833714984317791868677126646750472142344034986063829464610090237546690391691478471385470518691088939368411819093320208021974541233631076803791551915295076597578472887869287034616652426641475166464),
(96,8203204213297030275222355189383151753123255271489871722289524995009814559170087764438348740344365284570809591876300232179691264590849924552970627847622360803347237065353627906517639551150812128820619183849607919216881532957927777974172045388665952875139169009320761435396520493677032009510401010283048858499665752963637869511392825216059941098024670712193265966822035091718074123601629614603567867480748463861296073131353986202782114159545472673964936969538194565292496117254747763535623528478555341536371264941357182854479450660720995464647008369208116822862919096688331551500585420789349256583214799938352532786293234800648502139108994140651450921411206974635569349331073283586722147925517291676284831531623694265561689994171803612232249546072354763755080101224758496746190527357127152502695452990587435487817701847366614658809941476880639743856128974608347280444048113995842792475088855891108643422872848340696382435428962441684950535714996834741124349438008896991448768736310895838250300148358977856147180968231535679613413351070905131507005320429912652591208266209971783358749596393801596794249298752359161023106939380961121403980048538624),
(77,1352654303867878597581102406496701856574289421795505185515948704866946974905960085240382162828189693143316785445823853285784489296992094372908623217906471679049077895336242830893454152724423413394046520138278868353527611918620043997264496736896660511215112413646934665859299140744231841609101905391051740541769003518461793282972623600450936083760902665055767132483477108760753935517733293407221568081317830728129299996705143165980928492729919557456613683958040921228289476210563357747912762522007689883219189513572894085944276089026559012564236749425922913018346903319170020220977151485765068432350068307274013479176621735036038629861952089404666372137097258536435954544126495605631995484009300832305527528130171243305363934280191480994923670875527495498558211509544924910274154051272393821203914615398413007937673136523524624256946958986170022506600606739161755197035946585498699127108226668562726423670222653259408),
(98,9917065379353327402880156770629329276864728421421700108305637236755973238943937678399871491964123933034229246117641250975820702909228657829641913069496335216101590906058390709825178186835245088839660358706640227485179007139748680288552296843524916907964081863378735695070019741336241520790469304441444413179656465496577987091091901811270622465982857928058518216845332576340216676149106240316610232093953935817664435910947497507131167403943737373903403653946303427186597929140976400053102955053592468909580533261326405106482386338397396955063911434452737457106915855168374934869108876490872354615682349481474997868105022641751417338364745250567025097778381892610844389275742307720049974272849763622316627638005082395641149283653654025177916263462415535295655350666086788966888324804223623386941255437811473968076843837936690240166623831846109830085166640689934969149630627205783615406106641923082167068823530240077628935276198953571938996244260586428321873113135148354959288607841243636666038497223128185806859628262577114421594804391868636632691579257614225786375953078393578507593903245992484868317804353652197554064733705342069156276329297502886500069175316461942016),
(94,6785531487829979614660508605049807502026109770023405392586951073440873722330163259874090903157867282676079465158924639832196525698806911371099070519200252424807871722763494569508295161925624829509740671269415190973853611169473936569337918528016717502525696124177017591610613421805145646420711481099779670219040893716802678924143130165984894602981670201728695132834231645433929087632896847625555296495781731925668419007620723165708007649420010193523398476522106653651446790290038337470645448670498366754819813934405930057711869565236518978389493128074831920089060943459183213803327879997584654242057745631231241743267746085618865816459901981202737100632376785231253280661987360871031798027985107915573465349469119518204109248111443130152530872166511853140456730418997745080919914835038769515771768508037615201015525262700198696242691959050418279507335543559943124755200443532535765416278428572523945403427012675796609816983956224794135652099496387055895952469772714267371213661446844415353947262136688007146928420558661972202181932344049182305108242854962791961192649298224220763703903121511321142941479743577828922257536),
(88,3840474720365782059316510457007578307207274521682943255135783104152151841957420281081026358305973526905746389486429964466009757105672283597935598507843389905044537463271276361974050755993089946295333798686400458883349818404013133648730330670405522122102123296238193101784279493674834381602718043628671067433079451352089431230845910989529380070675693112825509690258481565395542017734956135604379560132304623915708885808377130538174462630356227051268380828375450191499973522134831159036353766381257717884494174687799106445454810266878833840483735266299139089964448651032339546173481146227533660428108142403611743144079801178997739871660876761768534004896761650900347144471557942782176528795412295659257712441769199041065147808910963701183265073729098653361892309523516492463742518408526661442236438897641943935851114124592938167128742791607852429370364426294015500088498352297754389115884569403958942973241334567701683086672938258794030947786623549833327040173499158263557876695873417750548963765914182333730454087609054238648981256021202259750705724),
(97,9019518417245843910034981560567171298188626669048432353990987897619731529501398419513601802145309995185678598007873357381069434915708276460407407114560698825214962787190508517172545358443166997085151441558298185644301850305272300122736227876904184362556315232670696745395969005398444083941356001144993100629616968956497523146374468089503733141781503860178708470209730460050621244862586595945442467707155727517040272253539763169841657818249711535799563917058991319624752090325421348781795228740045003633276045253169507230920589672035614787368074386403223793861540403721673455025822596251922304989943849138064387977762697413829739711045875127770859600086998994056901772840579398306844043237229883053677283512040695236715020933108183828567575018096032823374169400323084156450406407594400802663458905428059263963365277577635297680728274528488366692824835826124888596963875413240594831498775626712943618309799409559722937258002025339571874709343711551250772624127605518062497516950528245208649362288742111250776996252196988504650199429215577733381239109567275224722625354440818713170747589634107933019963779492406125131748912126814521722030798651337375599316480),
(78,1487259135139346296879191305834855267396611947188907469856115036941350018506795707817747165750008320791826840603218271626641542762135439823852934501053646061360108341541300809725728003361923248177876341624035382976977627735971540857429933358868177704795168063556301912740136976146938257441250046128263122794552842491316303508483483384528551775542140516108714295195500144697657754071394004127011220520462798452049113127742107868281000006509552804013903503539558551203558112724557486085432493579186671876279965200426439501615980858134301368516607141394631025589107110542605851746145082728418849171287699661896218983610043654756631044861162594567236414395046262142147694851424897360942264613344853434311793426596977623755831643766576851811407830991787473061834217029945082491320096800314863696982661168634348303411340891425442630619105265627186920497829707788380047423012857008832600006920737489344603902729404708311570070552723272),
(99,10903928696526232148523091273099753044643591095731223793709789212863561092618304171974933467977839411534061743728726453398834574572877696410553797455816057611539156643557424731288004475845081035633497949422497074865065391680792681941889858558261938620571565794430671808324911851113062580191202068671671074656279462699264440026489363002138980412336721760165404787191536788719500788470913190733442441446804063535488894138505520541204434446668661068437045862550964237501442825617947117529536648161230227476626020161634331470386228484197051003922337510494109158577910557907425522896358860935399530194141013870277111357298483102242224385597219866868323934539765957410603222845864009744911628347136501617576298249232757037429245642963142043094147133788184900114131420637245205502276958126024833828868563039502217913745622016052949224623062906537110231065335043366354541619706891290820450276494490434980979602270573990769099838768025121539337071235438372594237260160763650737748718619850836642317115204226327758787764596678011813243019623710817876579819508210535473484770135556282495429257414288217164018073955526550547659166776167470174281070652126410335839446895560501855076185360317056),
(82,2173631660714485424480772596521997190839706372693775675635481418719403505091868963580539346071625496064645162326930495581749823541769390062545606886207781572786205443755259657730672013036159737461833537021034835851843884624503111632454913712139505689507941426109370372100658107632874589979923702111689613670846938565046880574619995230005480493546174873155500348370712050381370309872890735429959946774825579389577784157880620212906331703699555624140647839952394368405234545541658158007572559256200488113033019656915478047271974588061362792060864385028810559592797958336574307394620592316900605889351437086920195216405072823987732004177363894843252132433604040606865348037706983260138961346588568280089423077466640067611721674969759078553233762232757627194438074283642989726889139008705220457168989513152919293037957900712727760760552632859992741271870439460604665592583994148354994129786305912271526599908247299864085484414551510858261929624255151711577466894284839534779706654),
(79,1635258712482807876680804215685101475790886710978811311356080401898022126837362152918472053310163656102894960180865806718135388762481960177050283667512552676299043831756960452470125516912644107443060584812250054743174123248916032786199048206884140892611045533877667783288094651067547055080556437291339648927551275338752970860890381895582611180521084422105776533640018156104338247103015914285497629571965510861551252354590044575841083406543670448894987806678815552977215208761816442867314584864981922995281953097920120986087751297579310114188207095285206279209409062801880853902589869820265585758883145600044450953631873915899226799096781126034277741780114423364976256603999715498895430193459996318046301847083306507070369501321217718052627426163564599114755728110517170159434794142860840950942353203234249489522174098056029807655078604691600930744927571728363909549257995735369982544474178758099958848003067067558184799092073282672703580720),
(98,9917065377269818648560737370869266319057055399488512895826672024992123872697281856451318005843351024162038422930477088570221733005124581793090955553407651292648003986806106316647552010267689995020092623964502177363919958798007585615180388786945520709201102805338166745183206835899378956725585198747519217029031110730915262350281852774195811966689394986266237649889660418289854422776543423305292359874919153108913639500778394297220161730462448655342365852224364475557089546514236983334504195962502309440835228987857585328393591035405414905070290592161128426139718307776421536526017750849788279126571956456222348916451620768345235928077663716119438059761266045144411293221218360756797503576226761932434843400969553051609677894371510412550445436870334037560304917599654241253447390088750561423934233918671769526259057256864249276620799015377783833545643759207742227356757669250858156099376718831639492324095270663451750982536125727982758232917013311025954747531696104753444671217319187950369738480792304105239082019017437569261561191560219419553288226253053334812233237640142029993123537356474359650288397493511855855458350342966722495705588409073906205803687227634493184),
(78,1487259134977027780485611977180413153146238796168904325220727745963437086821027962803252596575243316524083168494246642046151559169168845943499316616566763178012164460659380136643263100154416391312645765490715815311747462782505255052537621253447439412920002617581257232413872111163485886154341241607947279960162206281430096678383257466515741350938224208224592595571471976143698388384074352923711617092784626820874817907957707655266040766824191635572517705118736477849939107615995409969349981604632036509266438157351607826854074274129459793626588084320200344314379113836196139563554160492669151913480508259868900000932425672349324718507062557755826304775343090345962747060008492883881718677505559652559450054446127866784860605638686177668920022445161589826145428001384764989906684768880393652402079726302959144035196082762000377643493824160610605477467114889512300541211483606303175993954110914388992146571793033701988861189562276),
(99,10903928695633696264647547990509427957311749616551304748100323077193818455421362112446251842625892039766681162943537094430199999578099625939819772018796502388314798897439522218420273841536299952212100013459683751814244851950405161140692885349273425133940950426037435591760592826277062790573786555618876065819289313972921992624324013083278525944971074408114626654462359623434142309819943408791950108301273538267544939021543093126264256428022500256969470946895773740755578963637394269373769264422477782427804189866613894696272981449292236624726303128192825003203952053695866696620882038669325136561280227739628205903790172368319090066109005866446420598568103869455248078368767848144578112792460393734561665798176745896311492970353080008802127961402423677866143897105142483921287100548352921997177768981419376924737579122799779361696985809459530945717405398900013196207801404565076829778568550461656326129997244590603547505298035180856679126721957282635609787815048634227963534348943563158920586014390774023225871851696588771397986569328463409835395619862222247684180138748852768640067736451465491967751415364002917288959210915720856642388580947449713596503995810596448918091916647744),
(96,8203204213416402607524697434221015391669211613622467314889338634176362426299910851943426841531599565134566999571913176907206525229725605126173393920786664598580991163806871731225265414742468018573242421635737461282192696135678424608531033911958574249777257826835413741930404601764184224534497982187828048067112621243609316089308909385017468629530768743628891503568654616754371643664444610273198497589639435115806686044652571763827631106352146367684535758479792159259446713335411417044390664024839211393975987107081694774077737960311682031878667641329854645390329918992027231458664011206316996452236751409560167563975611309331602129856699292273232603971992337983366501930721259976566416729855092718314186295836506153724103424721768320060050262972695629002311887005301894725971424690462246620058649216130773508943620725209178030689182019149269051125908160408947216802343821888468203942049914001103546200979630906620111392493219666939129946832295879046426743908806703510801689966159715441455821535802063961586047961855264088499870504289981788694384935098627857810363956227510667211269888120172881629066665985924936848035717721224690081955556891680),
(83,2389933285451113125270907487345368879425511323277134862754263052827888343998187358325825074146929499385449604592913667775016863178959328271919125653667471124221149155922968360137537894600319302556653296323716260258024256577328433054594348791527252518211738950621028008677779756383512013982908826124945600274728066745824095336802260134870309280157924386370394786292225398377266219498164957209150475080537611427778202504402549435536632744911709931688133487640037190935331823164019462890459078140097545024469296870108369642716869739531443015131105223324295995009752077786061471652044894105415176711839958205667475571682178248077542548874209448657469192051137024358370654222269991354977316727664826683886013299187003315823833442935756019676399149974845045046839878778063155513978562940528160233233561030251050569997651650208211301445952545597274753466301079458680144860877721008903499649889888339557367023308255509619591408284718600881494437350391178525782272673287565662218114834948985722511),
(80,1797985968666037361924559640490316805835024040070141154870028891521348545741280692352744027666566373793550909424307397030875967111027533760038706573043721513487246084274965271140379039871921088665924666926737591234873568027732307594090296991491482550281320773522919947707356214654294367442743535866342884751217771504040985654406304501647743382115707096296969049150857996978834525116418336111060628235467384381178697723124470708372825407149056016118577118188297689558666178876184804158045987701317577316633328322234139115212980683910673657820939033211768105347093814962540720857287946157589862897951698584127541164145825010904605146973923691192800995527526961554804207127082122553977827948114081063414046819952429662840870028581801280358614527060806594658458575550229839388412754329586547897756346488672393125816965477452141967217377328441115595333435077866615507724770246464965515371308494636339230333052247382646851306259362431231148910557541502555416),
(93,6171404935210883317445169316266648160621961847252025679081525353856682972904355444196362151935449009215678080451036132192422775021006305972445536670412003194703649777397823449219733791327990655749998389401927991466571598872769901426790246628425549425664208898386743772082934235040388732040502435083019338408087919849321055034304034936572739453905969313937716573175596830247066306996109426925659193876330232572467984334249639268320765465682625954170874420728481327765237911926917104512242929413789090233745856655751872246620162472228065605761427251564439766245346270065435449902608339298310344144871549737823271282673945351046437300227842026160517905492596866053667038920888919363134915400940915878227536148645656251739884545012318418287550226970220812965123684893743860971486756517492693401626583369704112704302255137217565206198208926074814583629200702555065563937023063852694308201632836606169536822563669321385912166080628218139852645777086443456972799944222294086324499690275751196612126593717917228317891545886643548571306205011464304458114456473444881378814434343829173500449826783456030881598832382848),
(84,2627759437055604448968579904418193636600732843284349000754061119390845122260678558034047246110776936859417174024739000702595701871719024966981008618998434453072823135484871467623854573970272999804953840275650676354721854113835472249448030886275377755467933677521128961970374217990005485518123504156236421088133948691283955031662677569839981622445967151257509046028458035529860067317068448987242694283320480108030772130680443217088879733217137626230024075349210419303240865326748765581532393225893099891959422029121320317849831931717740144657169889339828755660914725157256954032854679278093261495609189681519696821887115147998584278806714320733500508310059510680373845535777086847767606851017014190596703495188576484163105860236506446037458343691820207546940272564088659364795428779987280898389393048712040302003168661256459837967303957178651856106893800925834427409065764611520480945358869516883105719924875155170743509473964526712771430450210555248959177385610267889408489425075261541007303418843240),
(81,1976906479090443151766535670780117027541044833563653020033491909714175298710472226640767862043766652684178239110117295761920047546615437303638811248737402745835810851748904073901902322959584476296793116246443312628222261866537469426130457521072967508049062179029896460657093260243239116036562860477632420998474686614739005967479194517350253377603591841597226123744690580722747654556832756734823515865535377779768396557271361784859893865645060197476789430470773957645615540153364189907467049423839887903855518053965468731674264571361754003971596747081832917901276887981506175850924196498704291789120277447706717948752266115513797542755046832229145354934092892360729727567977085339810251444245551997088154271250555540632599103287684279439418528255478284419493437068870785162215585526435458059150552922616480810340925310650079169022530343802083019088152131280870769575982097182021664802626489190937184483577301488634490193245879082502378105027623072369731428625158098),
(80,1797985968574462874038729260513370485558208526550238911866733469540481032011885168576773318146481240981835686775510399410181647944373501796675819574808753829037114110795742378489808823586807504393441469533880764272728007981804463529476524410171259743836246078686932193464464780180913693758720702334108052335885546692876159023222517348301156312179704057438378178998554569049805210840557632567513942732746178075745568979573620929913078709948981784359248213194883917496854035130497526589858423900627349978165783981369877068794132005616837321777189257255846338823896374790848374242817989250963718797266285869207732042679142435771535879461771619983027715807806949071258135322943611995128610603549238544960892956849471496456073803902365458889259843209175400413920324346007723610758423687072002202056904279446210786891235659243804357780463361065507307132966488499960997489866145798192323944385553617979236776910267420509325840109197164203110073828287153442464),
(91,5104866514564802345017745729475049032704839907573920830679393738041255938035975790449479866972314098035829643821047418914810752381700870227875110427430926268469770448344518339998997674876805822998660018439933094021400611000476448945872207783470560250263476418029514741618854196116122785641670371218928863296619128038928322071322015703477791738609402249801343895657891575519212386830125975700823575252330617059353311095434606790268683452500825494218557216817566817107072893750082834748025672414648114961774676944809091656989685910812840145219293673155386026900927635328883166411670869693756790453176513351457743743383263736852500961637513037549693794544762109332349076407512952103423761146826810511241276265628184849979989949845699262467024355201440733275929488779443160513782588020041546444395176282003071215665707361900751602688389331938076574144424335990528094576936580637592709019387921972285766899917215908935087117000533556731595709412471158118545457753741765117600453905356184945877769434162644311127398185501558088445455959949996495150724947108784011244517391012967748873489936),
(81,1976906479063473362238458363044578605734631295829183222254685359825216624306341951672702730761353149706093448140772542846257454485466654258901786440389844316037877139899722081056513921807548228441980553798485298768025993283103684163027066995368704929064564968217351178824038793300042210223704719134509171601312182375763515995597401940823926927102064652935491470133706293240323381441068403279688112698700744775101887623072418107787086088205621962923828186622593434248012111355420494028900279893212170892565442798215650021317440868745654842444490065550295606577655076539609467466813521961039652681076018862481154468179740171283975021536427775751062979524257403569305158542513184782653172158120215434632677720906183762632675869312756685246701116216874422931972287349073047661756379756302732787753237108337302348830072476972272631783326667728583116589931475461952405491748225564462347569785962395406093378993190100536798945935280608934528589348807372494863139667446715),
(86,3176766231114513365624274357462968895713599340400936969937789557061453991465302129639752284090082490862938025864812972451662552615453581432870247649816842769818028169883696513117094905982651654747165622567743961943088759224542891026884869339667513890074991068433691053455152905760523352707717783289684399154600455139688611330582345042306887433011124084319465755989133484571190537731186370031841411247652883566442752362464693737246839123495897647699363162825762494522643877763128076229348232639249514455615396135304838210484539572076002541307545270774088245990441110097101764719704585356186204906083934514586351978047305531715024045067094904088652719763669715461993728894152455097914090061459702335481853264868138881236986587737188173770232661333445748526452757620670261372392041334232471305065430746726749629979009327386752287222097892775869564006555863423353908434369287791113919180331426164098500392706961188743944568552158395127861266590367539634637166222402074798543142611194374994763826903297219838057194333300091521888),
(82,2173631660746115928144292245991988477148549036628660882139102842536467037394988397666338333293390447212656644413355631286098075475314902103343831435027807375579620555034906137823061376171394101696093333759095620192091933328711602997297886115950953310659190833711553843880591208079854313932906414167748451203633103180694207180073526908191989317219638096662329365599101754782556534877848177672894177469658564681930609786532799971869173667401876706815444862884400109243015438165033280575325872415401016528309837156613386511132023762172695263572671991628281260272345834503430575350203273160663076750064653044484061674354838181592018892452880944271178996637848824811216397874459300404766554957018058598394917431188330331005851965679298532272478411899745633687674095820027072137020723063744892105927247492584020670841586951059154329326125190434552173785568310532413448626597713110353168302248625906792833781683161113584749725720305403760351100689159807181477194062861866483008408204),
(81,1976906479018523713025015806589894876575142622089412746642963291193787879661978392538920250048846110784332274755622680089503031121665135199773343176246053501724037396476785695749718838695911810295114679949225249215787077979133940959539914146690634292569536213691857366826067596526387918231152297965597210327675261896227083353339317065989514568554355862159232220651668361487215879042808061687330409537946567533318663472718839374407933774600601847696378345988400421329373321730968842166517345447878832985103873248736959995991865274996353478611660726876557434802470837453314605224186285644695529123987814008014818004754482365604796737185479728389334786887430946836847096048170768346496872277602492290600029006616011728785867460342854086104385561076866838913974571943329293962490431646124532759205959487567242176800645660455088830205779838801062672395209714229816849274648469028400456372023682083092062048027551996629377836565633039241658444764249601659062135117842568),
(84,2627759436983906450406285480706652673925518835659226320123520524870841155165576517201696171594792512314494968979646463473240983710004319821460524140238017754815967996982657212526516405819067606676701497819930356218162458455745511927900018498838648580375669337477885387885176017635611803185490266880808157733339313894522845144091848379533898147853977485580246105441427787340270307089855933717388000185276101283487081567479823739067534699124231026999080315822199802783602004988610587195703215630347345110451316586241559092819638030066101459506196853014811527415297278512789406903957222865351910274431138886364201564780298426623869974620459521103942589904590228753441610432629619080396490695132833522093402638628732664823742395263383604583670479412064047163767784504769237482078651694292462001811339162039761061872836837296625385732896125585846257805843736403547862634726076913815166126654958669529071649280017366214055895492313643850010895019065185655485489935718596830311027630586627066864149611939892),
(81,1976906479036503572710381055309040183928217758094713424475878809936257949902211676700567103499106454170493713661569904704864233395410156856791830629648632161100275793647720793601899000090644977100499448100603122780863934663159453084668500090102011810098002068426972918082923348621881465349656950314226102713427710884820282298275019958101542746576082709601818484024970746509050996603249505476269949512847177419134906648792680182094487417955439573216260763491799341698834566596365527435673268336969067558304509405825738176791232470365465812946925775894381550616663127226135257326302978215893675261232354695990336837004216720814380539015575523121900468211655450098515174137047587110740923147750743636533820433548807603357852820621934030615126023491244853858698702580999714801008046556874997934795830856107909161319398583183443695138754035873369609617458046081632249839209273331009184760339167179726077204348414530102604567144448590293586662306046487418856324705814505),
(78,1487259134849878275977311860430199987048313780165918545699807565394990283129922957601529931711248347444791619463973185492208747641411468198280063972534589175377075992946835861703042838200042750882881377541480172372043757627200666923498205620932014791231344518542341995985992720542074480964282709202453632924267242462503177537060354814551531126978077240077161346060040919535977156087028103730383593477238406414723770869326236450271745700090668129544866369592493103243006067391388536943902659723608264951037655609128206172308360254714298850791751118502431010370131331591069409380460615426039263960959095449989895441713432962709156637422503261608493479085039376087271580282558907416769666469937838680624375563153919425578224640636585198889903246684161593854922005141313026378563707281692422038612471082008353911905720778796594218705154937804190431188630273453857922516567125324187811342943541447615560735400020850911511619911550800),
(61,296476034794292428246330587992612114293987082872346776801489851803273509430423358953459727166932136040270359067637303799925414274360171917097900746783647169933678300776936292841674168976476962628070271121789133758511421343041115697532335986967593946050639839598603780465699899736427348566018747189321848979328464523074742161429164617202907349188479390088147138815036109791359557273446598822194895467535945597629355310983462156428250714844420832082880488706214611475988606556523271531697451549398371278120357894191793114182635091931125153598961489400536401048098461727912034215487621258856845612422552443058109156017513474651783892747388954870014856721265522336335587227732281860407254457076867993580355272875425913911641494),
(47,78558290046793754504321394860509387204043944708341036957842948412178552912764775600628930119536197320301698580266004678316851375812174468438500579287957346236072274119844169571098404350879020122532010280583412067034307414577984358448483088106113838657085454645656382741640681917481728519272427058869790203985327113919365894163182324716038155759921368572928515459219372298769731611437628659592150468210930502601705227091370158371295750806912281542634480873072690182845071138381205836514852396104318943349635186108689883475162012132130607050172565240677067)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mesh : Nets 24908083200 table 93 := by
  apply chains_sound (xs := samples)
  decide +kernel

theorem enough : 3326400 ∣ 24908083200 := by decide +kernel
def target : Plan := ⟨17,table,93,8,10990,21010⟩
def region (m : ℕ) := target.goal 24908083200 m 1499990 179400000

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece0 : AllMasks (closeHalf 17 (Selected region)) 14 12 0 :=
  reduced_block (s:=target) (z:=63897324262532178869794634567520453535726168212519618686068333754743892665282149555233092251660347521202245764501131361331812444061946834634519507663089199896437898362954232380173308855519423975445746031313171287689652223600233080189630533410168935060703727555350948181247721676572011948651120955941786426784399397862846937536844731124490083369339250652494467082192066769751808089270937280872331950967122861711458965510521956613451482704806627771901255656443663509587645376575165207615095278836089782501127385749587074704499413663394546165659371254964112767186300946658655420807958671553906344410655899831232226855588953431955667115398701799417904883721932063707864296107227430493625124760419767856588032147886217713106214048511345798291118687746020147174292749842197837114890073699147431464371488187166153703717541367294791010626988107474680152370) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece1 : AllMasks (closeHalf 17 (Selected region)) 13 11 16384 :=
  reduced_block (s:=target) (z:=7478664803199925273576888372706726751877191348070381864521191318411339922103537270624292687080836513712332895114084023252201778988362844293525600779496301718161003383917757328281931734191054559911649916583293911265676791489374366803401202159394638102195066183179494258233198665132360904496489033925279986062503242509543413205573734802921601736307167118657162157537410998063951727386405095708756212569774648387201131014316312118024191633949093258751141840061682360843701787843741506871897295662527874221123608211521107521449953593162310179698819368720155455345549392566075986135541521087612636242798748637417807074170453423692260987624337504123739800764993489416187058257679891035230345695223413901153963763192230092909210136270716377316232318593007907) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece2 : AllMasks (closeHalf 17 (Selected region)) 12 10 24576 :=
  reduced_block (s:=target) (z:=20016197995501704199089307555827880821626512901170675218651996102450354083064169879464501578422857309895274903006982318812368894582208781477035587071027604679941994385157147150796948254215754106539238180177124602474038948122361879194352823027996216848530968279127039425903842105877491621632351993820206242148587841846146892507033867816347353466429435156834779977723717770823167285286215493013273790804904117942241803604930636753506085319002040522695673004225749161607065196405597339621325089916340432015279683230870821075374176709204895915048129645759263580158717480931233788606269364995905118605876482412930302505729583941168751246336459664924392151708598547) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece3 : AllMasks (closeHalf 17 (Selected region)) 11 9 28672 :=
  reduced_block (s:=target) (z:=12893870615560728377332211132718346229077458863165422532995690376237696231167811215379632488843735597865810976471512196761087516181677535443378907653367372810699343103310416330900789459039337849968710820502753562286409530174429566601945144226241180595741216995458666752446751300346309465785145295547970636635623521184343424416917165594944069291901577039518415126701331567716511776554068122823819643242855575101225820101575777545896202258282010824087267048727092107190843026911230887417350330079146544375805556471623498965071082339493572046474322881723109990472529683153155) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece4 : AllMasks (closeHalf 17 (Selected region)) 11 8 30720 :=
  reduced_block (s:=target) (z:=75011368176219469395964445878677358605742173686842004223513072750531532284078747102875660580831409797839964560988030989162171335563833566584018586209506985624818970216764726331990468737908186084391674877854862552045721661056971019242113996237903808167447081870128403861376800230375037557391752375758879841563475680850466161073699667366357879106569260248108755841370770331115840940338648134738433389046267105532827061799769040409089899923247412874010093621107761318752509405690791937362208438836452699242024026614843337874775271143173600342021721308589510209673989346321571074017183303577444868676490742336610110436039607087230734893939538611652487968100078231798397700274015867228372550112705555684402330976569444616113045980088994918279505726137282959739981111672107252226467898594066520379936156278970735881614402562445139617702896535442244458423000393329179250852299471506742377124164398709172767831097896047221290539586965779227762365732274735576589432652048533560855651939979788632695997000271325638521220909964850709967712913707702616447424246080326061570096665539363947723326639812326219493153254971166821530049881662635403450550135870962881154535507708136980566856672338684680206362835793358997434569913047357981447197654669165052025426219672761832472466578472597470349100643106883789417010538913480760282176131526165612262305354661607296163715457108532237763578047722044245536330834370353535551515842141278915594685166255168478638938041424244805793517957503340180152700532708415985277821936426015679874322458186230966716012079662948558466079343747571949736868979054682283322294713544370792471806936941109330619043656832092241886165818578548004018546576483614981715564321659411391847664517557915042840405085467821989977698370222547405059678480583734388606868549464739313732700123346342031085180925831054191535387588888144224385227079015232270711229472449409870393674948402811018032078239256153458356612382356006866568463031871782697995518176092253117307155248855352085271925018665748840265139561588468833354485254121670137022040) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece5 : AllMasks (closeHalf 17 (Selected region)) 14 11 32768 :=
  reduced_block (s:=target) (z:=0) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece6 : AllMasks (closeHalf 17 (Selected region)) 13 10 49152 :=
  reduced_block (s:=target) (z:=0) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece7 : AllMasks (closeHalf 17 (Selected region)) 13 9 57344 :=
  reduced_block (s:=target) (z:=0) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece8 : AllMasks (closeHalf 17 (Selected region)) 12 11 65536 :=
  reduced_block (s:=target) (z:=9098395373274408183196065471280668383371019791891203675688027727785138239661111132548676862462703607022215013379465310464149618420979093554466243341919450154336873046169370380879009306140101991711842238256899506251033111346349113133411855914499907620951374504451715375947318391130618365444212455567496322648134708980975903931497498332748359945164949017137430958651256074188247613212850912688732298678935560102015810863847891418435254288651) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece9 : AllMasks (closeHalf 17 (Selected region)) 11 10 69632 :=
  reduced_block (s:=target) (z:=585431426945993497078108478536556402106096452807519656454467910492752654932017596840936814610482660831599523019425966252348794506999058922305289967269360984758825747326542115872928794107918694540499364266906938547792600591799508820846957374637549840114094279391564733187829658984711404297572598074759080255596570659243676834999125214934832151708470083699) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece10 : AllMasks (closeHalf 17 (Selected region)) 11 9 71680 :=
  reduced_block (s:=target) (z:=15385227025544498538298933564066579400788448256372217188512775891038454388427359662868021998298871458953826836140829455828538808039669258615079791840453475147182064156837691884935224422232386162668550744427446786901946481629851192182770954997065058417882680583860689270703878911848011009783042269864494992901047361146951759081933800020264620784621961417704535903012784832412675333171976153721162191084528860814616417833134586232911203189614199124564205709828028452468583422720536517607269045037294166312902616388893307534478540787009730313675203215772538280689883961262698033692759534375408995808482208960301014379793358729187952715946325339400699050375034730486859791026377589196314428574789046368995134548904752870873643874221136533332151354242215299387453056189409355056130424716578066804804707128570288264995086052240819765904335449571380385310085577141738013412627075330778784588729668930343560113293028221373078160927813317905593594492186937057269109665772445961961225934106768830088972798598801757675815206725544474040287482265421018512553664387897985635258894387325738729585197410448787903167719385534404774206418370439365608382469286550807862424835508359414962446869544588686526922046065645510051238987446622034339077075666768341287547496272497599852556358806470639722901111657094140908399959711340485228969017671622501180109900914437997006616927932304557381038473716558210368360924474235939355000449246778229234040457808126339074837180445881402387) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece11 : AllMasks (closeHalf 17 (Selected region)) 11 10 73728 :=
  reduced_block (s:=target) (z:=587372787152685071397347830640465052028269709341614398153459933031501047163541186994032379050099595735056363549200813544162732876970039353437734017745009442186788013033832509715554305663741542662413072281177489770334926870463281073033967666232170589046313784997490513239886926371009599635737972509703801321727363701355332538855616303015459667870334845043) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece12 : AllMasks (closeHalf 17 (Selected region)) 11 9 75776 :=
  reduced_block (s:=target) (z:=15385227025544498538298933564066507274894967922538812962174902687933051152809408942658285375881892406053503580293898986312494883049722097453219632336346259243447519926609978340636857590789464360815671803052510105939162125666347180928558554566601030585300685145170058023147014912991313993087957978942209940764907041692598208561706106334780813088461100187432629692841856039150024737993886560009672867336514644231885416136638180622034588651313067489030995468193559864614318576564139406244157314621808666920058605849204831938457328283511141682648504879623052594489590882982890337983983878541288611242206294487729982731317755697530161636397672080490650789844872991790042480104603116190353886505461332183250266859674278753091742078342635255523224564429312019666140564401398276797236997563292631858268408141478982442642212108789454222351602985473559251572967837653296885318736096797787537198156529914555534544237268714272014706091399194543996142258663268609437486985697473923414617132981434260534207352583035599977804592266728197488133425649638229264226945720283897937898703381397737547864234453723285995955096221971185593551041896953143674143337293290307264093915785044967641558855595445185016040678638654428390308377101207967211228437353966696439700377894594130371029478911669948835415676035500976753293203157878722437008617837834919616903521870143816152272906035028245071834200234354503602652450883822390047932655740335844687547874496568218073686028934871909395) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece13 : AllMasks (closeHalf 17 (Selected region)) 11 9 77824 :=
  reduced_block (s:=target) (z:=216793461201028390601702137077542416600179836583539265065570022575612898902851289915930976635239225763910948350916715980192781395072557201623756666022003060941962065736135651529974559304895341257011403538440422538318332004647516596867111823228661254034709054808031116309646891842088724551525391501607848718157608461815512317611538246307458997796742859449477080607411393581955862602629031376714240259530382396124607271949834685385458460948137348498244318745714070091254013126939216392881731122695042606797376613106687425106105707075094406166619666140780965178329001873734065008693394441974932045944871601576705762009101189703033806343814813753180389634642326024320980775194762531866123790225399047396273568628190512623702218804557073550351478176880877976184902445690672559199723980284081906128263693333101535193415771909015273589395662628496599367030603817812589597013031508903671913392386037733345307453839112673154560741040328005760872966678486325836458856903080935763802576731422031380680672923617886143286896463192089090859318293217205203985157453553732254934757137963503721152318325606175120576074054583009408778221626930561479070790678877653177774220638367266357651681956269218358973378066146495614186249124141821099844819645615111467880598415350870337272164586898598435219453959646857533293495399144979316583808964747105177872922683992890747519718589426433772896295660690255676940915925420793125220280651746260961417083845215586473519673963332109331) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece14 : AllMasks (closeHalf 17 (Selected region)) 10 8 79872 :=
  reduced_block (s:=target) (z:=5959613463132011048702388066654095853009083015461873048818636019728616579983868226515028418857715660052709428562880319726470695521720121801351037469258898513057128565869560498040587984958151317766476684063868418393868403806220718173457430440807803274005028694827040609035630588886221564758463470601809048192611558333596226162122735874921978885339236424051975529732053508440558087592191380267922324144925199388269605587782465602881232167040250482077761284981198757278196789794501505487866133622202665716217046883162629867820117677405204059439855577739675334976987518703679933116709653660868077554204145054599946162770436186190537141208570748280159625709905845389624373323954481487330503332804799358553602164024179895496716635217468132508554970792880023012600286165387585632054373922839511325864420972739887724891741251587832449296727578557935881071878884681009313782281149811205313261255189311897915163094913687386787766304866430060870428062008345953789065686658740363064923173303536016169617613143159003395611048071862088974102037914353569533930697842136185125368656933141844786729028204430890823009222439409056615365024357609865309520789) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece15 : AllMasks (closeHalf 17 (Selected region)) 9 7 80896 :=
  reduced_block (s:=target) (z:=82079015395921524219893457047056184291295289043390261502508100974283338973294895182971323674640389288732005925343094078723033203976126341003938210681826872583403141102212541054293272522231444392359728265305646311856608771157599280257359320967701935386465377354593071765465314007018637327938578312933492475699094766209480288756237358997457155012027425071366882761320836377372669108801120402030720058158468357753278488115092795626494159538203141828075011043654446343587775970042997732117115742045551730692841889331038318322097005502616775209442482384331493567067924129883374011995428723994595562553484175789307895382342387156504578374958935996212275961744953822887428572216033660689008041229956667056584874118283948535892813668750622958377142560293092558593635528826044248023073583871340063616184567067393389939906067584789548930632275470673852993170941608722) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece16 : AllMasks (closeHalf 17 (Selected region)) 9 6 81408 :=
  reduced_block (s:=target) (z:=2044133859854179860716035829604275474543635394484188863033814640825738405756132521959006691248394346770601298498455020084124000602580692701798097309884977549626579150026222239723762007876537641632963264764386976108746523711574926429801613538263866895269756053574113071449675754684787355782037348929057585117104105937779852996566338040603100618993833344987153803744200009969120036272034190684613247052921021295247834825366403148916250028964263695159654540921439019761091946714725445228860198140493482132231904314807470462299985619700683454338367814174770203434892364345312202722713989659030423643451582334269793832076993391339710269506613474713559895380942441446302758405934555834021956864814207375988292087434909654654377214510095464734412534719961101713956445972703825555193480756460395557837974268265878862467555993922727768387267312991720723759288853498452509305469931869717213470929070669511371114665162190040618304768382104468570417407889699401324366589630988801999819882762539779113182818605307867472246271425560151118636623334354553513616610740356647052990836960914794015530512583933724286526516372325143019740667823843978602534518594748139380693134782367269057942800838111303608332327231235286788038645846718376537023212348873222435079641110575189353423220863675139070905825217286572365177081293174254941966566162232372176319975847931085958418865889729696471896745665801371820862001382992263820253528662340388359245801232438991448535541691353123604075257680388460316669) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece17 : AllMasks (closeHalf 17 (Selected region)) 11 10 81920 :=
  reduced_block (s:=target) (z:=587372787152685071397347830640465150857494957051877265582828448127842379991178203383684483562434142775014662378271718930134656838405449131665122416999951067657328400960816957033918318224712514344174593587785451526453423317585034150610193173467418518693214029210128838533744855125593486697560178087502296760921086211972245571119676887803135909704683225203) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece18 : AllMasks (closeHalf 17 (Selected region)) 11 9 83968 :=
  reduced_block (s:=target) (z:=7692613512772249269149466782033254800768346547298977516996126718210161112463058515203493278625091026460627971692867729008110812264940656266967398728579315743451547176168082831273753095076832871968838376317993481099448220331232266326407966145417369859133542633241062456396199682778368101944588519521420944754949775988489193964592286201951065178617846888845558742064795012311356679134649918971730436565723093494541695083535259383536817961794799288530337909061582120244099684667906282252391652338233988511608863042822494840093307688117740384302717419237537054567472274250717524514379228314719266695475964616797154631386495322050669562510673531502614026189165277691042812660408916311251786326767969231070451592425930313358289998587112867562149280170801968165603475675718749513156778151600411967853466862980467768574372384824276922135043495869315136268160353132151804979390694900584524621739646144388786859791991015429789995727435206424990490649916322191133320653810119349991477423823071309514998356487034030175669169318533042698467163276942077432762708651222800656281482625335872540390991659558992758678400561738332750769435419757350582579477514885862455761052666472851262869555805862957356035261399062955035471685443266437168927871530213367840599946078290289101766903386134555745442208458407600953479985826689152610439184165951575967278489601316148728662803170811443956346842152046525760643187995828276192867166576798914723481740362743381014309872609751335954) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece19 : AllMasks (closeHalf 17 (Selected region)) 11 9 86016 :=
  reduced_block (s:=target) (z:=192833169434904893921769631597362988119758494588862675007276619787843411866192348486033132788795863348926767148808709721597908130798435912685277810999321626744733452720971716448882802971800287774695488577556166986036416908875859923323631984277539154123816184798930666468429775086209687285127666075873434063698755830661512947064332828514880030892488835091715845842652880844083574337326883910385325401534350844752775320803186782042539740779667738986996516726773302541539699573487857367122670195299518293930440165750543498695328396706360037281417499324103005591071079133134797241455117680343378169873520234423002701620931827754936061697679260760654939381962401995035624408179934912197095722982532477004425376679650037684224561093976078469965871473611313558642162476719711044493838997678387653565743601593782596668744755666921707926571050035102021475438930192148492539947164713629789035478415014148500415631447133044912164182999444439513963606658894294409520128230877516784140538975257994846052341928752253838157267163468192723790451582779748930726852832605629228301117542497836095603665941045028348815812531408861090095560798618463338888556578855559239393410270853892282472103058759791576495295962376356329970362628738577869550751245213154159073206286708586584563626850551753991368572630373847335952648641356410648643442001221771322504762859791493455917835198138624784245885670596123979684515679846677522410831554929063958521437215942534903663403979940955155) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece20 : AllMasks (closeHalf 17 (Selected region)) 10 8 88064 :=
  reduced_block (s:=target) (z:=5470604696558410411167048958846938546565677185987787445952808192801182295179384555021330542153836233679414595010752388808337839038911534842565614950496256457408671284513561981048690649176572453216950505193806088364810718712338053662540508602756068842729811472717032416689143439686606784477026063365742108336563402513872505808833353578338618345730129818989718533967691849051704462785451992080344360822467224531195871281692116916680162369849843786248624521173302170053393156388642702621010593330461945503527315962686879540165547212026308519796938733694745396642375296362324516274436228683362382184137419436943537650633810950571526135789432526191972343736699084942441308111782100122922510547120700198261640109333668463951736265998125125949833520455420209322969665494758994039918346124889662022342618764702863467583268723744439562764021270277873730709247925310798390563495904679050702017513229156581332973090641403250205379195035636668056418814731395891349494440447293767284413498743742566825188471346470327467269170634838357793665793123513705533915835469651986420003781520352783531460749134665861065132151274057370959662198569880266082550677) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece21 : AllMasks (closeHalf 17 (Selected region)) 9 7 89088 :=
  reduced_block (s:=target) (z:=75344122549491615904784544411339424840559137524709247450715958485365276395811575030383307410670359459712658889024597404959492423234002163086217125394836016937552857482944913347899251948866929299584970602262459406985372391934120030710362750523711209480013648986634949660165064498017759236835057045408576026655133189190987591848682754679069870462121718552834297867396761033642408743762863294847999418879694737327425208434833128686982302320628021520524285285856712369712400930036621894536865756911691779388478294553240322091876127133327845704400031219810101979655427535225619410046200413489794005925201837063440181877142494614028902263612512430805982019393351211961020004165379378454529470640119398077799293036296161472560834344557837925673903624643323791656872590265916095934302308566421271054781880682710997255341476175154120511633756533066684701278890820370) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece22 : AllMasks (closeHalf 17 (Selected region)) 9 6 89600 :=
  reduced_block (s:=target) (z:=2044133859854179860716035829517091606907385974698408495970482990927949785368638335241763253441590882278683566662253751677314076090678467259593247816951828082947658496739538357975589807725237873536989018649052922197624289599658651959259099800924010379515110494463720412779298656304249488769569913864599025249953079728147070362906942822966900032820875114115830926923229943767868378937181723720470876129035877720060678015298519488038161775244915686358838183631733824173122264408774624933961154940859306446104700434060738934603671216135885378830361654446995595781860205544504858757365338004393202541772748172296059782875609853891532847025089915777711193628138424624491345736319219193081848974860415912546889266788493084004398039722155137575450056244348883056325922475142879996983147134971804528336967728320589650354624416149083918178767671939069941607041763777868094376788822542440355197798405248392294858325632944670264773031098276999058055842039760306696058805823375981631742110002290095259666660473693493153925334892536174376960311484434787547198398797940777450168843617297170114288658051463441447266621495045441954130234849970798148266402885072711296788661449391814725140794675590814915322161494702366120217825507847624085260945131822566835840062192244638130293187251820725853673581758913967799318574509746740021161747419818595904030698040185994039136805867730678358227115845105339961859314830907507502324119987157160354024897614635174800967256051027754952788177294276269377533) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece23 : AllMasks (closeHalf 17 (Selected region)) 11 9 90112 :=
  reduced_block (s:=target) (z:=1734370725927028452847141235786470936122843539382833749491849248326982797644076826711401472305457670233163744076088363743639048278546345328946909680635252904383823106598771018684778316626156694488697589670181484953486531846217560028157868454810304651399931240446485679407636856409084179765716831915960525846230705370449402335024344349355794341403928487358180308962522405476338031813734409736363301121509074337067733344992475639175265532965410373755329801880003011833380754376148244444702592611272359444681890485547167192696485122033724954684020618424109213853340867516090286723787843547609627471503950329245380362805446367774072322909818043613529634145615690222785081453190571781320542330580126811212633542175912292793984622275052675273373228759946430803450393659625833507025175981739257378819494460830503411866304894994677475606171075296168231207528029539583564087182488953322799625125142058968320993843813789425567881048912897868162515823199628234839143436342132325234200459104830371889066098635975293073453290884372272972773742260909802417468058131055028219553471025800247837885838394293761150058513423840400330530279959382924929314838455195850036978509896995517006304873522005251831699194915143204536494688437923619415942217090557004246562185855260212302296514389427280447127488703192510991600802084929752821427024021321790594661755117458141883184945188484725539328842414693233896272762902675748581411006559731950324783763068741316268754884184526423059) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece24 : AllMasks (closeHalf 17 (Selected region)) 10 8 92160 :=
  reduced_block (s:=target) (z:=201517579485608098581757870213746964661369650745388198659049581526184807732492049449374857639739956695762745267252160183693392508395436485369313235430837023339733860562719361309807559939957503873405716921583888926589085193751983164215094071057165910129282479164858375496595876876093422055778546470270980243811591087803396121770325502436947061525921824737940471283282959220158576499574553992326577916447790844789405009579820758015111956371166674653638722584339597137414671501955478894826467321232776290025766236233565316361937214679696503227058855899098094265897834130061012666401022310949174375600654147733572715364519667621562721286493431181663119515306735602948914824017275434719961462543618411263337068589920788227949038560324059904559856538727013586971200982020796367647262582273548166758602631615381147117471839426654959848148101051110939824186745543197677712172996160584250014085534460239955063914141887103407979259596724529827105030866024432513118086773979996845938334600375658974640378111984484204097989747689222427125598614420073395314818139161496117010156234534114414785690721050828319499365920891179336381503587353611832787856) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece25 : AllMasks (closeHalf 17 (Selected region)) 9 7 93184 :=
  reduced_block (s:=target) (z:=88813086212234738749528597226854089967591937929988383943165383759024148711275604180059078392888092850704459799327279377812633326186622041892977488186838159004410213269803760944740090903994578074852123038934548605616967015365729954882388459453094464667100944091135098767130222297509029831687315064686715379102134474383591423225643175523861856767031226915723179306648824309540274302874323154601285470630848601583142282215582391249615924377355905076758620303449902298889565303361572246169687036501991234053465912645261780177964066291732488547380332527563679543216732262052264486622906908320191609030642931065122284835988878779381176152303287138943192887259702178429579107351856518961983119696815724646759148750100942877758960386643150868102756731727965476066358949055815933502163288295083325644160208917025191791873219520845074714588941899577542977302140486418) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece26 : AllMasks (closeHalf 17 (Selected region)) 9 6 93696 :=
  reduced_block (s:=target) (z:=2932258978422314399867788922295414456838787213171582680390460003947493121291144709550490131440464229756685424937835088684219203401857701407390151242034460460378248128102661494957128273764025534306124937021951327737444615382993825841734037232530623155768115785826911629920057220800490760299712483865474725795404272875386374042378975130439899676395739198408331183583544514723587498873927996471968533413858413922594649076127522762710587459074706871880862409539269015811241088382637557159020806482732385409464595392445884902950005093308711667223605571285249275127590660096953454694468631646333037385857735817283711365077186441226974006132959380209984705406689875698917260654532755933794839553760444198235754214161986161542868846008680163433080190109918217488281427772548301787599823041446267808342539192450989318279842878646998895132532023493944201643590392748630679638082341973131881187884483022319460340213495491678873388991188110209379367087006780431000641287082593691885465454431092252778918638583010075089927500049055423965450244586464102874320707764985900502719084313021706073015282382041631163053500714391573771783596517362864017019147782526584388405992543846825873789295325578767094894181724695217251603349504101909419496793932698239863762436045726135784135127413652382359020411173739947954117174433746194553580755343740168143502150026255465303841046980849346157708961052324032023992972238151493391894400110933097422741647496479788366121676571684675141186055020865959954429) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece27 : AllMasks (closeHalf 17 (Selected region)) 10 8 94208 :=
  reduced_block (s:=target) (z:=3224281271769729577308125923419939757729315467989256102827227248824511508970709908017094303066327074752420810167198305097825701701162307941907997530812876683564305745171690265294153067422050091379810799914560607959602286584933848554644964196299042267332152125612328159992668911044773950203652466922329406070836020654067440543405291283267295190143462114870909124503239604428107796717159788507324262245258690902274225621325759659372196794563096570703718723447747395090180806208842654553306083976232240137992644899294709184915588247382140626708328236214471442719744877598166385073628543839853525117552103765957048954463250535680487340859601042395198598588715864497549171505457141203701437842936928662104411248555167279351121548786291890740289435694501650309240715352963773091196866364980854539443200336720364094923940369526423428875413509357711994335467308636766584348077952663733281132858121739433050663513202479206391811855667755565721424538112573868380521198832814908487262662020264291299850044793641528419474290455252911681232639344039792859635561893262133327959394498376620821295639439405093605080863860697492267395762975096888639030164) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece28 : AllMasks (closeHalf 17 (Selected region)) 9 7 95232 :=
  reduced_block (s:=target) (z:=88813086212234738749528597226854100343070689532758501241542245588741033888364141421720676063431538521046811640273310741904200441602143251745224527696802698105853107824932838872399587754872197474777427261699492173477101194907216842538858207514892178400230571907803185709624981792492804809205889157470787381130469482347317114915038956098961171720842598048257788973151542183199692946385713038842058841443467550630829840020672531609046869503564993925660720475797631963113359288837206502167064659188514423562099875076333290628991306964226436228642132347906373576614821449359073923896478211060304660944304704423675843352820075833022608862937465038377723147170641963775103348574394632774888535791730069592001936885844882345990368988229562679382666096850498324878433089534474595816472112307014621547983234840171368070208702704328675070524956685293038374197539308306) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece29 : AllMasks (closeHalf 17 (Selected region)) 9 6 95744 :=
  reduced_block (s:=target) (z:=2932258978422314399867788922295414800190502856875976921731452784450303286458672330839728900903549220578166453957766427315354180353058339531790425182687686842227317361333831477216918411267575288333522517617142357840809493197194971653156712887713165945776456430286456246360626453549713180078651157400445057998636137977086849971894577790643049526393480020668063411477984935917832609885957859076096013631363785932137809811129700570654855486325928697128725775351369838174051577893983931596077643479865999763192832461983528391931090055207462849591995922842060159292418547703020718405451760699169423033759052863531170423046677805078031164842201857008342770083148774845140705898273991221152547217053357581374349375204078453956941008315397544841440999092141976550294614812754071076376992351000435308505091559509348614819655272605693215096682843120129930046948183012441220602682808320360693996632241507765617752038326281367711250440120618560720292019497553438599082801527131528886426592691357886692322695787244189226344615731816619089017511198477701328253879750944767309759534746577714005522854532096656709322210171171892577122111406357567221539794487887647033975182333712557024367748752582947717037309747225594508151844702638801579723041291832802313675430711492008213188131107088380301759223189733949558807662696519545660703113822831713647853192453403492004523552645871201372473475719356668636883807654336657821160928626662429439309565179502839239922858999790121536735350113443962095613) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece30 : AllMasks (closeHalf 17 (Selected region)) 9 7 96256 :=
  reduced_block (s:=target) (z:=88813086212234737301174055154581410969769010832909819630620773369442350791171060923335643236471934174047831018346604273799870460376515581633822458237884918935126800029670620894531538194720532575666716426099084374508101290121017679973412604978142315210206767703017575060677533692335354664707791497066939986371808085175030946969346305265521826108200938497993844266749586752321946432542334652236989189469386195294365406887684853861956070118839974222727774148330661229481088325230106590952707427538050560723882722594316228211027587646574939016675523003922813032497802620581288324357644440196372817543999117364310646189273957016250587471028774933557479772031758445820047399816791294963225421640213418458806879193443721739504619474846209858491178291404955096667602438831870621639582365615947417985166585600376449288736131000247879236633328751265066866209933427474) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece31 : AllMasks (closeHalf 17 (Selected region)) 9 6 96768 :=
  reduced_block (s:=target) (z:=2500271618299039921408829217153965146469260945635986098563680920610876783713488380509215616877506622679132499312970256925401666529093517412445203706775880453464218652517461478839669346597164973137220847538321574639184155970191511652558920528539656587024129001207916291659337291751187127972569848018057612061763393797143721575218825145572610660987451945152107141240997094807859849533960847618279317941742554739417504366183383514076365654433227478944814744205185420528858095425256851367014876593489874837245112238260919639375633330594788263633508171136293454552165116879820295962580987243167564246274381034526801472602836827663738828817973933491142633995048977602933207644631140411988293363029091166155500104938764450170278287628044899383243528207949464135295142151787761615562554785764089734331780488123906068727431051979999445237972068288661457776165912952126485155516312073992007643927369505903572166210213093946149145476214268597856283481905420810767320004655896132060639910016905382328337346186029551375419095017543601514065005676584020591491449304120503498363483341295165329911992693512517339845420540421037384864717324516624585658734673043365381082420244792609933527517749476996051301322591284214310524295357377796973897046273170325695185240625778200812299432809817134819954545920147689566213057178429725711766499189227108350681739489133805437567012503131204375062076087942645836795364614609317871024966595266921659341550714913202806752663449013821605928076036347502987261) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece32 : AllMasks (closeHalf 17 (Selected region)) 9 6 97280 :=
  reduced_block (s:=target) (z:=2716347754617791786960798651646540181207157694123420130651703142363930760176678641414564070953192420507226644092779417205968837455688388051671388435959117088866182893477188628494558697154048835012008494753555664560743812194030365257140194519289646918029097214114638110517116346396729540966444979181786604051160693149394398801888048252727632922527068910474643485706106646774587510385415218016351532252485670323626405735225045257675243907727331742639844138589231032675590151209578724205392298764231316940597838768018451513685796692038056352151581138930732782816118396717811593655742941047192540517013816969831230094260475035074549434103135006297064938279357612686607289406661294899420935902093695575153152215636871775626314134102998122489491766558732749808793616937700196599874027455819490464152938111984343731563610609774420643617354774933820203481702794708320206254859453424797974662015659009503540107325665704605909438022925580542135282105650826562687630984930026037478534088519506195608507433116644719127400985183709533383650549865869430753369554062644939377623155906650092980385144929499205190631348231590255456064342545390337302151781387063170988825999183137618709297888260397517786713057185943512932277031118694500881932872807809225576862257929025899946348900228122314067293650765510933013932563750141849955788040408785169511110872803007567663852469599271124797375564789312086524165362137288618572709794468914628562522127477424709253851864265874240024618594613211666778109) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece33 : AllMasks (closeHalf 17 (Selected region)) 9 5 97792 :=
  reduced_block (s:=target) (z:=73602931787520239395603786150411712274993429684862979795794166431311992732390522495906585677779098233851547221039991162878795913934308526049444823279525386653992398308461024863616748079881653775683855372252507503531138342776933928467951572833149498361418475981070939509590211489509349733310797055268981652169436825543736526396219122608064138003163965108573983578440947308859078002099302898787067460095205130448430499746248649608422843297384345617600593860124481098258021171453883830068882519868146750141982856044757500892195733924648422263833615944367975708414607466798983668603794267908725570364242050408243971421505000035247924525792812243696868509124473542294105297273454332535720725483111813197840604567030252677000135117627713203746947529478388534612140900925599882561134080332791154537391886291345157719478127362523928792305871880798502902940062591737466158702699789105949801895629844487599837841944199544130936798147719289721508199775638210329422739385782671573986014524807419320642999621330179675426467153888938377805257218226395584928444705593150737182302270593390595793982308493688782763549127527837391911286946216886231194246068847692464581950006191274766162673057481858034173024110049475393663490394293647098637621240232548354049508675757777638080913018519252529164700646507641719622423493886480349413579823236774439945256246494125427220521517062741404063938106656917768240428200316962923989290037200108804107713766487177895008968018230666717381496980207568423136713469975622090663410877164592258246045832724347046623599738956417820) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece34 : AllMasks (closeHalf 17 (Selected region)) 13 10 98304 :=
  reduced_block (s:=target) (z:=0) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece35 : AllMasks (closeHalf 17 (Selected region)) 13 9 106496 :=
  reduced_block (s:=target) (z:=0) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece36 : AllMasks (closeHalf 17 (Selected region)) 13 9 114688 :=
  reduced_block (s:=target) (z:=0) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece37 : AllMasks (closeHalf 17 (Selected region)) 12 8 122880 :=
  reduced_block (s:=target) (z:=0) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece38 : AllMasks (closeHalf 17 (Selected region)) 11 7 126976 :=
  reduced_block (s:=target) (z:=0) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece39 : AllMasks (closeHalf 17 (Selected region)) 11 6 129024 :=
  reduced_block (s:=target) (z:=0) (L:=1499990) (U:=179400000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem total : AllMasks (closeHalf 17 (Selected region)) 17 12 0 :=
  (split_masks (split_masks (split_masks piece0
 (split_masks piece1
 (split_masks piece2
 (split_masks piece3
 piece4))))
 (split_masks piece5
 (split_masks piece6
 piece7)))
 (split_masks (split_masks (split_masks (split_masks piece8
 (split_masks piece9
 piece10))
 (split_masks (split_masks piece11
 piece12)
 (split_masks piece13
 (split_masks piece14
 (split_masks piece15
 piece16)))))
 (split_masks (split_masks (split_masks piece17
 piece18)
 (split_masks piece19
 (split_masks piece20
 (split_masks piece21
 piece22))))
 (split_masks (split_masks piece23
 (split_masks piece24
 (split_masks piece25
 piece26)))
 (split_masks (split_masks piece27
 (split_masks piece28
 piece29))
 (split_masks (split_masks piece30
 piece31)
 (split_masks piece32
 piece33))))))
 (split_masks (split_masks piece34
 piece35)
 (split_masks piece36
 (split_masks piece37
 (split_masks piece38
 piece39))))))

theorem result : ∀ m, Idx 17 12 m → Selected region m := by
  refine use_selected ?_ total
  intro m v h f R B x y l u
  apply reverse_made h
  dsimp only [region,Plan.goal,target] at f
  change 10990*R ≤ 2000*B at l
  change 2000*B ≤ 21010*R at u
  exact f _ _ x y (by omega) (by omega)

end SunGrid

open SunGrid
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H1_R2_H3_R1.H2 := by
  intro A ha c0 c1 R B hr hR hb hB
  obtain ⟨m,hm,h⟩ := mask A
  rw [ha] at hm
  apply project h
  have l0 : m.testBit 0 = true ↔ (0 : Fin 17) ∈ A := h 0
  have r0 : m.testBit 16 = true ↔ (16 : Fin 17) ∈ A := h 16
  have e0 : pair0 m = true ↔ ((0 : Fin 17) ∈ A ↔ (16 : Fin 17) ∈ A) := by
    unfold pair0
    rw [beq_iff_eq, Bool.eq_iff_iff, l0, r0]
  have t0 : pair0 m = true := e0.mpr c0
  have l1 : m.testBit 1 = true ↔ (1 : Fin 17) ∈ A := h 1
  have r1 : m.testBit 15 = true ↔ (15 : Fin 17) ∈ A := h 15
  have e1 : pair1 m = true ↔ ((1 : Fin 17) ∈ A ↔ (15 : Fin 17) ∈ A) := by
    unfold pair1
    rw [beq_iff_eq, Bool.eq_iff_iff, l1, r1]
  have t1 : pair1 m = false := Bool.eq_false_iff.mpr (fun eq => c1 (e1.mp eq))
  have pass : qualifies m = true := by
    simp [qualifies,t0,t1]
  have done := result m hm pass
  dsimp only [region,Plan.goal,target] at done
  exact done _ _ (by omega) (by omega) (by omega) (by omega)
