import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1_H1_R1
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

-- Reuse all preceding endpoints when the gap increases. Each net only
-- needs a fresh chain from the new endpoint to the previous endpoint.
def chain (G d stop : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, v, _ => v == stop
  | n+1, v, z =>
    let w := z % radix
    decide (0 < v) && (G % v == 0) && decide (v ≤ w+d) &&
      chain G d stop n w (z / radix)

def Good (G t d : ℕ) := 0 < t ∧ t ∣ G ∧ Net G t d

theorem chain_sound {G d stop n v z : ℕ} (base : Good G stop d)
    (ok : chain G d stop n v z = true) : Good G v d := by
  induction n generalizing v z with
  | zero =>
    simp only [chain,beq_iff_eq] at ok
    rw [ok]
    exact base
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

def prevTop (T : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => top T i

def prevGap (T : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => gap T i

theorem previous_net {G T n d : ℕ} (old : Nets G T n) (le : prevGap T n ≤ d) :
    Good G (prevTop T n) d := by
  cases n with
  | zero =>
    change 1 ≤ d at le
    change Good G 1 d
    refine ⟨by decide,one_dvd _,?_⟩
    intro X lo hi
    exact ⟨1,by decide,one_dvd _,by omega,by omega⟩
  | succ i =>
    change gap T i ≤ d at le
    change Good G (top T i) d
    obtain ⟨p,q,w⟩ := old i (by omega)
    refine ⟨p,q,?_⟩
    intro X lo hi
    obtain ⟨m,u,v,a,b⟩ := w X lo hi
    exact ⟨m,u,v,a,by omega⟩

def chains (G T : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => true
  | _i+1, [] => false
  | i+1, (n,z)::xs =>
    (decide (prevGap T i ≤ gap T i) &&
      chain G (gap T i) (prevTop T i) n (top T i) z) && chains G T i xs

theorem chains_sound {G T n : ℕ} {xs : List (ℕ × ℕ)}
    (ok : chains G T n xs = true) : Nets G T n := by
  induction n generalizing xs with
  | zero => exact fun i h => False.elim (by omega)
  | succ n ih =>
    cases xs with
    | nil => simp [chains] at ok
    | cons c xs =>
      obtain ⟨l,z⟩ := c
      simp only [chains,Bool.and_eq_true,decide_eq_true_eq] at ok
      have done := ih ok.2
      intro i hi
      by_cases e : i = n
      · subst i
        exact chain_sound (previous_net done ok.1.1) ok.1.2
      exact done i (by omega)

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

def pair0 (m : ℕ) : Bool := m.testBit 0 == m.testBit 17

theorem pair0_rev {m v : ℕ} (h : Reversed 18 m v) : pair0 v = pair0 m := by
  have x : v.testBit 0 = m.testBit 17 := h 0 (by decide)
  have y : v.testBit 17 = m.testBit 0 := h 17 (by decide)
  unfold pair0
  rw [x,y]
  cases m.testBit 0 <;> cases m.testBit 17 <;> rfl

def pair1 (m : ℕ) : Bool := m.testBit 1 == m.testBit 16

theorem pair1_rev {m v : ℕ} (h : Reversed 18 m v) : pair1 v = pair1 m := by
  have x : v.testBit 1 = m.testBit 16 := h 1 (by decide)
  have y : v.testBit 16 = m.testBit 1 := h 16 (by decide)
  unfold pair1
  rw [x,y]
  cases m.testBit 1 <;> cases m.testBit 16 <;> rfl

def pair2 (m : ℕ) : Bool := m.testBit 2 == m.testBit 15

theorem pair2_rev {m v : ℕ} (h : Reversed 18 m v) : pair2 v = pair2 m := by
  have x : v.testBit 2 = m.testBit 15 := h 2 (by decide)
  have y : v.testBit 15 = m.testBit 2 := h 15 (by decide)
  unfold pair2
  rw [x,y]
  cases m.testBit 2 <;> cases m.testBit 15 <;> rfl

def qualifies (m : ℕ) : Bool := (pair0 m == true) && (pair1 m == true) && (pair2 m == true)

def Selected (Q : ℕ → Prop) (m : ℕ) : Prop := qualifies m = true → Q m

theorem qualifies_rev {m v : ℕ} (h : Reversed 18 m v) : qualifies v = qualifies m := by
  unfold qualifies
  rw [pair0_rev h,pair1_rev h,pair2_rev h]

theorem use_selected {c : ℕ} {Q : ℕ → Prop}
    (rest : ∀ m v, Reversed 18 m v → Q v → Q m)
    (cert : AllMasks (closeHalf 18 (Selected Q)) 18 c 0) :
    ∀ m, Idx 18 c m → Selected Q m := by
  refine use_half (by decide) ?_ cert
  intro m v h f x
  exact rest m v h (f ((qualifies_rev h).trans x))

-- The high reflected positions force all 3 low bits in this branch.
-- Strip those bits before generating the support scan.
theorem cutLow {d n c u : ℕ} (h : Idx (d+n) c u) :
    ∃ a l b v : ℕ, Idx d a l ∧ Idx n b v ∧ c = b+a ∧ u = ((v <<< d) ||| l) := by
  induction n generalizing c u with
  | zero =>
    exact ⟨c,u,0,0,h,Idx.nil,(by omega),(by simp [Nat.shiftLeft_eq])⟩
  | succ n ih =>
    change Idx ((d+n)+1) c u at h
    cases h with
    | skip e =>
      obtain ⟨a,l,b,v,hl,hv,z,g⟩ := ih e
      exact ⟨a,l,b,v,hl,Idx.skip hv,z,g⟩
    | take e =>
      obtain ⟨a,l,b,v,hl,hv,z,g⟩ := ih e
      refine ⟨a,l,b+1,2^n ||| v,hl,Idx.take hv,by omega,?_⟩
      have p : ((2^n : ℕ) <<< d) = 2^(d+n) := by
        rw [Nat.shiftLeft_eq, Nat.add_comm d n, Nat.pow_add]
      rw [g,Nat.shiftLeft_or_distrib,p,Nat.or_assoc]

def patch (m l v : ℕ) : ℕ := m ||| ((v <<< 3) ||| l)

theorem patch_test {m l b v : ℕ} (h : Idx 12 b v) :
    qualifies (patch m l v) = qualifies (m ||| l) := by
  have x0 : (v <<< 3).testBit 0 = false := by rw [Nat.testBit_shiftLeft] <;> rfl
  have x1 : (v <<< 3).testBit 1 = false := by rw [Nat.testBit_shiftLeft] <;> rfl
  have x2 : (v <<< 3).testBit 2 = false := by rw [Nat.testBit_shiftLeft] <;> rfl
  have y0 : (v <<< 3).testBit 17 = false := by
    rw [Nat.testBit_shiftLeft]
    exact (cardinality h).2 14 (by decide)
  have y1 : (v <<< 3).testBit 16 = false := by
    rw [Nat.testBit_shiftLeft]
    exact (cardinality h).2 13 (by decide)
  have y2 : (v <<< 3).testBit 15 = false := by
    rw [Nat.testBit_shiftLeft]
    exact (cardinality h).2 12 (by decide)
  simp only [patch,qualifies,Nat.testBit_or,Bool.false_or,pair0,x0,y0,pair1,x1,y1,pair2,x2,y2]

def lowTest (m l a b u _z : ℕ) : Bool :=
  if qualifies (m ||| u) = true then decide (b = a ∧ u = l) else true

def lowTable (m l a : ℕ) : Bool :=
  scan (lowTest m l a 0) 3 0 0 0 && (scan (lowTest m l a 1) 3 1 0 0 && (scan (lowTest m l a 2) 3 2 0 0 && (scan (lowTest m l a 3) 3 3 0 0)))

theorem force_low {m l a : ℕ} (checks : lowTable m l a = true) :
    ∀ b u, Idx 3 b u → qualifies (m ||| u) = true → b = a ∧ u = l := by
  have aux : ∀ j, scan (lowTest m l a j) 3 j 0 0 = true →
      ∀ u, Idx 3 j u → qualifies (m ||| u) = true → j = a ∧ u = l := by
    intro j ok u h hu
    have z := scan_sound (Q:=fun w => lowTest m l a j w 0 = true)
      (f:=lowTest m l a j) (fun _ _ q => q) ok u h
    rw [Nat.zero_or,lowTest,if_pos hu] at z
    exact of_decide_eq_true z
  simp only [lowTable,Bool.and_eq_true] at checks
  intro b u h
  have bound := count_le h
  have sides : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases sides with rfl | rfl | rfl | rfl
  · exact aux _ checks.1 u h
  · exact aux _ checks.2.1 u h
  · exact aux _ checks.2.2.1 u h
  · exact aux _ checks.2.2.2 u h

def middle (m l : ℕ) (Q : ℕ → Prop) (v : ℕ) := closeHalf 18 Q (patch m l v)

theorem assemble {Q : ℕ → Prop} {m l a c : ℕ} (checks : lowTable m l a = true)
    (cert : AllMasks (middle m l Q) 12 (c-a) 0) :
    AllMasks (closeHalf 18 (Selected Q)) 15 c m := by
  intro u i canon hit
  obtain ⟨j,x,b,v,hx,hv,z,g⟩ := cutLow (d:=3) (n:=12) i
  subst u
  change qualifies (patch m x v) = true at hit
  rw [patch_test hv] at hit
  obtain ⟨ja,xl⟩ := force_low checks j x hx hit
  subst a
  subst l
  have ev : c - j = b := by omega
  rw [ev] at cert
  have done := cert v hv
  rw [Nat.zero_or] at done
  exact done canon

def midFilter (m l : ℕ) (f : ℕ → ℕ → Bool) (v z : ℕ) :=
  let u := patch m l v
  if canonical 18 u 18 then f u z else true

theorem mid_block {s : Plan} {G h c p z m l : ℕ} {L U : ℤ}
    (nets : Nets G s.T s.N) (t : 3326400 ∣ G) (lr : s.left ≤ s.right)
    (ok : scan (midFilter m l (checker s L U)) h c p z = true) :
    AllMasks (middle m l (fun w => s.goal G w L U)) h c p := by
  refine scan_sound (f:=midFilter m l (checker s L U)) ?_ ok
  intro v a good canon
  change canonical 18 (patch m l v) 18 = true at canon
  change (if canonical 18 (patch m l v) 18 then checker s L U (patch m l v) a else true) = true at good
  rw [if_pos canon] at good
  exact schedules_sound nets t lr good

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

def table : ℕ := 4387911807771198774542878576096065218355874187080651840308790740483216163477194241677305927357857474740519536491967340591537462367999724378400065675622652187315807534868972031236437333190860641481751396022967459984095326783206944356028799315542032900477379993303447847822975440527700909679132987393935993413012987705237903147607983555710804309013871268415145652999679833597526202041617587706844971418756893745117219911593358869106979646433594142180372966229018905156933679263431417712603723637601362574379051903491638608967940885816375798472432273209129228728462224975297874977274271652122825245565595182999711955136642040930253402832391872945909193652021848139608942853003911402021743574548208544275125135827250439737301068726703839776468858928221881520418908819099367395669192712228633506362699576471266363844680940858706522624332550462802325973467398910182844887379008338249619180167567353693689909341372207952705871250717855670292680199334487795718902907496545389680998129861340939001316169222137977776470541920122856275817783476205953854145503765311997566249507826855210178517210217250904927225458316574438095798094177735071946659563881003561225148714084829822334336091860908518263085984736745005593906114530140760171326700739409456321501785227571046777560389727379340749161734509286717370909774490589371546629251721376609923909730346330327730284180983887278681961706330841929931872138578535924447407230403131473506525939095620891221834319794930030412201432455579619838913134225696508712950692497795857740861502981013659880305494116947852609856205076997594031057494900984804990535098522450937842573970952314110860402545780046423548278627387993622318271315608957011651262723812853214695235689942329311715287941655355545152278650046284280619414230975328884886759867992266984908781396030129782091618943020874826570850109287547179540782902697900329238476018133512754335185079055086203642388243992565680298240164231518120140646978343795612819142117479753527030272017947402610844079966241287352151908052236064276962987653011292919646157211576679004057870914512061547165918265757478863047355699561041086654562979650817214098810051612950686501772014370228763069967445979579639735900375919573303212202927158207313894205177903947688671370907872758966931732382556100940692059637763173169068977070905846924270634850
def samples : List (ℕ × ℕ) := [
(8,2304198018936023909118877874038376970549964918986305050456773717340767200098373979104442212352),
(6,1601029860147445285430088359253565787170249527462641313335017392672768),
(5,1248109864443731789519335016665450597618779788250604621824),
(3,955937298337073507412401656227840),
(3,868616102815899738949527878393856),
(9,1266746257259276125343486636483626784478198261615130036097713673611623860199537989644099686846054657626112),
(13,1332973244928407773766782442450495858518576520817530591685059884140183086672029560492506656433876042157980733396768353258229292688666552469988519325717280),
(3,477968649168536753706200828113920),
(5,525046217013582167063150589794272045307119375224446066688),
(9,665041785061113072905273838438404561375309974503632642304889621782441484499333152794454178940348924266496),
(42,3261643035118496835736105838287218490601078201911035592384037409854169522571891532149038788401726166612369021379466686647026154647415594804137846312421796768920891400477023931822519080758794870462926713123504623479309145239746545230523497816787410067165213818439755227853609215693586885021420228752607531092594703161651101802402267903825993187798512509255730210642397302219518994994361651263999980818667297754961814631878474225252468436830540432422696461023339460185331083344668969949653974897290129408),
(5,91927283786888822477576726970904553729148618175008307200),
(6,93810343368012171478618759746681985677250428573857562579866253404928),
(3,68436420221857235186581689583872),
(4,71663466473615820679886949614020057040756736),
(7,88906613517608945394052770727375263833469469583430563644451458591760691122412544),
(3,58812548628158587612864915660800),
(2,52666782892379366400),
(19,214663008549593005275863706507205689747781606357145237983163650287806383292693416827929034381008420527829687272626935373805669595362878326668405282761099976190246414627220543808890518772439393180288860017996636677259433992192),
(3,45624280147904823457721126389248),
(7,61550732435267744883398322058238056238591157281244510069703106102890428817311744),
(4,44590601361360838104373722598017810343911168),
(22,197635380518466247244400753762767171618151557253895587331602261973136720116486044092226291014395408268558702086178832912017155078158416043410387994238776965905867788379278897252347947172898207234966697244772904971560773149726876685027569323137213341226015458496),
(6,40430046973419369075624113732685435064746819275289792916717730926080),
(24,172475077566716946313501880890768938374845355926761446501055917444213145678088823311810712031672975977279056047443666353856557013433828918366098482277203309253728571092837328983011138279435554364607619571568183045997965525901255685846156506502064756639739028887849180079496924197793792),
(3,22812140073952411728860563194624),
(4,23887822157871934840864456821500379030904832),
(8,32584618449599226776082837697728510167523188617774260526951746024854779884204536050148669952),
(21,89874165732210825464972346600355727613601428517493144377841536867498107365684538350354292112749775819137858928197071196344566068618594746754019067447542040966194594320440454454159383809022849272695861158791269802625416559349728569206332542943043584),
(6,20215023486709684537812056817342056695758270898918952988184243013376),
(24,86237538783358473156750940445384469187422677963380723250527958722106572838750948950063414020717788785714890946469190308298410643472096300479707504475821745875169042312392470818452699951391726222235784473057614664566302863794743969960344143949267902245547253611674543629770206480291840),
(7,15876180985287311677509423451179458134882213030369181177440885225125388439691648),
(8,16292309224799613388041418848864255083728763136106128860321345436345251360348717156428922112),
(5,11673305877700137308247513744023741764835651854207455232),
(23,50703893085997195878074534320305652912519341119336501811647443057407194542540693387344485327581081298716571795724391854470929489872057422660323863145291617189693312892538755748136807459176516817502592588662313152201892344528320559912196244322915721744636197944240729794560),
(79,1989311846552252990463490927490368001276519324007324667210204412052047639838091554534280473180842703208246119719851765076213272174708531941935567118557816034577110009466070981300190086755924948841492459852978655460861380301499482743492837206230264934213727420706532593496120503430779101643055256252357793032421452828879741000897298561244723617386218607675568696898966317475498627986951024148216393708293340705287617488554328102136003628274055528576726781477946566754876979674770730934612975802348956410776590730157353243593224953089350132247113583556551036471878332168006890339640268137970265796934032293865875573038508548134391034719091978912973350077534155787150686166373509861918781922106064188468405877435167144874494164226946465530655348026252711752458309508977365314718822251285576340217654026250145857797526468375207965990871870620523576311589913480793407800559740202444353655811510471629762067084076198937614866711935671073816373211622400),
(3,1429820745375930887080797959424),
(5,1646235444291045005009264770501577268738977333020581888),
(8,2036538653099951673505177356108031885466095392013266107540168179543156420043589644553621504),
(5,1459163234712517163530939218302176860959077202515710464),
(14,3044675058223931750570773419614095035793061478124262818752288956166968780137036240964714525854670121422794525033684294985890633144880121729854948479783711399679232),
(5,1234676583218283753756948572189395896087017361947584512),
(8,1531755568143553395456885527360336242684292917172461968340929445584556187273566964385893376),
(6,1203275207542239970407181022740157618578017749595675910864317972288),
(8,1357692435399967782336784904072021256977396928008844071693445450089872279212562905991696320),
(5,972775489808344775687292817714152978083125913251908608),
(14,2029783372149287833713848946409396690528707652082841879168192637444645853424690827309809683903113417174351496357737298023972692212452204891032795699290091545038336),
(5,823117722145522502504632385250788634369488666510290944),
(8,1018269326549975836752588678054015942733047696006633053770084089771578210021794822276810752),
(5,729581617356258581765469609151088430479538601257855232),
(14,1522337529111965875285386709807047517896530739062131409376144478083484390068518120482357262927335060711397262516842147492945316572440060864927474239891855699839616),
(5,617338291609141876878474288938091475778318815847691264),
(8,765877784071776697728442763680168121342146458586230984170464722792278093636783482192946688),
(6,601637603771119985203590511370078809289008874797837955432158986144),
(8,678846217699983891168392452036010628488698464004422035846722726514385473347863214851205088),
(5,486387744904172387843646408857076489041562956625954304),
(14,1014891686074643916856924473204698345264353826041420939584096318722322926712345413654904841951556707140931508344561431661961151771234294394713755972777758125524736),
(5,411558861072761251252316190729798632029005787315861504),
(8,509134663274987918376294339027007971366523848003316526885042044885789105010971628173280256),
(5,364790808678129290882734804575544215239769300628927616),
(14,761168764555982937642693354903523758948265369531065704688072239041742195034259060241178631463667530355698631258421073746472658286220030432463737119945927849919808),
(5,308669145804570938439237144469045737889159407923845632),
(8,382938892035888348864221381840084060671073229293115492085232361396139046818391741096473344),
(6,300818801885559992601795255685039404644504437398918977716079493072),
(8,339423108849991945584196226018005314244349232002211017923361363257192736673931607425602544),
(5,243193872452086193921823204428538244520781478312977152),
(31,2082747275046344239992150825956516395480323790674452161543400868697991718207927392313044559936760682948926997796346328247621033405596799285877826744290989478836760400779476845791325553580306745798333036768334389270521479573075783081840356533544332409119236035582646850234227243212559878527445620469180568892606789886077876557428222534370883432239739197933295289664384),
(10,260406401578202427028960525761964227701462528271663023559990046482503216910130017850507184263399119490219455403008),
(71,33440324940982207103043457246836890727170281936496744678835775286667676128938379970768314884665083235553382995836143248441177714555134814851938631348362841654130273015756182399516516814627070774014897813125622243661338771964334772361332235580056863473096829603704581998665444695006319506873446626183452242220045953703048737510695805121319621467483106957592400620799095864103710131518200765904718480735924888449360501513270065974205820515922065867485419333200717732283945919953848429838436636484590696650370918306608209947508868355572473970991343551036077444276565371018616902370176518087319887229992057518582832531176591709638675872944542312984148153212353044547240530859592537629925474784522064655431677673418728736913792691910863643121191929062420564218454326421606315852419927566560653428556044705360509574523278909350414380698751690548927638784),
(32,572501211658058714426548759652348306160906632938703806946892237457673420249280061351190456915184543643333871905055671180381233447073067462096129761723116551672455592720230585142265507029215909734102263288652404930046445477474580951988867699432573066151045592294707086451088153105263075908297836409501108989553344726187564531533185721579700350975084640607285291558541977519696064),
(24,207401488175465211280034408134188252325774655997110064695366648738230329542513185620464102474500483209209139117093196213650994583649447466815493773402559113326516719095141123278074534486264879466935213433172936258229007230468338673962970171249687237172653941680714975258491081487616),
(8,42427888606248993198024528252250664280543654000276377240420170407149092084247635681106558),
(3,25532513310284480126442820704),
(2,22869841857761860),
(23,132041388244784364265819099792462637793019117498272140134498549154609428914926017025250122349663980100442010442336940397088207057061108755127869963796409924867084040722083849935754385543743494714162061548406887368558166626296020166913929611078108420890312309180232388720),
(6,24296903229218381631343890240978721412948831993398560759706828616),
(24,103700744087732605640017204067094126162887327998555032347683324369115164771256592810232051237250241604604569558546598106825626006780851182339902797341262332786082161459448248615463413432992168668156312767563766122376905888139993642820075351713039655861321657911843250659703948065408),
(6,17547763443324378939072965987276090881734610155311591135576599838),
(3,12766256655142240063221410352),
(2,11434920928880930),
(3,12185972261726683696711346232),
(20,49680578953668554088987341895410994860993611130400954499532235302689590244295344581217372401793778854383352865540563470145646106673001828997163595732598930969368449101636845693822060085533668500439520176165039752819004946429916489472),
(6,12148451614609190815671945120489360706501616827640609536284303268),
(24,51850372043866302820008602033547063081443663999277516173841662184557582385628296405116025618625120802302284779273299053412813003390425591169951398670631166393041080729724124307731706716496084334078156383781883061188452944069996821410037675856519827930660828955921625329851974032704),
(6,8773881721662189469536482993638045440867305077655795567788299919),
(26,45260523567589739033970418357854701805063293014091015363542646600798893281619471283113706760734149898696269529919245166530392145497698448837240180979719140543421673983744448516305631597308599933176183334164969287581125971353513770767507144834229816941062675223599487989513353651797324815789195996694582552),
(3,4951760157146092868944793704),
(6,6074225807304595407835972560244680353250808413820304768142151634),
(3,4406534612499387136780275360),
(17,13796820427702265652998517120768996537486349150812135788470799287420488536796556940248850282585280496927942052628227425428261475576128863531705474553240555589712979113567713924071031631427112275472),
(3,3536108022376055885550062523),
(7,4823492486849443652021092190276554397425533079575856935489599889807352269664),
(16,9128934251546638184558905337430122209792720882659211103141558020021722171236840006797939296748560820175074129468486792674785615146662965460823807733851047872249536681165095682392984204),
(4,2807329527100335469455916265836948490376),
(9,4037015497894249979999667869828395184491392718620680276873018712422834865968660307980709358253115444),
(80,1797985968561380804340716947863636927735053491558133366163069897459073700929400214012004338986368216370581957812180103567111413999779041601601152604146262762382331597934221245030782217494375808005502706709451206643116264464875264107676484856846734727164741482776534540300327367773580051533263245835283856660985693721598722502289460833417478827723089020679516806099444994630861563022233378308050282368164798828208124853650460372101885715172330554430291937248453585150053457905508997559809219246487992886450120497793534221139454058029106262614514587570174713089564822103236063009592011569265038500310551867384982658420986019110137266854241389448189923775833140385874847079753969176260028287094436172177625642845336585703779715966668239022937195944789697222187614157766687107788372159937580426320991210563022321556191896746562863968456004417201795897692767568136198529979034321742316724231020521406960559121849839041822454662172538934974791825260961335120)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mesh : Nets 149448499200 table 96 := by
  apply chains_sound (xs := samples)
  decide +kernel

theorem enough : 3326400 ∣ 149448499200 := by decide +kernel
def target : Plan := ⟨18,table,96,8,12190,21810⟩
def region (m : ℕ) := target.goal 149448499200 m 144000000 563000000

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece0 : AllMasks (middle 0 0 region) 12 12 0 :=
  mid_block (s:=target) (m:=0) (l:=0) (z:=23651300563914180641289332952870420) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece1 : AllMasks (middle 32768 4 region) 12 10 0 :=
  mid_block (s:=target) (m:=32768) (l:=4) (z:=3460650680512511807868596446223527181900948087912115860197895464729569930435969656294779918992533189004829145731041601499108056850993229356796924229144226652147228224255603454152102557316118031301784517759547804499818072291998487096948753260764836852247774725247378303117363169033363062671090209452996000952853421845977819336841703399617973755832874234791509538238325995389818187464523082925673718661800319134035436251207082793646199909567257245141491844105376575020885254305504811945453105076961061649228025040097622074883078708551407792572632947666102595688393179720085946370720390253150311427779285934233465284112092876694029747936768290588273602559281413203069310258463385476093369586562028080885284617192267466270934283077811639949958333961900775219873250002872465950920702300464824688062319935618856839473396788257390181973081590928880136241524118805482902974876316968309420496024439740105862596243126649074222129294843933057873443176302759198703260638229287659783513280257597337952330118002730928927482036006904211701611770321070499118836835783139315528754163102194208692663640396310463897281244180459334788196503600752752069576082875671572103140430698322351362351025276584658954456083518015728110026082500942910325650477299227724290685649520728290652616145955588378771640876547208638419593408826620154769194360597872277646754609248116699264997767338311590652022098574035519127004634787546099493758905190911207971879695833425906064622993) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece2 : AllMasks (middle 65536 2 region) 12 10 0 :=
  mid_block (s:=target) (m:=65536) (l:=2) (z:=222852367325165685636046012338404087156961082948063180857772653477879724604952958934153796086866992245925252787216213651574610855921755223805758498919933981973691212146339833818296892598880126341593217211723510174563745632695455343052155311639230543382565840943981043893539939312550779368891140045861588532337715117913098572992952229119458547739349040839078306365840164809108643763718618881455041612077565105386674601205155167907908170502417661489695520394983023052232735618827785166406818543660765419376466164541739980521734593403414523817522793274091851853114156377856538285762580166323948639366300092865452965564933820920552733557701125873302255546683372776470041138118855669289144166278299035916269152008510286460268781605695998459801804581983337585688929819369160292590727763469792629438880069270029043322660229275577272720759951498378627815535614253475142412980203416702299767485274444284497539341266933297895004760281798949714077530716468411284781354432192481261612906172926210545011430053673592117470119550881627690537333771489684306777929488780129957264046936503589224640214848917965411283550741599066831581551261408731990499294777344113575176336647803018676615769887069227035908361791391543550103475374270662026577162605813007121457351237944835279876544568321788496073119027777254923651633348502381555806866957577017674890284533251512559542170408635840330677144235446108798149880321083681275718271345530711211647118071051441300430849425) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece3 : AllMasks (middle 98304 6 region) 10 8 0 :=
  mid_block (s:=target) (m:=98304) (l:=6) (z:=80483372934421318885252605329851236114459546955315020296020603384948431739740852514906282282507889576673918574795934597050161789411960593425308087599758342532893499585000394933841921599256775059844345692578787489713319795036268364736714651820310080324870896877268933816282273144916147621717833318200177160152477248494734382279195802329666376356684098189223114118924778954935020746506776579846666226424435305471742534918191100695280505868958193814806415961119047731082324572585185301017470094749559341172057223026391794330837076622646180455685682803483330760608357698627086988848140162165281047263552636281635766545194000886510717536290566903778211603206310495688150143129877907533569711752784301476051807751318433388621167303598654868924769883139304483946252357672147765076707767179050164262749586305603999288754227966564421813826669646977282769430542293168777573862700149983850780368137700649092620855236002709308789668862610608124356856725960179344539324611179810427710390631962733149165061533571443459769929740720121858393520894059490342847529002997571316515621727131924889110957060102575633877603183094600633609168583040274961482217666891695330819482483046649722663497235235255325429631662062239644856068562775549794715879008098797343895942984865926175072230376795775755271887347440735386342116058350245632351856224741776180254545192311994582112672566347866947753666332958345248089450515139441595088089825554001698521502652320890879257265779036610690204321846796213236003306110103606051812422531505766010180266277369462705862216036369117764743897735665622549254180063839243558307481236391829675819787480430342366119907872197104938163947423147538760414349272131053491795980263853370573413651695510832626970062783309767671108381757846350445915827007192996825099535497) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece4 : AllMasks (middle 98304 6 region) 9 7 1024 :=
  mid_block (s:=target) (m:=98304) (l:=6) (z:=943956042506463115602838010541054392868884776104515392120570062665060947925943370114505134821931348860815208058101177982947997086529835190499307261944532533677557046269845381006518374770201946490181963316393130294595866704878531083238706046022523430393601101058419751806422612026714943537196695321338375786084754368409446688624829357607562573497660318779775204665205010298319966903546002368193839593893939956407108954310642572556910749473370650650000550082659156890431181397289637543251525921892656116080384695549413332189505063470219937935949272078750417430830453413505973523979901069851358551582397754619432904567004367105712227098492823678554190701005795892870732083166868718778873654573027333877143509780928508499136631388410110325215617669337675976814818311427204295796904515441668779034221467542997261016782653654565250276132500988601228444017265147311503417175124194117494602496951378353029762303114502406662364310963151438955848505054754167622023038733311702587702731647543158130888737850682353438650744767777379950491599997396888099467520233932417150044418929804437325098447561954781628750762803914399337229002403064504879299818921874819605673245350586856705714718308735665709712948882314897431397955219659897246980665956710686866740614503124462823418208207723976539262179897424144608687053593632408066011776797616556807099235383247529745519313863354707998050703585248264) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece5 : AllMasks (middle 98304 6 region) 8 6 1536 :=
  mid_block (s:=target) (m:=98304) (l:=6) (z:=12674452456438827097110178152289183220768698586019967548251365720066471365694467247514053731169014271106955575348755063590377483704285487820183462773822779541477238113787757060698908538424333776336034564342451285169870626119018363860767759242274301285489312186701806399057156527800583079461173159413842015224078174382281467236132386363680129724730172740683438731135795717897066710279036467847732508963699404093900443781325640964652427549517550807254138282998155472420732157486308988664133285760069547939664704542190439439709372172155450828487950990197449169871863683274677484793736343014108323439816680760784846035999991597082242575243203715419301392180966408384219515909925548061793684990060806718918723032954549292524170969983308059985423008675298784807311201620799277251011272223749185923033771779703648874726492428015211628292620125885176236297643598891095303378592902105560181978692036660116760840800511231266714188069736432298556080174717450138228672995554286702194650974247301780355500479560955185940462571160581655871292293) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece6 : AllMasks (middle 98304 6 region) 8 5 1792 :=
  mid_block (s:=target) (m:=98304) (l:=6) (z:=6666174530694184588383995721072857342413234319091878625365125861853376887735027117820778337980701190221282879497694675016865433273315741762657264493988537003441421310824361360408633007879214160555223245018958338131582098006984120908584739462315070037451560130529233255690406883343512374188732708938044868962043501999751953063644670094884220308190119729658510921428716001074037741784220717701086060706370342543813930794745689201115432994532181285741575299315558733201674382657794648213845575538507313207181458148794533504089637944884383653227059765359949848146287719381924920416507791664859587205049756428233401488610462540735873990546257161052149414797450245565431770134394758053666481471221879222182137695946053678468519993240947827649707781952788849750164241061918887489776684834193422049972621927915654087658271042377916137962760854864804191946936479804343331344879383786335583050384369228494147956134246909790793488065717812103833429850026233251470437649587512574785541279452693691010789769821665358800106640753506485614484201006173427084951048702157619423363542756945807925945975618827122691171415354971846978874217413488993483417559626536598679770524222960135133859956540641510046926478786979116314198738566871675114318799078526750235058989660471213262807927021035783368021081914391356848961755487844608647968088968215268382449730485375014175825908491711339165707511688774125783953870430125384743035866187821426936865774319787474666540581506844610951197704363904439352303210655127026703718739070999292641058403245418607176141045784551826721057897691152248272914160216125624644817388504265141509764692731627862) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece7 : AllMasks (middle 98304 6 region) 9 7 2048 :=
  mid_block (s:=target) (m:=98304) (l:=6) (z:=4423899591886333107811241413465767380284163824921880291311874082743375892304333884589788276500769488397119681245345361689018673077067033521799603361029366720149941626221415330813427757509298782695338044229386650020618271586495705216763742821175522646781341398315898251467106920373772397511040824884143416567801160066601982399231974183498780645717124073269263437434302932489217015161815876545204152623113846595934911909782447973054061278592137338596580833436553360914224032098511394741708004000120296478284094163765677836622330598872663923910094649909781617996417605520806605469723455989710082914917997921167764966239119352120443170294692001223452534289609066334590558375597948477538019978177040663550194227081248114083672565287912805771133223449181690834410653550560980283074853606447981996519925177875225975993207311505353278188902980716078085698927010640759365329392647362431039217579652595902038995508303836153630558673045714495203539491164632450676960052595246955131396489539901912376275154621597592336566797370080908115794470065082897280208447216410082125213932616912251121624518106151495448271032159712553398632368318731104921256853) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece8 : AllMasks (middle 98304 6 region) 9 6 2560 :=
  mid_block (s:=target) (m:=98304) (l:=6) (z:=25703947814346398971891728474200483623952560731757929729845709268297853451350011700133822553929332830857792154788565405183692701736835099455950255726022792753722650198099575961981807674028679721190728842190150954981899863199403608672049284068342216634000735456217529484096910966724621960138468865221109524019207322506716517035066564424595627437957268458693975009138554915395370112535049248544657618824722946879796982320230376980358917388464606313570673622446778634171634933233663335071007578072862997654708909522738989356814766318181606077655501812646461663904656335519416101431106472293414954519478010661887019975758973594486822397119656584747046812505543307881938024112555541016207125592032046705806484593883952295913671107104974586091843254472294725054481973653956789340092249569232906687459812614845547761193735882630463704216101886583322292378092024940641768603084964124806097001766855211164222304350131228722650351861542088246582688516536581793935340245053284993932217401114429293291909530813513664871360860080829392338823151222919713203734324427589359879283010997484927459971519355946136524683047343462528100298794289891593445256955022121287813730100195680665959279438504309916078925821017400769854931368718027583620841742605373385231306221020799076512424141618567385740603529413307057967005403173402010713730403636254998780457708535787039731955845443407086305069499210716011784274781025614967697633005260127773402504846442369435282106181166050576110655033196790201201354187419219014814086472137502700887702947105130226114812161076266352425186203008535869246970070117566285308839659167087261873191116673380345221707010564595338125849327340011711463119964184656102671156655941905690844860667197151283777195181343826078972247735980318537198766298351664991515642028879799531823976405095258698889136723059784376654410663702170252) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece9 : AllMasks (middle 98304 6 region) 10 6 3072 :=
  mid_block (s:=target) (m:=98304) (l:=6) (z:=4291375887431255602729032970374828556557982772344679287857839189285254736599861573389878692849258266534379607045413985705609447384479920670080371613915256140852469969394199444519419451314054423087903265727020962976079862264524349409184854875012792327969382638366241007510830776129613001107316338505499383012505732375185383452402259985654275974951498487519106719213513369705226581453808021661085701461868496483659498248078116097528803717493601312127980862541591165243640158882695108623330862828007592365510011586695099642054963711822598328040324448641542620871880381801282152264669125024930012139726952594992036338450031038533375043137101023425950133614950117142961552113034656692956926863360430996877274830479068218064310663127285016268710442789385812517179878298458875401875622607354891333594494991641694044866982199689106747310727082176916588581163448759114240464450889411907736414471686153031725111031826539858121739428697122694748252005538302712888838679794702387722108997859455493889569932206721552979451424090964340545970537174865484625790193346999895068899143645337667044734947429566587961376330390432532852241650311189134314530464424907620921834465622204048881675961995790969564509617931210025021613183949886024542994050140685669922459891738005131063220449890077073433819785435074665651996528821495092134764657716802427636509377005575058014601708920865221003930337117025676404260167686818636038403497540185659870302451335107589992299628624301314142743350643888289527601232809348201488813405879903313905443061064052190836126453154439231106258289621580215260429383976033660684884949709736338182776966349217012467437511) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece10 : AllMasks (middle 131072 1 region) 12 10 0 :=
  mid_block (s:=target) (m:=131072) (l:=1) (z:=888662656885295977721231290414896812924730952374498931689355892663523093197076414561105971964818105048897789776418930445574491047644091929495629427132266107929377264946625025275856370983642187217452202361213411535560380468639599434788704515164842025746481677700292114922696350738020444165635731253254394240144018491796511480077753514488987590311986837326391633625446577368517289617572064128496618163432107703506619036467737745648007243456340963073695135331009814028528825672762930099331836754502245026187143240230604110941563305130736762289082835858111821180597784998836249455942031093852427472212212533080951149823792793695402336979906469034638092890415449992035043505305560671851061958429361471999340751399840308116163024918271652867370148259775010070612935710626484444309333920796396758889374824110195048797541240171589595099156117596993883477736855038828702884333646658720267492115999206585177740521005662809120418683583231928155979942343255733730203122001185138396579887661193745834860006559977328211097315995034427238009481338293363888110053341046513898530753543632246860259603093955870155816568101138211569042164270941992436601215411546692813854194780474123418786429856156002509900635439128133193267751175500179951016138044449639835272512625684535278224147633206315154952515996980459742781070827832685587704082495812652169330980090583920721871299711331354997684523156121132496819096849005732631621962559326116477478461013394012546048132499) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece11 : AllMasks (middle 163840 5 region) 10 8 0 :=
  mid_block (s:=target) (m:=163840) (l:=5) (z:=28169446236057759253204651572411626958197043157023042033065588042081307563439056333115068520603848689499515945692456749167762111332562984491660741506749923428978340176608191839279676885140646461574647301977292051654887117712937494392871391739278866138618170063769833592290157192202363400867432008579924186838086855610396110983089333468481208073840496108372160195833672432102416397104817059277005106817492177474990239389734269870932272567341747588903927059396456271500430102843877869803962740202273072724455257865325100104635721955785317664718031157308071988426627430863527183493763536508173150413062429052821919452183693650170386187165911066894716249395241810225001129426943781079308152904665818194453846026340977584417875453429946020802355927861279998276700647335456805293670117837531861034274160311099696178243952616137183369310479654806111049298657306532990911625978225363494846743145308803293901190565525259523929152460530412789203665190035418123367880114872727029105357884057759214958440322126323788688525220778313767845633840351990271460044983040421517586992595022369580255973162740523039472131547211635194064032703886046308589340768018701776674761436995923555915585593737817429377455276372932443027947512457969832902598492688522896227279619808793948913512560243986795151978240756186157496909889195830131420219991333619211377565964762885608176341099236025071136206737484808727533498235836566810079620881854885851955131287399688432847734205393809794537110102391649115089073656195213812967650475180705584626424410361994891415788007347019602889558414645492006054761226914015922604870673381703156958575946332754880107516182021645000297285128543311851539998962159312915105797633740831640904347321793798230193393638448179304465373418490781433537321673387349320492466386385437839) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece12 : AllMasks (middle 163840 5 region) 9 7 1024 :=
  mid_block (s:=target) (m:=163840) (l:=5) (z:=20171943742119806764497916071126382643052501377076730649602391258946670842264712725920155618724371230423332019729502721875688261802976821571603356914179568034377337878595562107448860519367368643205090173987249006088615699381346817547067641170724244574108583385566295019422586653559920798062153398436953263436591672692801730049439834951973030826665517367375289259058228054059658301433712202232586150481950879658973495107224168832460558761116211444932660321997358591985566226411155720474968648085287145951470832498783474284818617371033339475280361509510453328584665544241157834170055004825502526085564225878216840155893802998521868412170841791466954543239115317739994112972594058577539616993293600549577369803677758991942487904343144443293117942002892714602328860773098045799420268391877895550818493754968911453734098995342303412260758478976515931445276177666967006121097443950508239488585232672372248632764354737544734807944515857345046504365425461793714270174558676323944219233490480868785967623884586863000480244593979685955099380835093684437961573674011714773242454716787421277862511713061923236022192297981233040745918963314555628174961697965670827007848578676650139275036029977264329448255878867168419058223842084072474835517929496759943262667541361910079658363043292727415719231076913457605660186592177468610769468622968220910384416566871514605621831429503230968738928183821655879255062) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece13 : AllMasks (middle 163840 5 region) 8 6 1536 :=
  mid_block (s:=target) (m:=163840) (l:=5) (z:=120968617440702914637210510870504337977489237908817176068923842103788782523710005793652895560706123187200145317742178491334524268572908069844973836949034991171485047123391023409315996787366846270598715534123732513014590198016420975874116903748964420757983464524550483581289141027643268621855205966886887535101785674813590483552944238794614637788589112215911411806187730993719350483243056166555876942265837824510283095844483180228798434118688194362040714720778247201812383333845616264560230519770592997392050139833137936958124446099340261738945653766724376980482040608472901877807111578618544627371288247008009713209274336694491677608273702640571587390495342292527380832681267118225400637929695800885615641936862107867156863212768097853608458552883902842129283067451446403306690740664121740454117511010700808406907423208806445072387402062316336252533718552233447632423106357449501843840659442040204203317646427412027839266238032177938530096730210580676051260845263637250864650367439476395080945561957571705602555061848323820757386119) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece14 : AllMasks (middle 163840 5 region) 8 5 1792 :=
  mid_block (s:=target) (m:=163840) (l:=5) (z:=106990516071924740251658181356607183442484670060042745219284439452559810024146293499222530395515628462292233733755459245832219776454182273186547348365261941301265850381227259990333307190209267653169929185545130741475851625077657237115284458964676013194058518548360860574245876950988030957393913139052644889170338947429860183437554153783943772663442103446455607200298598063093344935858341395800056562780449889528295553018355439161033880886875958391791478801461090734955486068680091344796603858305932153557384800609584036984783910469540491398387341177217448790332634327345454105169543522287708114576117347566987997650519755093029188374655067291512810980828939799818577155069565359095626517087235732087485526280269189203550469744018594505516164279187513069016689728648874411036245658848045249681684427379047128644078263905438612569455774953979433299218998483094615948166228860592262238654377271736249164964618993694078738597004274785125386618747652736010323188835337368642429824677888938187701747425024356850992626967586170930043179196291143665369970200914249093024714050923197685387510433815588567674525190907734159966953857976454143724000709569923231296586592818982640782583600419952253585836091558867181501386349934709791582937483544915028813328753902181176987276358565451003930589096459094008148036670971311655077135031312357616766782768814338445243490844006799535626957384453735252547203853247354274335273907081764323089269015110255717768404964372477359042837641969657032830294261520986581145590775145550846816137499140645575038052133250351461093091391494588116692362876561111720686409043569825903103425711836498266) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece15 : AllMasks (middle 163840 5 region) 9 7 2048 :=
  mid_block (s:=target) (m:=163840) (l:=5) (z:=6952614067534557918148746904487007611177418387310288550187335653460296412809536903807616879755934465935496949081705243490591853849966009020934600945766398650408509131423982592953666390275858856991311052607214353511751307449687633087408863136248379542158850615036351080307311060835945859018598307441719132083040330920917166258691595345367849632746476994339620125453106031256455202691189120688949785289247548625072537768652147620273256789680764537012615223307896957421298550273537991001305859677961993200591837798176349600233447256769194261642645324569986348466831516640119589775324797781416324985902066927066423192486710386223396304495872262309635075514501568735868054611300330325692360340329055693273598804073952672278365930112237975507705529038512320905372841202221971490512275781677540275429604733821402995418861309435617927176975511020626466030206919612575876586810275449657657008278500358303194164575243248178911488678062289310287160403429400467499894280861505700132126643105804775038202827485116652099112788868193473856797635139329369755745729428063779628156471542279499517595637882013966114482498861471175713320739811111496292959125) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece16 : AllMasks (middle 163840 5 region) 9 6 2560 :=
  mid_block (s:=target) (m:=163840) (l:=5) (z:=412178000989173344026727505487273524372793154630002208570085405549221774681612856375277495560492709741271702411234039189519043000278700637432724886638646136346312562018253073270923065472874341587949092565297732002039676231719279510106417361648051740303060943746145814170214679125688621094741612981959719163766651103396966615180059239685597910130069926253059512840504661193849142405681301104238156203981252150785246399216844722795301321548412800833158436623485303227705816969293908071134938253702295801835761116784966419627444391392347283824487790845740645609064192037528267844058754367085761821878483826764991667770043554513456424953274999559839674974582330139959738085790306228339584373955063782251946627666703380982611121035024272755596101638640414507749154154016312536973007293827687732805177133284121282375296674543398962825748627829300680376800047531429357877724634675731865133869848184119513360633717812740925248986191617408751729878174894113952030988108808243498691239749647950392865317364465368417865271082643155166699484593093539754425610867998488425306521240909883855749105019870150931912631862117025341301790775117507804561315116149042316498045561640513230033255129337775378729213963771810551872785844557695074511121171484583197905192322852064050642977979143328041916573290282113113685508063726313805177758155814527068274416716538730369821750714585502395080350610114877923201369622288962365954450876919598710695085082659199427278535696095364535081783758040169506825621091475653853483262381973898699115659621593092327722926930272183177162449712265027621734452561135778017022108706004383608224760537199226931386634353874099906383382429566952466428751026273358285880495487736789484352232983324170366604471640473114637786990372668188614683180458960191912555055412405786356234903279534271410775639240845445286603883913810152076) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece17 : AllMasks (middle 163840 5 region) 10 6 3072 :=
  mid_block (s:=target) (m:=163840) (l:=5) (z:=3946193139688429448199899728449283630733220864306240990643595522756802146584761503230047411745705146428111793444555945983830259286119363485316285794619089059674926481904643625370421086218690915093384483563527106736748605428459459209195538796116140496905100766449985639178248151918878052925925750464662836687403232907313813854958233709925795191456177708228537401720629501053462121811140208247142532018332612734841878515279434739127409894044375955896052704327941278764769066438949206281397654406614769096147459774040460677899925222504926610412112864941716703185116229633733053745360366174520608893731599611886029487924396405856861548858202758664786314017562355477302205795947499857893587536239163490574168515207911680377982127092529480247055793682329142216970839188044831234948233680950998511507864257990064233968085258631243440655612240251665826239841655183821197631098805084143358946681436187819747154677192405839102356116458679820704978478406553805695043091760032236824500624820948974655126800350494449596630030742454159795093420181908413554742185797037625618330554005966791171800688047545373606448217665420786976611059657006256854026440259203420487710334891297012852716722586758151135294646219832107460579206601560944320624528762177101171431001944705976790534476682340001131907346084144583948129445370041724605608386988005163179214577481957114183389063769869078007391933128101086578957750339975577994337828500632603955360325184815321765150386800755462946912585551825115127615634263770416082496131327762511032851195793239224756963897056912471172057089520456343010989967886430638822156947733219747186485581487766854419943367) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece18 : AllMasks (middle 196608 3 region) 10 8 0 :=
  mid_block (s:=target) (m:=196608) (l:=3) (z:=172239768995068996226956889060794881465567280289158625599585765630541524512824844873657514452581467828520998847278648637611231781731442152310123287947287548491228446443364510879782807374518689330101322164661990657857622152303529491540219259808457454757598098247826801154348766086970244349632424136131488528879701409618994900573929136561560620952848370374634604003916091038224876648444808418836991233921295075304780893775688877586479492362167403062409272800114345909046186485874580769754888762583972187793556756508710580021657290580286775230749909186425793459534778969812473367716351939498043764142673552452585147067583892795597294645646326256620952068454817509065417559334518721128832992698957831918360450178818860489015046294103165403231824350437062997928118457184759563682066221949119767185230544012419957100860981771978353224424262134091854608552899292785137656502331260686021519520015720135389278799513205503255979057453673983788987665080593861569640811968377285604902885032271835115192328203252895730355215285950433184955580644210629511340663092120805529075547624914407331510341795730204572290851315888745972066422326278457345596604871187609677011329163193022792446121135506655820067321354590595039743968588551878506532585210710372938066207681403865542842822112189380784165708219728594055689133850623867689269773300295536354466830844097400039419199560109030841437894409741944961542218047002938741236769199978453332690260513293185592706539415111770389038805170466722939714175256735856318670180556400267686718308026253500789787827828463671219358893200611211224058958031010893851681786686287089310454579037896810496896052773764708714252298989615230815964529165768156334208246841809655875152494193101203139806499423979332543612184317196944972566530357558070535209948435392431244) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece19 : AllMasks (middle 196608 3 region) 9 7 1024 :=
  mid_block (s:=target) (m:=196608) (l:=3) (z:=252516086203434936131047669528913038405355459436932637053777833973562911605020067658476450484349918568623285389223656012949962189841693688169315100763559116352382331618381861804903585179743407775496976696810762972240090805922026392330616871055532921023037169988746520681509702807957613936026881733923505209495230853854535201576728503130492751242573938433245225449977855466310804379905302945749571338963983837188466488140431170477006273915934532905438866344275399352966015200135730988508033001650012369192435418814152836175152503740861945678895946830063118893340083996557863143017407162540636909965903837128571711397462249883847233362232480603984269711159960802397146526533551540480644970439326818261889492193872693318713387386788074287274212329336463305765693655421233157468602609543443930765834574089382392045299516729067587915976531393841997613053355246829875595098813011808520444154920644598533968770138809564913550972926508220525044512098872871439464741867756088723268819344340229970992608460276984141666763503876182297983870690334740349565449385320511819803134318726315454951923944864519728141822379611063323666395656293541758101808805540953492317288021879007651843128933841140788882931750200222206236355432438442440653639849986801121561915835504943879269862082077524806135966371559393405798401187556084927640162578588938704254457563569132217182786871374057603752479619993331570050064) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece20 : AllMasks (middle 196608 3 region) 8 6 1536 :=
  mid_block (s:=target) (m:=196608) (l:=3) (z:=492083096498016583917964733336718908690103129279016660236034635972950737414702497410591562292288344722383695493791213503383319980406502479262941742511482664370162420267284240592129008870944908019111112953693784230869218868018423143907207001922639033017021430415898707167759456961518212438715305735258441758066951839902529786952966038608120401561275114183938347965234719929906471580043072773807395053954366605053284688766660956912471678885348361346978235637025565923902227164162444054243564012985635874655200361446374869588184742696627754612428104251951769841886439315297479381691248164559556422151314849600240175292608895009061045963643757654660876823857396431467187981821624246549529966949819937404019884518946068047862806695629866847013358005380991911734606043835860293029688941780647798099646587314960595353275972010620376472441698077671661737499575761507475060452819583752569109172364781396239050645662524353433886085339743499379449087311702338684227996317023428308268937893245414237167984415651207051443925512676700686444097962891) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece21 : AllMasks (middle 196608 3 region) 8 5 1792 :=
  mid_block (s:=target) (m:=196608) (l:=3) (z:=222984024555862428616984022026365401269883294557853572691224737057219424650426708026601134281359686686001552033860408314521256107340465650263107225333738239019729749641932043950410111912652376818838758513803155440570360902229192759270272208431730528235630192591106693836240809237732634358481044536045617777798013577841521628870877134927147445461631139438390099460737369837570952232989289430584239764614582416277185212448098569672973067004657367994349090502223699006893377979843861807177092196559510133345854812554073080255961503755313551561052553234671119950210884027510984115041097377817239142461362429988165062161837100884096687388387466360537930550771464887457199646576754031902192448314654891105468448038243714086956011763373155590743362903602048937502518720966921663834217746871260601351868292320876025276601535534998468399040942608151542926115162801038532973671678740416805821913956392119719634851790751921926150863504886461446336525001978716715921301508136443320203417917711700259043172602307827471831698933643871601987193729447842608682097376325963019933960934502076470961100676373315697719587733044412790577178104717552414853756505234834221213846119386615334554472930469295593657719547568567712130103787780094267771133316894683960644563608660322770203959057032664693484747739161983383003079048278037934707993807815422037469147462864679533326783552444373884660606224084483075870168348568268821551523639253806075993336458010964360690716666776091890778269826159896246224689477481554142573223456045391430040402695173462207047857116753614152684723183583534526434187445649158738806609657143262808929086714570543374797161) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece22 : AllMasks (middle 196608 3 region) 9 7 2048 :=
  mid_block (s:=target) (m:=196608) (l:=3) (z:=525046136099892826726109154064014416751458340676304681664130005420342126282118317002339514986806534681078694917517405611608469034082466960308503909987418706338199034686252971080988104679560045212789870663150052460340403935615660152684107415009504440477318400484241733891704410743162108949153420480255890329314913314837357271191833860393982014505289917460481032026321075481159782906564283299455431099442500487614436240663581709930715325435556091673604713366279402306266031566807535970203222445035502505981126148892465631573045994182616804654993213873248725397058552987371809154632575199291990721436502073049112969948125581389772526293101075662431679251566341062973410569006168818284684002492965031083388740591812834022990689277393403349930744292513056183788431726199144329077901070513807728626384717719376460479325085056553262174836751826523465788684657657616022174966047278261634741282068375145075531746602892723200012806875067210627475909184891623667709256816508760198614797810909720267952791663996589918126674501316265769609213010986461556747528660643482290096065254283411222500821543565221285966604295293070607876556140002282473235718547440540) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece23 : AllMasks (middle 196608 3 region) 9 6 2560 :=
  mid_block (s:=target) (m:=196608) (l:=3) (z:=9839218717411749166282424365239994417632930592913491282166544040995662052672702564767339749439224966104219164515813931299159885971644038501732523135674288314530296597152669425221183846714983849767428311393815481106415893986882428485177600121963557042043411757603645557229353829557266938686367738004918376947882031078949466248331696190795370982571456251817618593000835938277974880343860850577698163256593832702737155625956208650331848064556483072237034314395832844238775206101909725325334625192603991782304517261178838135688621543715739229745273034350064073568777330951125824786975292015225113394329845337227962085753091900256781708784187646415466329525767627797326089310248728722877738026740621378326790939225324108211907692408731248594985858903221728717242742075790107341164074833702175397323244509370283345425042412362864163017568201786427324532988401801776791802932152406981621596851482735955990393732632087327320612963129190243279818300753117557306472268598231891617155199414249291281644811413427093661559566989380588292954966636476380419636806606657037096648575716548896140074017709842389339106407930071973271237204698304110458475187224088405506343356631499210038299322965565404544246037241520343649385183776181437258676002705861649832136386948066868903758875580996399817607167850265053160175503765726007944689980688944165586931178967874162012129689926389720440922654375273384822091764922347199666655726837032552918713334408128730224703429314367975541109457186801310960181093263114092946924723957630786652519140220544063727283323009637654930877211364426440424479334963222236848593617464538129707721984217428661180676496128413374499885401654802113876303379020299219719543431567389959617645434249157279201198001020951918081847094155658471843381550555243682877109503095195558943480414729233781491206110966553911614752774166763735883385498) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece24 : AllMasks (middle 196608 3 region) 10 6 3072 :=
  mid_block (s:=target) (m:=196608) (l:=3) (z:=19446600681755749847610714430194009158620765841726098090684557132605507885343397993043679611184896625660665629343463552686032307177015623801362710201798376061879780123981155502660525672391656974978729342973039431464904710491816715745482306740665508128473093218919775137738905734550695365673470707584389475204377871433902732068276924604464920715409571348268313258954880081711040395620314098794652275197560538837276419981332827492157037635395579305534677572085948929299288155522259614686756316669139234685884908911700968582692901017932342679673520049084193111520505938929353295498508837019147185982984880350715511085210714641100455271428685932950981685097847159568181316279932101395233583972521696904308124532763981832093892545497436624425127637964851656131536415459234241064212239111723173532277895481472711431470860970556964615732249594561247339522845536931111766545601640113335466488961501506022528827275861898573194675462256965495900508130256725731240622709679396602147989313971464882726478187136899477850888160809575388307329239149929796129676161254996847586805335593182034421185574061243866562623067531853108025972734653605558028557710614502586240119062964345067480739989605681952705176612446488351599969985487473009491559232767153531245647244841291992787035327817323822898303737430551376883416711685635452449003381928025851452276009284667991434189778750285570769970588474778480635415955623664460389280073208656001943651114423196446637522186920477772013108865097206515073809123112357009513091407124580325243975346117087778584440090670215387992615417849161247872278639149921309692608003141728523253990570078142315463155038687191) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece25 : AllMasks (middle 229376 7 region) 8 6 0 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=193251059451121945534363500513910598557423675510072325491690423564128789645852025485508950614761935839344360275997102682731113817738557294116976656280036050398490433232560567247939166916199980288549792184283523229810754823975226346468542700916812775304939723399310220301595360733760426750460674867382123447964627502847172166717484411161612300781688667392814557445589064564022434559788729632056854720744227645663505517781655460463003636726507679597355133677972731184714127349991869060346374351582350923812892650761576030775310216726174390880318113868605067507003897034801661289009211014272437176314041963240002585209373902569989408553098056497236707549299353481722142966665495910309223383656973036736500469534917353000380297957512805745710842465657499599030818529288415098937538129898781408893628406824450663384233836714308299619522526852219915494772107350815805139790383511303649997371908765943541621948251832016864771404023583676081652558859775788113327781672361046021671504889587708435560187707996353344700460358458069366114869954461950618060050011552601954111391536596355312377595846953083707956120519564) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece26 : AllMasks (middle 229376 7 region) 7 5 256 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=319430437831317411954694281587364778531245499992640954941293004986846863740475941697696017212857818407236555833760791088017638447468395371677511738584282031599368011393405442733510908023425826801373541828835121431829634080285867156181678618163699497252507441060107990060190036854157698655397211125186600712462983037355121691196185449805884793066516855349684194721425368958692820840952078344519555974579516385119682956504674966306806783894201295166940141305965297264415649813497283657660965394042332512236068647040564293276725499550603757206965701213419510567054959946931779961546651875736354783742642545534465711624081956124189578548311739372330189428329082366084436526160491180305922314814419977114211745474388968724334345990304777131994656827121075135468750767789443065335438387399818154167931210694453241995177963793075667718) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece27 : AllMasks (middle 229376 7 region) 7 4 384 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=802170853258474793830492834633418972924846780255872789853851636711111058576139778094026203605711027210891922103529482595486211560040174065542482382852328923920435758624751103176665264203319374198760153145709254222527984808054073660422698499134972644664163269321721431649238728669140157370296994940841186101104852512422706830661422076666375209931686922181845121373681826242776664343115233673959462124320059508488671181056146037787101521161926821097880054290101316826422509949973821217636595121163801336975289947641292507545276033460578226691137703856763172247329550488576086420785196943046639290453747653984476756105394693663788843782324103967669183977401132290110371273722274063719301976108294095143128588763653247856470465939963273513944087898742970308744694121584619782057618893209556151234274225996314352784953656833219943306872128908245335506585089328563918554044480455834524410059550976820874338230689263355028248328788044698317361154157563576142440663454816384742065509532677492939120237025272787960711522882787032405192169993863924394869075234136714673594206003167723141719190810851561298502370142914885283695077912773768237594410669318321563482647538044847668559471610622318659128887738986987141566017790838025947295348552112452004261046178922357126855237718734513961398686410205891082853954395927220265439322695619217809273040691554007186260870066434247239809824281373968299) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece28 : AllMasks (middle 229376 7 region) 7 5 512 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=681358839162275694019020766233331646260345796486796038502942198325841473989176171663466311685779040101497675957997217344818107730349606570495623671770301945414852150657576530972196581993302642169659501629174962074327758441228981063589677810159209728134679338989267281288426008807243798535018924603458208560219079614987704447940557496474724519197096969091798330111400152364417976924297698762056261056389841454177221429609151561243238338672292973647115684348391360250596026627232603612831391911478877045917913920303964862682582800010361925282160242544426549040503010710945120527634428987068554932840715311731392019622965265760189194713434098001186816811269898997468173871507312647062618411929713381510464752348455264910464201620897111110515675092839516664799211504917710187953234815526049220242319387150345537394093721863169770246) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece29 : AllMasks (middle 229376 7 region) 7 4 640 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=2898704480191169524635844222948508045194606082624232908642899133830674615811939468147457813970767712761171647157084432682973531452952381228952928376675222203950819657949437649108585876153283398257155590812578134504271972809387278692282442195236601854876307240139362929690011336453009644998121514505763540077209432283930070353024065944735171951069386639779997520958642747147970837791802802153361259983643924389905158510524996595293261303843427958338606661986663878653759251178508606873614570764791968379025415673445905668485393456178280774365369774670402554911822276315448306820193610104223776878837443690976930698473189575281719087337795390163129690814272836425283392622001638443714138913486624746895664846909039836318572542811978004722389961545470598477024936308998672517327897118966778909140085902621656681216874475155417475329616342946676660475037923231267199019577246586498035142896495939881793148277822452421896146522349409551544915722722720548371301021078479958412616948417888615278923918588313491088152051670152927533124701066442725694362752844236856841255780383665296999995559251185790984939524642145704319984699660504405035008098042994884219223454609364335487831585256471921101592478232317666163240770829198704785057655761883564145633995361862084111421854891870735574621181008915825734116707922284686461065367911716059039442199334007080875) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece30 : AllMasks (middle 229376 7 region) 7 4 768 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=1884666207346318884281191531051233500862453226824451723488193863006485023746714023551983326052602213510362081099876712146884533529667821476245017060193652375962948100509304791567295283854766695506823858780094856495450283595556834755174991531042201153122718623764434710509927487716241895641797912402746607999575441569363754001412626716242960889939221940697286506793437160144672923931250775193519924426263863583397042060985832347856649688006426272179116766571507759299681041249523470128651285778852547531911797236007132144213557352387532268127842460936234128159403387946408514464094545740446378270081847650068447460337247736838231920998326060769163416877973916828862406278399644542836070838468649661037009380039028006610204549759010626061233075997875538356404111906725897640694017895695832576660138713416241502713142784903554831633699044907299856486507693016102534662652829606289636484449513666619015031728274140141824298141405199257281158296056781626352799706410384581697756379777344255079149098085296864531786587082258240552219707804753498396637925690701774851855993796086329833442701811323321842749924520854982262970628836467237919413022085165334228822103459230290378386507157766748585452002896052079132020069125930762119500098298944806404757332156242645655781050076537425167670916018380243572472301362398674290602) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece31 : AllMasks (middle 229376 7 region) 7 3 896 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=4155770540667826570962243826825720386593189559646902116965194664963870811120165947760754556857692728114497928608922476313594237484435762361231296479779118939319812213282313918844274675717968380411061537506912590126964998854973170905432248301802412149943449407653535962931714930246415501807650943333878113378742461346356357435107748153052813766449722256896244766289136545634873661213002365567415021175873324765807794215688718183306859281025788467300716867085444778208567659525517441037320008387629716535674666445150929218578796450314296528966135739979422002102638640031980553724281190228332040885918958957072824868885748748718597561609232993397652917600167756768780193943460809536130375343966457208368823864954756295030173357521861819435536974224979160938721465474534713364288177851169181356260841147129800526277735291504597655449338487572811254516043111164980629838844222720973162177649114148955667417275530442779217449139174131984116913574119957008167459258577119551972250920432878382664354100191726888520133876017346946714605888266094991779188959689523988069091545) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece32 : AllMasks (middle 229376 7 region) 7 5 1024 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=4140553952567435825526209357593041907444606019870606623968385037865068479554712232380194658427255462009032233747476025828328669519201889271876803996111972034284034325270592864324813902293447718980829151203383500531120083541983210254771278344955951073819469743496758843461051958922334704990197562087184116428431957148142194567960764383747643247201138606996172068650968348635951273544529176288845446852782933423705662828453221494309983657050193779374884610790735114310320547971845044182901174106329938430203942551665923841473807477674692266054268835975068195426404565023100453913662767758974518973717208239747855940075847017072132958599144968994548058582609075955498119131332026840431815565247728123756599237337699094336882789572349308179474155543211491012453742274783073724542733817036743639814) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece33 : AllMasks (middle 229376 7 region) 7 4 1152 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=488502760404653790825029052728288479848710963542989653057562016474700978955332785716624272341561871403546765997160615301904835947150903200331339889705279946627465314080312601561084023840888068916508437402213430255276913453975337779905419847395115177640010879741963694658238562196664132744152868373774748384927362377569600113164170500997681420714656682750523031312786700462263807516668724007018787906136377799974213427566250742708776983975299327208003067907416236029146553653005135510432367224846233237630116829513031584013251811021707475503237716048365768300382778812974378983598563583410570625278447719908691183376951686498666717510153458263587640402804717253090424458527052420155558946226108701909367755924265217028734030640126451035629193717802228095754530607258942246933121584665606347641608352950390821484187908318047099545534891652358759156701911955463301652519031562679848512549416858059561668716040413544514202231476490617340399342899764002653348369199152169335300647386926910875791272508263263817837548335719298251284254854745689722007765041927627158196654225185077047937000693538320744625407060668929759530941894961690692700755753763359493762125783206414680744529464207792528713744913611806352869176) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece34 : AllMasks (middle 229376 7 region) 7 4 1280 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=10541213359679716390236465974680476538337017946873490045675076860308487692019706217956853381289284589024701667541484538978631526385526451918308203471809041650999043493038434572377375317215603491133830908807243711332733216139722063159812283282863181341481254790827600422811369080614795268150561453272036258651865055753947145298110745064449226949141931066287319418557454626508920933868658105285761043141813399338328866529752869978004824196552075236263137584650464935673073897647960915964618968741804772371729174934505779604432811790296015338085537948310372004053185096066978868743658401505509883235566407623021110081889586786447580431378830469986316322073734344710699937985090867965517259747400946267475650343334887920431227967059402839518999383881879936967287966345867417963504778295012322006153204170993060436840394525504267695440372568133333934582506268548093776592739322239383218223898095920943674449815958920002878482614990163194607798981131853919560909618517864649908414207218081208648469351128701837154622923530546912473432777221401686241506772833900965942132897732806612541026135973918599724166227562053696031379479686074339185448115752079295105413555446538334451795765) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece35 : AllMasks (middle 229376 7 region) 7 3 1408 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=134902389759084947679609800505704702861202678706962877669579140492831653067854313042292829168189189312174790792836605577095683046030943502852081529755117595993418840396324971686647671661749469485561283981201401516743136364328807212804293744412246019134143748117583755210718556711123566028767590294533204813316437669102717100145279710870805392632456410005893823924852907048752876209000426251753673004612437663137836985346102911842910689957260637207350643486564245937893099820999481762154622376693236347383408776655737529908404034250889045300527209349653510065698282718490977747307027638112210149831332511409297472551798675950108720514498236470766423596491287249123041771602447479671951092983535162745660861744258651335760868815973920582698866054718453991661587836432584177631475798270899159825216223098874402105657782328955110943667941601845950202831379040126) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece36 : AllMasks (middle 229376 7 region) 8 4 1536 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=3354058133669967878233161038610018946992972644604679905075065781193367398518586145311622116241498743728907140151599660353529533805181114591331103618934706144816269274122045844190352713253453345543526483752008476084322989220565760476712630838300179410687737898610214161130786587328840384814522431704193603758517710092953015836630355895360155104325280941699378645368416808172251873487762884788163553575387556415123693425287669671697377790845210953494007226065556385452641671491741079385358474029463498704151233462799532530992131386199724445734967243472562921008089404615425096566819158213996725220951880493127309810639456774981776194794723159078839390208433117662994434757814907540589849153842916015854125716620328704490580200380204911970264400495614846732880545616611310797835125291440183610859940022738918879089859022730132501493237053616628349956778624902766664511527102124057995973839939083513928091128503313001211994260948149772553054462336836985891379865034522690184291736798353537418228415713622958448309283679706358402460635883331883247877210346996478848752160735431106359024653551451877345688988078274719279129725507322935699437017958626615894530843427489910947445512635245662360677209233441866837154596697500480437747610993161882593270386865730607637604108036854539908673607879475542631534280282775249108819265828762926787786011281836494242408304283893389329312015872517719692525550411585794048363857178420116029292437557133954100084433286618144405591458688567408317237967647002375526235750567907632838709435971807068662652588349218515484382081213376824279266183982526429910921098241360404123136650107688883893995108158078733160285443394498049670991279578075044116742140642454445457727324243572247383992190353339704826063937910985638214413863911734939153886252750941421402621766885548366055159350924672275913256604732894) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece37 : AllMasks (middle 229376 7 region) 8 3 1792 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=143347460051365140577652696267555073370085283541967114444784108541165301300797096275603589690251690863714474954724741116988489750045041429182137585237316755471175834661055297559662961777863684556506872364438568329975670493792194387823915741332381817849571205269475905962825880091170393292630312880387095295590196542837950639735263103787788852061233394309239013237923520854914996848154240053966997982949004360542197500300444769412941801922280991213303362448996534502583146102916551506631695056195291446653484107059421357025617245983197987051748391218993348966487995525216740209062334285069713574369719143632128599448166370897122175150449888317198994125000797852289061692395345688577737372271668778869964264429847994884051854873533894383159912359438762829124895839111305702553084868536692725324494331830005708063927541810463650583876767065484402459917077119592072031006318222445983351851671763774129681505385557725645978763895831587848989202609970505344318212210123082305768795849867464587334440637797913403718432791538008747936086) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece38 : AllMasks (middle 229376 7 region) 8 5 2048 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=8427227432933350260225581457874791007484419354374071752242083076142099569347501910256190046262049461932963491620071198434685128276824785071937991409514561550495744455484380805389375300343155482157833676992512202488641340718132122032887094093766694205101563383652084250051645609105049460711796544350205119505700784256432237224988358570901172459207433075890141144241710830167732733618868708102366927912392011528902266121270723075739760904397056159769137971098813206937892084522168923022169181927912014663492526741462384944542106739162933502006958218287107185000085310141179756761660774983902870097373136250751865913644059996324036326207224904189141423079756758111949515094178156662255671308744393886111602955806190368210677278445638036628966252626768976452747337098788883854243006616738800353757966885235882404287576872950671826883321941512807707497751459132981482867512437461517170621946339714225086258343970603380291162995098880889418364767438667402130473739429601353291672934525964516317575975047234885439685857260988219942061249867732013403141358575376125986494381755437778900926337387124782772862851488941388694307393010247368879321058296694739949061019781922380743293930489416073161011088363207467109603139529627622051917182496564403191905876216818528701658949516078985856885129890785554298464016087968298858836880002648900603969386866646013747836042291470000619351594661279629790061213553437067311641109164379457595206282691177598152740091595855793725125954181228409058638366728) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece39 : AllMasks (middle 229376 7 region) 8 4 2304 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=9480228156130319991426247765836813272877569924943476166084808503429968291158468874553135119374660838540039688126536521143396059851044679182176732553251996349248882160453016424590822410069509888561259582017340931971313771046263756424913037004566595973294726061463986436048912329321499544352908731646022171855456759360773861784439458169381669195484682727762579560526287415416906780548246214095433326391099552807950991294216686952514838848757527265826656728351255182842669923069125257940685708520599455112145185473646914342037693527866883286845923375636582191524973350346295642671713507420111264593805266239299103345174442795518082965054466377031834619115037334975462031325281278588380374172100965821862089637056166326500676670829323100923479538126287258697309742708762330360879864401816477694383767758502479597168680594729929316402299729371993399711566355796266380777511674113046278317310756616723888408603284757896344941387841204374769575091580082954951611629216722666442648251288262481771648068723737834872202647030752649541347270387302107718219840547871844518807950237267275950535899545379823144750246539939064127890378369309432033026809264847655593892679304124768639493240368276217823011221293900906838909492585709970866219385428497521588357717959588907650) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece40 : AllMasks (middle 229376 7 region) 9 4 2560 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=29013537435363842442380797871885172511601936154163791180734183111438453806426185674055868424164014264688968675272664985067535152119015202409670125983652662217547296499001140674237875850783127368420035199574066802381237903763431421502504393827453230827986917574423480023536943666056465687592959605309094084763715750331754640095699837715488243684762516932543067313946553852874116493856506489057132775218416427118016605583194425959216080916789873579864948899272508853265336489222461939462953826557981964461792578641978500659723826637783475800157404848302341770073633127049985544240477829170788057563905655207745089502709681375313784193470481625090884279996031865054034736109490149426858161690212147048391110725665935376894467282495880234297884412882024199404073156907749490895819011700235116686623226839375792723215212986429936529172499485378611684235508779067950424936857084805533042672722206712120295447784235115462835515223375650597117833052919132078157454806937605385454781980235387705412684080737819088144117630673086152200531828240146307775115107034629254538790841393377187162519093701854382856163033848743011617057444819241636626720441941518653618606296411468736394061871770246492591060924692187406960594026640166100968034771441541686767675372124393116490302126286911682656362592283826200227734347228804187231091572909155468471286169186760674315523) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece41 : AllMasks (middle 229376 7 region) 10 4 3072 :=
  mid_block (s:=target) (m:=229376) (l:=7) (z:=2258074932359624914200130574351230191004587459713045149075386375210130367862787412273805348218778937401277787211666873985747505673097257023064825950904505505240543704996035477168312296538745775316122040540660954146474372117501987900828640583249898466985260378781821507071885232921028873878089400717607069109424927403216254973160992823073761884976976759255566043186455427341882005886802824707338775278325114577732591008371467851938326376814003705103533245268772902495445739916054235210377023898134848849965441946383405020564605716552780220281227071792475392079356180381054046158963604469644608141163928038859990174005560915765499200877562158611042364410848226316248410891774687824535890232957202454104611894682757549929886355533676851203944960057083234532) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem total : AllMasks (closeHalf 18 (Selected region)) 18 12 0 :=
  (split_masks (split_masks (split_masks (assemble (Q:=region) (m:=0) (l:=0) (a:=0) (c:=12) (by decide +kernel) piece0)
 (assemble (Q:=region) (m:=32768) (l:=4) (a:=1) (c:=11) (by decide +kernel) piece1))
 (split_masks (assemble (Q:=region) (m:=65536) (l:=2) (a:=1) (c:=11) (by decide +kernel) piece2)
 (assemble (Q:=region) (m:=98304) (l:=6) (a:=2) (c:=10) (by decide +kernel) (split_masks (split_masks piece3
 (split_masks piece4
 (split_masks piece5
 piece6)))
 (split_masks (split_masks piece7
 piece8)
 piece9)))))
 (split_masks (split_masks (assemble (Q:=region) (m:=131072) (l:=1) (a:=1) (c:=11) (by decide +kernel) piece10)
 (assemble (Q:=region) (m:=163840) (l:=5) (a:=2) (c:=10) (by decide +kernel) (split_masks (split_masks piece11
 (split_masks piece12
 (split_masks piece13
 piece14)))
 (split_masks (split_masks piece15
 piece16)
 piece17))))
 (split_masks (assemble (Q:=region) (m:=196608) (l:=3) (a:=2) (c:=10) (by decide +kernel) (split_masks (split_masks piece18
 (split_masks piece19
 (split_masks piece20
 piece21)))
 (split_masks (split_masks piece22
 piece23)
 piece24)))
 (assemble (Q:=region) (m:=229376) (l:=7) (a:=3) (c:=9) (by decide +kernel) (split_masks (split_masks (split_masks (split_masks piece25
 (split_masks piece26
 piece27))
 (split_masks (split_masks piece28
 piece29)
 (split_masks piece30
 piece31)))
 (split_masks (split_masks (split_masks piece32
 piece33)
 (split_masks piece34
 piece35))
 (split_masks piece36
 piece37)))
 (split_masks (split_masks (split_masks piece38
 piece39)
 piece40)
 piece41))))))

theorem result : ∀ m, Idx 18 12 m → Selected region m := by
  refine use_selected ?_ total
  intro m v h f R B x y l u
  apply reverse_made h
  dsimp only [region,Plan.goal,target] at f
  change 12190*R ≤ 2000*B at l
  change 2000*B ≤ 21810*R at u
  exact f _ _ x y (by omega) (by omega)

end SunGrid

open SunGrid
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro A ha c0 c1 c2 R B hr hR hb hB
  obtain ⟨m,hm,h⟩ := mask A
  rw [ha] at hm
  apply project h
  have l0 : m.testBit 0 = true ↔ (0 : Fin 18) ∈ A := h 0
  have r0 : m.testBit 17 = true ↔ (17 : Fin 18) ∈ A := h 17
  have e0 : pair0 m = true ↔ ((0 : Fin 18) ∈ A ↔ (17 : Fin 18) ∈ A) := by
    unfold pair0
    rw [beq_iff_eq, Bool.eq_iff_iff, l0, r0]
  have t0 : pair0 m = true := e0.mpr c0
  have l1 : m.testBit 1 = true ↔ (1 : Fin 18) ∈ A := h 1
  have r1 : m.testBit 16 = true ↔ (16 : Fin 18) ∈ A := h 16
  have e1 : pair1 m = true ↔ ((1 : Fin 18) ∈ A ↔ (16 : Fin 18) ∈ A) := by
    unfold pair1
    rw [beq_iff_eq, Bool.eq_iff_iff, l1, r1]
  have t1 : pair1 m = true := e1.mpr c1
  have l2 : m.testBit 2 = true ↔ (2 : Fin 18) ∈ A := h 2
  have r2 : m.testBit 15 = true ↔ (15 : Fin 18) ∈ A := h 15
  have e2 : pair2 m = true ↔ ((2 : Fin 18) ∈ A ↔ (15 : Fin 18) ∈ A) := by
    unfold pair2
    rw [beq_iff_eq, Bool.eq_iff_iff, l2, r2]
  have t2 : pair2 m = true := e2.mpr c2
  have pass : qualifies m = true := by
    simp [qualifies,t0,t1,t2]
  have done := result m hm pass
  dsimp only [region,Plan.goal,target] at done
  exact done _ _ (by omega) (by omega) (by omega) (by omega)
