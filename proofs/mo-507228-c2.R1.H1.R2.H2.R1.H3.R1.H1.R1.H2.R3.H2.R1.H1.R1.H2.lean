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

def qualifies (m : ℕ) : Bool := (pair0 m == true) && (pair1 m == true) && (pair2 m == false)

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
private theorem piece0 : AllMasks (middle 0 4 region) 12 11 0 :=
  mid_block (s:=target) (m:=0) (l:=4) (z:=11921415424018128915791382571645420978211357861028133284965345333485918805877731902164388382920778004286089112389530552627023259831452694741613721464379114891240850824389910885946978136241422069098652361955937059902566629516223875570182391379995854973083106662230253804285477166080428444953958019351324779878132264513787143923578881777517944429446411443662524156094337746877606869973515094939641722102935879769456082863801372455124400225018366057606843345700743841026503542341142553883234280949472123086212360110347) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece1 : AllMasks (middle 32768 0 region) 12 11 0 :=
  mid_block (s:=target) (m:=32768) (l:=0) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece2 : AllMasks (middle 65536 6 region) 10 9 0 :=
  mid_block (s:=target) (m:=65536) (l:=6) (z:=117750469185155014623869138181768890729017628010386655463841962091504789076794976970166959008462528637298586821988161432268085176603994784370279543484734211742442324041407070873436514697940910251734124877804316245654699149691130412979086705886296239916649152390719846781440913345390040554048988504439189419464123019649377328891750483183180745835226530594552603878597030385625077380982767731) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece3 : AllMasks (middle 65536 6 region) 10 8 1024 :=
  mid_block (s:=target) (m:=65536) (l:=6) (z:=1287733966950741102171516088279063730978249385757450550006514907738802801716574274464377135280736277683569165187741915154809257405801606854376254738118030189444619633353564186023870558612960672977492693639249720320144301672611516975858902085702003679959129629115043918950103995985109112458589680152371564835204880935697866522942121370315623060893194250539327797936550102839411426038289603898365470089813901440554214067973214267982437443909564760152465073869365886884830935972330289828500327352241580398160938151283230645165042805180546561578770126699289592226866122563574241408368350086807594920563374425750511431916858506732911396381861048454669845630460862430011790019496308910218150309701731845956318829473962051287124772855199376730036710531046853713194774651135092931202145867466159674997463991070092439321124444377732203830654014028185559599852127471762813135442806680295287372084364031305790530559540064703803076756236457578811624692921469497083831923822355102101438029724333307825045545387204888049696285395354480066845888851696770082822306283830626506348317632192743294927148299090508091611647999356240340558960436177336919189975772949774288481969567419241767357592852586644730050758207171990640949419445084162086546169911732446501752622707098558282899914580281898647701969097727169518906732666701366393591400380577868097441691115252721211036934763880149539341041499816168309250101235586691305162395970737630826851253226191380386292325854782402774519268792869412647763347801270976791161038793281924672685186399040261692527158623662905276493044728785971671952901018527252341700857663025667626692135447021046223141941798433624578218784997017977860699346795100963255425241540953200451416298869802112150250514432352694439750564974618357727587308602960038793678357645) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece4 : AllMasks (middle 65536 6 region) 10 8 2048 :=
  mid_block (s:=target) (m:=65536) (l:=6) (z:=20603743471211857634622738086247879527856916788967963815706153572044997769721426561680255170499516188789882439496987133528954536839987303481997334951924481044839377521942194265094073213688468760243324947008086604676427352161355284072867005796407182098231883133934003366398828743909835894153660669699975024178268241578891514162149584831194681131225779412829561936421552329172714877850788861338184897991435891349414907467837783406082260869908781558498321513908779945447203742224709068559579431441474836778323200385455895991353034647930028287316725117063674542346649316021509694396557547454677912798572771785059162041359182451297365689509318202788501563431849714272913600279137183812714175186906408058636207853535141924362790133428754174222830863722948630870828865641969839799747796799975179800166310395829847944668568278796522185120646842794206618751252178129305661276979020667175827440968601456788938486511134964430118187007752252136391676828067737512414145876413735386500942449551434599265287692650661151423976516467037004129051876056244316899861010820462397307519562241070079621509972169497677536550644645338471748036915396809863192469832385119078498880558685699003232832489875835675343464500116332193787151761433824365186634309656005837372983103104169987306677670308589938885700724820972043601530160254219546617964601313128901225188134355451260556776534941388458126997071467300757429314692033940051024304541192720664985891086220362872024944598318242341334117594035492221524388841157886304729552251376594967277505960391622702430706643739143236159213425930801378833732919709515150431019014050959716273866227560998762128568658189838277388854904311000224364895197722409498484172978504749466843228132146949539506284364055522742099672270165053578488137005486618027321080284300) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece5 : AllMasks (middle 65536 6 region) 9 7 3072 :=
  mid_block (s:=target) (m:=65536) (l:=6) (z:=39210399952810213212019959687371524271536012650764757629627648630478206830518079313288608200395455150073571313296299630808046604575591149162210503943546718948222277342217919877759827614285304745407112280045779627261193537810129350734180417029736917723963187087139625369347717960262744426580397936811898195803900546903903198992244925558044725489184071074387332878130032958755671977691813633958826149614050549190073094167565074257461865304074604594688077602290837030451642525245092168421821209717866182214945575361351066168174925098475419610612829912641725287797192621701572558700703627655743701069084361211016541991624836071143990452676313984338230969829359612462805344316418090441991297973093441649836984402733061812583107644679791975662067819606881491864032551127384490270993129200669927863670134244575242673559927183501362503102404006460889393154744154202308347135542037971467174420223681497091769393147363939556163337770295327577737223312417014550041294844539217425991122248713689890818175120051539521457428032008932914065612859533324157784136925401773179207099756119380801261008006057381798609228170103531814497372548142636626492593541602071713266637675916912020731007212205449703143392798391405705305185945849035494747570856059923934947011560404999365801109175389616132978050542257667185709385969476195778921557230648675457241841367285244853739411874648467845579707536730331364238205411402060528911781045928968) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece6 : AllMasks (middle 65536 6 region) 8 6 3584 :=
  mid_block (s:=target) (m:=65536) (l:=6) (z:=13000327039086453102107314779828603617312286298820781339383322579621484871216052342087777520385402306702719873001348299874862941479449751773938930473471402896796426241102969157861057447897652991338413373118320908644508118925718233339563538889472697177810837536374687366578576953753780224073919229008675927568287474613170583420222122943587219525296515204250620094204651723290484318071208834423591746780779599657574080888604527582003541788841683835219426510904597571353695266128852157871515945539240942686739720112712914468779554987371195515485919719056937916322032477775230980284734797436946244916466003302650222356860200863357221576876597875699039985882621697522469654660679967394451198930315527628956944650139029286921748566793592286900806236754127844286502840978738605096008138614750754339071509329682692706680709613678908979420067569977773174595230698777001288002660569902690121384112496476151637895527563411345442339109223985100200635745059132471368093743453986106301723481380290089905864877844290175641759404068427109353773828752532030347308944435272938722085460612851571702565515949545457124229) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece7 : AllMasks (middle 65536 6 region) 7 5 3840 :=
  mid_block (s:=target) (m:=65536) (l:=6) (z:=16922891497890220763932165195047407718232600717343301628417831222880121429201673205685505787305414028297510319077405389318949460212275014350538420361927191078946635932335852379009397793209375746027186766396864721531456126529651970965493834677415103293353349924162748615291042529504984471500015489886718988527072453665138884008318188988156513543449363907175578728182385482780819383718815786418269608073480296264436922035023982835999250497650380097897104147795459726913595004409705187365126356714508397279646004671458819331530901798430669323549488457774724718242621032288711571930272217738310577330528551470119017137459610225581194811461466921414249042397739471713994464146245241196405729909160055833002448367282903742789286704161093722331209076185166429514184434206441670110017591110573823991151906391404784707911199902335746) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece8 : AllMasks (middle 65536 6 region) 7 4 3968 :=
  mid_block (s:=target) (m:=65536) (l:=6) (z:=21094389972278188931781854543809037675806212090159944748017789255011523855201024796794882672815188726452771605047634614780609996438446200497157877244688385903875635915888520006353861425001351718799353999654321752386258878178685938131221208400656219835034806946964269462251306893525717153610501565164056456614678265837069678029768900463016162748796468688759503768451064685831139138042025979690537230129535628523554876504684212787846176677038838878186369999240150934824307645163615509319588277825590533134290571240040905913613579613904028317295081645277102598729805570716461269353837012201291742248283604057875272134713028909246496393147371859103790005106157348904721774524213764018193775522884525042330762086589817326612014575226610942932890339584428353325467078189170469873098983353948275516643460464664235317090169806051865825098862880815482877512561824962750030002777979408888112368223300582660227410844578463477139561795682649636395206202880461631312200227631491741671696005768684557195026634701534579690818372215676840096670501436871102678778352185115180618235168624255674267258777535151111538473720017047886005004985644244486956256832112403294303792807743546208240161239406968420601814272658266265057998147442414944332040758716156523396633381808790083111242695525150945279401933074797509909133776197327857344958696192521868499163807499983262197294811761406594955589126045) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece9 : AllMasks (middle 98304 2 region) 12 9 0 :=
  mid_block (s:=target) (m:=98304) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece10 : AllMasks (middle 131072 5 region) 10 9 0 :=
  mid_block (s:=target) (m:=131072) (l:=5) (z:=898600543174835270788725326900981726266591717829433940080315985215828752464170549814301641777794439899129317115446591082404173356057562338012731446651137181812532678328113800292401001314329476203709849699965686104078091006496766736507499982370154401194740324452681199653008905606055702825660275999324070785575413127907966347349215685716199721823105896172865655868566264970998777542122668147) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece11 : AllMasks (middle 131072 5 region) 10 8 1024 :=
  mid_block (s:=target) (m:=131072) (l:=5) (z:=83550245883493650024404783600578154574716587097949122547537018703927576414547079687091416910332095504737201753464331108982802010729113969330753595070339855995758600409012253797907801339034411510887445048746443309911655518895559638274159138282482409701068420249635994629497263691809135395779571495529063244939986830856058537092425034249494220597435294488597314737684171295921190731316468109264399885470757369398108285567757997723457574885326899256220746539623078344424366165289553871210050354435607502113448391666283470318174429153042447524100074650462313503697623168725053931846138509371824175480105986452014747878332704710022973037451665639419086423669401862648494399058983740189553966484359881004421443928171917038987651583977483868670232434711295188111944182042255903735525921932077039563196093903811546406434983855590876309820437140900001238028357211495603662907767473409443660214942374349052585656554191561662072178497364664094951682537124901159953967267553079661197793119446074670185413893384578384448310013263562492674711167007986369250453099952595931371100043996662824924148120088118685858035110166186282905208476688167833059311121145904274248051266989072325722842114500674549854306324632582691062663730828706667574063636449584894307123315165674093924472515319479154979215385326425905207866006636408643531699633170705954862881066843001004262229416252833059106251741781287967070717943578030367373052042435744125770773390951844035263991786014379956345032574632758427338991271507643270475477130003649179493355059835891713997806310304497260816260121706553869929709889608327078296626151321032624496015953052857759220171436786508781916557589583989988528481553477514507034602035346048143948136018643919930982143434762630437127621132698395370048681238103245400942503462031) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece12 : AllMasks (middle 131072 5 region) 10 8 2048 :=
  mid_block (s:=target) (m:=131072) (l:=5) (z:=342221807138789906360858133376317389183522588699865649904743731546219129296649257604886310187196557159034412872623590837901283985501298210752628232832877290282218762207846103943191928019018158348124347583199731083439263619706365071657700034754646766131817820193100116606614542279620917096265855998893353636059337345298633202878045750506339647646140120012323531983154532306167980528586469554807875479136795072676107564226697060923506333516723200407238396402774589556800428106287401346235505618372619076048179865093897398787661993176713288743622340668535719339885466051033224984071306164961446118479074439326055711343645314096502820226894201476006191177781743582368990978303278971930499381571498287001431944945565313291030597270775177592756624174743223614471321316072607716390901755127795993562437829097726160770482018963678431946903995985922573991738241426264122851299061791392748461193172135258947177828133859252977609994017906911912053112549940053895445899374368240423792855410468135726731689715048273150587642649142778448556554811780079848271478616529425794229859110529223514397591303635618883919632666996871477702852344165316146405702889592478516464490993139542061154947941720014143650168686106064712762525418676809438541439848766587749217387170025785121934396863538356123203695127208573846015531875345474492332806613630579667252163502654983461776593844939401815502452748902348774512500572547741623748927920571207356601116953946797793554037810892852727431903420601432494499767426896109802130589228232583461230191852004961668672011843457707173213210831314703824750549617071403000755272033925686904585357664001038783459686370051823095780470384317504769074239671475374827199059866868407396838952408819908964209094127125582317083669054165143870124922065083213286674627787162767) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece13 : AllMasks (middle 131072 5 region) 9 7 3072 :=
  mid_block (s:=target) (m:=131072) (l:=5) (z:=229157903312047070266124962247931872699531189247541040735575376381985996974531090084181371486475751751086180291119643653288087584446176903035834140341585058362209779654149733160559688396218330710465121640138269239145653692396037690980792323454802601349412424205272421473415459771025286933080574313668115732087587490391750947369392327688830179200162860974506613456358383964831675934663790544035347613584534967666867310799129048859030140857340598105568861635977827387139089305935912486485218785340024876035467071747460266607008224314120067321268842943106480801684060989516922951673736048368513185797101237326962249394350091626034988053226325709499360461316908573561163463743152965333539687988317737543387715040732931713248757277568442321200416553351263622824142922748078306720511750026437067034658796244743091900051412806038278881973428140622971028107969020837483596125583386062969911455828040542201323009012041531386063192010184010011325331256435271962808999309360510338440578985601294679374112545311096825847830299317233545888219732221468857654080699624863998966991476606242400871644365046899863430916035898637164426797713788571604814607183612337622604432202135737730712702239284818560118789937137384554564876210781130480232051574251685966435285954021802769130271947603454960037874945227146308803055819973038016710578311564570884675116992558008801616632330130081339755204177155188210559386741735164376941121798079496) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece14 : AllMasks (middle 131072 5 region) 8 6 3584 :=
  mid_block (s:=target) (m:=131072) (l:=5) (z:=18995004152132449970415676212363245853900186598527098794024054446571770754513510865617797701824178662945440589875110631789859408847005938943577405462151591178621812638728457803608956553109038591786678335301311983222336123717108737300012618502251490017069470001634923737535936695367074888520646588747705033946720089779268610778807473359811086353254246336236736834759876975888983585728481180834660993753453368485420300419757357354723275823403097213951460041239420340779497261850297963117452334153300433773509655587753410842060605641776459619281097298883116834767350320282144867314834968859948891982373183810010556295891096841693923387062302973550106253828608148959077310801222327937222992860468880007273494063096430263843831939855838900430326324182556361824130611728865933191795858156063352857331704718649893360247969931193814346403580887425330922702974410127662654559604407728860505240561448580007229153010756484554249665620017096993603475494171940984281128235036509343608296454167119980028266748940106131371516009070405514169980712753606827451694923285439128087400704603871775284726185632076359992197) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece15 : AllMasks (middle 131072 5 region) 7 5 3840 :=
  mid_block (s:=target) (m:=131072) (l:=5) (z:=68579349329917164088130727852071490745465966885731334341049268044889992714293237335713864234175945736800737111228752014654304888085179778174407682164178022248074178462862886355314315252029579292978710998430127049470343837748575914169663422511697988489374122221996973467027388282298288639687061054761993185152497751349123064884391185782505850781884969562920502586437271977461622128680391454039720416690156959391380777916173107410337028766984108575934312872701289831550230201530664525554823189147751484616912177024466329695202863947938642107916632674731088866768656810328023106871293209942261598455294633189522084919800706626986426107659636574889240884745468040854969620185072664035648161738881342027756286646799749791298098009290103679154700702003905444076144173509506772731029299775880325543528010798564396229321462291563266) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece16 : AllMasks (middle 131072 5 region) 7 4 3968 :=
  mid_block (s:=target) (m:=131072) (l:=5) (z:=5400163832903216366536154805348611359015382363578986591645056778168959031342871175465109182934680505233932772536552465214735035695340165091941562011949275127939996954183394776217583359696516850525640561844864921734136841784885199764279973542345162843062893001684996118861323975482548266082630392937085795627815146959022259225712073831562882212445460524966431958203542971789230235210843361393084259308836765823150531437607145933847754024493715043351477371060294914079054119483279443358866990496187322066892498352497979455754598790296302793470449061676185025844863801163371015997689899752438790579610409931908713026341217737794877674357324041702875326092486785837942574074420809624957234337068517211323629128209184274505939004265742846514019687207916447009149574195050229182189768743452483652522065227972296945783268149275638299072293938653169265896611972871521043804284779559420576029277893493012867008721345862821061237152640668113477606055847777095117706223962486441161630730824317263071630164129133220991388817756194882419942156945846405754810403403157997744714033715398054744812033540375260864852184407383124457975266307458200439501696045608867233941948107624966646879933681471128220318300937824608577059481955987280380788696626204226325477946289306084984170441114635119427715969833731830377584820745916938805965836526115572280329094315247040659407988972974565874868705757085) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece17 : AllMasks (middle 163840 1 region) 12 9 0 :=
  mid_block (s:=target) (m:=163840) (l:=1) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece18 : AllMasks (middle 196608 7 region) 9 7 0 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=542831986297553523845992857234860997431340424168828973021994812217391310829773441497178424937289812650341055937567328719169489279425730204659568547345120755068437605053150032730460464895243583191602122047420565544812053719599775353846653315372424723397097662766920513109529557714423552042721906863661115524719019117397081220418104762916057294247758067747690823528587638170622453550278290572196122716952120815731487960330315972811738890299382564975697208496476162027999408858122613239569572706874859359609916579065253395241517649414668152369915830818451304686843803089847699590621729381366967409931438734651369609537463130360484129170260890761903788850104270516016516336660993327617948084415584957129282723316670586737721593019692733384076863279749366762994118217766370726468348773143306032999042174052630045266231261104928242839959224841604699138161735262761802803387788057146110304510868126693572845268107712355035188955951685278507377595681347526213668219484567864153871655510331952011520090479888739708162949797255882261000382484503448955888880269908044470596275631721393625556607959691496939467094608818597551733407935822107307046174607934831387271502673161067783676002665076110648065713133600753076882059161780303985218523315677361962305819422395302896531753717455921330043824640906268739566674935482888546890898704652249608050529412390591432850302239543807095592435648318985444628636582299318667268607575042) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece19 : AllMasks (middle 196608 7 region) 8 6 512 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=12597099538134080229108719883802406641416778745291063816086397111061713936533554507819430580296203635400462936293866234450857684548629614530590393240457918548813380292779252382640771936859269708652469449867964072114358798550350088859794179482093959969472868597573182871908759069157186943935493796769363268413114052003946384595335253952952662532858600219274875868451427518273350994994678372504666936481285628187739449616076439549957928827643226160733221105893007717435211460769130383714042140475650113751442250053136432617027642465206730581754531145721854630102949425381554919318698963610105105968068606173696494085586135431992802786755924269576364543063325160762382421895814885719486015631178020437275122393082518786057783982086460134893316162336941180117814437704278652578335971963856807750889193557473247802725890133546296850996026912746692598559107317113220443590788003073288353977508013870347280571194306482797997995564540694899263168825257431636717955204456240057727407618613389948936630613385478931677217048748427399078189998708271984302553630254848779125188032597433853751353826368677619029061100695382025523509579680660562927011252751540981355111593752512851882834323345644840477809825678522) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece20 : AllMasks (middle 196608 7 region) 7 5 768 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=10901741426596411104304341188445070819096041704796911326080843329997096550469811935155866708698428733269858070684949986616382710707590889452023757526464509245675232426671257969302166027409089657477847406845021033203338940210658179477654539184688643454692346951206483507676651845654287049863838893438045494973805863570354650056773647144260961287074884958695074663759033411490060251215964281581973298208165722340627280116795191142533690999833075836077579848184980325645453200841560428569834030110101030178972095859353738400424868043276188573420031225414549362166211290969764425526630883820662941434217606880798132996253699335412160757955765294262059757715901755840530117856660316986611547557892299747306201109310810898586730491219520066206367895677422873006217584773089042360718672813146354837518787799550225268435365794688705757960) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece21 : AllMasks (middle 196608 7 region) 7 4 896 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=6851378924821010845229880176863516659362387334777317677489701837143609470250474938296223400862526308711565447684767512816924021125119596458715199234697184060615510120742925416841643523799276845139986759750371478941833406449877746519374961405489639968399720252130356544669901044775399976717376353594180051695510483574666265069709348246154799372311781499845717402836856316662434478381962936232553795598335634826181087884602366707531100029433210638601422151536980937565730136778882352658278496348406756491801066936108361828979477823893430945718802144477960655846765991677756364391603549957613212130685673376334324491675823481116293399514819551249858789642590998269791767422693655461777274493858684647658857998307575918166751867273708417264727840744659932367675657114252168011374745828822850811422812598799586522210220243492157328341026437839036000734936396244696342453349421090364768646529708845101142899299959423101727920593620738380352697537130241256583243141017463703002171230056332715502268915335156761969360634542011326219069153122726702809871887080298024646344086568578516735892456051838986121539139244298890329418011186554354000324857259639671126004364097957239495209265632082979830484053533392181125096806973809723186882704060625670257188524890680425703244487484961560789745196078557403997523900953978201425255931535379243259910334449927493946626474121073042133644518651408418731) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece22 : AllMasks (middle 196608 7 region) 8 6 1024 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=1546008475608975564274908004111293999871900739319003667142793900775648303916940243195535100484872314794955165328728190939169840753232080803553038504059288782042811526259426974660871152261328174185492259958553676818460170325455186165201039634849224463978598897014957010322417275894351624273735194773559520978812919603685295751941246564121351483993857715865042656329531488325774283067759315704025472235254228347761920520592530220525081070523979110805866284834881499735846201822294244304054933259164419671909227349994156153950100257053733585531209318391219201364573543118788119623227553338384670708717303428269836610015380604274452707015223397847276757641051368431695168905976331738579334866731229845354043029558272241944396755851215836469915931694641650725687398916720532228052584123390120630059619217357572416937711967313102114885078673998308673172369049081552711312690236531974626801952323300331294486594783931289398144514952635507297194517523162413011810774247298724447333660347336295071572636235502341211036812803220822792375510032219727855114864349164050199494129413247703308463202040789398119084438324108) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece23 : AllMasks (middle 196608 7 region) 7 5 1280 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=5450870713298205552152170594222535933375832698205478136109834362449365420784972873990354954039976299111332226124552929732937872710165187111241636105682230721556976609602735243233608880769189047946973410937698865861919857195451949909930621565810352884757642414878474295637739187495117012292930710547891239403726042811552343154228444507147251854790270371391201813564998985824856405235262443226906534593959147019181117664189793394659950379140504769330089215103754740764322227967782455338749601077439821874630459935307823276794595426689878214811268694957199904641678628009761688879610070660641008200895314529426212235384471905869344146876886131997074079224764535435463775941716879189551847537602652283057280792422040790768924628633044950402027721880423920431496080233684945663426247113617734017378540925456185873795579009622728770312) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece24 : AllMasks (middle 196608 7 region) 7 4 1408 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=6851378924821010845229880176863496248457867599056449801636584272394374296387994926243189750854533535409968947460404905862557341837463243062931563280847652816298021063123327056939824778917128813154504929508671835373477348603103130921071277720329836961947966211484890615669431378036755154025049727988052418771562393198639788806021867370140682952430805731461062064916544087443258156786661656265796076874194630964070079960281412368727198175354377181968382736891145208384615476575730331086889770416324493222518959078887411745525352243372986522287588019813903042777201177896275821463230182435124093546295708615865741863371270232875973481356780408647501225498509802980293348973254369605049205214276359351694337633523200143000019626561007892095814546543983229927758668861995348654751878948455584511804552323444035722226178764881390835564887887522889710258067483922607743585700529716548605512195034167225732409541861052115986786015235625177317386976795945155783584620195563426281871217565172957137232968455232519238704370660877847716618167475569823736140448361992525458577786727463982994471408334078475473056646706313754466325689750932105234513444396879007511526893918670280868615555987920052363167816371514727339140989864091472463511138257007977933343250790674048690284330134104581989347598215225248712998252109794765534984799212940652774085586122717325968678931387736589997812388337627170732) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece25 : AllMasks (middle 196608 7 region) 7 5 1536 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=5450870713298205552152166129866652122427142680280323361884712191705501043080690233508887663186908918348115962746659821855124620206769180703136610595665968772645500992170744635597297656825313937929962403131741812525882360277774621769366832668116756579556130246479334766526624938337175753527056264278530748217878674945018808473034603770859878652258430649528694697680874486079427819054417574190263243103037854531982943025763328980154121614989058562662074791754238120266137892194504028153145752213189561031150742027251052665143941084548940181771435448768477053498132567011649908189900045336336576388693037740076205562150347817681920744767563489656195496766599198951323920683307580753523101298550853986156631716511075228012209469922348480045293423734335237829300598154728273645029422063200003868187678712587537422507478229755618394888) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece26 : AllMasks (middle 196608 7 region) 7 4 1664 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=13702757849642021690459754786345393883265549207965574939427209841861436713948170658426516826600738723200324942837108115798156659995137019703353863061288420695116778946950937063600968570651219506591275275884510878461149518648797461943842126289123312438247201958324532471041776072067873018133030738994149626990314512538863842316703502580563996787977686714672934344674842306002030895579927477780241817970808983812609599422757460679436472681644985736466846566178250218603234729606451291903909756666467450017436837863399632491454932929873281545342801478766523656703382767315094064482095817100315312130247371931143517706827328718297763966113822914295610089714753690311661278503159112194215481411480056938452482221763549254209892556988448904724945563235118195370683777860994826116783938110237384569378965975270882806938996374028813012782973372516022484683976541853008458876032398584376635469332131898140577140000850627344861186570567242529777418033863546873256866417822516732105202272583656985074416601642953237816124342349976252210112720955703761443498871565854483996811551535607144849281889161945834076797033471046070315797017433929438595420029725103282998778741747235598738726432228882130437361866379827969157444322874146699856428007384574101662357957768014763962311836231711281289956100842222268997487375748369183998100675490560418303145147409890063173112666725074376681346638240599508909) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece27 : AllMasks (middle 196608 7 region) 7 4 1792 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=6931240450389639069229647841282532007652723179902243844512830260790150225078041407606134536171246526597082584335775351406653526047680358691518590038067005702403293366386881138791540512401576458607721258064421218303623245802657043446167043924432546143683968668322517385386816383213848543750773106948002027233784627876177494079440841801400166327609888129078845147424175243714406298696724838129838508176731611054430943831064864182682405225121017461660896236094533296576325786412570014964729482400609742384317495439421006570801522647132789259958951627045176342531785594966695675135201469943192211829589680160561715314914382831275258749226154172902840476843030378104634090806153261912374740087002112548452644575440531990634438484226111388438635056592734232069959327726691147113976197034643836685819776004629737630877690317313360423384447966341797860205919438395767680058232306982275331693996342085096994497109762430144603928647131327128928386057887112597056283274385791296182389691765146356815465416338756457066835625793464008868789565492478030679037794658405469004427884626268860458447490417598221435291129118213998578399950585107922388162927659364227005587069565155944112351536760685469671616300230095800866241003834088453026722176101202129987510798810468784504580302119458881182358045810109199038035105126730707572001991497747689143967650604781526474436287377430262837323032616591689643) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece28 : AllMasks (middle 196608 7 region) 7 3 1920 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=13563664719899539833272197489790329683637140071140014536421347825679818256143404010194949607702844025293672687600721850590148460461006588954427547398038182092367923925783144730273320274481651271297735908155712217980373646594691217062195960297580650977871936926321324062851055323193848810981515187537517967871180218755344831332767545584800437010424793893267364077846726374119120697846108111719650841038297798891581479503443829467222105156026196012684158675853799709792339266890482226208919381558137894686579176708409645119251939508152395674718667818514927260147850999558291315603747451306866294885870409845621627887065233891789342220803896420853127632283019736509924317509453776493488239951504089431339631948263975683588385857534141793963605443684304659100826390575630426694739414869777303062544940462637972523685448357154812334475081065902913799226139743627072220176005117584453878047064550912774434862837771446502113855396352637789241557103593510984865061104919384783111072759801324866275922433964091021951703352515616861853200065365778569881459124241717735144481742156741332372077955513441897289004149850821281617438099665173505309326299225810741536859481648191857652782409003409808038711360054158386021486015672884732810491850334382369181033520898199333010014139648756806595784948820923949498330331724347854400585611038370476825539817437105093635355731820274216681574732146281018) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece29 : AllMasks (middle 196608 7 region) 8 6 2048 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=1546008475608975564274908004111289394165645071699791135538158644644310696775449701339340633275729076083480915486276756605453304079099107877256119061968395130357495246972717821910716197376710794959692221518066673876505768061368694792174724422919828673344173671252719657707442505126206594358835704157017905777829803357369851332134510601528026854102596000035024042930449338414248537522374670142137194902123675100451740416686770570872265708137910303577422824516177413700299472059889381474639809913362082278206345828113032687758149763280041949243875044565945672265418241104946865365289731708903859898712085336539094557429446293680683868475530166606151647329070599877688092867627941938557440942903063767941048399038244104376531071742769272640974180219148363045528069132825106361619528792363726612468187809501023799054089871075988568622746351906873672661733046793701437812752461988192005043773660213838695872816785046681402084961116055495153559896519195427809712381277713087293819033833094414106811529304790873604380913096701485240559010942773209002648217477719499400401687147081349808717539811845226718114174206860) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece30 : AllMasks (middle 196608 7 region) 7 5 2304 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=21803482853192822208608682376890078778854661912751125883832162965896135634931595100821141454505425569070170519572609493798187821668497599618893575547939152573834212778959080897054863376236456638326308758594573455202273058879231176894206209784079163019905228629843979005313790729454165314782776599338284800863813636187565662135570550457912966563727079116212898011351994815780939621165131635531741230589135145201367136736965343728730760810304997010282121085384521520872070741669041000316386870070371457718101235962680206131539945077400469487405697029979148226027430319456492850727881157821709993967575302043759435581520233087677699172210571404893513658480183904228446033295651713256505980760316364706300433884429544497407348243438824381440355784293403840698181296893709533679081794334215769263980062014471494167425800239731900154632) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece31 : AllMasks (middle 196608 7 region) 7 4 2432 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=219244125594272347047356165659631901019972557735711805653251334202812736373564204103836816440256549544272192643733992994967291628321578687985796781723524660390795830416940810249461639252929188908539048468643195960522899930437149557435863614178990769236196461098993045145935011962895537629472790477773450072512621165019669359866903590722917323393867826922752112078790596870151479629111019995246258714317193696192582812323540835491594925481276004373274168253930456675428426059157813740174620445040646607914180815274959605028348745943564137588151084261757330447717438751303288358007183681779007767400003747011694730474164478872574209456847864565656834237117268824380491379044546697559923294526661778664675696528465154004006765471086254998100006940464767208966035007029163483038296039658051794625968302638255107009781241271370162900367314838166224851526204038749020404607365421512560520101335138152439767151044113096864089927262585673790201064794648482859231650088430460305746354627864692170076264805741723461443709628727940681283477159674436928253882740555150419145631628646532779589188165512964393126137261669605801054090187616066475634998218043362970757429349492323615270677229647608481603042378810364582657102935886346540379509640550764393797165444586090681807394851610767104274039591181524451302062233527950421594155570601257736140239242149419487072903300063829130020708695336808613804) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece32 : AllMasks (middle 196608 7 region) 7 5 2560 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=5450870713298205552152166129866652646254954526087345834954124889156116417497049803408309078336570619581263051043818530744193593915840738782976538116971200297192394045167596160641558897254438700283996408829682734829583056218998934395286002185196641687601797766597840916335606221799537896800158560954027616500632186370989967195331954308237886578067109193890180459893016249313286715929576369793269236857971727081976683563299679978866474321718591147166943223826740787053947446974259604226646176917153435622595996695957147844293802460791928031109344730041063862289429580193529154644489982960186720974259383986214760239922635558704923158346424395469680087553195569819634841226124452000186777349548029545049914822193962645014189389872383777635585058500448766777445222220586236126740463732236464230513133313779193957795720034393720619784) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece33 : AllMasks (middle 196608 7 region) 7 4 2688 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=6931240450389639256039977937891919653453319747163862069730719346001991507624341770991891851204874048784046778534174376799455986391669458261315466388712767891427755466662076372960857567046673471583409138624612750861153236249455985723438458507402363902072144329384246379803454769072163512565104238852020699334587576425273392801569937884124466457736053723413147521052756034604226550172636395599592200512556718948272788253897392893161898421891595707043569345526363138681377503613215464289902009306742989083407139767807033857578673885287064434481788414128888106123295809735564698657475506220143264628061676760715926045672407130397365903948633805466288083658301711987559148406016121693083022299787336678613876451242610647363653121434785414699796658497041835436398703335851435038929187966230344670528851427863921630809947850818150532162962385992398785514372105420456725711876182066844037665730834576381297710684387537181372788017545636520272256948747926013611138128721544563391621409884290974844486259442171338760116219383197286019689907320240176413216878616189248675388288067830085036352416223906495588101253181720514306050841210496487597540175699012967832229684400645670839719138737636967059754108868722076924386321486121435833427531427755105541494799295697150378196571816104669838400493480382043016539136871469787627827794832352946528011929504854073832718521048644844813433629874044798893) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece34 : AllMasks (middle 196608 7 region) 7 4 2816 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=1774397555299747601722789847368328362513663490582217720202329646651755603875843683825807375864969674786131458805878344749328401512474320852971535082369179482799274549027273336442614578817771971803425267066788107409714064319703185409454132264871049293061783255612859709756533796606081164436237914194048543021158426750622453071884067824297125289310571538925111940193887365921684519543380782938668833768344765670041916019417326241400672285994987489991749773368624830488152376947760370709349001227306153347608420631200487283590343101057184389864027473889884002574805273806264673506263360107226165866266430062056457136532710779813545790036598805754785145357902499863049738060322803163902737000644807440298955289244000523527880465668833768675125742141373394725266787204789343612444623851553670826003935930602998057233608081537387523654530222962244087821874671853682643553052963706882992928585334028725861329467734747824208227851677712286271189556604668919043121963383599958547964246785759436379187166032137569263273850635450163732988971623638730110895068423896477168038086712613347616693863621028691978328982244192754497480270282222244391199649229992109600684728845211310803019332361785206609386222748053958833673371477525122305465036126563640135225591981538748093938108807564746614824053015073253509379084674915839597729431426222487275617188296852088397832461475880792332542785781156985178027) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece35 : AllMasks (middle 196608 7 region) 7 3 2944 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=423864522496860619789756171555946556830914061322193577074866486938405259599788991770433383125968223122907175519214841025809926988578280845347507104366880807413270133670963858998615731078233796982585748015236100416252720804182734064032857046554075109407525194090057946333994178582563716300729807840555016299879672389926788800616274376296943850401102646585848257085946794820487641859486555247183034421662514125619657011888742730984519235667494366659539035652643337801802247711412703496110931197514623714685064332049944238154769700913019933049686658544317146319798218726227401629170430169261633078610498633756482461355575360025310064743270717746984576733008602732931338309369723902939252273407692805816992254458611108039004630092663250307306025341713755054928352453719221536703568690578614827141842651138887115310721325336172826505565995457779892382802623323261380897524545565107791370477048921131095049424416327648882172399370179619704692217753332603145164014736143927250609706830261896530111764295255907996043196279917940244961995322449856845454733030882076256150129712380361864413204251584952589367845248834788072369961061878629324197034177022141938093747019567613182147526096403900042123578623188472489827923411829693744306920544095917921634224175196881898178692492135483894300961922149765451889751025540832400324318777510134682659689685499412220043029156058955193983623832537653) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece36 : AllMasks (middle 196608 7 region) 7 5 3072 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=1362717678324551388038041541255035507708201741869376178556806230916476458461022267241404761865151743941577101769666554855582774980174946695137934315961937856717027075108329654707546402855359507819999712327489239916034674349541299340917496014045599592274308183203579311574130872624712094104417239289698453815236329986644047261686725531594785436232450954507113038183377267648432458750352759718757684315809458593482163700897240170134146756427349785751971989842596743811674197774712423675514385228568710999305413621064718713402028207140877183622952951646871305438341082286535104772743581978478091302085780123754320951668236752797676672513830686898067448192189121044511846494902342987936346103635142881578404491855111821556645302116037791898621915041349646257816201748625072853404807191645412386950225406645890442842885969355547607815) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece37 : AllMasks (middle 196608 7 region) 7 4 3200 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=433202528149352453502498447137570021604223518471784625811709234344994544088595346154722548846068146697010408554248990953219945912471337101083969787920482361234561289475628943761042953636571418707926608833173564457957266693044218951337477361321154751617905333607848173175779529959267696496539839138128481775495397999475879090369441641110276047796112669218404600581206613114600643747577708442563169313748926509573990962645231605514222636162000774902383422879890958316164844714552306487693518566439268285147366500494136063834465703152091786023033659687358305257036160958112286920235195961213736987145038347011608010712597311892073522955758881114676989149915245847993541461820629371730652370501036865881515081640425839452192170667316207294816366116842073605598849278290497847506695564687416255215112133261514103221257560600619669582773031290551202878043723691017448196716110395495131721559730626449237089383099149676708875843669633803213726072325847984251131379593064801587072931857718753367898476531343681955983913487736760295520500245448334049841574883459158172903117119876044025464817738475358580394056557325161940995201733835548647950010614379965913024727274704853781089400005827624945504188530675642256965517424643442285143431812244157586117084830636544066310136096037259665329529027457911525704832711090913624849971832883968372411169727458145186215278721705870456834804366524483498) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece38 : AllMasks (middle 196608 7 region) 7 4 3328 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=1732810112597409767307411971367025227258618919168814700051444319815379458907872534477341748418428615466952389940717482403839536961262605309298158530894679467922313538411484263068785002819618598334191300794998184188127419734395043707246043827038883100349397178843795485480850333113740230477085875523793487301786036742989375376576061166912238992113154754807393607702245571716328649296100082870580206870370710702028475874738317353186257728928956630401681188967730307424475397802266306682254566239784142550664306887671498204647606822047574164611258918378145281393133943865228410937513375803145045898189572152688678307402596375754431167425219608659384582038931115369184710206230679303200113512807347309213964811503838751288656162645049877799665299529610890868644500805456358773912641832993331543130065176334814111302650940017922042013711415520647381793541171718369074192031247302185148567665676497020640408633416178684758011152826800934824614805034662052046412452871593715190044995141811494301152168463836096644779231790333205622143416562686088977689480478540598999032712273836279086977869029731520648329187748328704349615411946828753638234644044168981540945724383417419429152904525157533366461402063643480049602891967667234852244379094763761352055888068574751118581070995698817725641280691769500321443820285300904042586092236263545843865290442039087111758244063466087879064558359676127146) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece39 : AllMasks (middle 196608 7 region) 7 3 3456 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=510260745449871779475243949815864938774618046794196205752489337558239314054903544499660680224254754399146058983596074408215866707988021431408203088478401760012041707481502983288435068930279391168542531846324568540233666553681271298994883476832617145291870314530891616750677139843253267529779764286406667021124018207110486353111221514055638424378514718216028777150912823916428829885231788778760732821928133409332624134438535786424150059472671032673447034295501700735693326816710661936727415979791595860637189858434159241428427579832466123051607446062740928495417188986199895990354102469199130011998664381576772854383084817243226366097612588467488386466538853198385809606052053287717114115540527803498995433771537614058582517310455102137217353801489789848405737631603862012326086391582075002293941259908739113552758939208083843274263747932090025392177637226980654709783033254732624938066647811407136428937727202441479534406052639745069324720310221811005330418222152644543848087975893194272838428689197755029158282070250623991477681600181008667879955711249612220712524960861364610252572676306073876804922537578818643113642164687463949141941151074057268227683810746316753020682038427557534415225481710158870495036652302024280104315283831888994275797830481251815518459671744410100698443030392599785487751714727359359948403080242996596022623501687085317271972795691846334832081701425) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece40 : AllMasks (middle 196608 7 region) 7 4 3584 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=27724961801558555909228423584366143155794646621757335110051118674858848398195536595709417133629364060246470638682533184487854714148580732286727024897683767815417150112290087664987157136178794363537333232887732090120864075122635451643653661493154474635973835880818805210636194971150113247959988670285461512071743201838141565609783345930763815500325878718944594478094883778757353749726407479096449562269257329485302681252623446791057383822146238996708059479362481281094073679222641360790270299107921997680848911260507745887960605527877526840496172554573698541745462025826997211258940167207859431261214411161777139978076315090732420166192550091187086693658312999546793449879852870489137901579018142257423437372862987590361642476059397302376321992989793133417631893727224343316988803486833317775275278990033358074507351568515380463904570787124604784875010696234630830182852677939447601582836979847748745203487507060352355570444636062650150316785575333137076683823310875040189754953229836310243070211984110641547891558494597913647370533371514910080678379927476165673341745513355613021292376042555469703846932113599666333525180557971311258684614419507446605553809306522762772280508492348696712760898591364744856349407460214219778719663248238729908450995010599898234339529810442157232731740877367365645616707826765566135721429826354817192240442342765822834061192460967398587142777791303583658) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece41 : AllMasks (middle 196608 7 region) 7 3 3712 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=217018635518392631494532345698400301334339122194194259289676137997953403745353835046922954701676215688733428187103125864299741623898383070212890910531713305169281260232224526711779749588390172917824104585240049430032814737927254837698589204742244517354799500776574371931111097727766451172478787083082662731568068195894425918783546546350902998758519353757121262026985297992546067451814395727874910862974272600554797211959875802650938240431681168941657780200697063843679239767624231155099950858136952284277834131715323841067373058682786052315921320166199354194271465917790340027484887111188642992443362282279054251633300922470835713027103966868796868519025703339753190680265808044414339172211173522153529690758407724390203322274403711061421185063918600629124498221057769187467105617461755780472234599444220796035375998776949119806161859749307785245421219264112874725403471058390508691989130050236110050845812244757907753793637010971333678611937384062943979562627756532320180755596024878490970623427361645704898258822557639524928566829469408767532394566635428897935844446080879866573181238538122223024722497238937168815350721367906356052328554228460348239626485076105721622069602109048419163944509364460418222803668684586620671038749073568643369975872432923099090409442973537011564182865064108272252369701873247614043318081004370698949535275015171225696705602393219399772905928018758200) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece42 : AllMasks (middle 196608 7 region) 7 3 3840 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=53578601069185478606377106478444865468319516110060706067635474259906434103208287334894767058033705606251422527328545900536940561255048269823758858249223672367782309842397190155805685576921890236490463266536075299983426195422616913321616694471938003385607374619694061073911603970334027667020187721777288459232031225404763368527524675029047006965298540326332212333417232920101296263170432854323825390488229741669537261682691011546522440561021374145041157395315988565604244016992729476352417815371737067634614597276236012095601666098863509204079397530937726024235977649812605967879474705778278977931935973581641673776675323048072188816341920255296490466659998201955691488546832241507757747442580561276613371583864101986105016091947074642846470701603302091810082219173296668677260357932979312680876352264905466656841931101278970236168005614277177718647994928743055767224049042104039774077786937180382352137963759109207542758312995574533497536921828684799176609011186046702464586387111510067899579122145659679723209755568779128442465472590889164091483844510401262713749588795792480143087324083113937843626111153032681914845216891211166492334256670204613017431737287003711673752741426067776363800756845570300272364247733522293605736164577383079884238523481685299818421003229067497599820399665608942035547778893145596364625894516404959101490033726327067337689777313901669516132081695132213) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece43 : AllMasks (middle 196608 7 region) 7 2 3968 :=
  mid_block (s:=target) (m:=196608) (l:=7) (z:=28575441601546544984446639599863990879861961612181513572182844459945398816815821410105829521573887890001099326318732634559688290594726118059416303424478735454142790097655962235932117865466922255654863341366150629368639752222919569480779777789272356699090305979219191722989560960360932471926519516377721168688587886863990581768621042723681173711342450886883089578521299519074716765648708098360095561328695058580638471772967373978431339459108110902644060103778637564892754635395699970367373542952464255012348289909724810996683338979781668163678184729998602502486000885517189684753828051457592608573918903214575487839374035932727379269259331201560565514428219198779512500015594270338423302008473443693597659204903453705910426354020933346072158917728942205216469217392369801246293646764845632660593357625089358771733470603315102) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece44 : AllMasks (middle 229376 3 region) 10 7 0 :=
  mid_block (s:=target) (m:=229376) (l:=3) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece45 : AllMasks (middle 229376 3 region) 10 6 1024 :=
  mid_block (s:=target) (m:=229376) (l:=3) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece46 : AllMasks (middle 229376 3 region) 10 6 2048 :=
  mid_block (s:=target) (m:=229376) (l:=3) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece47 : AllMasks (middle 229376 3 region) 10 5 3072 :=
  mid_block (s:=target) (m:=229376) (l:=3) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem total : AllMasks (closeHalf 18 (Selected region)) 18 12 0 :=
  (split_masks (split_masks (split_masks (assemble (Q:=region) (m:=0) (l:=4) (a:=1) (c:=12) (by decide +kernel) piece0)
 (assemble (Q:=region) (m:=32768) (l:=0) (a:=0) (c:=11) (by decide +kernel) piece1))
 (split_masks (assemble (Q:=region) (m:=65536) (l:=6) (a:=2) (c:=11) (by decide +kernel) (split_masks (split_masks piece2
 piece3)
 (split_masks piece4
 (split_masks piece5
 (split_masks piece6
 (split_masks piece7
 piece8))))))
 (assemble (Q:=region) (m:=98304) (l:=2) (a:=1) (c:=10) (by decide +kernel) piece9)))
 (split_masks (split_masks (assemble (Q:=region) (m:=131072) (l:=5) (a:=2) (c:=11) (by decide +kernel) (split_masks (split_masks piece10
 piece11)
 (split_masks piece12
 (split_masks piece13
 (split_masks piece14
 (split_masks piece15
 piece16))))))
 (assemble (Q:=region) (m:=163840) (l:=1) (a:=1) (c:=10) (by decide +kernel) piece17))
 (split_masks (assemble (Q:=region) (m:=196608) (l:=7) (a:=3) (c:=10) (by decide +kernel) (split_masks (split_masks (split_masks piece18
 (split_masks piece19
 (split_masks piece20
 piece21)))
 (split_masks (split_masks piece22
 (split_masks piece23
 piece24))
 (split_masks (split_masks piece25
 piece26)
 (split_masks piece27
 piece28))))
 (split_masks (split_masks (split_masks piece29
 (split_masks piece30
 piece31))
 (split_masks (split_masks piece32
 piece33)
 (split_masks piece34
 piece35)))
 (split_masks (split_masks (split_masks piece36
 piece37)
 (split_masks piece38
 piece39))
 (split_masks (split_masks piece40
 piece41)
 (split_masks piece42
 piece43))))))
 (assemble (Q:=region) (m:=229376) (l:=3) (a:=2) (c:=9) (by decide +kernel) (split_masks (split_masks piece44
 piece45)
 (split_masks piece46
 piece47))))))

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
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1_H1_R1.H2 := by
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
  have t2 : pair2 m = false := Bool.eq_false_iff.mpr (fun eq => c2 (e2.mp eq))
  have pass : qualifies m = true := by
    simp [qualifies,t0,t1,t2]
  have done := result m hm pass
  dsimp only [region,Plan.goal,target] at done
  exact done _ _ (by omega) (by omega) (by omega) (by omega)
