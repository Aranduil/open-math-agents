import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3

-- Credit: @KoukiHama
/-!
Reduce the XOR of the two odd tables for ratio four to explicit local
identities for four products of Hilbert symbols and the product formula.
The signs are defined by Jacobi symbols of the unit parts, with the
usual dyadic correction. All inputs are positive, so there is no sign at
infinity. The proof below checks positivity and all table lookups.

The four rows are ordered by increasing bit significance.
the first entry is a symmetric incidence mask on the displayed 48 values.
Bit i*(i+1)/2+j records the pair (i,j) for 0 <= j <= i, starting at zero.
The four masks have weights 259, 194, 263, 265. Entries two and five are
the exponents at 2 and 7. Entries three and four are lookup tables for
3 and 5 with address (12*(X%9)+Y%9)%27 and (50*(X%25)+Y%25)%140.
Both addresses are checked on every row of the parent tables.

The two local goals require the identities for every prime, with only
the valuation at that prime of each lcm used at 2, 3 and 5. These goals
are left open. There is no inference from tested examples to a general
local identity here. For related calculations on the 49 shared factors
see T. Julsgaard, T-Julsgaard/Erdos677, commit
a81ae3e2cba9c05200dad6be2e576f235a57fd03, supplementary edge reciprocity.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1
open Finset

def H1 : Prop :=
  let v := fun p a : ℕ => a.factorization p
  let u := fun p a : ℕ => a / p^(v p a)
  let h := fun p a b : ℕ =>
    if p=2 then qrSign (u p a) (u p b) * jacobiSym 2 (u p a)^(v p b) *
      jacobiSym 2 (u p b)^(v p a)
    else jacobiSym (-1) p^(v p a * v p b) * jacobiSym (u p a) p^(v p b) *
      jacobiSym (u p b) p^(v p a)
  ∀ L : List ℕ, (∀ x ∈ L, 0 < x) → ∀ mask d : ℕ, ∃ S : Finset ℕ,
    (∀ p ∈ S, Nat.Prime p) ∧ ({2,3,5,7} : Finset ℕ) ⊆ S ∧
    (∀ p : ℕ, Nat.Prime p → ∀ x ∈ L, p ∣ x → p ∈ S) ∧
    (∏ p ∈ S, (∏ i ∈ range d, ∏ j ∈ range (i+1),
      if mask.testBit (i*(i+1)/2+j) then h p (L.getD i 1) (L.getD j 1) else 1)) = 1

def H2 : Prop :=
  let v := fun p a : ℕ => a.factorization p
  let u := fun p a : ℕ => a / p^(v p a)
  let h := fun p a b : ℕ =>
    if p=2 then qrSign (u p a) (u p b) * jacobiSym 2 (u p a)^(v p b) *
      jacobiSym 2 (u p b)^(v p a)
    else jacobiSym (-1) p^(v p a * v p b) * jacobiSym (u p a) p^(v p b) *
      jacobiSym (u p b) p^(v p a)
  let data : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800,
     0,0x37fda79,0x20404048180810090081018120202041249,0),
    (0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400,
     1,0x13f9279,0x40000000000020000000002004,0)]
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  ∀ n m : ℕ, n+7 ≤ m → F (m+4) = 4*F (n+4) →
  ∀ p : ℕ, Nat.Prime p →
    (p≤5 → v p (lcmInterval n 7) = v p (lcmInterval m 7)) →
  let X := n+4
  let Y := m+4
  let L : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  ∀ t ∈ data, (∏ i ∈ range 48, ∏ j ∈ range (i+1),
    if t.1.testBit (i*(i+1)/2+j) then h p (L.getD i 1) (L.getD j 1) else 1) =
      (-1)^(if p=2 then t.2.1 else if p=3 then
        t.2.2.1 / 2^((X%9*12+Y%9)%27)%2 else if p=5 then
        t.2.2.2.1 / 2^((X%25*50+Y%25)%140)%2 else if p=7 then t.2.2.2.2 else 0)

def H3 : Prop :=
  let v := fun p a : ℕ => a.factorization p
  let u := fun p a : ℕ => a / p^(v p a)
  let h := fun p a b : ℕ =>
    if p=2 then qrSign (u p a) (u p b) * jacobiSym 2 (u p a)^(v p b) *
      jacobiSym 2 (u p b)^(v p a)
    else jacobiSym (-1) p^(v p a * v p b) * jacobiSym (u p a) p^(v p b) *
      jacobiSym (u p b) p^(v p a)
  let data : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (0xc600306018080009c013cd84111e47579c000002625500000000000002004b41108038643fa000907d2cc01008402c1000414e1400200872c00024810000000000000000002000c43700230124001681c002241040c0c02408290b84140ae2c20130400920009902228be028b4105c0124a8d00e101e049d091630d64b81c023025850f1760800,
     1,0x4116830,0x848f800068800168001144001f13100007,1),
    (0x8002e12c1400800a801eaa00000000000000004060b140000209071400000000000848000e000842000b00008038748d5200b1711aa0000000000004403f70002801f7a0008103cc002181324000c4372000c4370222406c049780b00f0cc000c0c02408214104102840820010410010000001028983148c0441c113389036881b00cb2036319180807e0212f9712c52c000,
     0,0x7fffe79,0x284038000a8810108081154001c0314100b,0)]
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  ∀ n m : ℕ, n+7 ≤ m → F (m+4) = 4*F (n+4) →
  ∀ p : ℕ, Nat.Prime p →
    (p≤5 → v p (lcmInterval n 7) = v p (lcmInterval m 7)) →
  let X := n+4
  let Y := m+4
  let L : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  ∀ t ∈ data, (∏ i ∈ range 48, ∏ j ∈ range (i+1),
    if t.1.testBit (i*(i+1)/2+j) then h p (L.getD i 1) (L.getD j 1) else 1) =
      (-1)^(if p=2 then t.2.1 else if p=3 then
        t.2.2.1 / 2^((X%9*12+Y%9)%27)%2 else if p=5 then
        t.2.2.2.1 / 2^((X%25*50+Y%25)%140)%2 else if p=7 then t.2.2.2.2 else 0)

theorem limit {n m : ℕ}
    (eq : (m+4)*((m+4)^2-1)*((m+4)^2-4)*((m+4)^2-9) =
      4*((n+4)*((n+4)^2-1)*((n+4)^2-4)*((n+4)^2-9))) : m ≤ 2*n := by
  by_contra bad
  have k : 2*n+5 ≤ m+4 := by omega
  have sq := Nat.pow_le_pow_left k 2
  have le := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul k (Nat.sub_le_sub_right sq 1))
    (Nat.sub_le_sub_right sq 4)) (Nat.sub_le_sub_right sq 9)
  rw [eq] at le
  have u : (2*n+5)^2 = 4*n^2+20*n+25 := by ring
  have w : (n+4)^2 = n^2+8*n+16 := by ring
  have s1 : (2*n+5)^2-1=4*n^2+20*n+24 := by omega
  have s4 : (2*n+5)^2-4=4*n^2+20*n+21 := by omega
  have s9 : (2*n+5)^2-9=4*n^2+20*n+16 := by omega
  have t1 : (n+4)^2-1=n^2+8*n+15 := by omega
  have t4 : (n+4)^2-4=n^2+8*n+12 := by omega
  have t9 : (n+4)^2-9=n^2+8*n+7 := by omega
  rw [s1,s4,s9,t1,t4,t9] at le
  ring_nf at le
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem lines {X Y : ℕ} (lo : X+7 ≤ Y) (hi : Y+4 ≤ 2*X) :
    ∀ x ∈ ([2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2] : List ℕ), 0 < x := by
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true]
  repeat' first | apply And.intro | omega

theorem balance (hf : H1) (L : List ℕ) (pos : ∀ x ∈ L, 0 < x)
    (mask a b c e : ℕ)
    (local_sign :
    let v := fun p a : ℕ => a.factorization p
    let u := fun p a : ℕ => a / p^(v p a)
    let h := fun p a b : ℕ =>
      if p=2 then qrSign (u p a) (u p b) * jacobiSym 2 (u p a)^(v p b) *
        jacobiSym 2 (u p b)^(v p a)
      else jacobiSym (-1) p^(v p a * v p b) * jacobiSym (u p a) p^(v p b) *
        jacobiSym (u p b) p^(v p a)
    ∀ p : ℕ, Nat.Prime p → (∏ i ∈ range 48, ∏ j ∈ range (i+1),
      if mask.testBit (i*(i+1)/2+j) then h p (L.getD i 1) (L.getD j 1) else 1) =
      (-1 : ℤ)^(if p=2 then a else if p=3 then b else if p=5 then c else if p=7 then e else 0)) :
    (-1 : ℤ)^a * ((-1)^b * ((-1)^c * (-1)^e)) = 1 := by
  obtain ⟨S,pr,sub,_,total⟩ := hf L pos mask 48
  let f := fun p : ℕ => (-1 : ℤ) ^
    (if p=2 then a else if p=3 then b else if p=5 then c else if p=7 then e else 0)
  have all : ∏ p ∈ S, f p = 1 := by
    refine Eq.trans ?_ total
    exact Finset.prod_congr rfl (fun p hp => (local_sign p (pr p hp)).symm)
  have small : ∏ p ∈ ({2,3,5,7} : Finset ℕ), f p = 1 := by
    refine Eq.trans (Finset.prod_subset sub ?_) all
    intro p _ far
    simp only [mem_insert,mem_singleton,not_or] at far
    simp [f,far.1,far.2.1,far.2.2.1,far.2.2.2]
  simpa [f] using small

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem decode3 :
  let T3 : List (ℕ × ℕ × ℕ) := [
    (0,0,11),(0,3,11),(0,6,11),(1,1,12),(1,2,13),(1,7,11),
    (1,8,15),(2,1,9),(2,2,12),(2,7,15),(2,8,15),(3,0,11),
    (3,3,11),(3,6,11),(6,0,11),(6,3,11),(6,6,11),(7,1,15),
    (7,2,15),(7,7,8),(7,8,13),(8,1,15),(8,2,11),(8,7,9),
    (8,8,8)]
  ∀ z ∈ T3, z.2.2 < 16 ∧
    0x37fda79 / 2^((z.1*12+z.2.1)%27)%2 = z.2.2 / 1%2 ∧
    0x13f9279 / 2^((z.1*12+z.2.1)%27)%2 = z.2.2 / 2%2 ∧
    0x4116830 / 2^((z.1*12+z.2.1)%27)%2 = z.2.2 / 4%2 ∧
    0x7fffe79 / 2^((z.1*12+z.2.1)%27)%2 = z.2.2 / 8%2 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem decode5 :
  let T5 : List (ℕ × ℕ × ℕ) := [
    (0,0,13),(0,1,12),(0,24,12),(1,0,12),(1,1,1),(1,24,0),
    (2,2,6),(2,3,9),(2,22,5),(2,23,4),(3,2,9),(3,3,2),
    (3,22,4),(3,23,5),(4,15,12),(4,19,1),(4,21,0),(5,9,12),
    (5,11,12),(5,20,13),(6,15,12),(6,19,0),(6,21,1),(7,8,4),
    (7,18,9),(8,7,4),(8,17,9),(9,5,12),(9,14,1),(9,16,0),
    (10,15,13),(10,19,12),(10,21,12),(11,5,12),(11,14,0),(11,16,1),
    (14,9,1),(14,11,0),(14,20,12),(15,4,12),(15,6,12),(15,10,13),
    (16,9,0),(16,11,1),(16,20,12),(17,8,9),(17,18,4),(18,7,9),
    (18,17,4),(19,4,1),(19,6,0),(19,10,12),(20,5,13),(20,14,12),
    (20,16,12),(21,4,0),(21,6,1),(21,10,12),(22,2,5),(22,3,4),
    (22,22,6),(22,23,9),(23,2,4),(23,3,5),(23,22,9),(23,23,2),
    (24,0,12),(24,1,0),(24,24,1)]
  ∀ z ∈ T5, z.2.2 < 16 ∧
    0x20404048180810090081018120202041249 / 2^((z.1*50+z.2.1)%140)%2 = z.2.2 / 1%2 ∧
    0x40000000000020000000002004 / 2^((z.1*50+z.2.1)%140)%2 = z.2.2 / 2%2 ∧
    0x848f800068800168001144001f13100007 / 2^((z.1*50+z.2.1)%140)%2 = z.2.2 / 4%2 ∧
    0x284038000a8810108081154001c0314100b / 2^((z.1*50+z.2.1)%140)%2 = z.2.2 / 8%2 := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem four_bits : ∀ a b : Fin 16,
    (-1 : ℤ)^0 * ((-1)^(a.val/1%2) * ((-1)^(b.val/1%2) * (-1)^0)) = 1 →
    (-1 : ℤ)^1 * ((-1)^(a.val/2%2) * ((-1)^(b.val/2%2) * (-1)^0)) = 1 →
    (-1 : ℤ)^1 * ((-1)^(a.val/4%2) * ((-1)^(b.val/4%2) * (-1)^1)) = 1 →
    (-1 : ℤ)^0 * ((-1)^(a.val/8%2) * ((-1)^(b.val/8%2) * (-1)^0)) = 1 →
    Nat.xor a.val b.val = 2 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3.H2 := by
  intro hf firstRows lastRows n m gap lc eq a b ha hb
  let X := n+4
  let Y := m+4
  let L : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  have lim := limit (n:=n) (m:=m) eq
  have pos : ∀ x ∈ L, 0 < x := lines (X:=X) (Y:=Y) (by unfold X Y;omega) (by unfold X Y;omega)
  obtain ⟨a16,a0,a1,a2,a3⟩ := decode3 ((n+4)%9,(m+4)%9,a) ha
  obtain ⟨b16,b0,b1,b2,b3⟩ := decode5 ((n+4)%25,(m+4)%25,b) hb
  change 0x37fda79 / 2^((X%9*12+Y%9)%27)%2 = a / 1%2 at a0
  change 0x20404048180810090081018120202041249 / 2^((X%25*50+Y%25)%140)%2 = b / 1%2 at b0
  change 0x13f9279 / 2^((X%9*12+Y%9)%27)%2 = a / 2%2 at a1
  change 0x40000000000020000000002004 / 2^((X%25*50+Y%25)%140)%2 = b / 2%2 at b1
  change 0x4116830 / 2^((X%9*12+Y%9)%27)%2 = a / 4%2 at a2
  change 0x848f800068800168001144001f13100007 / 2^((X%25*50+Y%25)%140)%2 = b / 4%2 at b2
  change 0x7fffe79 / 2^((X%9*12+Y%9)%27)%2 = a / 8%2 at a3
  change 0x284038000a8810108081154001c0314100b / 2^((X%25*50+Y%25)%140)%2 = b / 8%2 at b3
  refine four_bits ⟨a,a16⟩ ⟨b,b16⟩ ?_ ?_ ?_ ?_
  · change (-1 : ℤ)^0 * ((-1)^(a/1%2) * ((-1)^(b/1%2) * (-1)^0)) = 1
    rw [←a0,←b0]
    refine balance hf L pos 0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800 _ _ _ _ ?_
    intro v u h p hp
    exact firstRows n m gap eq p hp (fun _ => by rw [lc]) (0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800,
     0,0x37fda79,0x20404048180810090081018120202041249,0)
      (by simp)
  · change (-1 : ℤ)^1 * ((-1)^(a/2%2) * ((-1)^(b/2%2) * (-1)^0)) = 1
    rw [←a1,←b1]
    refine balance hf L pos 0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400 _ _ _ _ ?_
    intro v u h p hp
    exact firstRows n m gap eq p hp (fun _ => by rw [lc]) (0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400,
     1,0x13f9279,0x40000000000020000000002004,0)
      (by simp)
  · change (-1 : ℤ)^1 * ((-1)^(a/4%2) * ((-1)^(b/4%2) * (-1)^1)) = 1
    rw [←a2,←b2]
    refine balance hf L pos 0xc600306018080009c013cd84111e47579c000002625500000000000002004b41108038643fa000907d2cc01008402c1000414e1400200872c00024810000000000000000002000c43700230124001681c002241040c0c02408290b84140ae2c20130400920009902228be028b4105c0124a8d00e101e049d091630d64b81c023025850f1760800 _ _ _ _ ?_
    intro v u h p hp
    exact lastRows n m gap eq p hp (fun _ => by rw [lc]) (0xc600306018080009c013cd84111e47579c000002625500000000000002004b41108038643fa000907d2cc01008402c1000414e1400200872c00024810000000000000000002000c43700230124001681c002241040c0c02408290b84140ae2c20130400920009902228be028b4105c0124a8d00e101e049d091630d64b81c023025850f1760800,
     1,0x4116830,0x848f800068800168001144001f13100007,1)
      (by simp)
  · change (-1 : ℤ)^0 * ((-1)^(a/8%2) * ((-1)^(b/8%2) * (-1)^0)) = 1
    rw [←a3,←b3]
    refine balance hf L pos 0x8002e12c1400800a801eaa00000000000000004060b140000209071400000000000848000e000842000b00008038748d5200b1711aa0000000000004403f70002801f7a0008103cc002181324000c4372000c4370222406c049780b00f0cc000c0c02408214104102840820010410010000001028983148c0441c113389036881b00cb2036319180807e0212f9712c52c000 _ _ _ _ ?_
    intro v u h p hp
    exact lastRows n m gap eq p hp (fun _ => by rw [lc]) (0x8002e12c1400800a801eaa00000000000000004060b140000209071400000000000848000e000842000b00008038748d5200b1711aa0000000000004403f70002801f7a0008103cc002181324000c4372000c4370222406c049780b00f0cc000c0c02408214104102840820010410010000001028983148c0441c113389036881b00cb2036319180807e0212f9712c52c000,
     0,0x7fffe79,0x284038000a8810108081154001c0314100b,0)
      (by simp)

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1
