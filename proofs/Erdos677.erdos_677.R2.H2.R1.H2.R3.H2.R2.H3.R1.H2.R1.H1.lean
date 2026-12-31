import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1

-- Credit: @KoukiHama

/-!
# A checked million-bit prefix for each of the twenty-two ratios

The root enclosure, matrix action and final error checks are adapted from
PR 416076. Here a block keeps both columns as integer pairs in radix 2^1060.
Before another step the denominator is below 2^1024. With the digit cap this
guarantees no carry between fields. The starting identity matrix requires a
bound on row sums for the first step. The two packed columns are finally
concatenated in radix 2^2120, and decoding recovers the matrix.

The search clips trial digits to a legal range. Neither the accuracy of a
trial quotient nor the amount of precision dropped in the recursion is an
assumption. Only the action of the resulting word and the last exact
inequalities enter the proof. All evaluations below are kernel decisions.
-/

namespace ShortScale

def chain (m : Nat → Nat → Nat) (x : Nat) : Nat :=
  let p := m x x
  let q := m p x
  let r := m p p
  m q r

def lower (R x y : Nat) : Nat := x*y/R
def upper (R x y : Nat) : Nat := x*y/R+1

theorem chain_lower {R : Nat} (hr : 0 < R) (x : Nat) :
    chain (lower R) x * R^7 ≤ x^7*R := by
  let P := fun n z : Nat => z*R^n ≤ x^n*R
  have step {i j u v : Nat} (l : P i u) (r : P j v) : P (i+j) (lower R u v) := by
    unfold P at *
    apply Nat.le_of_mul_le_mul_right _ hr
    calc
      _ = (u*v/R*R)*(R^i*R^j) := by unfold lower;rw [Nat.pow_add];grind
      _ ≤ (u*v)*(R^i*R^j) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = (u*R^i)*(v*R^j) := by grind
      _ ≤ (x^i*R)*(x^j*R) := Nat.mul_le_mul l r
      _ = _ := by rw [Nat.pow_add];grind
  have one : P 1 x := by unfold P; simp only [Nat.pow_one];exact Nat.le_refl _
  have two := step one one
  exact step (step two one) (step two two)

theorem chain_upper {R : Nat} (hr : 0 < R) (x : Nat) :
    x^7*R ≤ chain (upper R) x * R^7 := by
  let P := fun n z : Nat => x^n*R ≤ z*R^n
  have step {i j u v : Nat} (l : P i u) (r : P j v) : P (i+j) (upper R u v) := by
    unfold P at *
    have z : u*v ≤ (u*v/R+1)*R := by
      have e := Nat.div_add_mod (u*v) R
      have h := Nat.mod_lt (u*v) hr
      rw [Nat.succ_mul,Nat.mul_comm (u*v/R)]
      omega
    apply Nat.le_of_mul_le_mul_right _ hr
    calc
      _ = (x^i*R)*(x^j*R) := by rw [Nat.pow_add];grind
      _ ≤ (u*R^i)*(v*R^j) := Nat.mul_le_mul l r
      _ = (u*v)*(R^i*R^j) := by grind
      _ ≤ ((u*v/R+1)*R)*(R^i*R^j) := Nat.mul_le_mul_right _ z
      _ = _ := by unfold upper;rw [Nat.pow_add];grind
  have one : P 1 x := by unfold P; simp only [Nat.pow_one];exact Nat.le_refl _
  have two := step one one
  exact step (step two one) (step two two)
end ShortScale

namespace ShortScale

def bounds (a b t S B : Nat) : Bool :=
  let R := S*B
  Nat.ble (a*chain (upper R) (t*B)) (b*R) &&
  Nat.ble (b*R+1) (a*chain (lower R) ((t+1)*B))

theorem bounds_sound {a b t S B : Nat} (hs : 0 < S) (hb : 0 < B)
    (e : bounds a b t S B = true) : a*t^7 ≤ b*S^7 ∧ b*S^7 < a*(t+1)^7 := by
  let R := S*B
  have hr : 0 < R := Nat.mul_pos hs hb
  simp only [bounds,Bool.and_eq_true,Nat.ble_eq] at e
  obtain ⟨l,u⟩ := e
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos (n:=7) hb) hr)
    calc
      _ = a*((t*B)^7*R) := by rw [Nat.mul_pow];grind
      _ ≤ a*(chain (upper R) (t*B)*R^7) := Nat.mul_le_mul_left _ (chain_upper hr _)
      _ = (a*chain (upper R) (t*B))*R^7 := (Nat.mul_assoc _ _ _).symm
      _ ≤ b*R*R^7 := Nat.mul_le_mul_right (R^7) l
      _ = _ := by unfold R;rw [Nat.mul_pow];grind
  · have hu : b*R < a*chain (lower R) ((t+1)*B) := u
    apply Nat.lt_of_mul_lt_mul_right (a:=B^7*R)
    calc
      _ = b*R*R^7 := by unfold R;rw [Nat.mul_pow];grind
      _ < (a*chain (lower R) ((t+1)*B))*R^7 := Nat.mul_lt_mul_of_pos_right hu (Nat.pow_pos hr)
      _ = a*(chain (lower R) ((t+1)*B)*R^7) := Nat.mul_assoc _ _ _
      _ ≤ a*(((t+1)*B)^7*R) := Nat.mul_le_mul_left _ (chain_lower hr _)
      _ = _ := by rw [Nat.mul_pow];grind

theorem dyadic_bounds {a b t P G : Nat} (e : bounds a b t (1 <<< P) (1 <<< G) = true) :
    a*t^7 ≤ b*(2^P)^7 ∧ b*(2^P)^7 < a*(t+1)^7 := by
  rw [Nat.one_shiftLeft,Nat.one_shiftLeft] at e
  exact bounds_sound (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) e

end ShortScale

namespace ShortScale

-- Approximate the inverse seventh root. The subsequent bounds are the certificate.
def seed (n S : Nat) : Nat → Nat
  | 0 => S
  | i+1 => let q := seed n S i; (6*q+n/q^6)/7

def liftInv (a b j z : Nat) : Nat :=
  let p := (z*z) >>> j
  let q := (p*p) >>> j
  let r := (q*q) >>> j
  (8*a*z-b*r)/(7*a)

def recip (a b : Nat) : Nat → Nat → Nat
  | 0, j => seed ((a <<< (7*j))/b) (1 <<< j) 24
  | n+1, j =>
    if j ≤ 160 then seed ((a <<< (7*j))/b) (1 <<< j) 24
    else
      let k := (j+33)/2
      liftInv a b j ((recip a b n k) <<< (j-k))

def candidate (a b P : Nat) : Nat :=
  let j := P + 96
  (1 <<< (P+j))/recip a b 25 j

end ShortScale

namespace ShortBlocks

def step (k : Nat) (z : Nat × Nat) : Nat × Nat := (z.2,z.1+k*z.2)

def good (d : List Nat) : Prop := ∀ k ∈ d, 0 < k ∧ k+2 ≤ 2^28

def word (a b c d : Nat) : Prop :=
  ∃ w : List Nat, good w ∧ ∀ x y : Nat, w.foldr step (x,y) = (a*x+b*y,c*x+d*y)

theorem product {a b c d e f g h : Nat} (l : word a b c d) (r : word e f g h) :
    word (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  obtain ⟨u,hu,lu⟩ := l
  obtain ⟨v,hv,rv⟩ := r
  refine ⟨u++v,?_,?_⟩
  · intro k hk
    rw [List.mem_append] at hk
    exact hk.elim (hu k) (hv k)
  · intro x y
    rw [List.foldr_append,rv,lu]
    grind

theorem single {k : Nat} (hk : 0 < k) (lim : k+2 ≤ 2^28) : word 0 1 1 k := by
  refine ⟨[k],?_,?_⟩
  · intro a h
    simp only [List.mem_singleton] at h
    exact h.symm ▸ And.intro hk lim
  · intro x y; simp [step]

structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Quad.ok (m : Quad) : Prop := word m.a m.b m.c m.d

def mul (l r : Quad) : Quad :=
  ⟨l.a*r.a+l.b*r.c, l.a*r.b+l.b*r.d, l.c*r.a+l.d*r.c, l.c*r.b+l.d*r.d⟩

theorem mul_ok {l r : Quad} (hl : l.ok) (hr : r.ok) : (mul l r).ok :=
  product hl hr

def absDiff (x y : Nat) : Nat := (x-y)+(y-x)

-- Binary search on the bit length. Only natural shifts and comparisons are used.
def bits (n x : Nat) : Nat :=
  Nat.rec (motive:=fun _ => Nat → Nat)
    (fun _ => 0)
    (fun j f a =>
      let jump := 1 <<< (if Nat.ble 30 j then 30 else j)
      let b := a >>> jump
      if Nat.beq b 0 then f a else jump + f b) n x

theorem empty_ok : Quad.ok ⟨1,0,0,1⟩ := by
  refine ⟨[],?_,?_⟩
  · intro k hk;cases hk
  · intro x y; simp

def input (a b P : Nat) : Prop :=
  ∃ t u v r k : Nat, 2^P ≤ v^2 ∧ 0 < k ∧ k+2 ≤ 2^28 ∧
    (∃ ds : List Nat, (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 2^28) ∧
          (let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
           u = r*c.1 + (1+k*r)*c.2 ∧ v = 1*c.1+k*c.2)) ∧
    a*t^7 ≤ b*(2^P)^7 ∧ b*(2^P)^7 < a*(t+1)^7 ∧
    u*2^P ≤ v*t+v ∧ v*t ≤ u*2^P+v

def lastCheck (S t k : Nat) (m : Quad) : Bool :=
  let u := m.b+(1+k)*m.d
  let v := m.b+k*m.d
  Nat.ble S (v*v) && Nat.ble 1 k && Nat.ble (k+2) (2^28) &&
  Nat.ble (u*S) (v*t+v) && Nat.ble (v*t) (u*S+v)

theorem emit {a b P t k : Nat} {m : Quad} (ok : m.ok)
    (e : ShortScale.bounds a b t (1 <<< P) (1 <<< 64) = true)
    (endpt : lastCheck (1 <<< P) t k m = true) : input a b P := by
  have roots := ShortScale.dyadic_bounds e
  rw [Nat.one_shiftLeft] at endpt
  simp only [lastCheck,Bool.and_eq_true,Nat.ble_eq] at endpt
  rcases endpt with ⟨⟨⟨⟨q,hk⟩,km⟩,h₁⟩,h₂⟩
  let u := m.b+(1+k)*m.d
  let v := m.b+k*m.d
  refine ⟨t,u,v,1,k,?_,hk,km,?_,roots.1,roots.2,h₁,h₂⟩
  · rw [Nat.pow_two];exact q
  · obtain ⟨ds,hd,he⟩ := ok
    refine ⟨ds,hd,?_⟩
    change u=1*(ds.foldr step (0,1)).1 + (1+k*1)*(ds.foldr step (0,1)).2 ∧
      v=1*(ds.foldr step (0,1)).1+k*(ds.foldr step (0,1)).2
    rw [he]
    simp only [Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.one_mul]
    exact ⟨rfl,rfl⟩

def pairs : List (Nat × Nat) :=
  [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
   (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]

end ShortBlocks

open ShortBlocks ShortScale
namespace PackedSeven
def K : Nat := 1 <<< 1060
noncomputable def seg (n x y L c d : Nat) : Nat :=
  Nat.rec (motive:=fun _ => Nat → Nat → Nat → Nat → Nat)
    (fun _ _ c d => c + (d <<< 2120))
    (fun _ f x y c d =>
       Bool.rec (motive:=fun _ => Nat)
         (let k := Nat.succ (Nat.mod (Nat.sub (Nat.div y x) 1) 268435454)
          let y := Nat.mod y x
          let c := Nat.add c (Nat.mul k d)
          f y x d c)
         (c+ (d <<< 2120))
         (Nat.ble L d))
    n x y c d
def unpack (m : Nat) : Quad :=
  let r := m % (1 <<< 2120)
  let s := m >>> 2120
  ⟨r % K,s % K,r >>> 1060,s >>> 1060⟩
noncomputable def tree (budget n x y g : Nat) : Quad :=
  Nat.rec (motive:=fun _ => Nat → Nat → Nat → Quad)
    (fun _ _ _ => ⟨1,0,0,1⟩)
    (fun j prev X Y G =>
      let drop := bits (j+8) Y - (2*G+200)
      let U := X >>> drop
      let V := Y >>> drop
      if Nat.ble G 1024 then unpack (seg budget X Y ((1 <<< G) <<< 1060) 1 K)
      else
        let m := prev U V (G/2)
        let h := bits (j+6) m.d
        if Nat.ble G h then m else
        let XX := absDiff (m.d*U) (m.b*V)
        let YY := absDiff (m.a*V) (m.c*U)
        let r := prev XX YY (G-h)
        mul m r)
    n x y g

noncomputable def fast (a b P : Nat) : Bool :=
  let S := 1 <<< P
  let t := ShortScale.candidate a b P
  let V := t-S
  let k := S/V
  let m := tree 1544 (bits 5 P) (S%V) V (P/2+3)
  ShortScale.bounds a b t S (1 <<< 64) && lastCheck S t k m
def pack (a c : Nat) := a+c*K

theorem concat {a b k : Nat} (ha : a < k) :
    (a+b*k) % k = a ∧ (a+b*k) / k = b := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, Nat.add_mul_div_right _ _ pos,
      Nat.div_eq_of_lt ha, Nat.zero_add]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1800000 in
theorem decode {a b c d : Nat} (ha : a < K) (hb : b < K) (hc : c < K) :
    unpack (pack a c + (pack b d <<< 2120)) = ⟨a,b,c,d⟩ := by
  have powK : 2^1060 = K := (Nat.one_shiftLeft 1060).symm
  have powR : 2^2120 = K*K := by
    rw [←powK,←Nat.pow_add]
  have bound : pack a c < 2^2120 := by
    calc
      _ < K + c*K := Nat.add_lt_add_right ha _
      _ = (c+1)*K := by rw [Nat.succ_mul,Nat.add_comm]
      _ ≤ K*K := Nat.mul_le_mul_right _ hc
      _ = _ := powR.symm
  have r := concat (b:=pack b d) bound
  simp only [unpack,Nat.shiftLeft_eq,Nat.one_mul,Nat.shiftRight_eq_div_pow,
    r.1,r.2,powK]
  unfold pack
  rw [(concat (b:=c) ha).1,(concat (b:=d) hb).1,(concat (b:=c) ha).2,(concat (b:=d) hb).2]

theorem catRight (a b c d j : Nat) :
    pack (a+j*b) (c+j*d) = pack a c+j*(pack b d) := by
  unfold pack
  simp only [Nat.add_mul,Nat.mul_add, Nat.mul_assoc]
  omega

set_option maxHeartbeats 1800000 in
theorem control {a b c d j : Nat} (cd : c ≤ d) (db : d < 2^1024)
    (bd : b ≤ d) (row : a+b ≤ c+d)
    (jp : 0 < j) (lim : j+2 ≤ 2^28) :
    c+j*d < K ∧ a+j*b ≤ c+j*d ∧ d ≤ c+j*d ∧ b+(a+j*b) ≤ d+(c+j*d) := by
  have ad : a+j*b ≤ c+j*d := by
    have h := Nat.mul_le_mul_left (j-1) bd
    have e : (j-1).succ=j := Nat.sub_add_cancel jp
    have r₁ := Nat.succ_mul (j-1) b
    have r₂ := Nat.succ_mul (j-1) d
    rw [e] at r₁ r₂
    omega
  have ge : d ≤ j*d := by
    have t := Nat.mul_le_mul_right d jp
    rw [Nat.one_mul] at t
    exact t
  refine ⟨?_,ad, by omega,by omega⟩
  calc
    _ ≤ d+j*d := Nat.add_le_add_right cd _
    _ = (j+1)*d := by rw [Nat.succ_mul,Nat.add_comm]
    _ ≤ 2^28*d := Nat.mul_le_mul_right d (by omega)
    _ < 2^28*2^1024 := Nat.mul_lt_mul_of_pos_left db (by decide)
    _ ≤ K := by
      rw [←Nat.pow_add,K,Nat.one_shiftLeft]
      exact Nat.pow_le_pow_right (by decide) (by decide)

theorem seg_step (x y L c d n : Nat) :
    seg (n+1) x y L c d =
    Bool.rec (motive:=fun _ => Nat)
      (seg n (Nat.mod y x) x L d
        (Nat.add c (Nat.mul (Nat.succ (Nat.mod (Nat.sub (Nat.div y x) 1) 268435454)) d)))
      (c + (d <<< 2120)) (Nat.ble L d) := rfl

set_option maxHeartbeats 1800000 in
theorem seg_ok (n x y L a b c d : Nat) (hL : L ≤ 2^1024)
    (ok : word a b c d) (ha : a < K) (hd : d < K)
    (bd : b ≤ d) (cd : c ≤ d) (row : a+b ≤ c+d) :
    (unpack (seg n x y (L <<< 1060) (pack a c) (pack b d))).ok := by
  induction n generalizing x y a b c d with
  | zero =>
    change (unpack (pack a c + (pack b d <<< 2120))).ok
    rw [decode ha (Nat.lt_of_le_of_lt bd hd) (Nat.lt_of_le_of_lt cd hd)]
    exact ok
  | succ n ih =>
    let j := Nat.succ (Nat.mod (Nat.sub (Nat.div y x) 1) 268435454)
    rw [seg_step]
    cases hh : Nat.ble (L <<< 1060) (pack b d) with
    | true =>
      change (unpack (pack a c + (pack b d <<< 2120))).ok
      rw [decode ha (Nat.lt_of_le_of_lt bd hd) (Nat.lt_of_le_of_lt cd hd)]
      exact ok
    | false =>
      have db : d < L := by
        apply Nat.lt_of_not_ge
        intro op
        have sh : L <<< 1060 = L*K := by rw [Nat.shiftLeft_eq,K,Nat.one_shiftLeft]
        have t : L <<< 1060 ≤ pack b d := by
          rw [sh]
          exact Nat.le_trans (Nat.mul_le_mul_right _ op) (Nat.le_add_left _ _)
        have truth : Nat.ble (L <<< 1060) (pack b d) = true := by rw [Nat.ble_eq];exact t
        exact Bool.noConfusion (truth.symm.trans hh)
      have jp : 0 < j := Nat.succ_pos _
      have lim : j+2 ≤ 2^28 := by
        have h := Nat.mod_lt (Nat.sub (Nat.div y x) 1) (by decide : 0 < 268435454)
        have w : j ≤ 268435454 := h
        omega
      obtain ⟨ld,ab',cd',sum⟩ := control cd (Nat.lt_of_lt_of_le db hL) bd row jp lim
      have new := product ok (single jp lim)
      simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.mul_comm _ j] at new
      change (unpack (seg n (y%x) x (L <<< 1060) (pack b d) (pack a c+j*pack b d))).ok
      rw [←catRight]
      exact ih _ _ _ _ _ _ new (Nat.lt_of_le_of_lt bd hd) ld ab' cd' sum

set_option maxHeartbeats 1800000 in
theorem tree_ok (budget n x y g : Nat) : (tree budget n x y g).ok := by
  induction n generalizing x y g with
  | zero => exact empty_ok
  | succ n ih =>
    let w := bits (n+8) y - (2*g+200)
    let u := x >>> w
    let v := y >>> w
    let l := tree budget n u v (g/2)
    let h := bits (n+6) l.d
    let r := tree budget n (absDiff (l.d*u) (l.b*v)) (absDiff (l.a*v) (l.c*u)) (g-h)
    let z := unpack (seg budget x y ((1 <<< g) <<< 1060) 1 K)
    let o := if Nat.ble g 1024 then z else if Nat.ble g h then l else mul l r
    change o.ok
    unfold o
    split
    · rename_i small
      rw [Nat.ble_eq] at small
      have ht : 1 <<< g ≤ 2^1024 := by
        rw [Nat.one_shiftLeft];exact Nat.pow_le_pow_right (by decide) small
      have hk : 1 < K := by
        rw [K,Nat.one_shiftLeft]
        exact Nat.one_lt_pow (by decide) (by decide)
      have ready := seg_ok budget x y _ 1 0 0 1 ht empty_ok hk hk
        (by decide) (by decide) (by decide)
      simp only [pack,Nat.zero_mul,Nat.add_zero,Nat.one_mul,Nat.zero_add] at ready
      exact ready
    split
    · exact ih u v (g/2)
    · exact mul_ok (ih _ _ _) (ih _ _ _)

set_option maxHeartbeats 1800000 in
theorem fast_ok {a b P : Nat} (pass : fast a b P = true) : input a b P := by
  rw [fast,Bool.and_eq_true] at pass
  exact emit (tree_ok _ _ _ _ _) pass.1 pass.2
end PackedSeven

namespace PackedSeven
open ShortBlocks
-- Keeping the individual kernel decisions in the same declaration bounds
-- the number of simultaneous million-bit evaluations on parallel builders.
set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16000 in
theorem complete_1048576 : ∀ a b, (a,b) ∈ pairs → input a b 1048576 := by
  intro a b h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩
  · exact fast_ok (a:=1) (b:=2) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=1) (b:=3) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=1) (b:=4) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=1) (b:=5) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=1) (b:=6) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=1) (b:=10) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=1) (b:=12) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=1) (b:=15) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=1) (b:=20) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=1) (b:=30) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=1) (b:=60) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=2) (b:=3) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=2) (b:=5) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=2) (b:=15) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=3) (b:=4) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=3) (b:=5) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=3) (b:=10) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=3) (b:=20) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=4) (b:=5) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=4) (b:=15) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=5) (b:=6) (P:=1048576) (by decide +kernel)
  · exact fast_ok (a:=5) (b:=12) (P:=1048576) (by decide +kernel)
end PackedSeven

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1.H1 := by
  exact PackedSeven.complete_1048576
