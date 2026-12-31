import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3

-- Credit: @KoukiHama
/-!
The parent is a residual product equation. It no longer assumes equality
of the lcms, so its untagged centers require a separate step H2.

Write Z(t)=t^2-4, Q(t)=t(t^2-1)(t^2-9). Cancel the common divisor of
Z(x),Z(y) before reducing both equations Z(x)p=Z(y)q, Q(y)p=4Q(x)q.
A local row records (x mod d, y mod d, a, b) with [a:b]=[p:q] mod h
in the two disjoint normalized charts. For each row the same x,y must
pass both congruences. The triples of center residues are equivalent
to center pairs mod 3600 by CRT on 16,9,25.

H1 asks for the exact joint image and its liftability. The projected
counts are 944 and 498, whereas only 15120 combinations survive. Each
must admit arbitrarily large, simultaneous approximations at every
positive modulus D, with actual reduced directions, preservation of
the three lcm valuations, and strictly unequal integer lcms.
H3 is the global exclusion task within these persistent classes.
The quantifier order in H1 does not give an integral point.

For the folded ratio compare T. Julsgaard, Lemma 10.3 of
https://aixiv.online/pdf/2612.03214v1 and the fixed-modulus discussion
in T-Julsgaard/Erdos677 at a81ae3e2cba9c05200dad6be2e576f235a57fd03.
The center tables come from the current ratio-four branch.
-/
namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1
open Finset

def H1 : Prop :=
  let Z := fun x : ℕ => x^2-4
  let Q := fun x : ℕ => x*(x^2-1)*(x^2-9)
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  let tagged := fun (u v a b c d : ℕ) =>
    (u,v)∈[(0,1),(0,3),(0,13),(0,15),(8,5),(8,7),(8,9),(8,11)] ∧
    (((a,b)∈[(0,0),(0,3),(0,6),(1,7),(3,0),(3,3),(3,6),(6,0),(6,3),(6,6),(8,2)] ∧
      (c,d)∈[(2,3),(3,2),(7,18),(8,17),(17,8),(18,7),(22,23),(23,22)]) ∨
     ((a,b)∈[(1,8),(2,7),(2,8),(7,1),(7,2),(8,1)] ∧
      (c,d)∈[(0,0),(5,20),(10,15),(15,10),(20,5)]))
  let V := ℕ×ℕ×ℕ×ℕ
  let T := V×V×V
  let test := fun (P d h : ℕ) (w:V) =>
    let a := w.2.2.1
    let b := w.2.2.2
    ((a<h ∧ b=1) ∨ (a=1 ∧ b<h ∧ b%P=0)) ∧
      ∃ x y : ℕ, 4≤x ∧ 4≤y ∧ x%d=w.1 ∧ y%d=w.2.1 ∧
        Z x*a ≡ Z y*b [MOD h] ∧ Q y*a ≡ 4*Q x*b [MOD h]
  let ok := fun (k:T) =>
    tagged k.1.1 k.1.2.1 k.2.1.1 k.2.1.2.1 k.2.2.1 k.2.2.2.1 ∧
      test 2 16 128 k.1 ∧ test 3 9 9 k.2.1 ∧ test 5 25 125 k.2.2
  let hit := fun (d h x y p q : ℕ) (w:V) =>
    w.1=x%d ∧ w.2.1=y%d ∧ p*w.2.2.2 ≡ w.2.2.1*q [MOD h]
  let all := fun (x y p q : ℕ) (k:T) =>
    hit 16 128 x y p q k.1 ∧ hit 9 9 x y p q k.2.1 ∧
      hit 25 125 x y p q k.2.2
  let L := fun n => lcmInterval n 7
  let live := fun (k:T) =>
    ∀ D B : ℕ, 0<D → ∃ n m p q g : ℕ, B≤n ∧ n+7≤ m ∧ m≤2*n ∧
      Nat.gcd q p=1 ∧ Z (n+4)=g*q ∧ Z (m+4)=g*p ∧ all (n+4) (m+4) p q k ∧
      F (m+4) ≡ 4*F (n+4) [MOD D] ∧ Q (m+4)*p ≡ 4*Q (n+4)*q [MOD D] ∧
      (∀ r∈[2,3,5], (L n).factorization r = (L m).factorization r) ∧
      L n ≡ L m [MOD D] ∧ L n < L m
  let ctr := fun (w:V) => (w.1,w.2.1)
  let dir := fun (w:V) => w.2.2
  ∃ K : Finset T, K.card=15120 ∧
    (K.image (fun k => (ctr k.1,ctr k.2.1,ctr k.2.2))).card=944 ∧
    (K.image (fun k => (dir k.1,dir k.2.1,dir k.2.2))).card=498 ∧
    (∀ k, k∈K ↔ ok k) ∧ (∀ k∈K, live k) ∧
    ∀ x y p q : ℕ, 4≤x → 4≤y → Nat.gcd q p=1 → Z x*p=Z y*q → Q y*p=4*Q x*q →
      tagged (x%16) (y%16) (x%9) (y%9) (x%25) (y%25) →
      ∃ k∈K, all x y p q k

def H2 : Prop :=
  let Z := fun x : ℕ => x^2-4
  let Q := fun x : ℕ => x*(x^2-1)*(x^2-9)
  let tagged := fun (u v a b c d : ℕ) =>
    (u,v) ∈ [(0,1),(0,3),(0,13),(0,15),(8,5),(8,7),(8,9),(8,11)] ∧
    (((a,b) ∈ [(0,0),(0,3),(0,6),(1,7),(3,0),(3,3),(3,6),(6,0),(6,3),(6,6),(8,2)] ∧
      (c,d) ∈ [(2,3),(3,2),(7,18),(8,17),(17,8),(18,7),(22,23),(23,22)]) ∨
     ((a,b) ∈ [(1,8),(2,7),(2,8),(7,1),(7,2),(8,1)] ∧
      (c,d) ∈ [(0,0),(5,20),(10,15),(15,10),(20,5)]))
  ∀ x y p q : ℕ, 4≤x → x+7≤y → Nat.gcd q p=1 → Z x*p=Z y*q → Q y*p=4*Q x*q →
    x%8=0 → y%2=1 → (x+y)%5=0 →
    ((q%128=(44*p)%128 ∨ q%128=(76*p)%128) ∧
       (((p%9=q%9 ∨ p%3=0) ∧
         (p%5=0 ∨ q%5=0 ∨ p%25=(6*q)%25 ∨ p%25=(16*q)%25)) ∨
        (p%3≠0 ∧ p%125=q%125))) →
    ¬ tagged (x%16) (y%16) (x%9) (y%9) (x%25) (y%25) → x ≤ 2^251840000 + 4

def H3 : Prop :=
  let Z := fun x : ℕ => x^2-4
  let Q := fun x : ℕ => x*(x^2-1)*(x^2-9)
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  let tagged := fun (u v a b c d : ℕ) =>
    (u,v)∈[(0,1),(0,3),(0,13),(0,15),(8,5),(8,7),(8,9),(8,11)] ∧
    (((a,b)∈[(0,0),(0,3),(0,6),(1,7),(3,0),(3,3),(3,6),(6,0),(6,3),(6,6),(8,2)] ∧
      (c,d)∈[(2,3),(3,2),(7,18),(8,17),(17,8),(18,7),(22,23),(23,22)]) ∨
     ((a,b)∈[(1,8),(2,7),(2,8),(7,1),(7,2),(8,1)] ∧
      (c,d)∈[(0,0),(5,20),(10,15),(15,10),(20,5)]))
  let V := ℕ×ℕ×ℕ×ℕ
  let T := V×V×V
  let test := fun (P d h : ℕ) (w:V) =>
    let a := w.2.2.1
    let b := w.2.2.2
    ((a<h ∧ b=1) ∨ (a=1 ∧ b<h ∧ b%P=0)) ∧
      ∃ x y : ℕ, 4≤x ∧ 4≤y ∧ x%d=w.1 ∧ y%d=w.2.1 ∧
        Z x*a ≡ Z y*b [MOD h] ∧ Q y*a ≡ 4*Q x*b [MOD h]
  let ok := fun (k:T) =>
    tagged k.1.1 k.1.2.1 k.2.1.1 k.2.1.2.1 k.2.2.1 k.2.2.2.1 ∧
      test 2 16 128 k.1 ∧ test 3 9 9 k.2.1 ∧ test 5 25 125 k.2.2
  let hit := fun (d h x y p q : ℕ) (w:V) =>
    w.1=x%d ∧ w.2.1=y%d ∧ p*w.2.2.2 ≡ w.2.2.1*q [MOD h]
  let all := fun (x y p q : ℕ) (k:T) =>
    hit 16 128 x y p q k.1 ∧ hit 9 9 x y p q k.2.1 ∧
      hit 25 125 x y p q k.2.2
  let L := fun n => lcmInterval n 7
  let live := fun (k:T) =>
    ∀ D B : ℕ, 0<D → ∃ n m p q g : ℕ, B≤n ∧ n+7≤ m ∧ m≤2*n ∧
      Nat.gcd q p=1 ∧ Z (n+4)=g*q ∧ Z (m+4)=g*p ∧ all (n+4) (m+4) p q k ∧
      F (m+4) ≡ 4*F (n+4) [MOD D] ∧ Q (m+4)*p ≡ 4*Q (n+4)*q [MOD D] ∧
      (∀ r∈[2,3,5], (L n).factorization r = (L m).factorization r) ∧
      L n ≡ L m [MOD D] ∧ L n < L m
  ∀ k, ok k → live k → ∀ x y p q : ℕ, 4≤x → x+7≤y →
    Nat.gcd q p=1 → Z x*p=Z y*q → Q y*p=4*Q x*q → all x y p q k → x ≤ 2^251840000 + 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3.H3 := by
  intro image off onRows n m high gap eq dx oy sy p q g cop z w cond
  obtain ⟨K,_,_,_,exactSet,lift,cover⟩ := image
  have le : 4≤n+4 := Nat.le_add_left _ _
  have le' : 4≤ m+4 := Nat.le_add_left _ _
  have gap' : n+4+7≤ m+4 := by rw [Nat.add_right_comm n];exact Nat.add_le_add_right gap _
  have pg : 0<g := by
    have h : 16 ≤ (n+4)^2 := Nat.pow_le_pow_left le 2
    exact Nat.pos_of_ne_zero (fun bad => by rw [bad,zero_mul] at z;exact (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 4<16) h)).ne' z)
  have ze : ((n+4)^2-4)*p=((m+4)^2-4)*q := by rw [z,w];ring
  have qe : (m+4)*((m+4)^2-1)*((m+4)^2-9)*p=
      4*((n+4)*((n+4)^2-1)*((n+4)^2-9))*q := by
    apply Nat.eq_of_mul_eq_mul_left pg
    calc
      _ = (m+4)*((m+4)^2-1)*((m+4)^2-4)*((m+4)^2-9) := by rw [w];ring
      _ = 4*((n+4)*((n+4)^2-1)*((n+4)^2-4)*((n+4)^2-9)) := eq
      _ = _ := by rw [z];ring
  let tagged := fun (u v a b c d : ℕ) =>
    (u,v) ∈ [(0,1),(0,3),(0,13),(0,15),(8,5),(8,7),(8,9),(8,11)] ∧
    (((a,b) ∈ [(0,0),(0,3),(0,6),(1,7),(3,0),(3,3),(3,6),(6,0),(6,3),(6,6),(8,2)] ∧
      (c,d) ∈ [(2,3),(3,2),(7,18),(8,17),(17,8),(18,7),(22,23),(23,22)]) ∨
     ((a,b) ∈ [(1,8),(2,7),(2,8),(7,1),(7,2),(8,1)] ∧
      (c,d) ∈ [(0,0),(5,20),(10,15),(15,10),(20,5)]))
  apply (Nat.not_le_of_lt (Nat.add_lt_add_right high 4))
  by_cases t : tagged ((n+4)%16) ((m+4)%16) ((n+4)%9) ((m+4)%9) ((n+4)%25) ((m+4)%25)
  · obtain ⟨k,hk,hit⟩ := cover (n+4) (m+4) p q le le' cop ze qe t
    exact onRows k ((exactSet k).mp hk) (lift k hk) (n+4) (m+4) p q le gap' cop ze qe hit
  · exact off (n+4) (m+4) p q le gap' cop ze qe dx oy sy cond t

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1
