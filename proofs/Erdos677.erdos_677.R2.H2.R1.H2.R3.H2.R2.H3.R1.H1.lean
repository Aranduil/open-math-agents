import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1

-- Credit: @KoukiHama

/-!
# Finite continued fraction certificates for the seven-term center ratio

The kernel checks a lower and an upper enclosure of the scaled seventh
powers. A reciprocal iteration proposes the integer but does not establish
any inequality by itself.

Each continued fraction word acts on two natural numbers. A small block
with ordered entries and determinant of absolute value one is a word with
digits at most its lower-right entry. We also certify longer segments by
checking their individual factors and compose matrices by a balanced tree.
Dropping low bits, taking absolute differences and choosing a target length
only affect the proposed word. The final fraction must meet the exact
denominator and error tests, and the word must satisfy the digit condition.
No external results or numerical logs are trusted by these implications.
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

def rootCheck (a b P : Nat) : Bool :=
  bounds a b (candidate a b P) (1 <<< P) (1 <<< 64)

theorem rootCheck_sound {a b P : Nat} (h : rootCheck a b P = true) :
    ∃ t : Nat, a*t^7 ≤ b*(2^P)^7 ∧ b*(2^P)^7 < a*(t+1)^7 :=
  ⟨candidate a b P, dyadic_bounds (G:=64) h⟩

end ShortScale

namespace ShortBlocks

def step (k : Nat) (z : Nat × Nat) : Nat × Nat := (z.2,z.1+k*z.2)

def good (d : List Nat) : Prop := ∀ k ∈ d, 0 < k ∧ k+2 ≤ 2^28

def word (a b c d : Nat) : Prop :=
  ∃ w : List Nat, good w ∧ ∀ x y : Nat, w.foldr step (x,y) = (a*x+b*y,c*x+d*y)

def unitDet (a b c d : Nat) : Prop := a*d=b*c+1 ∨ b*c=a*d+1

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

theorem remainder {a b c d k i j : Nat}
    (det : unitDet a b c d) (ec : c=k*a+i) (ed : d=k*b+j) :
    unitDet i j a b := by
  unfold unitDet at *
  have e₁ : a*d=k*a*b+j*a := by rw [ed];grind
  have e₂ : b*c=k*a*b+i*b := by rw [ec];grind
  omega

theorem no_step {a b c d : Nat} (ha : 0 < a) (ab : a ≤ b)
    (ac : a ≤ c) (cd : c ≤ d) (bd : b ≤ d) (det : unitDet a b c d) :
    b < d := by
  by_cases h : b=d
  · subst d
    unfold unitDet at det
    rw [Nat.mul_comm a b] at det
    have r := Nat.mul_le_mul_left b ac
    by_cases eq : a=c
    · subst c;omega
    have big : 2 ≤ b := by omega
    have t := Nat.mul_le_mul_left b (by omega : a+1 ≤ c)
    rw [Nat.mul_succ] at t
    omega
  · omega

theorem order {i j a b : Nat} (ha : 0 < a) (ab : a ≤ b)
    (det : unitDet i j a b) (first : i < a ∨ j < b) : i ≤ a ∧ j ≤ b := by
  unfold unitDet at det
  constructor
  · by_cases h : i ≤ a
    · exact h
    have y : j < b := by omega
    have e := Nat.mul_le_mul_right b (by omega : a+1 ≤ i)
    have f := Nat.mul_le_mul_right a (by omega : j+1 ≤ b)
    rw [Nat.succ_mul] at e
    rw [Nat.succ_mul,Nat.mul_comm b a] at f
    omega
  · by_cases h : j ≤ b
    · exact h
    have y : i < a := by omega
    have e := Nat.mul_le_mul_right a (by omega : b+1 ≤ j)
    have f := Nat.mul_le_mul_right b (by omega : i+1 ≤ a)
    rw [Nat.succ_mul,Nat.mul_comm b a] at e
    rw [Nat.succ_mul] at f
    omega

end ShortBlocks

namespace ShortBlocks

theorem rows {a b c d k i j : Nat} (ha : 0 < a) (ab : a ≤ b)
    (cd : c ≤ d) (ec : c=k*a+i) (ed : d=k*b+j) (det : unitDet i j a b) :
    i ≤ j := by
  by_cases h : i ≤ j
  · exact h
  unfold unitDet at det
  have e := Nat.mul_le_mul_right b (by omega : j+1 ≤ i)
  rw [Nat.succ_mul] at e
  have f := Nat.mul_le_mul_left j ab
  have eq : a=b := by omega
  rw [eq] at ec
  omega

theorem block_aux {a b c d : Nat} (n : Nat) (cap : d ≤ n) (ab : a ≤ b) (ac : a ≤ c)
    (bd : b ≤ d) (cd : c ≤ d) (lim : d+2 ≤ 2^28) (det : unitDet a b c d) :
    word a b c d := by
  induction n generalizing a b c d with
  | zero =>
    unfold unitDet at det
    have az : a=0 := by omega
    have bz : b=0 := by omega
    rw [az,bz,Nat.zero_mul,Nat.zero_mul] at det
    omega
  | succ n ih =>
    by_cases az : a=0
    · subst a
      unfold unitDet at det
      rw [Nat.zero_mul] at det
      have h : b*c=1 := by omega
      have hb : 0 < b := by
        apply Nat.pos_of_ne_zero
        intro z
        rw [z,Nat.zero_mul] at h
        omega
      have hc : 0 < c := by
        apply Nat.pos_of_ne_zero
        intro z
        rw [z,Nat.mul_zero] at h
        omega
      have h₁ := Nat.mul_le_mul_left b hc
      have h₂ := Nat.mul_le_mul_right c hb
      rw [Nat.mul_one] at h₁
      rw [Nat.one_mul] at h₂
      have z : b=1 := by omega
      have w : c=1 := by omega
      rw [z,w]
      exact single (by omega) lim
    have ha : 0 < a := by omega
    have hb : 0 < b := by omega
    have hbd := no_step ha ab ac cd bd det
    let k := if c/a ≤ d/b then c/a else d/b
    have ka : k ≤ c/a := by unfold k;split <;> omega
    have kb : k ≤ d/b := by unfold k;split <;> omega
    have kp : 0 < k := by
      have ca := (Nat.le_div_iff_mul_le ha).mpr (show 1*a ≤ c by rw [Nat.one_mul];exact ac)
      have db := (Nat.le_div_iff_mul_le hb).mpr (show 1*b ≤ d by rw [Nat.one_mul];exact bd)
      unfold k;split <;> omega
    have h₁ := (Nat.le_div_iff_mul_le ha).mp ka
    have h₂ := (Nat.le_div_iff_mul_le hb).mp kb
    let i := c-k*a
    let j := d-k*b
    have ec : c=k*a+i := (Nat.add_sub_of_le h₁).symm
    have ed : d=k*b+j := (Nat.add_sub_of_le h₂).symm
    have small : i < a ∨ j < b := by
      by_cases h : c/a ≤ d/b
      · left
        have e : k=c/a := if_pos h
        rw [e,Nat.mul_comm] at ec
        have t := Nat.div_add_mod c a
        have u := Nat.mod_lt c ha
        omega
      · right
        have e : k=d/b := if_neg h
        rw [e,Nat.mul_comm] at ed
        have t := Nat.div_add_mod d b
        have u := Nat.mod_lt d hb
        omega
    have hdet := remainder det ec ed
    have ij := rows ha ab cd ec ed hdet
    have both := order ha ab hdet small
    have sub := ih (by omega : b ≤ n) ij both.1 both.2 ab (by omega) hdet
    have kl : k+2 ≤ 2^28 := by
      have h := Nat.mul_le_mul_left k hb
      rw [Nat.mul_one] at h
      omega
    have out := product (single kp kl) sub
    simp only [Nat.zero_mul,Nat.one_mul,Nat.zero_add] at out
    rw [Nat.add_comm i,Nat.add_comm j,← ec,← ed] at out
    exact out

theorem block {a b c d : Nat} (ab : a ≤ b) (ac : a ≤ c) (bd : b ≤ d) (cd : c ≤ d)
    (lim : d+2 ≤ 2^28) (det : unitDet a b c d) : word a b c d :=
  block_aux d (Nat.le_refl _) ab ac bd cd lim det

end ShortBlocks

namespace ShortBlocks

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

def bit (m : Quad) : Bool :=
  Nat.ble m.a m.b && Nat.ble m.a m.c && Nat.ble m.b m.d && Nat.ble m.c m.d &&
  Nat.ble (m.d+2) (2^28) &&
  (Nat.beq (m.a*m.d) (m.b*m.c+1) || Nat.beq (m.b*m.c) (m.a*m.d+1))

theorem bit_ok {m : Quad} (h : bit m = true) : m.ok := by
  simp only [bit,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  exact block h₁ h₂ h₃ h₄ h₅ h₆

-- The reducer is permitted to propose any matrix. Acceptance is based only on
-- its entries, and the final two integer error tests, never on its heuristic.
def short : Nat → Nat → Nat → Nat → Quad → Quad
  | 0,_,_,_,m => m
  | n+1,x,y,L,m =>
    if Nat.ble L m.d then m else
    let k := y/x
    short n (y%x) x L ⟨m.b,m.a+k*m.b,m.d,m.c+k*m.d⟩

def absDiff (x y : Nat) : Nat := (x-y)+(y-x)

-- Binary search on the bit length. Only natural shifts and comparisons are used.
def bits (n x : Nat) : Nat :=
  Nat.rec (motive:=fun _ => Nat → Nat)
    (fun _ => 0)
    (fun j f a =>
      let jump := 1 <<< (if Nat.ble 30 j then 30 else j)
      let b := a >>> jump
      if Nat.beq b 0 then f a else jump + f b) n x

-- Sequential base case for a longer segment. Each factor is tested individually.
def segment : Nat → Nat → Nat → Nat → Quad → Quad × Bool
  | 0, _, _, _, m => (m,false)
  | n+1,x,y,L,m =>
    if Nat.ble L m.d then (m,true) else
    let k := y/x
    if Nat.ble 1 k && Nat.ble (k+2) (2^28) then
      segment n (y%x) x L ⟨m.b,m.a+k*m.b,m.d,m.c+k*m.d⟩
    else (m,false)

theorem segment_ok (n x y L : Nat) (m : Quad) (init : m.ok)
    (pass : (segment n x y L m).2 = true) : (segment n x y L m).1.ok := by
  induction n generalizing x y m with
  | zero => contradiction
  | succ n ih =>
    by_cases h : Nat.ble L m.d = true
    · rw [segment,if_pos h];exact init
    rw [segment,if_neg h] at pass ⊢
    dsimp only at pass ⊢
    split at pass
    · rename_i cond
      rw [if_pos cond]
      rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at cond
      have z := mul_ok (l:=m) (r:=⟨0,1,1,y/x⟩) init (single cond.1 cond.2)
      simp only [mul,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.mul_comm _ (y/x)] at z
      exact ih _ _ _ z pass
    · contradiction

theorem empty_ok : Quad.ok ⟨1,0,0,1⟩ := by
  refine ⟨[],?_,?_⟩
  · intro k hk;cases hk
  · intro x y; simp

def build (n x y g : Nat) : Quad × Bool :=
  Nat.rec (motive:=fun _ => Nat → Nat → Nat → Quad × Bool)
    (fun _ _ _ => (⟨0,0,0,0⟩,false))
    (fun j prev X Y G =>
      let drop := bits (j+8) Y - (2*G+112)
      let U := X >>> drop
      let V := Y >>> drop
      if Nat.ble G 512 then
        segment 1028 X Y (1 <<< G) ⟨1,0,0,1⟩
      else
        let l := prev U V (G/2)
        let m := l.1
        let h := bits (j+6) m.d
        if Nat.ble G h then l else
        let XX := absDiff (m.d*U) (m.b*V)
        let YY := absDiff (m.a*V) (m.c*U)
        let r := prev XX YY (G-h)
        (mul m r.1,l.2 && r.2))
    n x y g

theorem build_ok (n x y g : Nat) : (build n x y g).2 = true → (build n x y g).1.ok := by
  induction n generalizing x y g with
  | zero => intro h;contradiction
  | succ n ih =>
    let d := bits (n+8) y - (2*g+112)
    let u := x >>> d
    let v := y >>> d
    let l := build n u v (g/2)
    let m := l.1
    let h := bits (n+6) m.d
    let r := build n (absDiff (m.d*u) (m.b*v)) (absDiff (m.a*v) (m.c*u)) (g-h)
    let z := segment 1028 x y (1 <<< g) ⟨1,0,0,1⟩
    let o := if Nat.ble g 512 then z
             else if Nat.ble g h then l else (mul m r.1,l.2 && r.2)
    change o.2 = true → o.1.ok
    unfold o
    split
    · exact segment_ok _ _ _ _ _ empty_ok
    split
    · exact ih u v (g/2)
    · intro hh
      change (l.2 && r.2) = true at hh
      rw [Bool.and_eq_true] at hh
      exact mul_ok (ih _ _ _ hh.1) (ih _ _ _ hh.2)

end ShortBlocks

namespace ShortBlocks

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

def verify (a b P : Nat) : Bool :=
  let S := 1 <<< P
  let t := ShortScale.candidate a b P
  let V := t-S
  let k := S/V
  let m := build (bits 5 P) (S%V) V (P/2+3)
  ShortScale.bounds a b t S (1 <<< 64) && m.2 && lastCheck S t k m.1

theorem verify_ok {a b P : Nat} (h : verify a b P = true) : input a b P := by
  simp only [verify,Bool.and_eq_true] at h
  exact emit (build_ok _ _ _ _ h.1.2) h.1.1 h.2

end ShortBlocks

namespace ShortBlocks
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_1_2_65536 : input 1 2 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_1_3_65536 : input 1 3 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_1_4_65536 : input 1 4 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_1_5_65536 : input 1 5 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_1_6_65536 : input 1 6 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_1_10_65536 : input 1 10 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_1_12_65536 : input 1 12 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_1_15_65536 : input 1 15 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_1_20_65536 : input 1 20 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_1_30_65536 : input 1 30 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_1_60_65536 : input 1 60 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_2_3_65536 : input 2 3 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_2_5_65536 : input 2 5 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_2_15_65536 : input 2 15 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_3_4_65536 : input 3 4 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_3_5_65536 : input 3 5 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_3_10_65536 : input 3 10 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_3_20_65536 : input 3 20 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_4_5_65536 : input 4 5 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_4_15_65536 : input 4 15 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_5_6_65536 : input 5 6 65536 :=
  verify_ok (by decide +kernel)
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 10000 in
theorem exact_5_12_65536 : input 5 12 65536 :=
  verify_ok (by decide +kernel)
end ShortBlocks

namespace ShortBlocks

def pairs : List (Nat × Nat) :=
  [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
   (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]

theorem check_all {P : Nat} (v : ∀ a b, (a,b) ∈ pairs → verify a b P = true) :
    ∀ a b, (a,b) ∈ pairs → input a b P :=
  fun a b h => verify_ok (v a b h)

set_option maxHeartbeats 1500000 in
theorem complete_65536 : ∀ a b, (a,b) ∈ pairs → input a b 65536 := by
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
  · exact exact_1_2_65536
  · exact exact_1_3_65536
  · exact exact_1_4_65536
  · exact exact_1_5_65536
  · exact exact_1_6_65536
  · exact exact_1_10_65536
  · exact exact_1_12_65536
  · exact exact_1_15_65536
  · exact exact_1_20_65536
  · exact exact_1_30_65536
  · exact exact_1_60_65536
  · exact exact_2_3_65536
  · exact exact_2_5_65536
  · exact exact_2_15_65536
  · exact exact_3_4_65536
  · exact exact_3_5_65536
  · exact exact_3_10_65536
  · exact exact_3_20_65536
  · exact exact_4_5_65536
  · exact exact_4_15_65536
  · exact exact_5_6_65536
  · exact exact_5_12_65536


end ShortBlocks

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1.H1 := by
  exact ShortBlocks.complete_65536
