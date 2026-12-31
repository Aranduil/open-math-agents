import OMAReductions.R_bb6_two_unused_counter_R1

-- Capacity argument for the gap map of #400332. Includes gap two,
-- which is meaningful in this total map even if the machine would stop.
namespace GapRoom
abbrev St := List ℕ × Bool × List Bool
def off := fun (i : ℕ) => List.replicate i false
def slide := fun (h : ℕ) (t : List ℕ) (a : Bool) (w : List Bool) =>
  (List.replicate (h%2) 0 ++ t, if h=2 then true else false,
    if h=2 then a::w else off (h/2-2) ++ true::a::w)
def sub := fun (n : ℕ) (x : List ℕ) => if x.isEmpty then [] else (x.headD 0 - n)::x.tail
def plain := fun (s j : ℕ) (t : List ℕ) (v : List Bool) (a b : Bool) =>
  ((if b then s+4 else if a then s+5 else s+3)::t, if b then a else !a,
    if b then off j ++ true::v else if a then off (j-1) ++ [true] else off j ++ [true])
def move := fun (z : List ℕ × Bool × List Bool) =>
  let i := (z.1.takeWhile (· == 4)).length
  let x := z.1.dropWhile (· == 4)
  let a := z.2.1
  let w := z.2.2
  let j := (w.takeWhile id).length
  let y := w.dropWhile id
  if x.headD 5 = 0 then slide (5*i+2) (sub 1 x.tail) a w
  else if x.headD 5 = 3 then slide (5*i+4) x.tail a w
  else plain (5*i) j (sub 5 x) y.tail a (!y.isEmpty)

def seed : St := ([],true,[true])
def n4 (x : List ℕ) := (x.takeWhile (· == 4)).length
def rem4 (x : List ℕ) := x.dropWhile (· == 4)
def OK (z : St) := (rem4 z.1).headD 5 = 0 → (rem4 z.1).tail.headD 5 ≠ 0

def val : List Bool → ℕ
  | [] => 0
  | b::w => 2*val w + b.toNat
def cap (w : List Bool) := 2^w.length
def Count (w : List Bool) (m d : ℕ) := val w = m ∧ m+d = cap w ∧ 0<m ∧ 0<d
def NP (v : ℕ) := ∀ k : ℕ, v ≠ 2^k

inductive Reg : List ℕ → ℕ → Prop
  | nil : Reg [] 0
  | cons (k : ℕ) {t n} : Reg t n → Reg ((5*k+4)::t) (2^k*(2*n+1))

-- The pending digit is at scale u and p contains all lower regular bits.
-- s=true denotes a zero gap, s=false denotes a gap of three.
inductive Wait (t : List ℕ) : Bool → List ℕ → ℕ → ℕ → Prop
  | zero (k : ℕ) : Wait t true ((5*k)::t) (2^k) 0
  | three (k : ℕ) : Wait t false ((5*k+3)::t) (2^k) 0
  | two (k : ℕ) : Wait t true ((5*k+2)::t) (2^(k+1)) 0
  | cons (k : ℕ) {s x u p} : Wait t s x u p →
      Wait t s ((5*k+4)::x) (2^k*(2*u)) (2^k*(2*p+1))

def Good (z : St) : Prop :=
  ∃ m d, Count z.2.2 m d ∧
    ((∃ n, Reg z.1 n ∧ n < m ∧ (z.2.1 = true → NP (m-n))) ∨
     ∃ t y s u p, Reg t y ∧ Wait t s z.1 u p ∧ (s=true → 2≤u) ∧
       y≤m ∧ u≤d+p ∧ u+y≤d+p+1)

def Next (z : St) := Good z ∨ (OK z ∧ z.1.headD 5 = 0 ∧ Good (move z))

theorem regHead {x n} (h : Reg x n) : 4 ≤ x.headD 5 := by
  cases h
  · decide
  · simp [List.headD]

theorem regCut {x n} (h : Reg x n) :
    ∃ y, Reg (sub 5 (rem4 x)) y ∧ n+1 = 2^(n4 x)*(2*y+1) ∧ 5 ≤ (rem4 x).headD 5 := by
  induction h with
  | nil => exact ⟨0,.nil,rfl,by decide⟩
  | @cons k t n h ih =>
    cases k with
    | zero =>
      obtain ⟨y,g,e,a⟩ := ih
      refine ⟨y,g,?_,a⟩
      change 2^0*(2*n+1)+1 = 2^(n4 t+1)*(2*y+1)
      rw [pow_succ]
      linear_combination 2*e
    | succ k =>
      have e : (5*(k+1)+4 == 4) = false := by simp
      refine ⟨2^k*(2*n+1),?_,?_,?_⟩
      · have a : sub 5 (rem4 ((5*(k+1)+4)::t)) = (5*k+4)::t := by
          simp [sub,rem4,List.dropWhile,e,List.headD]; omega
        rw [a]; exact Reg.cons k h
      · simp [n4,List.takeWhile,e,pow_succ]; ring
      · simp [rem4,List.dropWhile,e,List.headD]; omega

theorem waitLess {t s x u p} (h : Wait t s x u p) : p<u := by
  induction h with
  | cons k _ ih => exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  | _ => positivity

theorem waitCut {t s x u p} (h : Wait t s x u p) :
    ∃ U P, Wait t s (rem4 x) U P ∧ u = 2^(n4 x)*U ∧
      p+1 = 2^(n4 x)*(P+1) ∧ (rem4 x).headD 5 ≠ 4 := by
  induction h with
  | @cons k s x u p h ih =>
    cases k with
    | zero =>
      obtain ⟨U,P,g,e,f,a⟩ := ih
      refine ⟨U,P,g,?_,?_,a⟩
      · change 2^0*(2*u) = 2^(n4 x+1)*U
        rw [pow_succ,e]; ring
      · change 2^0*(2*p+1)+1 = 2^(n4 x+1)*(P+1)
        rw [pow_succ]
        linear_combination 2*f
    | succ k =>
      have a := Wait.cons (k+1) h
      have e : (5*(k+1)+4 == 4) = false := by simp
      simp only [rem4,n4,List.takeWhile,List.dropWhile,e]
      exact ⟨_,_,a,by simp,by simp,by simp [List.headD]⟩
  | zero k | three k | two k =>
    all_goals
      have z (g : ℕ) (hs : g ≠ 4) : (g==4)=false := by simpa using hs
      simp only [rem4,n4,List.takeWhile,List.dropWhile,z _ (by omega : 5*k ≠ 4),
        z _ (by omega : 5*k+3 ≠ 4),z _ (by omega : 5*k+2 ≠ 4)]
      first
      | exact ⟨_,_,Wait.zero k,by simp,by simp,by simp [List.headD]; omega⟩
      | exact ⟨_,_,Wait.three k,by simp,by simp,by simp [List.headD]⟩
      | exact ⟨_,_,Wait.two k,by simp,by simp,by simp [List.headD]; omega⟩

theorem expose {t s x U P} (h : Wait t s x U P) (g : x.headD 5 ≠ 4) :
    (U=1 ∧ P=0 ∧ x=(if s then 0 else 3)::t) ∨
    (x.headD 5 ≠ 0 ∧ x.headD 5 ≠ 3 ∧
      ∃ v r, Wait t s (sub 5 x) v r ∧ U=2*v ∧ P=2*r) := by
  cases h with
  | zero k =>
    cases k with
    | zero => exact .inl ⟨rfl,rfl,rfl⟩
    | succ k =>
      have e : sub 5 ((5*(k+1))::t) = (5*k)::t := by simp [sub,List.headD]; omega
      rw [e]
      exact .inr ⟨by simp [List.headD],by simp [List.headD]; omega,_,_,.zero k,by ring,rfl⟩
  | three k =>
    cases k with
    | zero => exact .inl ⟨rfl,rfl,rfl⟩
    | succ k =>
      have e : sub 5 ((5*(k+1)+3)::t) = (5*k+3)::t := by simp [sub,List.headD]; omega
      rw [e]
      exact .inr ⟨by simp [List.headD],by simp [List.headD],_,_,.three k,by ring,rfl⟩
  | two k =>
    cases k with
    | zero => exact .inr ⟨by simp [List.headD],by simp [List.headD],_,_,.zero 0,rfl,rfl⟩
    | succ k =>
      have e : sub 5 ((5*(k+1)+2)::t) = (5*k+2)::t := by simp [sub,List.headD]; omega
      rw [e]
      exact .inr ⟨by simp [List.headD],by simp [List.headD],_,_,.two k,by ring,rfl⟩
  | @cons k s x u p h =>
    cases k with
    | zero => exact False.elim (g rfl)
    | succ k =>
      have e : sub 5 ((5*(k+1)+4)::x) = (5*k+4)::x := by simp [sub,List.headD]; omega
      rw [e]
      exact .inr ⟨by simp [List.headD],by simp [List.headD],_,_,.cons k h,by ring,by ring⟩

def len1 (w : List Bool) := (w.takeWhile id).length
def rest (w : List Bool) := w.dropWhile id
def inc (w : List Bool) := off (len1 w) ++ true::(rest w).tail

theorem valLt (w : List Bool) : val w < cap w := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change 2*val w + b.toNat < 2^(w.length+1)
    rw [pow_succ]
    unfold cap at ih
    cases b <;> simp <;> omega

theorem carry (w : List Bool) :
    (rest w = [] ∧ len1 w = w.length ∧ val w+1=cap w) ∨
    (rest w ≠ [] ∧ val (inc w) = val w+1 ∧ cap (inc w) = cap w) := by
  induction w with
  | nil => exact .inl ⟨rfl,rfl,rfl⟩
  | cons b w ih =>
    cases b
    · right
      change false::w ≠ [] ∧ 2*val w + 1 = 2*val w + 0+1 ∧ cap (true::w) = cap (false::w)
      simp [cap]
    · rcases ih with ⟨e,f,g⟩|⟨e,f,g⟩
      · left
        refine ⟨e,congrArg Nat.succ f,?_⟩
        change 2*val w+1+1 = 2^(w.length+1)
        unfold cap at g
        rw [pow_succ]; omega
      · right
        refine ⟨e,?_,?_⟩
        · change 2*val (inc w)+0 = 2*val w+1+1
          omega
        · change 2^((inc w).length+1) = 2^(w.length+1)
          unfold cap at g
          rw [pow_succ,pow_succ,g]

theorem countInc {w m d} (c : Count w m d) (e : rest w ≠ []) :
    1<d ∧ Count (inc w) (m+1) (d-1) := by
  obtain ⟨r,h,l,p⟩ := c
  rcases carry w with h'|⟨_,f,g⟩
  · exact (e h'.1).elim
  have := valLt (inc w)
  unfold Count
  omega

theorem shifted (q : ℕ) (v : List Bool) :
    val (off q ++ v) = 2^q*val v ∧ cap (off q ++ v) = 2^q*cap v := by
  induction q with
  | zero => simp [off]
  | succ q ih =>
    change 2*val (off q ++ v)+0=2^(q+1)*val v ∧
      2^((off q ++ v).length+1)=2^(q+1)*cap v
    unfold cap at *
    rw [ih.1,pow_succ,pow_succ,ih.2]
    constructor <;> ring

theorem powWord (k : ℕ) : Count (off k ++ [true]) (2^k) (2^k) := by
  unfold Count
  rw [(shifted k _).1,(shifted k _).2]
  simp [cap,val,← two_mul,mul_comm]

theorem stepPlain {x : List ℕ} (a : Bool) (w : List Bool) (h : (rem4 x).headD 5 ≠ 0)
    (g : (rem4 x).headD 5 ≠ 3) :
    move (x,a,w) = plain (5*n4 x) (len1 w) (sub 5 (rem4 x)) (rest w).tail a
      (!(rest w).isEmpty) := if_neg h |>.trans (if_neg g)

theorem incPlain {x : List ℕ} (a : Bool) {w : List Bool} (h : (rem4 x).headD 5 ≠ 0)
    (g : (rem4 x).headD 5 ≠ 3) (e : rest w ≠ []) :
    move (x,a,w) = ((5*n4 x+4)::sub 5 (rem4 x),a,inc w) := by
  rw [stepPlain _ _ h g,show (!(rest w).isEmpty) = true by simpa using e]
  rfl

theorem room (k i y : ℕ) (h : 2^i*(2*y+1)<2^(k+1))
    (g : 2^i*(2*y+1) ≠ 2^k) :
    2^(i+1) ≤ 2^k ∧ 2^(i+1)+y ≤ 2^k+1 := by
  rw [pow_succ] at h
  have pos : 0 < 2^i := by positivity
  have e : 2^i < 2^k := by
    by_contra! bad
    by_cases v : y=0
    · subst y
      simp only [mul_zero,zero_add,mul_one] at g h
      have := (Nat.pow_lt_pow_iff_right (show 1 < (2:ℕ) by decide)).mp
        (show 2^k < 2^i by omega)
      have t := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show k+1 ≤ i by omega)
      rw [pow_succ] at t
      omega
    · have : 1 ≤ y := by omega
      nlinarith
  have ik := (Nat.pow_lt_pow_iff_right (show 1 < (2:ℕ) by decide)).mp e
  have p := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show i+1≤k by omega)
  refine ⟨p,?_⟩
  by_cases l : y≤1
  · omega
  rw [pow_succ]
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ y by omega)
  nlinarith [Nat.mul_le_mul_right z (show 1 ≤ 2^i by omega)]

theorem regular {x n a w m d} (h : Reg x n) (c : Count w m d)
    (lt : n<m) (np : a=true → NP (m-n)) :
    OK (x,a,w) ∧ Good (move (x,a,w)) := by
  obtain ⟨y,hy,en,hi⟩ := regCut h
  have h0 : (rem4 x).headD 5 ≠ 0 := by omega
  have h3 : (rem4 x).headD 5 ≠ 3 := by omega
  refine ⟨fun e => (h0 e).elim,?_⟩
  rcases carry w with ⟨e,j,top⟩|⟨e,_,_⟩
  · rw [stepPlain _ _ h0 h3,e,j]
    obtain ⟨v,cw,hm,hd⟩ := c
    have hn : 2^(n4 x)*(2*y+1) < 2^w.length := by unfold cap at *; omega
    cases a
    · change Good ((5*n4 x+3)::sub 5 (rem4 x),true,off w.length ++ [true])
      have lo : 2^(n4 x)+y ≤ 2^(n4 x)*(2*y+1) := by
        nlinarith [Nat.le_mul_of_pos_left y (show 0<2^(n4 x) by positivity)]
      have py : 0 < 2^(n4 x) := by positivity
      exact ⟨_,_,powWord _,.inr ⟨_,_,_,_,_,hy,.three _,by simp,by omega,by omega,by omega⟩⟩
    · change Good ((5*n4 x+5)::sub 5 (rem4 x),false,off (w.length-1) ++ [true])
      have hp : 0<w.length := by
        by_contra! g
        rw [Nat.eq_zero_of_le_zero g] at hn
        omega
      have ne : 2^(n4 x)*(2*y+1) ≠ 2^(w.length-1) := by
        intro he
        apply np rfl (w.length-1)
        have t : cap w = 2^(w.length-1)*2 := by
          rw [← pow_succ,Nat.sub_add_cancel hp]; rfl
        omega
      have u := room (w.length-1) (n4 x) y (by rw [Nat.sub_add_cancel hp]; exact hn) ne
      have h2 : 2 ≤ 2^(n4 x+1) := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide)
        (show 1 ≤ n4 x+1 by omega)
      rw [show 5*n4 x+5=5*(n4 x+1) by omega]
      exact ⟨_,_,powWord _,.inr ⟨_,_,_,_,_,hy,.zero _,fun _ => h2,by omega,by omega,by omega⟩⟩
  · rw [incPlain _ h0 h3 e]
    have hc := (countInc c e).2
    have r : Reg ((5*n4 x+4)::sub 5 (rem4 x)) (n+1) := by rw [en]; exact .cons _ hy
    exact ⟨_,_,hc,.inl ⟨_,r,by omega,fun ha => by simpa using np ha⟩⟩

theorem stepWait {x t y a w m d s u p} (h : Reg t y) (c : Count w m d)
    (b : s=true → 2≤u) (z : y≤m) (h1 : u≤d+p) (h2 : u+y≤d+p+1)
    (h0 : (rem4 x).headD 5 ≠ 0) (h3 : (rem4 x).headD 5 ≠ 3)
    {v r} (g : Wait t s (sub 5 (rem4 x)) v r)
    (eu : u = 2^(n4 x)*(2*v)) (ep : p+1 = 2^(n4 x)*(2*r+1)) :
    Good (move (x,a,w)) := by
  have hx : p+1 < u := by
    rw [ep,eu]
    exact Nat.mul_lt_mul_of_pos_left (by have := waitLess g; omega) (by positivity)
  have e : rest w ≠ [] := by
    intro e
    rcases carry w with h'|h'
    · have := c.1; have := c.2.1; omega
    exact h'.1 e
  rw [incPlain _ h0 h3 e]
  have hw : Wait t s ((5*n4 x+4)::sub 5 (rem4 x)) u (p+1) := by
    rw [eu,ep]
    exact .cons _ g
  have hc := (countInc c e).2
  exact ⟨_,_,hc,.inr ⟨_,_,_,_,_,h,hw,b,by omega,by omega,by omega⟩⟩

theorem oddNP (q n : ℕ) (h : 0<n) : NP (2^q*(2*n+1)) := by
  intro k eq
  have lt : 2^q < 2^k := by
    rw [← eq]
    exact lt_mul_of_one_lt_right (by positivity) (by omega)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp lt).le
  rw [hr,pow_add] at eq
  have e := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^q) eq
  cases r with
  | zero => simp at e; omega
  | succ r => rw [pow_succ] at e; omega

theorem expand (q : ℕ) (a : Bool) {w m d} (c : Count w m d) :
    ∃ M D, Count (off q ++ true::a::w) M D ∧ m < M ∧ d ≤ D ∧ NP (2*M) := by
  obtain ⟨e,g,l,r⟩ := c
  let b := 2*m+a.toNat
  let v := 4*d-1-2*a.toNat
  have hb : 0 < b := by unfold b; omega
  have hv : d ≤ v := by unfold v; cases a <;> simp <;> omega
  have eq : 2*b+1+v = cap (true::a::w) := by
    change _ = 2^(w.length+1+1)
    rw [pow_succ,pow_succ]
    unfold cap at g
    unfold v b
    cases a <;> simp <;> omega
  have lo : m < 2^q*(2*b+1) := by
    have : m < 2*b+1 := by unfold b; omega
    exact this.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have hi := hv.trans (Nat.le_mul_of_pos_left v (by positivity : 0 < 2^q))
  refine ⟨2^q*(2*b+1),2^q*v,⟨?_,?_,by omega,by omega⟩,lo,hi,?_⟩
  · rw [(shifted _ _).1]
    simp [val,e,b]
  · rw [(shifted _ _).2,← mul_add,eq]
  · rw [← mul_assoc,← pow_succ']
    exact oddNP _ b hb

theorem twice {w m d} (h : Count w m d) : Count (false::w) (2*m) (2*d) := by
  obtain ⟨e,g,p,l⟩ := h
  unfold Count cap
  unfold cap at g
  rw [List.length_cons,pow_succ]
  simp [val,e]
  omega

theorem subSmall (t : List ℕ) (y : ℕ) (h : Reg t y) (s : Bool) :
    (sub (if s then 1 else 0) t).headD 5 ≠ 0 := by
  cases h with
  | nil => cases s <;> decide
  | cons k h => cases s <;> simp [sub,List.headD]

theorem oneMark {t y w m d a} (h : Reg t y) (c : Count w m d)
    (l : y<m) (r : y≤d) (g : a=true → NP m) :
    Good (sub 1 t,a,w) := by
  refine ⟨m,d,c,?_⟩
  cases h with
  | nil => exact .inl ⟨0,.nil,l,by simpa using g⟩
  | @cons k t y h =>
    have e : sub 1 ((5*k+4)::t) = (5*k+3)::t := by simp [sub,List.headD]
    have py : 2^k+y ≤ 2^k*(2*y+1) := by
      nlinarith [Nat.le_mul_of_pos_left y (by positivity : 0 < 2^k)]
    rw [e]
    have ps : 0 < 2^k := by positivity
    exact .inr ⟨_,_,_,_,_,h,.three k,by simp,by omega,by omega,by omega⟩

theorem twoMark {t y w m d} (h : Reg t y) (c : Count w m d)
    (l : y<m) (r : y≤d) (g : NP (2*m)) :
    Good (sub 1 (sub 1 t),true,false::w) := by
  refine ⟨_,_,twice c,?_⟩
  cases h with
  | nil => exact .inl ⟨0,.nil,by omega,by simpa using g⟩
  | @cons k t y h =>
    have e : sub 1 (sub 1 ((5*k+4)::t)) = (5*k+2)::t := by simp [sub,List.headD]
    have py : 2^(k+1)+y ≤ 2*(2^k*(2*y+1)) := by
      rw [pow_succ]
      nlinarith [Nat.le_mul_of_pos_left y (by positivity : 0 < 2^k)]
    have ge : 2 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1≤k+1)
    rw [e]
    exact .inr ⟨_,_,_,_,_,h,.two k,fun _ => ge,by omega,by omega,by omega⟩

theorem transient {t w} (h : (t : List ℕ).headD 5 ≠ 0)
    (g : Good (sub 1 t,true,false::w)) : Next (0::t,false,w) :=
  by
    have e : move (0::t,false,w) = (sub 1 t,true,false::w) := by
      simp [move,List.takeWhile,List.dropWhile,List.headD,slide]
    exact .inr ⟨fun _ => h,rfl,by rwa [e]⟩

theorem slideGood (i : ℕ) (a s : Bool) {t y w m d} (h : Reg t y) (c : Count w m d)
    (l : y≤m) (r : y≤d) (ge : 4 ≤ i) :
    Next (slide i (if s then sub 1 t else t) a w) := by
  obtain ⟨M,D,u,p,q,g⟩ := expand (i/2-2) a c
  have lh := l.trans_lt p
  have rh := r.trans q
  unfold slide
  rw [if_neg (by omega : ¬i=2),if_neg (by omega : ¬i=2)]
  rcases (show i%2=0 ∨ i%2=1 by omega) with e|e <;> rw [e]
  · left
    cases s
    · exact ⟨_,_,u,.inl ⟨y,h,lh,by simp⟩⟩
    · exact oneMark h u lh rh (by simp)
  · cases s
    · exact transient (by have := regHead h; change t.headD 5 ≠ 0; omega)
        (oneMark h (twice u) (by omega) (by omega) (fun _ => g))
    · exact transient (subSmall t y h true) (twoMark h u lh rh g)

theorem arrive {x t y w m d} (s a : Bool) (h : Reg t y) (c : Count w m d)
    (l : y≤m) (r : y≤d) (e : rem4 x = (if s then 0 else 3)::t)
    (b : s=true → 2 ≤ 2^(n4 x)) :
    OK (x,a,w) ∧ Next (move (x,a,w)) := by
  have ht := regHead h
  constructor
  · change (rem4 x).headD 5 = 0 → (rem4 x).tail.headD 5 ≠ 0
    rw [e]
    intro _
    change t.headD 5 ≠ 0
    omega
  · cases s with
    | false =>
      have u : move (x,a,w) = slide (5*n4 x+4) t a w := by
        unfold move; dsimp only; unfold rem4 at e; unfold n4
        rw [e]; rfl
      rw [u]
      exact slideGood _ _ false h c l r (by omega)
    | true =>
      have hi : 0 < n4 x := by
        by_contra! bad
        have hb := b rfl
        rw [Nat.eq_zero_of_le_zero bad] at hb
        omega
      have u : move (x,a,w) = slide (5*n4 x+2) (sub 1 t) a w := by
        unfold move; dsimp only; unfold rem4 at e; unfold n4
        rw [e]; rfl
      rw [u]
      exact slideGood _ _ true h c l r (by omega)

theorem progress (z : St) (h : Good z) : OK z ∧ Next (move z) := by
  obtain ⟨x,a,w⟩ := z
  obtain ⟨m,d,c,h⟩ := h
  rcases h with ⟨n,g,l,np⟩|⟨t,y,s,u,p,g,q,b,lo,h1,h2⟩
  · have hu := regular g c l np
    exact ⟨hu.1,.inl hu.2⟩
  · change Wait t s x u p at q
    obtain ⟨U,P,f,eu,ep,hn⟩ := waitCut q
    rcases expose f hn with ⟨rfl,rfl,e⟩|⟨h0,h3,v,r,hh,rfl,rfl⟩
    · simp only [zero_add,mul_one] at eu ep
      rw [eu] at b
      exact arrive s a g c lo (by omega) e b
    · exact ⟨fun e => (h0 e).elim,.inl (stepWait g c b lo h1 h2 h0 h3 hh eu ep)⟩

theorem inductiveStep {z : St} (h : Next z) : OK z ∧ Next (move z) := by
  rcases h with h|⟨o,_,g⟩
  · exact progress z h
  · exact ⟨o,.inl g⟩

theorem init : Good (move^[4] seed) := by
  have e : move^[4] seed = ([],true,[false,true,true,false,true]) := by rfl
  rw [e]
  refine ⟨22,10,?_,.inl ⟨0,Reg.nil,by decide,fun _ => oddNP 1 5 (by decide)⟩⟩
  unfold Count
  decide

theorem active (k : ℕ) : Next (move^[4+k] seed) := by
  have h (j : ℕ) : Next (move^[4+j] seed) := by
    induction j with
    | zero => exact .inl init
    | succ j ih =>
      rw [← Nat.add_assoc,Function.iterate_succ_apply']
      exact (inductiveStep ih).2
  exact h k

theorem noOne (z : St) (hz : Next z) : (rem4 z.1).headD 5 ≠ 1 := by
  rcases hz with ⟨m,d,_,h⟩|⟨_,e,_⟩
  · rcases h with ⟨n,g,_⟩|⟨t,y,s,u,p,_,g,_⟩
    · have := regCut g
      obtain ⟨v,_,_,hv⟩ := this
      omega
    · obtain ⟨U,P,f,_⟩ := waitCut g
      generalize rem4 z.1 = x at f ⊢
      cases f <;> simp [List.headD]
  · cases e' : z.1 with
    | nil => simp [e',List.headD] at e
    | cons a x =>
      rw [e'] at e
      change a = 0 at e
      subst a
      simp [rem4,List.dropWhile,List.headD]

theorem forever (n : ℕ) : OK (move^[n] seed) ∧ (rem4 (move^[n] seed).1).headD 5 ≠ 1 := by
  by_cases e : n<4
  · interval_cases n <;> unfold OK <;> decide +kernel
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤n by omega)
  exact ⟨(inductiveStep (active k)).1,noOne _ (active k)⟩

end GapRoom

theorem OMA.solution : OMA.R_bb6_two_unused_counter_R1.H2 := by
  exact fun n => (GapRoom.forever n).1
