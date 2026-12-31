import OMAStatements.S_matroid_blocking_approximation_ratio
import Mathlib
-- Credit: @Qwert-ly

/-!
# Deterministic matroid blocking

The resampling argument compares both dates with the same schedule obtained
by erasing a single item. A four-stack program implements the resulting rule.
-/

open OMA.S_matroid_blocking_approximation_ratio
open scoped Classical
noncomputable section
namespace MB

/- A structured deterministic fragment of the four-stack language. The oracle
   sees stack b. Logical data consist of delimited words on a, with c and d
   as temporary reverse buffers. No hidden registers are used. -/
abbrev W := List Bool
abbrev Oracle := W → Bool

structure St where
  a : W
  b : W
  c : W
  d : W

structure Eye where
  a : Option Bool
  b : Option Bool
  c : Option Bool
  d : Option Bool
  yes : Bool

abbrev Move := Op × Op × Op × Op
def nop : Move := (.keep, .keep, .keep, .keep)

def see (o : Oracle) (s : St) : Eye :=
  ⟨s.a.head?, s.b.head?, s.c.head?, s.d.head?, o s.b⟩

def act (m : Move) (s : St) : St :=
  ⟨update m.1 s.a, update m.2.1 s.b, update m.2.2.1 s.c, update m.2.2.2 s.d⟩

inductive P where
  | one (f : Eye → Move)
  | seq (p q : P)
  | cond (f : Eye → Bool) (p q : P)
  | loop (f : Eye → Bool) (p : P)

inductive Go (o : Oracle) : P → St → St → ℕ → Prop where
  | one (f : Eye → Move) (s : St) : Go o (.one f) s (act (f (see o s)) s) 1
  | seq {p q : P} {s u v : St} {i j : ℕ} :
      Go o p s u i → Go o q u v j → Go o (.seq p q) s v (i+j)
  | left {f : Eye → Bool} {p q : P} {s u : St} {i : ℕ} :
      f (see o s) = true → Go o p s u i → Go o (.cond f p q) s u (1+i)
  | right {f : Eye → Bool} {p q : P} {s u : St} {i : ℕ} :
      f (see o s) = false → Go o q s u i → Go o (.cond f p q) s u (1+i)
  | stop {f : Eye → Bool} {p : P} {s : St} :
      f (see o s) = false → Go o (.loop f p) s s 1
  | more {f : Eye → Bool} {p : P} {s u v : St} {i j : ℕ} :
      f (see o s) = true → Go o p s u i → Go o (.loop f p) u v j →
      Go o (.loop f p) s v (1+i+j)

def lit (m : Move) := P.one fun _ => m
def pop := lit (.pop, .keep, .keep, .keep)
def put (z : Bool) := lit (.push z, .keep, .keep, .keep)
def emitBit (z : Bool) := P.seq (put z) (put true)

def wrap : W → W
  | [] => [false]
  | z :: l => true :: z :: wrap l

def duo (x y : W) := wrap x ++ y
def cell (x t : W) : St := ⟨duo x t, [], [], []⟩
def two (x y t : W) : St := cell x (duo y t)

@[simp] lemma wrap_len (x : W) : (wrap x).length = 2*x.length+1 := by
  induction x <;> simp_all [wrap]
  omega

@[simp] lemma duo_len (x y : W) : (duo x y).length = 2*x.length+1+y.length := by
  simp [duo]

def load (left right : Bool) := P.seq
  (.loop (fun e => e.a.getD false) (.seq pop
    (.one fun e =>
      let op := fun b : Bool => if b then Op.push (e.a.getD false) else Op.keep
      (.pop,.keep,op left,op right)))) pop
abbrev loadC := load true
abbrev loadD := load false true

def fromC := P.loop (fun e => e.c.isSome)
  (.seq (.one fun e => (.push (e.c.getD false),.keep,.pop,.keep)) (put true))
def fromD := P.loop (fun e => e.d.isSome)
  (.seq (.one fun e => (.push (e.d.getD false),.keep,.keep,.pop)) (put true))
def storeC := P.seq (put false) fromC
def storeD := P.seq (put false) fromD
def discard := P.loop (fun e => e.c.isSome) (lit (.keep,.keep,.pop,.keep))
def clearB := P.loop (fun e => e.b.isSome) (lit (.keep,.pop,.keep,.keep))
def queryC := P.loop (fun e => e.c.isSome)
  (.one fun e => (.keep,.push (e.c.getD false),.pop,.keep))
def initC := P.loop (fun e => e.a.isSome)
  (.one fun e => (.pop,.keep,.push (e.a.getD false),.keep))

variable (o : Oracle)

lemma gPop (z : Bool) (a b c d : W) :
    Go o pop ⟨z::a,b,c,d⟩ ⟨a,b,c,d⟩ 1 := Go.one _ _

lemma gPut (z : Bool) (a b c d : W) :
    Go o (put z) ⟨a,b,c,d⟩ ⟨z::a,b,c,d⟩ 1 := Go.one _ _

lemma transfer (l r : Bool) (x a b c d : W) :
    Go o (load l r) ⟨duo x a,b,c,d⟩
      ⟨a,b,if l then x.reverse ++ c else c, if r then x.reverse ++ d else d⟩
      (3*x.length+2) := by
  let op := fun (e : Eye) (z : Bool) => if z then Op.push (e.a.getD false) else Op.keep
  let m := fun e => (Op.pop,Op.keep,op e l,op e r)
  have h : Go o (.loop (fun e => e.a.getD false) (.seq pop (.one m))) ⟨duo x a,b,c,d⟩
      ⟨false::a,b,if l then x.reverse ++ c else c, if r then x.reverse ++ d else d⟩
      (3*x.length+1) := by
    induction x generalizing c d with
    | nil => cases l <;> cases r <;> exact Go.stop rfl
    | cons i x ih =>
      rw [show 3*(i::x).length+1 = 1+(1+1)+(3*x.length+1) by simp; omega]
      apply Go.more rfl ((gPop o true (i::duo x a) b c d).seq (Go.one m _))
      have u := ih (if l then i::c else c) (if r then i::d else d)
      cases l <;> cases r <;> simpa [m,op,see,act,update] using u
  exact h.seq (gPop o _ _ _ _ _)

lemma gFromC (c y a b d : W) :
    Go o fromC ⟨duo y a,b,c,d⟩ ⟨duo (c.reverse ++ y) a,b,[],d⟩ (3*c.length+1) := by
  induction c generalizing y with
  | nil => exact Go.stop rfl
  | cons i c ih =>
    rw [show 3*(i::c).length+1 = 1+(1+1)+(3*c.length+1) by simp; omega]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact Go.more rfl ((Go.one _ _).seq (gPut o true (i::duo y a) b c d)) (ih (i::y))

lemma gFromD (d y a b c : W) :
    Go o fromD ⟨duo y a,b,c,d⟩ ⟨duo (d.reverse ++ y) a,b,c,[]⟩ (3*d.length+1) := by
  induction d generalizing y with
  | nil => exact Go.stop rfl
  | cons i d ih =>
    rw [show 3*(i::d).length+1 = 1+(1+1)+(3*d.length+1) by simp; omega]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact Go.more rfl ((Go.one _ _).seq (gPut o true (i::duo y a) b c d)) (ih (i::y))

lemma gStoreC (x a b d : W) :
    Go o storeC ⟨a,b,x.reverse,d⟩ ⟨duo x a,b,[],d⟩ (1+(3*x.length+1)) := by
  apply Go.seq (gPut o false a b x.reverse d)
  simpa [duo,wrap] using gFromC o x.reverse [] a b d

lemma gStoreD (x a b c : W) :
    Go o storeD ⟨a,b,c,x.reverse⟩ ⟨duo x a,b,c,[]⟩ (1+(3*x.length+1)) := by
  apply Go.seq (gPut o false a b c x.reverse)
  simpa [duo,wrap] using gFromD o x.reverse [] a b c

lemma gDiscard (c a b d : W) :
    Go o discard ⟨a,b,c,d⟩ ⟨a,b,[],d⟩ (2*c.length+1) := by
  induction c with
  | nil => exact Go.stop rfl
  | cons i c ih =>
    rw [show 2*(i::c).length+1 = 1+1+(2*c.length+1) by simp; omega]
    exact Go.more rfl (Go.one _ _) ih

lemma gClearB (b a c d : W) :
    Go o clearB ⟨a,b,c,d⟩ ⟨a,[],c,d⟩ (2*b.length+1) := by
  induction b with
  | nil => exact Go.stop rfl
  | cons i b ih =>
    rw [show 2*(i::b).length+1 = 1+1+(2*b.length+1) by simp; omega]
    exact Go.more rfl (Go.one _ _) ih

lemma gQueryC (c a b d : W) :
    Go o queryC ⟨a,b,c,d⟩ ⟨a,c.reverse ++ b,[],d⟩ (2*c.length+1) := by
  induction c generalizing b with
  | nil => exact Go.stop rfl
  | cons i c ih =>
    rw [show 2*(i::c).length+1 = 1+1+(2*c.length+1) by simp; omega]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact Go.more rfl (Go.one _ _) (ih (i::b))

lemma gInitC (a b c d : W) :
    Go o initC ⟨a,b,c,d⟩ ⟨[],b,a.reverse ++ c,d⟩ (2*a.length+1) := by
  induction a generalizing c with
  | nil => exact Go.stop rfl
  | cons i a ih =>
    rw [show 2*(i::a).length+1 = 1+1+(2*a.length+1) by simp; omega]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact Go.more rfl (Go.one _ _) (ih (i::c))

def emptyBit (e : Eye) := e.a.getD false
def sink := P.seq (loadC false) discard
def dup := P.seq (loadC true) (.seq storeC storeD)
def flip2 := P.seq (loadC false) (.seq loadD (.seq storeC storeD))
def present := P.seq (loadC false) queryC
def consult := P.seq present (.seq (put false) (.seq
  (.one fun e => (.push e.yes,.keep,.keep,.keep)) (.seq (put true) clearB)))

lemma gTake (x a : W) :
    Go o (loadC false) ⟨duo x a,[],[],[]⟩ ⟨a,[],x.reverse,[]⟩ (3*x.length+2) := by
  simpa using transfer o true false x a [] [] []

lemma gSink (x t : W) :
    Go o sink (cell x t) ⟨t,[],[],[]⟩ (5*x.length+3) := by
  rw [show 5*x.length+3 = (3*x.length+2)+(2*x.reverse.length+1) by simp; omega]
  exact (gTake o x t).seq (gDiscard o _ _ _ _)

lemma gDup (x t : W) :
    Go o dup (cell x t) (two x x t) (9*x.length+6) := by
  have h : Go o (loadC true) (cell x t) ⟨t,[],x.reverse,x.reverse⟩ (3*x.length+2) := by
    simpa [cell] using transfer o true true x t [] [] []
  rw [show 9*x.length+6 = 3*x.length+2 + ((1+(3*x.length+1))+(1+(3*x.length+1))) by omega]
  exact h.seq ((gStoreC o x t [] x.reverse).seq (gStoreD o x _ [] []))

lemma gFlip (x y t : W) :
    Go o flip2 (two x y t) (two y x t) (6*x.length+6*y.length+8) := by
  have h : Go o loadD ⟨duo y t,[],x.reverse,[]⟩ ⟨t,[],x.reverse,y.reverse⟩
      (3*y.length+2) := by simpa using transfer o false true y t [] x.reverse []
  rw [show 6*x.length+6*y.length+8 = 3*x.length+2 +
    (3*y.length+2 + ((1+(3*x.length+1))+(1+(3*y.length+1)))) by omega]
  exact (gTake o x (duo y t)).seq (h.seq ((gStoreC o x t [] y.reverse).seq
    (gStoreD o y _ [] [])))

lemma gPresent (x t : W) :
    Go o present (cell x t) ⟨t,x,[],[]⟩ (5*x.length+3) := by
  rw [show 5*x.length+3 = 3*x.length+2 + (2*x.reverse.length+1) by simp; omega]
  apply Go.seq (gTake o x t)
  simpa using gQueryC o x.reverse t [] []

lemma gConsult (x t : W) :
    Go o consult (cell x t) (cell [o x] t) (7*x.length+7) := by
  rw [show 7*x.length+7 = 5*x.length+3+(1+(1+(1+(2*x.length+1)))) by omega]
  apply Go.seq (gPresent o x t)
  apply Go.seq (gPut o false t x [] [])
  exact (Go.one _ _).seq ((gPut o true (o x::false::t) x [] []).seq (gClearB o x _ _ _))

def nestLoop := P.loop (fun e => e.c.isSome)
  (.seq (.one fun e => (.push (e.c.getD false), .keep, .pop, .keep))
    (.seq (put true) (.seq (put true) (put true))))
def nest := P.seq (loadC false) (.seq (emitBit false) nestLoop)

lemma gNestLoop (x v y t : W) :
    Go o nestLoop ⟨duo (duo v y) t,[],x,[]⟩
      (cell (duo (x.reverse ++ v) y) t) (5*x.length+1) := by
  induction x generalizing v with
  | nil => exact Go.stop rfl
  | cons i x ih =>
    rw [show 5*(i::x).length+1 = 1+(1+(1+(1+1)))+(5*x.length+1) by simp; omega]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    let a := duo (duo v y) t
    exact Go.more rfl ((Go.one _ _).seq ((gPut o true (i::a) [] x []).seq
      ((gPut o true (true::i::a) [] x []).seq (gPut o true (true::true::i::a) [] x []))))
      (ih (i::v))

lemma gNest (x y t : W) :
    Go o nest (two x y t) (cell (duo x y) t) (8*x.length+5) := by
  rw [show 8*x.length+5 = 3*x.length+2+((1+1)+(5*x.reverse.length+1)) by simp; omega]
  apply Go.seq (gTake o x (duo y t))
  apply Go.seq ((gPut o false _ _ _ _).seq (gPut o true _ _ _ _))
  simpa [duo,wrap] using gNestLoop o x.reverse [] y t

def splitLoop := P.loop emptyBit (.seq pop (.seq pop (.seq
  (.one fun e => (.pop,.keep,.push (e.a.getD false),.keep)) pop)))
def splitWord := P.seq pop (.seq splitLoop (.seq pop storeC))

lemma gSplitLoop (x y t c : W) :
    Go o splitLoop ⟨(duo (duo x y) t).tail,[],c,[]⟩
      ⟨false::duo y t,[],x.reverse ++ c,[]⟩ (5*x.length+1) := by
  induction x generalizing c with
  | nil => exact Go.stop rfl
  | cons i x ih =>
    rw [show 5*(i::x).length+1 = 1+(1+(1+(1+1)))+(5*x.length+1) by simp; omega]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    let a := duo (duo x y) t
    have hg : Go o pop ⟨a,[],i::c,[]⟩ ⟨a.tail,[],i::c,[]⟩ 1 := by
      exact Go.one _ _
    exact Go.more rfl ((gPop o true (true::i::a) [] c []).seq
      ((gPop o true (i::a) [] c []).seq ((Go.one _ _).seq hg))) (ih (i::c))

lemma gSplit (x y t : W) :
    Go o splitWord (cell (duo x y) t) (two x y t) (8*x.length+5) := by
  rw [show 8*x.length+5 = 1+(5*x.length+1+(1+(1+(3*x.length+1)))) by omega]
  have h : Go o splitLoop ⟨(duo (duo x y) t).tail,[],[],[]⟩
      ⟨false::duo y t,[],x.reverse,[]⟩ (5*x.length+1) := by
    simpa using gSplitLoop o x y t []
  exact (Go.one _ _).seq (h.seq ((gPop o false _ _ _ _).seq (gStoreC o x _ _ _)))

/- Polynomial resources. A context ranges over arbitrary simultaneous inputs
   and oracles. Its index is only used by proofs, never by the finite control. -/
variable {ι κ : Type}

structure Budget (ι : Type) where
  val : ι → ℕ
  lb : ∀ i, 2 ≤ val i

def Small (b : Budget ι) (z : ι → ℕ) := ∃ k : ℕ, ∀ i, z i ≤ b.val i ^ k

def Budget.pull (b : Budget ι) (f : κ → ι) : Budget κ :=
  ⟨fun j => b.val (f j), fun j => b.lb (f j)⟩

variable {b : Budget ι} {x y z : ι → ℕ}

lemma Small.mono (hx : Small b x) (h : ∀ i, y i ≤ x i) : Small b y := by
  obtain ⟨k,hk⟩ := hx
  exact ⟨k, fun i => (h i).trans (hk i)⟩

lemma Small.pull (hx : Small b x) (f : κ → ι) :
    Small (b.pull f) fun j => x (f j) := by
  obtain ⟨k,hk⟩ := hx
  exact ⟨k, fun j => hk (f j)⟩

lemma Budget.power (b : Budget ι) (k : ℕ) : Small b fun i => b.val i ^ k :=
  ⟨k,fun _ => le_rfl⟩

lemma Budget.self (b : Budget ι) : Small b b.val :=
  ⟨1,fun i => by simp⟩

lemma Budget.konst (b : Budget ι) (k : ℕ) : Small b fun _ => k := by
  refine ⟨k,fun i => ?_⟩
  exact (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (b.lb i) k)

lemma Small.mul (hx : Small b x) (hy : Small b y) : Small b (fun i => x i * y i) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hy
  exact ⟨k+l,fun i => by rw [pow_add]; exact Nat.mul_le_mul (hk i) (hl i)⟩

lemma Small.add (hx : Small b x) (hy : Small b y) : Small b (fun i => x i + y i) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hy
  refine ((b.konst 2).mul (b.power (max k l))).mono fun i => ?_
  have hb := b.lb i
  have hz : 0 < b.val i := by omega
  have a := (hk i).trans (Nat.pow_le_pow_right hz (le_max_left k l))
  have d := (hl i).trans (Nat.pow_le_pow_right hz (le_max_right k l))
  omega

lemma Small.plus (hx : Small b x) (n : ℕ) : Small b fun i => x i+n :=
  hx.add (b.konst n)
lemma Small.times (hx : Small b x) (n : ℕ) : Small b fun i => n*x i :=
  (b.konst n).mul hx

structure Ctx (ι : Type) where
  o : ι → Oracle
  b : Budget ι
  src : ι → W
  hs : Small b fun i => (src i).length

def Ctx.pull (c : Ctx ι) (f : κ → ι) : Ctx κ :=
  ⟨fun j => c.o (f j), c.b.pull f, fun j => c.src (f j), c.hs.pull f⟩

def Within (o : Oracle) (p : P) (s u : St) (n : ℕ) :=
  ∃ t ≤ n, Go o p s u t

lemma Within.mono {p : P} {o : Oracle} {s u : St} {m n : ℕ}
    (h : Within o p s u m) (hm : m ≤ n) : Within o p s u n := by
  obtain ⟨t,ht,hg⟩ := h
  exact ⟨t,ht.trans hm,hg⟩

lemma Go.within {p : P} {o : Oracle} {s u : St} {m : ℕ}
    (h : Go o p s u m) : Within o p s u m := ⟨_,le_rfl,h⟩

lemma Within.seq {p q : P} {o : Oracle} {s v u : St} {m n : ℕ}
    (h : Within o p s v m) (g : Within o q v u n) : Within o (.seq p q) s u (m+n) := by
  obtain ⟨t,ht,ha⟩ := h
  obtain ⟨r,hr,hb⟩ := g
  exact ⟨_,Nat.add_le_add ht hr,ha.seq hb⟩

def Can (c : Ctx ι) (v : ι → W) :=
  ∃ (p : P) (k : ℕ), ∀ i t, Within (c.o i) p (cell (c.src i) t) (cell (v i) t) (c.b.val i ^ k)

variable {c : Ctx ι} {u v w : ι → W}

lemma build {p : P} (hs : Small c.b x)
    (h : ∀ i t, Within (c.o i) p (cell (c.src i) t) (cell (u i) t) (x i)) :
    Can c u := by
  obtain ⟨k,hk⟩ := hs
  exact ⟨p,k,fun i t => (h i t).mono (hk i)⟩

lemma Go.grow {o : Oracle} {p : P} {a d : St} {n : ℕ} (h : Go o p a d n) :
    d.a.length ≤ a.a.length+n := by
  induction h with
  | one f s => simp only [act]; cases (f (see o s)).1 <;> simp [update]; omega
  | _ => omega

lemma Can.bound (h : Can c u) : Small c.b fun i => (u i).length := by
  obtain ⟨p,k,hp⟩ := h
  refine (c.hs.add (c.b.power k)).mono fun i => ?_
  obtain ⟨t,ht,hh⟩ := hp i []
  have hg := hh.grow
  simp only [cell, duo_len] at hg
  omega

lemma Ctx.id (c : Ctx ι) : Can c c.src := by
  exact ⟨lit nop,0,fun _ _ => ⟨1,by simp,Go.one _ _⟩⟩

lemma Can.pull (h : Can c u) (f : κ → ι) :
    Can (c.pull f) fun j => u (f j) := by
  obtain ⟨p,k,hp⟩ := h
  exact ⟨p,k,fun j => hp (f j)⟩

lemma Can.post (h : Can c u) {q : P} (hs : Small c.b x)
    (g : ∀ i t, Go (c.o i) q (cell (u i) t) (cell (v i) t) (x i)) :
    Can c v := by
  obtain ⟨p,k,hp⟩ := h
  exact build ((c.b.power k).add hs) fun i t => (hp i t).seq (g i t).within

lemma Can.eq (h : Can c u) (he : ∀ i, u i = v i) : Can c v := funext he ▸ h

lemma Can.pair (hu : Can c u) (hv : Can c v) : Can c fun i => duo (u i) (v i) := by
  have a := hu.bound
  have b := hv.bound
  obtain ⟨p,k,hp⟩ := hu
  obtain ⟨q,l,hq⟩ := hv
  apply build (p := .seq dup (.seq q (.seq flip2 (.seq p nest))))
    (((c.hs.times 9).plus 6).add ((c.b.power l).add
      ((((b.times 6).add (c.hs.times 6)).plus 8).add ((c.b.power k).add ((a.times 8).plus 5)))))
  intro i t
  exact (gDup _ _ _).within.seq ((hq i _).seq ((gFlip _ _ _ _).within.seq
    ((hp i _).seq (gNest _ _ _ _).within)))

lemma Can.fst (h : Can c fun i => duo (u i) (v i)) : Can c u := by
  have a : Small c.b fun i => (u i).length :=
    h.bound.mono fun i => by simp only [duo_len]; omega
  have b : Small c.b fun i => (v i).length :=
    h.bound.mono fun i => by simp only [duo_len]; omega
  exact h.post (((a.times 8).plus 5).add
    ((((a.times 6).add (b.times 6)).plus 8).add ((b.times 5).plus 3))) fun i t =>
      (gSplit _ _ _ _).seq ((gFlip _ _ _ _).seq (gSink _ _ _))

lemma Can.snd (h : Can c fun i => duo (u i) (v i)) : Can c v := by
  have a : Small c.b fun i => (u i).length :=
    h.bound.mono fun i => by simp only [duo_len]; omega
  exact h.post (((a.times 8).plus 5).add ((a.times 5).plus 3)) fun i t =>
    (gSplit _ _ _ _).seq (gSink _ _ _)

lemma Can.cons (h : Can c u) (a : Bool) : Can c fun i => a :: u i := by
  exact h.post (q := emitBit a) (c.b.konst 2) fun i t =>
    (gPut _ a (duo (u i) t) [] [] []).seq (gPut _ true _ _ _ _)

lemma Ctx.nil (c : Ctx ι) : Can c (fun _ => []) := by
  exact build (p := .seq sink (put false)) (((c.hs.times 5).plus 3).plus 1)
    fun i t => ((gSink _ _ _).seq (gPut _ false t [] [] [])).within

lemma Ctx.const (c : Ctx ι) (a : W) : Can c (fun _ => a) := by
  induction a with
  | nil => exact c.nil
  | cons a _ ih => exact ih.cons a

lemma Can.ask (h : Can c u) : Can c fun i => [c.o i (u i)] :=
  h.post ((h.bound.times 7).plus 7) fun _ _ => gConsult _ _ _

def answer (b : Bool) := P.seq sink (.seq (put false) (emitBit b))

lemma gAnswer (o : Oracle) (x t : W) (b : Bool) :
    Go o (answer b) (cell x t) (cell [b] t) (5*x.length+3+3) :=
  (gSink _ _ _).seq ((gPut _ false t [] [] []).seq
    ((gPut _ b _ _ _ _).seq (gPut _ true _ _ _ _)))

lemma Can.nonempty (h : Can c u) : Can c fun i => [!(u i).isEmpty] := by
  apply h.post (q := .cond emptyBit (answer true) (answer false))
    ((c.b.konst 1).add (((h.bound.times 5).plus 3).plus 3))
  intro i t
  cases u i with
  | nil => exact Go.right rfl (gAnswer _ _ _ false)
  | cons a l => exact Go.left rfl (gAnswer _ _ _ true)

lemma Can.tail {a : ι → Bool} (h : Can c fun i => a i :: u i) : Can c u :=
  h.post (q := .seq pop pop) (c.b.konst 2) fun i t =>
    (gPop _ true (a i :: duo (u i) t) [] [] []).seq (gPop _ _ _ _ _ _)

lemma Can.head {a : ι → Bool} (h : Can c fun i => a i :: u i) :
    Can c fun i => [a i] := by
  have hb : Small c.b fun i => (u i).length := h.bound.mono fun _ => by simp
  apply h.post (q := .seq pop (.cond emptyBit (.seq pop (answer true))
    (.seq pop (answer false)))) ((c.b.konst 3).add (((hb.times 5).plus 3).plus 3))
  intro i t
  rw [show 3+(5*(u i).length+3+3) = 1+(1+(1+(5*(u i).length+3+3))) by omega]
  apply Go.seq (gPop _ true (a i::duo (u i) t) [] [] [])
  cases a i
  · exact Go.right rfl ((gPop _ false _ _ _ _).seq (gAnswer _ _ _ false))
  · exact Go.left rfl ((gPop _ true _ _ _ _).seq (gAnswer _ _ _ true))

def Ctx.sub (c : Ctx ι) (h : ι → Prop) : Ctx (Subtype h) := c.pull Subtype.val

lemma Can.sub (h : Can c u) (r : ι → Prop) :
    Can (c.sub r) (fun i => u i.val) := h.pull _

lemma splitCan {f : ι → Bool} (hf : Can c fun i => [f i])
    (hl : Can (c.sub fun i => f i = true) fun j => v j.val)
    (hr : Can (c.sub fun i => f i = false) fun j => v j.val) :
    Can c v := by
  obtain ⟨p,k,hp⟩ := hf
  obtain ⟨q,l,hq⟩ := hl
  obtain ⟨r,m,hr⟩ := hr
  let trim := fun s => P.seq pop (.seq pop s)
  apply build (p := .seq dup (.seq p (.seq pop (.cond emptyBit (trim q) (trim r)))))
    (((c.hs.times 9).plus 6).add ((c.b.power k).add
      ((c.b.konst 4).add ((c.b.power l).add (c.b.power m)))))
  intro i t
  apply (gDup _ _ _).within.seq
  apply (hp i _).seq
  let a := duo (c.src i) t
  dsimp only
  cases he : f i with
  | true =>
    obtain ⟨j,hj,hg⟩ := hq ⟨i,he⟩ t
    change j ≤ c.b.val i ^ l at hj
    refine ⟨_,?_,(gPop _ true (true::false::a) [] [] []).seq (Go.left (f := emptyBit) rfl
      ((gPop _ true (false::a) [] [] []).seq ((gPop _ false a [] [] []).seq hg)))⟩
    omega
  | false =>
    obtain ⟨j,hj,hg⟩ := hr ⟨i,he⟩ t
    change j ≤ c.b.val i ^ m at hj
    refine ⟨_,?_,(gPop _ true (false::false::a) [] [] []).seq (Go.right (f := emptyBit) rfl
      ((gPop _ false (false::a) [] [] []).seq ((gPop _ false a [] [] []).seq hg)))⟩
    omega

/- An inner computation may use the whole external input. Its resource
   parameter remains the external budget. This is important for nested loops. -/
variable {ι κ : Type} {c : Ctx ι} {d : Ctx κ} {f : κ → ι}

structure Ext (c : Ctx ι) (d : Ctx κ) (f : κ → ι) : Prop where
  orc : ∀ i, d.o i = c.o (f i)
  val : ∀ i, d.b.val i = c.b.val (f i)
  read : Can d fun i => c.src (f i)

lemma Can.lift {u : ι → W} (hu : Can c u) (e : Ext c d f) : Can d fun i => u (f i) := by
  obtain ⟨q,k,hq⟩ := hu
  obtain ⟨p,l,hp⟩ := e.read
  apply build (p := .seq p q) ((d.b.power l).add (d.b.power k))
  intro i t
  apply (hp i t).seq
  rw [e.val, e.orc]
  exact hq _ _

lemma Small.lift {x : ι → ℕ} (h : Small c.b x) (e : Ext c d f) :
    Small d.b fun i => x (f i) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun i => by rw [e.val]; exact hk _⟩

lemma Ctx.restrict (c : Ctx ι) (p : ι → Prop) : Ext c (c.sub p) Subtype.val :=
  ⟨fun _ => rfl,fun _ => rfl,(c.sub p).id⟩

lemma Ext.comp {ν : Type} {a : Ctx ν} {g : ν → κ} (e : Ext c d f) (h : Ext d a g) :
    Ext c a (fun i => f (g i)) :=
  ⟨fun i => (h.orc i).trans (e.orc _), fun i => (h.val i).trans (e.val _),e.read.lift h⟩

lemma Can.ite {p : ι → Bool} {x y : ι → W} (h : Can c fun i => [p i])
    (a : Can c x) (b : Can c y) : Can c fun i => if p i then x i else y i := by
  apply splitCan h
  · exact (a.sub _).eq fun i => by rw [if_pos i.property]
  · exact (b.sub _).eq fun i => by rw [if_neg (by simp [i.property])]

def Limited (b : Budget ι) (n : ι → ℕ) (x : ι → ℕ → W) :=
  ∃ k : ℕ, ∀ i j, j < n i → (x i j).length ≤ b.val i ^ k

lemma Small.limit {b : Budget ι} {n z : ι → ℕ} {x : ι → ℕ → W}
    (h : Small b z) (g : ∀ i j, j < n i → (x i j).length ≤ z i) : Limited b n x := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun i j hj => (g i j hj).trans (hk i)⟩

lemma Limited.fiber {b : Budget ι} {n : ι → ℕ} {x : ι → ℕ → W} (h : Limited b n x) :
    Small (b.pull (fun a : Σ i, Fin (n i) => a.1)) fun a => (x a.1 a.2).length := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun a => hk _ _ a.2.isLt⟩

lemma smallDuo {b : Budget ι} {x y : ι → W}
    (hx : Small b fun i => (x i).length) (hy : Small b fun i => (y i).length) :
    Small b fun i => (duo (x i) (y i)).length := by
  simp only [duo_len]
  exact ((hx.times 2).plus 1).add hy

def iterP (p : P) := P.seq nest (.seq p splitWord)

lemma loopWithin {o : Oracle} {p : P} {x y : ℕ → W} {n k : ℕ} (t : W)
    (nz : ∀ j, j < n → x j ≠ []) (ez : x n = [])
    (h : ∀ j, j < n → Within o p (two (x j) (y j) t)
      (two (x (j+1)) (y (j+1)) t) k) :
    Within o (.loop emptyBit p) (two (x 0) (y 0) t) (two [] (y n) t) (n*(1+k)+1) := by
  suffices ∀ m j : ℕ, j+m=n → Within o (.loop emptyBit p)
      (two (x j) (y j) t) (two [] (y n) t) (m*(1+k)+1) from this n 0 (by omega)
  intro m
  induction m with
  | zero =>
    intro j hj
    simp only [Nat.add_zero] at hj
    subst j
    rw [ez,zero_mul,zero_add]
    exact (Go.stop rfl).within
  | succ m ih =>
    intro j hj
    have hj' : j < n := by omega
    have htest : emptyBit (see o (two (x j) (y j) t)) = true := by
      cases he : x j with
      | nil => exact (nz j hj' he).elim
      | cons => rfl
    obtain ⟨s,hs,gs⟩ := h j hj'
    obtain ⟨r,hr,gr⟩ := ih (j+1) (by omega)
    exact ⟨_,by rw [Nat.succ_mul];omega,Go.more htest gs gr⟩

lemma Can.scan {n : ι → ℕ} {x y : ι → ℕ → W}
    (hx : Can c fun i => x i 0) (hy : Can c fun i => y i 0)
    (hn : Small c.b n) (bx : Limited c.b n x) (by' : Limited c.b n y)
    (nz : ∀ i j, j < n i → x i j ≠ []) (ez : ∀ i, x i (n i) = [])
    (step : ∀ {ν : Type} {a : Ctx ν} {g : ν → ι} (j : ν → ℕ), Ext c a g →
      (∀ r, j r < n (g r)) → Can a (fun r => x (g r) (j r)) →
      Can a (fun r => y (g r) (j r)) → Can a (fun r => x (g r) (j r + 1)) ∧
        Can a (fun r => y (g r) (j r + 1))) :
    Can c fun i => y i (n i) := by
  let J := Σ i, Fin (n i)
  let g : J → ι := Sigma.fst
  let j : J → ℕ := fun r => r.2
  let z := fun i l => duo (y i l) (c.src i)
  let a : Ctx J := ⟨fun r => c.o (g r), c.b.pull g,
    fun r => duo (x (g r) (j r)) (z (g r) (j r)),
    smallDuo bx.fiber (smallDuo by'.fiber (c.hs.pull g))⟩
  have hd : Can a (fun r => duo (x (g r) (j r)) (duo (y (g r) (j r)) (c.src (g r)))) :=
    a.id
  have e : Ext c a g := ⟨fun _ => rfl,fun _ => rfl,hd.snd.snd⟩
  obtain ⟨ha,hb⟩ := step j e (fun r => r.2.isLt) hd.fst hd.snd.fst
  obtain ⟨q,k,hq⟩ := ha.pair (hb.pair e.read)
  obtain ⟨l,hl⟩ := (((hd.fst.bound.times 8).plus 5).add
    ((a.b.power k).add ((ha.bound.times 8).plus 5)))
  have hstep (i : ι) (t : W) (u : ℕ) (hu : u < n i) :
      Within (c.o i) (iterP q) (two (x i u) (z i u) t)
        (two (x i (u+1)) (z i (u+1)) t) (c.b.val i ^ l) := by
    let r : J := ⟨i,⟨u,hu⟩⟩
    exact ((gNest (c.o i) (x i u) (z i u) t).within.seq ((hq r t).seq
      (gSplit (c.o i) (x i (u+1)) (z i (u+1)) t).within)).mono (hl r)
  obtain ⟨p,m,hp⟩ := hx.pair (hy.pair c.id)
  have hz : Can c (fun i => duo (y i (n i)) (c.src i)) := by
    apply build (p := .seq p (.seq splitWord (.seq (.loop emptyBit (iterP q)) pop)))
      ((c.b.power m).add (((hx.bound.times 8).plus 5).add
        ((hn.mul ((c.b.konst 1).add (c.b.power l))).plus 1 |>.plus 1)))
    intro i t
    exact (hp i t).seq ((gSplit _ _ _ _).within.seq
      ((loopWithin (x := x i) (y := z i) t (nz i) (ez i) (hstep i t)).seq
        (gPop _ false _ _ _ _).within))
  exact hz.fst

/- Data types and their representations on the stack. -/
class Wire (α : Type) where
  bits : α → W

export Wire (bits)
def sz {α : Type} [Wire α] (a : α) := (bits a).length

instance : Wire Bool := ⟨fun b => [b]⟩
instance : Wire ℕ := ⟨fun n => List.replicate n true⟩
instance {n : ℕ} : Wire (Fin n) := ⟨fun i => bits i.val⟩
instance {α β : Type} [Wire α] [Wire β] : Wire (α × β) :=
  ⟨fun p => duo (bits p.1) (bits p.2)⟩
instance {α : Type} [Wire α] : Wire (List α) :=
  ⟨fun l => l.flatMap (fun a => wrap (bits a))⟩

section
variable {α β : Type} [Wire α] [Wire β]

@[simp] lemma sz_bool (x : Bool) : sz x = 1 := rfl
@[simp] lemma sz_nat (n : ℕ) : sz n = n := List.length_replicate
@[simp] lemma sz_fin {n : ℕ} (i : Fin n) : sz i = i.val := sz_nat _
@[simp] lemma sz_pair (p : α × β) : sz p = 2*sz p.1 + 1 + sz p.2 :=
  duo_len _ _
@[simp] lemma sz_nil : sz ([] : List α) = 0 := rfl
@[simp] lemma sz_cons (a : α) (l : List α) : sz (a::l) = 2*sz a + 1 + sz l :=
  duo_len (bits a) (bits l)
@[simp] lemma sz_append (l r : List α) : sz (l++r) = sz l + sz r := by
  induction l <;> simp_all [add_assoc]
@[simp] lemma sz_rev (l : List α) : sz l.reverse = sz l := by
  induction l <;> simp_all
  omega

lemma sz_drop (l : List α) (i : ℕ) : sz (l.drop i) ≤ sz l := by
  have h := congrArg sz (List.take_append_drop i l)
  rw [sz_append] at h
  omega

lemma sz_take (l : List α) (i : ℕ) : sz (l.take i) ≤ sz l := by
  have h := congrArg sz (List.take_append_drop i l)
  rw [sz_append] at h
  omega

lemma len_le_sz (l : List α) : l.length ≤ sz l := by
  induction l <;> simp_all
  omega

lemma sz_of_mem {a : α} {l : List α} (ha : a ∈ l) : sz a ≤ sz l := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
  simp only [sz_append,sz_cons]
  omega

lemma sz_le {l : List α} {k : ℕ} (h : ∀ a ∈ l, sz a ≤ k) :
    sz l ≤ l.length * (2*k+1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun z hz => h z (by simp [hz])
    rw [sz_cons,List.length_cons,Nat.succ_mul l.length (2*k+1)]
    omega

@[simp] lemma sz_bools (l : List Bool) : sz l = 3*l.length := by
  induction l <;> simp_all
  omega

lemma bits_ne (a : α) (l : List α) : bits (a::l) ≠ [] := by
  intro h
  have he : sz (a::l) = 0 := by simp [sz,h]
  rw [sz_cons] at he
  omega
end

def Comp {ι : Type} (c : Ctx ι) {α : ι → Type} [∀ i, Wire (α i)] (x : ∀ i, α i) :=
  Can c fun i => bits (x i)

section
variable {ι κ : Type} {c : Ctx ι} {d : Ctx κ} {g : κ → ι}
variable {α β : ι → Type} [∀ i, Wire (α i)] [∀ i, Wire (β i)]
variable {x y : ∀ i, α i} {z : ∀ i, β i} {l : ∀ i, List (α i)}
variable {p q : ι → Bool} {m n : ι → ℕ}

lemma Comp.raw (h : Comp c x) : Can c fun i => bits (x i) := h

lemma Comp.size (h : Comp c x) : Small c.b fun i => sz (x i) := h.raw.bound

lemma Comp.small (h : Comp c n) : Small c.b n :=
  h.size.mono fun _ => le_of_eq (sz_nat _).symm

lemma Comp.lift (h : Comp c x) (e : Ext c d g) : Comp d fun r => x (g r) :=
  h.raw.lift e

lemma Comp.eq (h : Comp c x) (he : ∀ i, x i = y i) : Comp c y := funext he ▸ h

lemma Comp.asBits (h : Comp c p) : Can c fun i => [p i] := h

lemma Comp.pair (hx : Comp c x) (hz : Comp c z) : Comp c fun i => (x i,z i) :=
  hx.raw.pair hz.raw

lemma Comp.fst {a : ∀ i, α i × β i} (h : Comp c a) : Comp c fun i => (a i).1 := by
  have h' : Can c fun i => duo (bits (a i).1) (bits (a i).2) := h
  exact h'.fst

lemma Comp.snd {a : ∀ i, α i × β i} (h : Comp c a) : Comp c fun i => (a i).2 := by
  have h' : Can c fun i => duo (bits (a i).1) (bits (a i).2) := h
  exact h'.snd

lemma Comp.cons (hx : Comp c x) (hl : Comp c l) : Comp c fun i => x i :: l i :=
  hx.raw.pair hl.raw

lemma Comp.uncons (h : Comp c fun i => x i :: l i) : Comp c x ∧ Comp c l := by
  have h' : Can c fun i => duo (bits (x i)) (bits (l i)) := h
  exact ⟨h'.fst,h'.snd⟩

lemma compNil (c : Ctx ι) (α : ι → Type) [∀ i, Wire (α i)] :
    Comp c (fun i => ([] : List (α i))) := c.nil

lemma compConst (c : Ctx ι) {γ : Type} [Wire γ] (a : γ) :
    Comp c (fun _ => a) := c.const _

lemma compIf (h : Comp c p)
    (ht : ∀ {ν : Type} {a : Ctx ν} {f : ν → ι}, Ext c a f →
      (∀ j, p (f j) = true) → Comp a (fun j => x (f j)))
    (hf : ∀ {ν : Type} {a : Ctx ν} {f : ν → ι}, Ext c a f →
      (∀ j, p (f j) = false) → Comp a (fun j => x (f j))) : Comp c x :=
  splitCan h.asBits (ht (c.restrict _) fun j => j.property) (hf (c.restrict _) fun j => j.property)

lemma Comp.ite (h : Comp c p) (hx : Comp c x) (hy : Comp c y) :
    Comp c fun i => if p i then x i else y i :=
  (h.asBits.ite hx.raw hy.raw).eq fun i => by dsimp only; split <;> rfl

lemma Comp.bool (h : Comp c p) (f : Bool → Bool) : Comp c fun i => f (p i) :=
  (h.ite (compConst c (f true)) (compConst c (f false))).eq fun i => by cases p i <;> rfl

lemma Comp.bool₂ (h : Comp c p) (j : Comp c q) (f : Bool → Bool → Bool) :
    Comp c fun i => f (p i) (q i) :=
  (h.ite (j.bool (f true)) (j.bool (f false))).eq fun i => by cases p i <;> rfl

lemma Comp.succ (h : Comp c n) : Comp c fun i => n i + 1 := by
  exact (h.raw.cons true).eq fun i => rfl

lemma Comp.positive (h : Comp c n) : Comp c fun i => decide (0 < n i) := by
  exact h.raw.nonempty.eq fun i => by
    change [!(List.replicate (n i) true).isEmpty] = [decide (0 < n i)]
    cases n i <;> simp [List.replicate_succ]

lemma Comp.pred (h : Comp c n) : Comp c fun i => n i - 1 := by
  apply h.raw.post (q := .cond emptyBit (.seq pop pop) (.seq (lit nop) (lit nop)))
    (c.b.konst 3)
  intro i t
  change Go _ _ (cell (bits (n i)) t) (cell (bits (n i - 1)) t) 3
  cases n i with
  | zero => exact Go.right (i := 2) rfl ((Go.one _ _).seq (Go.one _ _))
  | succ n => exact Go.left (i := 2) rfl ((Go.one _ _).seq (Go.one _ _))

lemma Comp.existsHead (h : Comp c l) : Comp c fun i => !(l i).isEmpty := by
  apply h.raw.nonempty.eq
  intro i
  change [!(bits (l i)).isEmpty] = [!(l i).isEmpty]
  cases l i with
  | nil => rfl
  | cons x xs => simp [bits_ne x xs]

lemma Comp.tail (h : Comp c l) : Comp c fun i => (l i).tail := by
  apply compIf h.existsHead
  · intro ν a f e hn
    have hs (j) : l (f j) ≠ [] := by simpa using hn j
    have hh : Comp a fun j => (l (f j)).head (hs j) :: (l (f j)).tail :=
      (h.lift e).eq fun _ => by simp
    exact hh.uncons.2
  · intro ν a f e hn
    exact (h.lift e).eq fun j => by simp [show l (f j) = [] by simpa using hn j]
lemma Comp.head (h : Comp c l) (hn : ∀ i, l i ≠ []) :
    Comp c fun i => (l i).head (hn i) := by
  have hh : Comp c fun i => (l i).head (hn i) :: (l i).tail :=
    h.eq fun _ => by simp
  exact hh.uncons.1

variable {b : ι → ℕ}

lemma Comp.natLoop (hn : Comp c n) (s : ∀ i, ℕ → α i)
    (h0 : Comp c fun i => s i 0)
    (hb : Small c.b b) (bound : ∀ i j, j < n i → sz (s i j) ≤ b i)
    (step : ∀ {κ : Type} {d : Ctx κ} {f : κ → ι} (_ : Ext c d f)
      (j : κ → ℕ), (∀ r, j r < n (f r)) → Comp d (fun r => s (f r) (j r)) →
      Comp d (fun r => s (f r) (j r+1))) : Comp c fun i => s i (n i) := by
  apply Can.scan (n := n) (x := fun i j => bits (n i-j)) (y := fun i j => bits (s i j))
    hn.raw h0.raw hn.small (hn.small.limit fun i j _ => (sz_nat _).le.trans (Nat.sub_le _ _))
    (hb.limit bound)
  · intro i j hj
    change List.replicate (n i-j) true ≠ []
    simp [Nat.ne_of_gt (Nat.sub_pos_of_lt hj)]
  · intro i
    simp only [Nat.sub_self]
    rfl
  · intro κ d f j e hj hx hy
    have ht : Comp d fun r => n (f r) - j r := hx
    exact ⟨ht.pred.raw.eq fun r => by rw [Nat.sub_sub], step e j hj hy⟩

lemma Comp.listLoop (hl : Comp c l) (s : ∀ i, List (α i) → β i)
    (h0 : Comp c fun i => s i [])
    (hb : Small c.b b) (bound : ∀ i u v, u ++ v = l i → sz (s i u) ≤ b i)
    (step : ∀ {κ : Type} {d : Ctx κ} {f : κ → ι} (_ : Ext c d f)
      (u : ∀ j, List (α (f j))) (x : ∀ j, α (f j)) (v : ∀ j, List (α (f j))),
      (∀ j, u j ++ x j :: v j = l (f j)) → Comp d x → Comp d (fun j => s (f j) (u j)) →
      Comp d (fun j => s (f j) (u j ++ [x j]))) : Comp c fun i => s i (l i) := by
  let n := fun i => (l i).length
  let X := fun i j => bits ((l i).drop j)
  let Y := fun i j => bits (s i ((l i).take j))
  have hh : Can c (fun i => Y i (n i)) := by
    apply Can.scan (n := n) (x := X) (y := Y) (hl.raw.eq fun i => by simp [X])
      (h0.raw.eq fun i => by simp [Y]) (hl.size.mono fun i => len_le_sz _)
      (hl.size.limit fun i j _ => sz_drop _ _)
      (hb.limit fun i j _ => bound i _ _ (List.take_append_drop j (l i)))
    · intro i j hj
      unfold X
      rw [List.drop_eq_getElem_cons hj]
      exact bits_ne _ _
    · intro i
      simp [X,n]
      rfl
    · intro κ d f j e hj hx hy
      let u := fun r => (l (f r)).take (j r)
      let x := fun r => (l (f r))[j r]'(hj r)
      let v := fun r => (l (f r)).drop (j r + 1)
      have h : Comp d fun r => x r :: v r := by
        apply hx.eq
        intro r
        unfold X
        rw [List.drop_eq_getElem_cons (hj r)]
      have he (r) : u r ++ x r :: v r = l (f r) := by
        unfold u x v
        rw [← List.drop_eq_getElem_cons (hj r), List.take_append_drop]
      exact ⟨h.uncons.2, (step e u x v he h.uncons.1 hy).raw.eq
        fun r => by simp only [Y, u, x, List.take_succ_eq_append_getElem (hj r)]⟩
  exact hh.eq fun i => by simp [Y,n]

lemma Comp.length (hl : Comp c l) : Comp c fun i => (l i).length := by
  apply hl.listLoop (fun _ u => u.length) (compConst c 0) hl.size
  · intro i u v he
    rw [sz_nat,← he,sz_append]
    exact (len_le_sz u).trans (Nat.le_add_right _ _)
  · intro κ d f e u x v he hx hs
    exact hs.succ.eq fun _ => by simp

lemma Comp.reverse (hl : Comp c l) : Comp c fun i => (l i).reverse := by
  apply hl.listLoop (fun _ u => u.reverse) (compNil c α) hl.size
  · intro i u v he
    rw [sz_rev,← he,sz_append]
    omega
  · intro κ d f e u x v he hx hs
    exact (hx.cons hs).eq fun _ => by simp

lemma Comp.append {r : ∀ i, List (α i)} (hl : Comp c l) (hr : Comp c r) :
    Comp c fun i => l i ++ r i := by
  suffices Comp c (fun i => (l i).reverse.reverse ++ r i) from this.eq fun _ => by simp
  apply hl.reverse.listLoop (fun i u => u.reverse ++ r i) hr (hl.size.add hr.size)
  · intro i u v he
    have := congrArg sz he
    simp only [sz_append,sz_rev] at *
    omega
  · intro κ d f e u x v he hx hs
    exact (hx.cons hs).eq fun _ => by simp
lemma Comp.drop (hl : Comp c l) (hn : Comp c n) : Comp c fun i => (l i).drop (n i) := by
  apply hn.natLoop (fun i j => (l i).drop j) (hl.eq fun i => by simp)
    hl.size (fun i j _ => sz_drop _ _)
  intro κ d f e j hj hs
  exact hs.tail.eq fun _ => by simp [List.tail_drop]

lemma Comp.get (hl : Comp c l) (hn : Comp c n) (h : ∀ i, n i < (l i).length) :
    Comp c fun i => (l i)[n i]'(h i) := by
  have hh : Comp c fun i => (l i)[n i]'(h i) :: (l i).drop (n i+1) :=
    (hl.drop hn).eq fun i => List.drop_eq_getElem_cons (h i)
  exact hh.uncons.1

lemma Comp.add (hm : Comp c m) (hn : Comp c n) : Comp c fun i => m i + n i := by
  apply hn.natLoop (fun i j => m i + j) hm (hm.small.add hn.small)
  · intro i j hj
    rw [sz_nat]
    omega
  · intro κ d f e j hj hs
    exact hs.succ

lemma Comp.sub (hm : Comp c m) (hn : Comp c n) : Comp c fun i => m i - n i := by
  apply hn.natLoop (fun i j => m i - j) hm hm.small
  · intro i j hj
    rw [sz_nat]
    omega
  · intro κ d f e j hj hs
    exact hs.pred.eq fun _ => by omega

lemma Comp.mul (hm : Comp c m) (hn : Comp c n) : Comp c fun i => m i * n i := by
  apply hn.natLoop (fun i j => m i * j) ((compConst c (0 : ℕ)).eq fun _ => by simp)
    (hm.small.mul hn.small)
  · intro i j hj
    rw [sz_nat]
    exact Nat.mul_le_mul_left _ hj.le
  · intro κ d f e j hj hs
    exact (hs.add (hm.lift e)).eq fun _ => by rw [Nat.mul_succ]

lemma Comp.lt (hm : Comp c m) (hn : Comp c n) : Comp c fun i => decide (m i < n i) :=
  (hn.sub hm).positive.eq fun _ => by simp

lemma Comp.le (hm : Comp c m) (hn : Comp c n) : Comp c fun i => decide (m i ≤ n i) :=
  ((hn.lt hm).bool (!·)).eq fun _ => by apply Bool.eq_iff_iff.mpr; simp

lemma Comp.equal (hm : Comp c m) (hn : Comp c n) : Comp c fun i => decide (m i = n i) :=
  ((hm.le hn).bool₂ (hn.le hm) (· && ·)).eq fun i => by
    simp [le_antisymm_iff]

lemma Comp.min (hm : Comp c m) (hn : Comp c n) : Comp c fun i => min (m i) (n i) :=
  ((hm.le hn).ite hm hn).eq fun i => by simp [min_def]

lemma Comp.max (hm : Comp c m) (hn : Comp c n) : Comp c fun i => max (m i) (n i) :=
  ((hm.le hn).ite hn hm).eq fun i => by simp [max_def]

lemma Comp.mod (hm : Comp c m) (hn : Comp c n) (pos : ∀ i, 0 < n i) :
    Comp c fun i => m i % n i := by
  apply hm.natLoop (fun i j => j % n i)
    ((compConst c (0 : ℕ)).eq fun _ => by simp) hn.small
  · intro i j hj
    rw [sz_nat]
    exact (Nat.mod_lt _ (pos i)).le
  · intro κ d f e j hj hs
    exact (((hs.succ.lt (hn.lift e)).ite hs.succ (compConst d 0))).eq fun r => by
      have hl := Nat.mod_lt (j r) (pos (f r))
      rw [← Nat.mod_add_mod (j r) (n (f r)) 1]
      simp only [decide_eq_true_eq]
      split
      · exact (Nat.mod_eq_of_lt (by omega)).symm
      · rw [show j r % n (f r) + 1 = n (f r) by omega, Nat.mod_self]

lemma Comp.range (hn : Comp c n) : Comp c fun i => List.range (n i) := by
  apply hn.natLoop (fun _ j => List.range j) (compConst c (List.range 0))
    (hn.small.mul ((hn.small.times 2).plus 1))
  · intro i j hj
    apply (sz_le (k := n i) ?_).trans
    · rw [List.length_range]
      exact Nat.mul_le_mul_right _ hj.le
    intro a ha
    rw [sz_nat]
    exact (List.mem_range.mp ha).le.trans hj.le
  · intro κ d f e j hj hs
    have hj' := hs.length.eq (y := j) fun _ => List.length_range
    exact (hs.append (hj'.cons (compConst d ([] : List ℕ)))).eq fun _ => List.range_succ.symm

lemma Comp.val {i : ∀ j, Fin (n j)} (h : Comp c i) : Comp c fun j => (i j).val := h

lemma Comp.finRange (hn : Comp c n) : Comp c fun i => List.finRange (n i) := by
  apply hn.range.raw.eq
  intro i
  have he : (List.finRange (n i)).map Fin.val = List.range (n i) := by
    apply List.ext_getElem <;> simp
  rw [← he]
  change ((List.finRange (n i)).map Fin.val).flatMap (fun x => wrap (bits x)) = _
  rw [List.flatMap_map]
  rfl


lemma Comp.take (hl : Comp c l) (hn : Comp c n) : Comp c fun i => (l i).take (n i) :=
  (hl.reverse.drop (hl.length.sub hn)).reverse.eq fun i => by
    simp only [List.drop_reverse,List.reverse_reverse]
    rw [Nat.sub_sub_eq_min]
    simp [min_comm]

lemma Comp.replicate (hn : Comp c n) (hx : Comp c x) :
    Comp c fun i => List.replicate (n i) (x i) := by
  apply hn.natLoop (fun i j => List.replicate j (x i)) (compNil c α)
    (hn.small.mul ((hx.size.times 2).plus 1))
  · intro i j hj
    apply (sz_le (k := sz (x i)) ?_).trans
    · rw [List.length_replicate]
      exact Nat.mul_le_mul_right _ hj.le
    intro a ha
    rw [(List.mem_replicate.mp ha).2]
  · intro κ d f e j hj hs
    exact (hx.lift e).cons hs

lemma Comp.map (hl : Comp c l) (g : ∀ i, α i → β i)
    (hg : ∀ {κ : Type} {d : Ctx κ} {f : κ → ι} (_ : Ext c d f)
      (a : ∀ j, α (f j)), (∀ j, a j ∈ l (f j)) →
      Comp d a → Comp d fun j => g (f j) (a j)) :
    Comp c fun i => (l i).map (g i) := by
  let J := Σ i, {a // a ∈ l i}
  let f : J → ι := Sigma.fst
  let a := fun r : J => r.2.val
  have ha : Small (c.b.pull f) fun r => sz (a r) :=
    (hl.size.pull f).mono fun r => sz_of_mem r.2.property
  let d : Ctx J := ⟨fun r => c.o (f r),c.b.pull f,
    fun r => duo (bits (a r)) (c.src (f r)),smallDuo ha (c.hs.pull f)⟩
  have h : Can d fun r => duo (bits (a r)) (c.src (f r)) := d.id
  have e : Ext c d f := ⟨fun _ => rfl,fun _ => rfl,h.snd⟩
  obtain ⟨k,hk⟩ := (hg e a (fun r => r.2.property) h.fst).size
  apply hl.listLoop (fun i u => u.map (g i)) (compNil c β)
    (hl.length.small.mul (((c.b.power k).times 2).plus 1))
  · intro i u v he
    apply (sz_le (k := c.b.val i ^ k) ?_).trans
    · rw [List.length_map,← he,List.length_append]
      exact Nat.mul_le_mul_right _ (by omega)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact hk ⟨i,⟨x, by rw [← he]; simp [hx]⟩⟩
  · intro ν b r er u x v he hx hs
    have ht := hg er x (fun j => by rw [← he j]; simp) hx
    exact (hs.append (ht.cons (compNil b (fun j => β (r j))))).eq fun _ => by simp

lemma Comp.maxList {l : ι → List ℕ} (hl : Comp c l) :
    Comp c fun i => (l i).foldl Max.max 0 := by
  have bound (u : List ℕ) (k : ℕ) : u.foldl Max.max k ≤ k+sz u := by
    induction u generalizing k with
    | nil => simp
    | cons a u ih =>
      simp only [List.foldl_cons,sz_cons,sz_nat]
      exact (ih _).trans (by omega)
  apply hl.listLoop (fun _ u => u.foldl Max.max 0) (compConst c 0) hl.size
  · intro i u v he
    rw [sz_nat,← he,sz_append]
    have := bound u 0
    omega
  · intro κ d f e u x v he hx hs
    exact (hs.max hx).eq fun _ => by simp

end

/- Bit strings. Only delays, positions and counters are used in unary.
   Products for comparing rewards always stay in binary. -/
structure Raw where
  val : W

instance : Wire Raw := ⟨Raw.val⟩

section
variable {ι : Type} {c : Ctx ι} {a b : ι → W} {n m : ι → ℕ}

lemma Can.toList (h : Can c a) : Comp c a := by
  have r : Comp c fun i => (a i).reverse := by
    let X := fun i j => (a i).drop j
    let Y := fun i j => bits (((a i).take j).reverse)
    have g : Can c fun i => Y i (a i).length := by
      apply Can.scan (x := X) (y := Y) (n := fun i => (a i).length)
        (h.eq fun _ => by simp [X]) (c.nil.eq fun i => by simp [Y];rfl) h.bound
        (h.bound.limit fun i j _ => by simp [X])
        ((h.bound.times 3).limit ?_)
      · intro i j hj
        simp [X,List.drop_eq_nil_iff,hj.not_ge]
      · simp [X]
      · intro κ d f j e hj hx hy
        have he : Can d fun r => (a (f r))[j r]'(hj r) :: X (f r) (j r+1) :=
          hx.eq fun r => List.drop_eq_getElem_cons (hj r)
        have hc : Comp d fun r => (a (f r))[j r]'(hj r) := he.head
        have hs : Comp d fun r => ((a (f r)).take (j r)).reverse := hy
        exact ⟨he.tail,(hc.cons hs).raw.eq fun r => by
          unfold Y
          rw [List.take_succ_eq_append_getElem (hj r),List.reverse_append]
          rfl⟩
      · intro i j hj
        change sz ((a i).take j).reverse ≤ _
        simp
    exact g.eq fun i => by simp [Y]
  exact r.reverse.eq fun _ => by simp

lemma Comp.toRawAux (h : Comp c a) : Can c fun i => (a i).reverse := by
  have g : Comp c fun i => Raw.mk (a i).reverse := by
    apply h.listLoop (fun _ u => Raw.mk u.reverse) (compConst c (Raw.mk [])) h.length.small
    · intro i u v he
      change u.reverse.length ≤ _
      rw [List.length_reverse,← he,List.length_append]
      omega
    · intro κ d f e u x v he hx hs
      have hu : Can d fun r => (u r).reverse := hs
      apply (hx.asBits.ite (hu.cons true) (hu.cons false)).eq
      intro r
      change (if x r then true :: (u r).reverse else false :: (u r).reverse) =
        (u r ++ [x r]).reverse
      cases x r <;> simp
  exact g

lemma Comp.toRaw (h : Comp c a) : Can c a := h.reverse.toRawAux.eq fun _ => by simp

lemma Comp.getBit (h : Comp c a) (k : Comp c n) :
    Comp c fun i => (a i).getD (n i) false := by
  apply compIf (k.lt h.length)
  · intro κ d f e hj
    exact ((h.lift e).get (k.lift e) (fun j => of_decide_eq_true (hj j))).eq
      fun j => by simp [List.getD, of_decide_eq_true (hj j)]
  · intro κ d f e hj
    apply (compConst d false).eq
    intro j
    have hl := Nat.le_of_not_gt (of_decide_eq_false (hj j))
    simp [List.getD, List.getElem?_eq_none hl]

lemma Comp.forNat {α : ι → Type} [∀ i, Wire (α i)] (hn : Comp c n)
    (s : ∀ i, ℕ → α i) (h0 : Comp c fun i => s i 0)
    (hb : Small c.b m) (bound : ∀ i j, j < n i → sz (s i j) ≤ m i)
    (step : ∀ {κ : Type} {d : Ctx κ} {f : κ → ι} (_ : Ext c d f)
      (j : κ → ℕ), (∀ r, j r < n (f r)) → Comp d j → Comp d (fun r => s (f r) (j r)) →
      Comp d (fun r => s (f r) (j r+1))) : Comp c fun i => s i (n i) := by
  suffices Comp c (fun i => (n i,s i (n i))) from this.snd
  apply hn.natLoop (fun i j => (j,s i j)) ((compConst c (0 : ℕ)).pair h0)
    (((hn.small.times 2).plus 1).add hb)
  · intro i j hj
    have := bound i j hj
    simp only [sz_pair,sz_nat]
    omega
  · intro κ d f e j hj hs
    exact hs.fst.succ.pair (step e j hj hs.fst hs.snd)

end

def dec : W → ℕ
  | [] => 0
  | b :: l => b.toNat + 2*dec l

@[simp] lemma dec_nil : dec [] = 0 := rfl

lemma dec_append (a b : W) : dec (a++b) = dec a + 2^a.length * dec b := by
  induction a with
  | nil => simp
  | cons x a ih =>
    simp only [List.cons_append,dec,ih,List.length_cons,pow_succ]
    ring

lemma dec_lt (l : W) : dec l < 2^l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [dec,List.length_cons,pow_succ]
    cases b <;> simp <;> omega

lemma dec_step (l : W) (j : ℕ) :
    dec (l.take (j+1)) = dec (l.take j) + 2^j * (l.getD j false).toNat := by
  by_cases h : j < l.length
  · rw [List.take_succ_eq_append_getElem h,dec_append,List.length_take,min_eq_left h.le]
    simp [List.getD,h,dec]
  · have hl := Nat.le_of_not_gt h
    rw [List.take_of_length_le hl, List.take_of_length_le (show l.length ≤ j+1 by omega)]
    simp [List.getD,List.getElem?_eq_none hl]

def digits (n : ℕ) : W := (Nat.digits 2 n).map fun z => decide (z = 1)

lemma dec_digits (n : ℕ) : dec (digits n) = n := by
  have h (l : List ℕ) (hl : ∀ b ∈ l, b < 2) :
      dec (l.map fun z => decide (z = 1)) = Nat.ofDigits 2 l := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      have hb := hl b (by simp)
      rw [List.map_cons,dec,ih (fun x hx => hl x (by simp [hx]))]
      interval_cases b <;> rfl
  exact (h _ (fun b hb => Nat.digits_lt_base (by decide : 1 < 2) hb)).trans
    (Nat.ofDigits_digits _ _)

lemma code_eq (n : ℕ) : code n = wrap (digits n) := by
  unfold code digits
  induction Nat.digits 2 n with
  | nil => rfl
  | cons b l ih => simp [wrap,ih]

section
variable {ι : Type} {c : Ctx ι} {a : ι → W} {n m : ι → ℕ}

lemma Comp.bitNat {f : ι → Bool} (h : Comp c f) : Comp c fun i => (f i).toNat :=
  (h.ite (compConst c (1 : ℕ)) (compConst c (0 : ℕ))).eq fun i => by cases f i <;> rfl

lemma Comp.truncDec (h : Comp c a) (k : Comp c n) :
    Comp c fun i => Min.min (n i) (dec (a i)) := by
  suffices Comp c (fun i => Min.min (n i) (dec (a i).reverse.reverse)) from
    this.eq fun i => by simp
  apply h.reverse.listLoop (fun i u => Min.min (n i) (dec u.reverse))
    ((compConst c (0 : ℕ)).eq fun _ => by simp) k.small
  · intro i u v he
    rw [sz_nat]
    exact min_le_left _ _
  · intro κ d f e u x v he hx hs
    apply ((k.lift e).min (hx.bitNat.add (hs.add hs))).eq
    intro j
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,dec]
    omega

lemma Comp.decSmall (h : Comp c a) (k : Comp c n) (he : ∀ i, dec (a i) ≤ n i) :
    Comp c fun i => dec (a i) :=
  (h.truncDec k).eq fun i => min_eq_right (he i)

lemma Comp.pow2 (h : Comp c n) (k : Comp c m) (he : ∀ i, 2^n i ≤ m i) :
    Comp c fun i => 2^n i := by
  apply h.natLoop (fun _ j => 2^j) (compConst c 1) k.small
  · intro i j hj
    rw [sz_nat]
    exact (Nat.pow_le_pow_right (by decide : 0<2) hj.le).trans (he i)
  · intro κ d f e j hj hs
    exact (hs.add hs).eq fun _ => by rw [pow_succ,mul_two]
end

def carryBit (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def sumBit (a b c : Bool) : Bool := xor (xor a b) c

lemma digitSum (a b c : Bool) :
    (sumBit a b c).toNat + 2*(carryBit a b c).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

def addRun (x y : W) : ℕ → Bool × W
  | 0 => (false,[])
  | n+1 =>
    let p := addRun x y n
    let a := x.getD n false
    let b := y.getD n false
    (carryBit a b p.1,p.2 ++ [sumBit a b p.1])

@[simp] lemma addRun_len (x y : W) (j : ℕ) : (addRun x y j).2.length = j := by
  induction j <;> simp_all [addRun]

lemma dec_one (b : Bool) : dec [b] = b.toNat := by simp [dec]

lemma addRun_value (x y : W) (j : ℕ) :
    dec (addRun x y j).2 + 2^j * (addRun x y j).1.toNat = dec (x.take j) + dec (y.take j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [addRun, dec_step,dec_step]
    simp only [dec_append,addRun_len,dec_one,pow_succ]
    have h := congrArg (fun z => 2^j * z)
      (digitSum (x.getD j false) (y.getD j false) (addRun x y j).1)
    linarith

def binAdd (x y : W) : W :=
  let p := addRun x y (x.length+y.length)
  p.2 ++ [p.1]

@[simp] lemma binAdd_len (x y : W) : (binAdd x y).length = x.length+y.length+1 := by
  simp [binAdd]

lemma binAdd_value (x y : W) : dec (binAdd x y) = dec x + dec y := by
  simp only [binAdd,dec_append,addRun_len,dec_one,addRun_value]
  rw [List.take_of_length_le (show x.length ≤ x.length+y.length by omega),
      List.take_of_length_le (show y.length ≤ x.length+y.length by omega)]

def binMul (x : W) : W → W
  | [] => []
  | b :: y => binAdd (if b then x else []) (false :: binMul x y)

lemma binMul_len (x y : W) : (binMul x y).length ≤ y.length * (x.length+2) := by
  induction y with
  | nil => simp [binMul]
  | cons b y ih =>
    rw [binMul,binAdd_len,List.length_cons,List.length_cons,Nat.succ_mul y.length]
    cases b <;> simp <;> omega

lemma binMul_value (x y : W) : dec (binMul x y) = dec x * dec y := by
  induction y with
  | nil => simp [binMul]
  | cons b y ih =>
    rw [binMul,binAdd_value,dec,dec,ih]
    cases b <;> simp <;> ring

def cmpRun (x y : W) : ℕ → Bool
  | 0 => true
  | n+1 => if x.getD n false == y.getD n false then cmpRun x y n else y.getD n false

lemma take_dec_lt (x : W) (n : ℕ) : dec (x.take n) < 2^n := by
  apply (dec_lt _).trans_le
  apply Nat.pow_le_pow_right (by decide)
  simp

lemma cmpRun_ok (x y : W) (n : ℕ) :
    cmpRun x y n = decide (dec (x.take n) ≤ dec (y.take n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cmpRun,ih,dec_step,dec_step]
    have hx := take_dec_lt x n
    have hy := take_dec_lt y n
    apply Bool.eq_iff_iff.mpr
    cases x.getD n false <;> cases y.getD n false <;> simp <;> omega

section
variable {ι : Type} {c : Ctx ι} {x y : ι → W}

lemma Comp.bool₃ {a b z : ι → Bool} (ha : Comp c a) (hb : Comp c b) (hz : Comp c z)
    (f : Bool → Bool → Bool → Bool) : Comp c fun i => f (a i) (b i) (z i) :=
  (ha.ite (hb.bool₂ hz (f true)) (hb.bool₂ hz (f false))).eq fun i => by cases a i <;> rfl

lemma Comp.badd (hx : Comp c x) (hy : Comp c y) :
    Comp c fun i => binAdd (x i) (y i) := by
  have hn := hx.length.add hy.length
  have h : Comp c fun i => addRun (x i) (y i) ((x i).length+(y i).length) := by
    apply hn.forNat (fun i => addRun (x i) (y i)) (compConst c (false,([] : W)))
      ((hn.small.times 3).plus 3)
    · intro i j hj
      simp only [sz_pair,sz_bool,sz_bools,addRun_len]
      omega
    · intro κ d f e j hj hj' hs
      have ha := (hx.lift e).getBit hj'
      have hb := (hy.lift e).getBit hj'
      exact (ha.bool₃ hb hs.fst carryBit).pair
        (hs.snd.append ((ha.bool₃ hb hs.fst sumBit).cons (compConst d ([] : W))))
  exact h.snd.append (h.fst.cons (compConst c ([] : W)))

lemma Comp.bmul (hx : Comp c x) (hy : Comp c y) :
    Comp c fun i => binMul (x i) (y i) := by
  suffices Comp c (fun i => binMul (x i) (y i).reverse.reverse) from this.eq fun _ => by simp
  apply hy.reverse.listLoop (fun i u => binMul (x i) u.reverse) (compConst c ([] : W))
    ((hy.length.small.mul (hx.length.small.plus 2)).times 3)
  · intro i u v he
    rw [sz_bools]
    apply Nat.mul_le_mul_left
    apply (binMul_len _ _).trans
    apply Nat.mul_le_mul_right
    have h := congrArg List.length he
    simp only [List.length_reverse,List.length_append] at *
    omega
  · intro κ d f e u a v he ha hs
    apply ((ha.ite (hx.lift e) (compConst d ([] : W))).badd
      ((compConst d false).cons hs)).eq
    intro r
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append,binMul]

lemma Comp.ble (hx : Comp c x) (hy : Comp c y) :
    Comp c fun i => decide (dec (x i) ≤ dec (y i)) := by
  have hn := hx.length.add hy.length
  have h : Comp c fun i => cmpRun (x i) (y i) ((x i).length+(y i).length) := by
    apply hn.forNat (fun i => cmpRun (x i) (y i)) (compConst c true)
      (c.b.konst 1) (fun _ _ _ => le_rfl)
    intro κ d f e j hj hj' hs
    have ha := (hx.lift e).getBit hj'
    have hb := (hy.lift e).getBit hj'
    exact (ha.bool₂ hb (· == ·)).ite hs hb
  apply h.eq
  intro i
  rw [cmpRun_ok, List.take_of_length_le (Nat.le_add_right _ _),
      List.take_of_length_le (Nat.le_add_left _ _)]
end

/- Parsing the instance. Its first field contains the binary expansion of n.
   The remaining fields form a list of delimited words. -/
variable {n : ℕ}

section
variable (I : Instance n)

def fields (i : Fin n) : List Raw :=
  [⟨digits (I.w i).num.natAbs⟩, ⟨digits (I.w i).den⟩, ⟨digits (I.d i)⟩]

def data := (List.finRange n).flatMap (fields I)

lemma input_eq :
    input I = duo (digits n) (bits (data I)) := by
  unfold input data duo
  rw [code_eq]
  congr 1
  change _ = ((List.finRange n).flatMap (fields I)).flatMap (fun a => wrap a.val)
  rw [List.flatMap_assoc]
  congr 1
  funext i
  simp [fields,code_eq]

lemma fields_len (l : List (Fin n)) :
    (l.flatMap (fields I)).length = 3*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    simp [fields]
    omega

lemma n_le_input : n ≤ (input I).length := by
  rw [input_eq,duo_len]
  have h := len_le_sz (data I)
  change _ ≤ (bits (data I)).length at h
  rw [show (data I).length = 3*n by unfold data; rw [fields_len,List.length_finRange]] at h
  omega

lemma flatRow {α : Type} (f : Fin n → List α) (i : Fin n) (k : ℕ)
    (len : ∀ u : List (Fin n), (u.flatMap f).length = u.length * k) :
    ((List.finRange n).flatMap f).drop (i.val*k) =
      f i ++ ((List.finRange n).drop (i.val+1)).flatMap f := by
  let l := List.finRange n
  have h := List.take_append_drop i.val l
  rw [List.drop_eq_getElem_cons (show i.val < l.length by simp [l])] at h
  have he := congrArg (List.flatMap f) h
  rw [List.flatMap_append,List.flatMap_cons] at he
  rw [show (List.finRange n).flatMap f = _ from he.symm,
    List.drop_left' (by simp [len,l])]
  simp [l]

lemma row_drop (i : Fin n) :
    (data I).drop (3*i.val) =
      fields I i ++ ((List.finRange n).drop (i.val+1)).flatMap (fields I) := by
  rw [Nat.mul_comm]
  exact flatRow (fields I) i 3 fun u => by rw [fields_len,Nat.mul_comm]
def height : ℕ :=
  ((List.finRange n).map fun i => (digits (I.d i)).length).foldl max 0

def width := height I + 48
def coins := 32 + n * width I
def D := Finset.univ.sup I.d

lemma d_le (i : Fin n) : I.d i ≤ D I :=
  Finset.le_sup (f := I.d) (Finset.mem_univ i)

lemma Dpos (hn : 0 < n) : 0 < D I :=
  (I.hd ⟨0,hn⟩).trans_le (d_le I _)

lemma foldMax_le (l : List ℕ) (a b : ℕ) :
    l.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ l, x ≤ b := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih, and_assoc]

lemma digit_bound (i : Fin n) :
    (digits (I.d i)).length ≤ height I := by
  exact ((foldMax_le _ 0 (height I)).mp (show height I ≤ height I from le_rfl)).2 _
    (List.mem_map.mpr ⟨i,by simp,rfl⟩)

lemma width_lo (i : Fin n) :
    (I.d i + 1) * 2^48 ≤ 2 ^ width I := by
  rw [width,pow_add]
  apply Nat.mul_le_mul_right
  have hd := dec_lt (digits (I.d i))
  rw [dec_digits] at hd
  exact hd.trans_le (Nat.pow_le_pow_right (by decide) (digit_bound I i))

lemma foldMax_mem (l : List ℕ) (a : ℕ) :
    l.foldl max a = a ∨ l.foldl max a ∈ l := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons,List.mem_cons]
    have := ih (max a x)
    grind

lemma width_hi (hn : 0 < n) : 2 ^ width I ≤ 2^49 * D I := by
  have hb : 2 ^ height I ≤ 2 * D I := by
    unfold height
    rcases foldMax_mem ((List.finRange n).map fun i => (digits (I.d i)).length) 0 with h|h
    · rw [h,pow_zero]
      have := Dpos I hn
      omega
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      rw [← he,digits,List.length_map]
      exact (Nat.base_pow_length_digits_le 2 (I.d i) (by decide) (I.hd i).ne').trans
        (Nat.mul_le_mul_left 2 (d_le I i))
  rw [width,pow_add]
  exact (Nat.mul_le_mul_right (2^48) hb).trans (by ring_nf; exact le_rfl)

end

def Knows {ι : Type} (c : Ctx ι) {N : ι → ℕ} (I : ∀ i, Instance (N i)) :=
  Can c fun i => input (I i)

section
variable {ι κ : Type} {c : Ctx ι} {N : ι → ℕ} {I : ∀ i, Instance (N i)}
variable {a b : ∀ i, Fin (N i)} {t : ι → ℕ}

lemma Knows.raw (h : Knows c I) : Can c fun i => input (I i) := h

lemma Knows.lift {d : Ctx κ} {g : κ → ι} (h : Knows c I) (e : Ext c d g) :
    Knows d fun j => I (g j) := h.raw.lift e

lemma Knows.parse (h : Knows c I) :
    Can c fun i => duo (digits (N i)) (bits (data (I i))) :=
  h.raw.eq fun i => input_eq (I i)

lemma Knows.num (h : Knows c I) : Comp c N := by
  exact (h.parse.fst.toList.decSmall h.raw.toList.length (fun i => by
    rw [dec_digits]; exact n_le_input _)).eq fun _ => dec_digits _

lemma Knows.data (h : Knows c I) : Comp c fun i => MB.data (I i) := h.parse.snd

lemma Knows.row (h : Knows c I) (ha : Comp c a) :
    Comp c (fun i => digits ((I i).w (a i)).num.natAbs) ∧
    Comp c (fun i => digits ((I i).w (a i)).den) ∧
    Comp c (fun i => digits ((I i).d (a i))) := by
  have hr := (h.data.drop ((compConst c (3 : ℕ)).mul ha.val)).eq fun i => row_drop (I i) (a i)
  let rest := fun i => ((List.finRange (N i)).drop ((a i).val+1)).flatMap (fields (I i))
  have hh : Comp c fun i =>
      Raw.mk (digits ((I i).w (a i)).num.natAbs) ::
      Raw.mk (digits ((I i).w (a i)).den) ::
      Raw.mk (digits ((I i).d (a i))) :: rest i := hr
  exact ⟨hh.uncons.1.raw.toList,hh.uncons.2.uncons.1.raw.toList,
    hh.uncons.2.uncons.2.uncons.1.raw.toList⟩

lemma Knows.hgt (h : Knows c I) : Comp c fun i => height (I i) := by
  have hmap := h.num.finRange.map (fun i a => (digits ((I i).d a)).length)
    (fun e a _ ha => ((h.lift e).row ha).2.2.length)
  exact hmap.maxList

lemma Knows.width (h : Knows c I) : Comp c fun i => MB.width (I i) :=
  h.hgt.add (compConst c 48)

lemma Knows.coins (h : Knows c I) : Comp c fun i => MB.coins (I i) :=
  (compConst c 32).add (h.num.mul h.width)

lemma Knows.weightLE (h : Knows c I) (ha : Comp c a) (hb : Comp c b) :
    Comp c fun i => decide ((I i).w (a i) ≤ (I i).w (b i)) := by
  obtain ⟨u,v,_⟩ := h.row ha
  obtain ⟨x,y,_⟩ := h.row hb
  apply ((u.bmul y).ble (x.bmul v)).eq
  intro i
  rw [binMul_value,binMul_value,dec_digits,dec_digits,dec_digits,dec_digits]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,Rat.le_iff]
  have hu := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ((I i).hw (a i)).1)
  have hv := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ((I i).hw (b i)).1)
  rw [← Int.ofNat_le,Int.natCast_mul,Int.natCast_mul,hu,hv]

lemma Knows.delay (h : Knows c I) (ha : Comp c a)
    (ht : Comp c t) (hd : ∀ i, D (I i) ≤ t i) :
    Comp c fun i => (I i).d (a i) :=
  (((h.row ha).2.2).decSmall ht (fun i => by
    rw [dec_digits]; exact (d_le _ _).trans (hd i))).eq fun _ => dec_digits _

lemma Knows.ready (h : Knows c I) (ht : Comp c t) :
    Comp c fun i => decide (D (I i) ≤ t i) := by
  have hl := h.num.finRange.map
    (fun i a => min (t i + 1) (dec (digits ((I i).d a))))
    (fun e a _ ha => ((h.lift e).row ha).2.2.truncDec (ht.succ.lift e))
  apply (hl.maxList.le ht).eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [foldMax_le,D,Finset.sup_le_iff,dec_digits]
end

/- The actual oracle algorithm. The same priority list is used in every round.
   While executing a query, the candidate mask occupies stack b on its own. -/
variable {n : ℕ}

abbrev Sub (n : ℕ) := Finset (Fin n)
def reprSet (s : Sub n) : W := (List.finRange n).map fun i => decide (i ∈ s)
instance {n : ℕ} : Wire (Sub n) := ⟨fun s => bits (reprSet s)⟩

@[simp] lemma repr_len (s : Sub n) : (reprSet s).length = n := by simp [reprSet]

@[simp] lemma sz_set (s : Sub n) : sz s = 3*n := by
  change sz (reprSet s) = _
  simp

lemma repr_get (s : Sub n) (i : Fin n) :
    (reprSet s).getD i.val false = decide (i ∈ s) := by
  simp [List.getD,reprSet,i.isLt]

@[simp] lemma mask_repr (s : Sub n) : mask n (reprSet s) = s := by
  ext i
  simp only [mask,Finset.mem_filter,Finset.mem_univ,true_and,repr_get,decide_eq_true_eq]

section
variable (I : Instance n)

def oracle : Oracle :=
  fun w => decide (I.M.Indep (mask n w : Set (Fin n)))

def higher (i j : Fin n) := I.w j ≤ I.w i
instance (I : Instance n) : DecidableRel (higher I) := fun i j => inferInstanceAs (Decidable (I.w j ≤ I.w i))
instance (I : Instance n) : Std.Total (higher I) :=
  ⟨fun i j => le_total (I.w j) (I.w i)⟩
instance (I : Instance n) : IsTrans (Fin n) (higher I) :=
  ⟨fun _ _ _ h g => le_trans g h⟩

def priority := (List.finRange n).insertionSort (higher I)

lemma prio_pair : (priority I).Pairwise (higher I) :=
  List.pairwise_insertionSort _ _
lemma prio_perm : (priority I).Perm (List.finRange n) :=
  List.perm_insertionSort _ _
lemma prio_nodup : (priority I).Nodup :=
  (prio_perm I).nodup_iff.mpr (List.nodup_finRange n)
lemma prio_mem (i : Fin n) : i ∈ priority I :=
  (prio_perm I).mem_iff.mpr (by simp)

def tryAdd (R A : Sub n) (i : Fin n) : Sub n :=
  if i ∈ R ∧ I.M.Indep (↑(insert i A : Sub n) : Set (Fin n)) then insert i A else A

def greedy (l : List (Fin n)) (R : Sub n) : Sub n :=
  l.foldl (tryAdd I R) ∅

@[simp] lemma gr_nil (R : Sub n) : greedy I [] R = ∅ := rfl
lemma gr_last (l : List (Fin n)) (R : Sub n) (i : Fin n) :
    greedy I (l ++ [i]) R = tryAdd I R (greedy I l R) i := by simp [greedy]

lemma sz_perm {α : Type} [Wire α] {x y : List α} (h : x.Perm y) : sz x = sz y := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [sz_cons];omega
  | trans _ _ ih jh => exact ih.trans jh

end


section
variable {ι : Type} {c : Ctx ι} {N : ι → ℕ} {I : ∀ i, Instance (N i)}
variable {l : ∀ i, List (Fin (N i))} {s u : ∀ i, Sub (N i)} {a : ∀ i, Fin (N i)}

lemma Knows.ordered (h : Knows c I) (ha : Comp c a) (hl : Comp c l) :
    Comp c fun i => (l i).orderedInsert (higher (I i)) (a i) := by
  let g := fun i (u : List (Fin (N i))) =>
    (u.reverse, u.reverse.orderedInsert (higher (I i)) (a i))
  have hc : Comp c (fun i => g i (l i).reverse) := by
    apply hl.reverse.listLoop g ((compNil c (fun i => Fin (N i))).pair
      (ha.cons (compNil c (fun i => Fin (N i)))))
      (((hl.size.times 3).add (ha.size.times 2)).plus 2)
    · intro i u v he
      have hb : sz u + sz v = sz (l i) := by rw [← sz_append,he,sz_rev]
      unfold g
      rw [sz_pair]
      dsimp only
      rw [sz_perm (List.perm_orderedInsert _ _ _),sz_cons,sz_rev]
      omega
    · intro κ d f e u x v he hx hs
      have hc := (h.lift e).weightLE hx (ha.lift e)
      have hnew := hx.cons hs.fst
      apply (hnew.pair (hc.ite ((ha.lift e).cons hnew) (hx.cons hs.snd))).eq
      intro j
      simp [g,higher]
      rfl
  exact hc.snd.eq fun _ => by simp [g]

lemma Knows.sort (h : Knows c I) (hl : Comp c l) :
    Comp c fun i => (l i).insertionSort (higher (I i)) := by
  suffices Comp c (fun i => (l i).reverse.reverse.insertionSort (higher (I i))) from
    this.eq fun _ => by simp
  apply hl.reverse.listLoop (fun i u => u.reverse.insertionSort (higher (I i)))
    (compNil c fun i => Fin (N i)) hl.size
  · intro i u v he
    rw [sz_perm (List.perm_insertionSort _ _),sz_rev]
    have := congrArg sz he
    simp only [sz_append,sz_rev] at this
    omega
  · intro κ d f e u x v he hx hs
    apply ((h.lift e).ordered hx hs).eq
    intro j
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.insertionSort_cons]

lemma Knows.priority (h : Knows c I) : Comp c fun i => MB.priority (I i) :=
  h.sort h.num.finRange

lemma Comp.repr (hs : Comp c s) : Comp c fun i => reprSet (s i) := hs

lemma Comp.mem (hs : Comp c s) (ha : Comp c a) :
    Comp c fun i => decide (a i ∈ s i) :=
  (hs.repr.getBit ha.val).eq fun _ => repr_get _ _

lemma compSet (hn : Comp c N)
    (h : ∀ {κ : Type} {d : Ctx κ} {f : κ → ι}, Ext c d f →
      ∀ a : (∀ j, Fin (N (f j))), Comp d a →
      Comp d fun j => decide (a j ∈ s (f j))) : Comp c s :=
  hn.finRange.map (fun i a => decide (a ∈ s i)) (fun e a _ ha => h e a ha)

lemma compEmpty (hn : Comp c N) : Comp c fun i => (∅ : Sub (N i)) := by
  apply compSet hn
  intro κ d f e a ha
  exact (compConst d false).eq fun _ => by simp

lemma Comp.insertSet (hs : Comp c s) (hn : Comp c N) (ha : Comp c a) :
    Comp c fun i => (insert (a i) (s i) : Sub (N i)) := by
  apply compSet hn
  intro κ d f e x hx
  apply ((hx.val.equal (ha.val.lift e)).bool₂ ((hs.lift e).mem hx) (· || ·)).eq
  intro j
  apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff]

lemma Comp.sdiff (hs : Comp c s) (hn : Comp c N) (hu : Comp c u) :
    Comp c fun i => s i \ u i := by
  apply compSet hn
  intro κ d f e x hx
  apply (((hs.lift e).mem hx).bool₂ ((hu.lift e).mem hx) (fun a b => a && !b)).eq
  intro j
  apply Bool.eq_iff_iff.mpr
  simp

lemma Comp.unionSet (hs : Comp c s) (hn : Comp c N) (hu : Comp c u) :
    Comp c fun i => s i ∪ u i := by
  apply compSet hn
  intro κ d f e x hx
  apply (((hs.lift e).mem hx).bool₂ ((hu.lift e).mem hx) (· || ·)).eq
  intro j
  apply Bool.eq_iff_iff.mpr
  simp

lemma Comp.indep (hs : Comp c s) (ho : ∀ i, c.o i = oracle (I i)) :
    Comp c fun i => decide ((I i).M.Indep (s i : Set (Fin (N i)))) := by
  apply hs.repr.toRaw.ask.eq
  intro i
  rw [ho,oracle,mask_repr]
  rfl

lemma Knows.greedy (h : Knows c I) (ho : ∀ i, c.o i = oracle (I i))
    (hl : Comp c l) (hs : Comp c s) : Comp c fun i => MB.greedy (I i) (l i) (s i) := by
  apply hl.listLoop (fun i u => MB.greedy (I i) u (s i))
    (compEmpty h.num) (h.num.small.times 3)
  · intro i u v he
    exact (sz_set _).le
  · intro κ d f e u x v he hx hg
    have hh := hg.insertSet (h.num.lift e) hx
    have hi := hh.indep (I := fun j => I (f j)) fun j => (e.orc j).trans (ho _)
    apply ((((hs.lift e).mem hx).bool₂ hi (· && ·)).ite hh hg).eq
    intro j
    rw [gr_last]
    simp [tryAdd]
end

/- The random input is a block of 32 mode bits followed by one fixed-width
   block per element. Its total length is computed before sampling begins. -/
variable {n : ℕ}

def bin : ℕ → ℕ → W
  | 0,_ => []
  | k+1,x => decide (x%2=1) :: bin k (x/2)

@[simp] lemma bin_len (k x : ℕ) : (bin k x).length = k := by
  induction k generalizing x <;> simp_all [bin]

lemma dec_bin (k x : ℕ) (hx : x < 2^k) : dec (bin k x) = x := by
  induction k generalizing x with
  | zero => simp [bin] at *;omega
  | succ k ih =>
    rw [pow_succ] at hx
    rw [bin,dec,ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hx)]
    by_cases h : x % 2 = 1 <;> simp [h] <;> omega

section
variable (I : Instance n)

def Q := 2 ^ width I
def modes : ℕ := 2^32
instance : NeZero modes := ⟨by unfold modes; positivity⟩
instance (I : Instance n) : NeZero (Q I) := ⟨by unfold Q; positivity⟩

abbrev Off := Fin n → Fin (Q I)
abbrev Seed := Fin modes × Off I

def blocks (u : Off I) (l : List (Fin n)) : W :=
  l.flatMap fun i => bin (width I) (u i).val

lemma blocks_len (u : Off I) (l : List (Fin n)) :
    (blocks I u l).length = l.length * width I := by
  induction l with
  | nil => simp [blocks]
  | cons i l ih =>
    unfold blocks at *
    simp [ih,Nat.succ_mul,add_comm]

def seedWord (r : Seed I) : W :=
  bin 32 r.1.val ++ blocks I r.2 (List.finRange n)

@[simp] lemma seed_len (r : Seed I) : (seedWord I r).length = coins I := by
  simp [seedWord,coins,blocks_len]

lemma seed_mode (r : Seed I) :
    dec ((seedWord I r).take 32) = r.1.val := by
  unfold seedWord
  rw [List.take_left' (bin_len 32 _),dec_bin _ _ r.1.isLt]

lemma seed_get (r : Seed I) (i : Fin n) :
    dec ((((seedWord I r).drop 32).drop (i.val * width I)).take (width I)) = (r.2 i).val := by
  unfold seedWord
  rw [List.drop_left' (bin_len 32 _)]
  unfold blocks
  rw [flatRow (fun j => bin (width I) (r.2 j).val) i (width I) (blocks_len I r.2),List.take_left' (bin_len _ _), dec_bin _ _ (r.2 i).isLt]

lemma seed_inj : Function.Injective (seedWord I) := by
  intro r s h
  apply Prod.ext
  · exact Fin.ext (by rw [← seed_mode I r,h,seed_mode])
  · funext i
    exact Fin.ext (by rw [← seed_get I r i,h,seed_get])

def vector {k : ℕ} (w : W) (h : w.length = k) : Fin k → Bool :=
  fun j => w[j.val]'(by rw [h];exact j.isLt)

@[simp] lemma vec_list {k : ℕ} (w : W) (h : w.length = k) :
    List.ofFn (vector w h) = w := by
  apply List.ext_getElem <;> simp [vector,h]

lemma seed_card : Fintype.card (Seed I) = 2 ^ coins I := by
  unfold Seed Off
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  unfold coins Q modes
  rw [pow_add,Nat.mul_comm n,pow_mul]

def seedEquiv : Seed I ≃ (Fin (coins I) → Bool) :=
  Equiv.ofBijective (fun r => vector _ (seed_len I r))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun r s h => seed_inj I (by simpa using congrArg List.ofFn h),
        by rw [seed_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]⟩)

@[simp] lemma seed_vec (r : Seed I) :
    List.ofFn (seedEquiv I r) = seedWord I r := vec_list _ (seed_len I r)

def period (b : Bool) (i : Fin n) := I.d i + b.toNat
lemma per_pos (b : Bool) (i : Fin n) : 0 < period I b i :=
  (I.hd i).trans_le (Nat.le_add_right _ _)

def due (b : Bool) (u : Off I) (t : ℕ) : Sub n :=
  Finset.univ.filter fun i => (u i).val % period I b i = t % period I b i

lemma mem_due (b : Bool) (u : Off I) (t : ℕ) (i : Fin n) :
    i ∈ due I b u t ↔ (u i).val % period I b i = t % period I b i := by
  simp [due]

def pool (b : Bool) (u : Off I) (t : ℕ) : Sub n :=
  let R := due I b u (t-1)
  if b && decide (t%2=1) then due I b u t ∪ (R \ greedy I (priority I) R)
  else due I b u t

def play (b : Bool) (u : Off I) (t : ℕ) :=
  greedy I (priority I) (pool I b u t)

def plan (r : Seed I) (t : ℕ) : Sub n :=
  if D I ≤ t then play I (decide (r.1.val = 0)) r.2 (t-D I) else ∅

end


section
variable {ι : Type} {c : Ctx ι} {N : ι → ℕ} {I : ∀ i, Instance (N i)}
variable {r : ∀ i, Seed (I i)} {t a : ι → ℕ} {b : ι → Bool}

lemma Knows.D (h : Knows c I) (ht : Comp c t) (hd : ∀ i, MB.D (I i) ≤ t i) :
    Comp c fun i => MB.D (I i) := by
  have hm := h.num.finRange.map (fun i => (I i).d)
    (fun e x _ hx => (h.lift e).delay hx (ht.lift e) (fun _ => hd _))
  apply hm.maxList.eq
  intro i
  apply eq_of_forall_ge_iff
  intro b
  simp [foldMax_le,MB.D,Finset.sup_le_iff]

lemma compMode (hr : Comp c fun i => seedWord (I i) (r i)) :
    Comp c fun i => decide ((r i).1.val = 0) := by
  apply (((hr.take (compConst c 32)).truncDec (compConst c 1)).equal (compConst c 0)).eq
  intro i
  rw [seed_mode]
  apply Bool.eq_iff_iff.mpr
  simp

lemma Knows.due (h : Knows c I) (hn : ∀ i, 0 < N i)
    (hr : Comp c fun i => seedWord (I i) (r i)) (ht : Comp c t)
    (hd : ∀ i, MB.D (I i) ≤ t i) (hb : Comp c b) (ha : Comp c a) :
    Comp c fun i => MB.due (I i) (b i) (r i).2 (a i) := by
  apply compSet h.num
  intro κ d f e x hx
  have hw := h.width.lift e
  have hs := (((hr.lift e).drop (compConst d 32)).drop (hx.val.mul hw)).take hw
  have hu : Comp d fun j => ((r (f j)).2 (x j)).val := by
    apply (hs.decSmall ((compConst d (2^49 : ℕ)).mul (ht.lift e)) ?_).eq
    · intro j
      exact seed_get _ _ _
    intro j
    rw [seed_get]
    exact ((r (f j)).2 (x j)).isLt.le.trans
      ((width_hi _ (hn _)).trans (Nat.mul_le_mul_left _ (hd _)))
  have hp := ((h.lift e).delay hx (ht.lift e) (fun j => hd _)).add (hb.bitNat.lift e)
  have hpos (j : κ) := per_pos (I (f j)) (b (f j)) (x j)
  apply ((hu.mod hp hpos).equal ((ha.lift e).mod hp hpos)).eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,mem_due]
  rfl

lemma Knows.active (h : Knows c I) (hn : ∀ i, 0 < N i)
    (ho : ∀ i, c.o i = oracle (I i)) (hr : Comp c fun i => seedWord (I i) (r i))
    (ht : Comp c t) (hd : ∀ i, MB.D (I i) ≤ t i)
    (hb : Comp c b) (ha : Comp c a) :
    Comp c fun i => play (I i) (b i) (r i).2 (a i) := by
  have prev := h.due hn hr ht hd hb ha.pred
  have now := h.due hn hr ht hd hb ha
  have rem := prev.sdiff h.num (h.greedy ho h.priority prev)
  have odd := (ha.mod (compConst c 2) (fun _ => by decide)).equal (compConst c 1)
  exact h.greedy ho h.priority ((hb.bool₂ odd (· && ·)).ite (now.unionSet h.num rem) now)

lemma Knows.plan (h : Knows c I) (hn : ∀ i, 0 < N i)
    (ho : ∀ i, c.o i = oracle (I i)) (hr : Comp c fun i => seedWord (I i) (r i))
    (ht : Comp c t) : Comp c fun i => MB.plan (I i) (r i) (t i) := by
  apply compIf (h.ready ht)
  · intro κ d f e hj
    have hd := fun j => of_decide_eq_true (hj j)
    have hi := h.lift e
    have hs := ht.lift e
    apply (hi.active (fun _ => hn _) (fun j => (e.orc j).trans (ho _))
      (hr.lift e) hs hd ((compMode hr).lift e) (hs.sub (hi.D hs hd))).eq
    intro j
    rw [MB.plan,if_pos (hd j)]
  · intro κ d f e hj
    apply (compEmpty (h.num.lift e)).eq
    intro j
    rw [MB.plan,if_neg (of_decide_eq_false (hj j))]
end

/- Compilation to finite control. Each program node has a finite set of
   instruction positions. None denotes a return to the enclosing continuation. -/
def Pos : P → Type
  | .one _ => Unit
  | .seq p q => Pos p ⊕ Pos q
  | .cond _ p q => Option (Pos p ⊕ Pos q)
  | .loop _ p => Option (Pos p)

instance posFinite (p : P) : Finite (Pos p) := by
  induction p <;> simp only [Pos] <;> infer_instance

def entry : (p : P) → Pos p
  | .one _ => ()
  | .seq p _ => Sum.inl (entry p)
  | .cond _ _ _ => none
  | .loop _ _ => none

def jump {X Y : Type} (f : X → Y) (z : Y) : Option X → Y
  | none => z
  | some i => f i

def instr : (p : P) → Pos p → Eye → Option (Pos p) × Move
  | .one m, _, e => (none,m e)
  | .seq p q, .inl x, e =>
    let u := instr p x e
    (some (jump Sum.inl (Sum.inr (entry q)) u.1),u.2)
  | .seq _ q, .inr x, e =>
    let u := instr q x e
    (u.1.map Sum.inr,u.2)
  | .cond f p q, none, e =>
    (some (some (if f e then Sum.inl (entry p) else Sum.inr (entry q))),nop)
  | .cond _ p _, some (.inl x), e =>
    let u := instr p x e
    (u.1.map (fun i => some (Sum.inl i)),u.2)
  | .cond _ _ q, some (.inr x), e =>
    let u := instr q x e
    (u.1.map (fun i => some (Sum.inr i)),u.2)
  | .loop f p, none, e => (if f e then some (some (entry p)) else none,nop)
  | .loop _ p, some x, e =>
    let u := instr p x e
    (some u.1,u.2)

abbrev Ctrl (Z : Type) := Z → Eye → Bool → Z × Move × Bool

def Link {Z : Type} (δ : Ctrl Z) (p : P) (f : Pos p → Z) (z : Z) :=
  ∀ x e b, δ (f x) e b = (jump f z (instr p x e).1, (instr p x e).2,false)

inductive Silent {Z : Type} (δ : Ctrl Z) (o : Oracle) : Z → St → Z → St → ℕ → Prop where
  | tick {x y : Z} {s : St} {m : Move} :
      (∀ b, δ x (see o s) b = (y,m,false)) → Silent δ o x s y (act m s) 1
  | seq {x y z : Z} {r s t : St} {i j : ℕ} :
      Silent δ o x r y s i → Silent δ o y s z t j → Silent δ o x r z t (i+j)

section
variable {Z : Type} {δ : Ctrl Z} {o : Oracle} {p : P} {s t : St} {k : ℕ} {x y : Z}

lemma Silent.skip (h : ∀ b, δ x (see o s) b = (y,nop,false)) :
    Silent δ o x s y s 1 := Silent.tick (m := nop) h

lemma Go.compile (h : Go o p s t k) {f : Pos p → Z} {z : Z} (e : Link δ p f z) :
    Silent δ o (f (entry p)) s z t k := by
  induction h generalizing z with
  | one m u =>
    exact Silent.tick (m := m (see o u)) fun b => e () _ b
  | @seq p q r s t i j hp hq ip iq =>
    refine (ip (f := fun x => f (.inl x)) (z:=f (.inr (entry q))) ?_).seq
      (iq (f := fun x => f (.inr x)) ?_)
    · intro u a b; refine (e (.inl u) a b).trans ?_; simp only [instr]; cases (instr p u a).1 <;> rfl
    · intro u a b; refine (e (.inr u) a b).trans ?_; simp only [instr]; cases (instr q u a).1 <;> rfl
  | @left r p q s t i hr hp ip =>
    refine Silent.seq (s:=s) (Silent.skip ?_) (ip (f:=fun x => f (some (.inl x))) ?_)
    · intro b; rw [e]; simp [entry,instr,hr,jump]
    · intro u a b; refine (e (some (.inl u)) a b).trans ?_; simp only [instr]; cases (instr p u a).1 <;> rfl
  | @right r p q s t i hr hq iq =>
    refine Silent.seq (s:=s) (Silent.skip ?_) (iq (f:=fun x => f (some (.inr x))) ?_)
    · intro b; rw [e]; simp [entry,instr,hr,jump]
    · intro u a b; refine (e (some (.inr u)) a b).trans ?_; simp only [instr]; cases (instr q u a).1 <;> rfl
  | @stop r p s hr =>
    exact Silent.skip fun b => by rw [e]; simp [entry,instr,hr,jump]
  | @more r p s u v i j hr hp hq ip iq =>
    refine (Silent.seq (s:=s) (Silent.skip ?_)
      (ip (f:=fun a => f (some a)) (z:=f none) ?_)).seq (iq e)
    · intro b; rw [e]; simp [entry,instr,hr,jump]
    · intro w a b; refine (e (some w) a b).trans ?_; simp only [instr,jump]; cases (instr p w a).1 <;> rfl

end

/- The compiler uses an actual Fin q, and exactly the operation and stack
   conventions in advance. -/
def reg (s : St) : Fin 4 → W := ![s.a,s.b,s.c,s.d]
def moves (m : Move) : Fin 4 → Op := ![m.1,m.2.1,m.2.2.1,m.2.2.2]

lemma reg_act (s : St) (m : Move) :
    (fun j => update (moves m j) (reg s j)) = reg (act m s) := by
  funext j
  fin_cases j <;> rfl

section
variable {Z : Type} [Finite Z] {n : ℕ}

def index (Z : Type) [Finite Z] :=
  @Fintype.equivFin Z (Fintype.ofFinite Z)

def machine (δ : Ctrl Z) (start : Z) : Machine where
  q := @Fintype.card Z (Fintype.ofFinite Z)
  start := index Z start
  step := fun z h r b =>
    let u := δ ((index Z).symm z) ⟨h 0,h 1,h 2,h 3,r⟩ b
    (index Z u.1,moves u.2.1,u.2.2)

def cfg (δ : Ctrl Z) (start x : Z) (s : St) (l : List (Sub n)) :
    Config (machine δ start) n := ⟨index Z x,reg s,l⟩

variable {δ : Ctrl Z} {I : Instance n} {x y : Z} {s v : St} {m : Move} {k : ℕ}

lemma tick_cfg (start : Z) (l : List (Sub n)) (b a : Bool)
    (h : δ x (see (oracle I) s) b = (y,m,a)) :
    advance (machine δ start) I (cfg δ start x s l) b =
      cfg δ start y (act m s) (if a then l ++ [mask n s.b] else l) := by
  simp only [advance,cfg,machine,Equiv.symm_apply_apply,reg_act]
  let u := δ x (see (oracle I) s) b
  change (⟨index Z u.1, reg (act u.2.1 s), if u.2.2 then l ++ [mask n s.b] else l⟩ :
      Config (machine δ start) n) = _
  unfold u
  rw [h]
  rfl

lemma Silent.run (h : Silent δ (oracle I) x s y v k) (start : Z) (l : List (Sub n))
    (w : W) (hw : k ≤ w.length) :
    w.foldl (advance (machine δ start) I) (cfg δ start x s l) =
      (w.drop k).foldl (advance (machine δ start) I) (cfg δ start y v l) := by
  induction h generalizing w with
  | tick hg =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      rw [List.foldl_cons,tick_cfg start l b false (hg b)]
      rfl
  | @seq x y z s t u i j _ _ hi hj =>
    rw [hi w (by omega),hj (w.drop i) (by rw [List.length_drop];omega),List.drop_drop]

lemma Silent.initialRun (h : Silent δ (oracle I) x s y v k) (start : Z) (l : List (Sub n))
    (w t : W) (hw : w.length = k) :
    (w++t).foldl (advance (machine δ start) I) (cfg δ start x s l) =
      t.foldl (advance (machine δ start) I) (cfg δ start y v l) := by
  rw [h.run start l (w++t) (by rw [List.length_append];omega), List.drop_left' hw]
end

lemma rounds_append {n : ℕ} (A : Machine) (I : Instance n) (x : Config A n) (w : W) :
    ∃ l, (w.foldl (advance A I) x).rounds = x.rounds ++ l := by
  induction w generalizing x with
  | nil => exact ⟨[],(List.append_nil _).symm⟩
  | cons b w ih =>
    obtain ⟨l,h⟩ := ih (advance A I x b)
    rw [List.foldl_cons,h]
    simp only [advance]
    split
    · exact ⟨_,List.append_assoc _ _ _⟩
    · exact ⟨l,rfl⟩

/- Initialization and one round. The run time for each fragment is bounded
   by a power of the current round number plus the input size plus two. -/
variable {n : ℕ}

section
variable (I : Instance n)

def scale (t : ℕ) := t + (input I).length + 2
def block (r : Seed I) (t : ℕ) :=
  duo (bits t) (duo (seedWord I r) (input I))

def initP (p : P) := P.seq initC (.seq storeC (.seq dup (.seq p (loadC false))))
def setupP := P.seq storeD (.seq nest (.seq (put false) nest))
def roundP (p : P) := P.seq clearB (.seq p (.seq splitWord present))

def blank : St := ⟨input I,[],[],[]⟩
def loading (k : ℕ) (v : W) : St :=
  ⟨duo (input I) [],[],List.replicate k true,v⟩
def frame (r : Seed I) (t : ℕ) (v : W) : St :=
  ⟨duo (block I r t) [],v,[],[]⟩

lemma goInit (p : P) (k : ℕ)
    (hp : Go (oracle I) p (two (input I) (input I) [])
      (two (bits (coins I)) (input I) []) k) :
    Go (oracle I) (initP p) (blank I) (loading I (coins I) [])
      (14*(input I).length+k+3*coins I+11) := by
  let x := input I
  have h := gInitC (oracle I) x [] [] []
  rw [List.append_nil] at h
  have ht := gTake (oracle I) (bits (coins I)) (duo x [])
  change Go _ _ _ ⟨_,[],(List.replicate (coins I) true).reverse,[]⟩
    (3*(List.replicate (coins I) true).length+2) at ht
  rw [List.reverse_replicate,List.length_replicate] at ht
  rw [show 14*(input I).length+k+3*coins I+11 =
    2*x.length+1+((1+(3*x.length+1))+(9*x.length+6+(k+(3*coins I+2)))) by unfold x;omega]
  exact h.seq ((gStoreC _ x [] [] []).seq ((gDup _ x []).seq (hp.seq ht)))

lemma goSetup (r : Seed I) :
    Go (oracle I) setupP (loading I 0 (seedWord I r).reverse)
      (frame I r 0 []) (11*coins I+13) := by
  rw [show 11*coins I+13 = 1+(3*(seedWord I r).length+1)+
    (8*(seedWord I r).length+5+(1+(8*0+5))) by rw [seed_len];omega]
  exact (gStoreD _ (seedWord I r) (duo (input I) []) [] []).seq
    ((gNest _ _ _ _).seq ((gPut _ false _ _ _ _).seq (gNest _ [] _ _)))

lemma goRound (r : Seed I) (t : ℕ) (v : W) (p : P) (k : ℕ)
    (hp : Go (oracle I) p (cell (block I r t) [])
      (cell (duo (reprSet (plan I r t)) (block I r (t+1))) []) k) :
    Go (oracle I) (roundP p) (frame I r t v)
      (frame I r (t+1) (reprSet (plan I r t))) (2*v.length+k+13*n+9) := by
  let u := reprSet (plan I r t)
  have hu : u.length = n := repr_len _
  rw [show 2*v.length+k+13*n+9 =
    2*v.length+1+(k+(8*u.length+5+(5*u.length+3))) by omega]
  exact (gClearB _ v (duo (block I r t) []) [] []).seq
    (hp.seq ((gSplit _ u _ []).seq (gPresent _ u _)))

end

def PreOK (p : P) (k : ℕ) :=
  ∀ {n} (I : Instance n), ∃ m, Go (oracle I) p (blank I) (loading I (coins I) []) m ∧
    m + coins I + 1 + (11*coins I+13) ≤ scale I 0 ^ k

def RoundOK (p : P) (k : ℕ) :=
  ∀ {n} (I : Instance n), 0 < n → ∀ (r : Seed I) (t : ℕ) (v : W), v.length ≤ n →
    ∃ m, Go (oracle I) p (frame I r t v) (frame I r (t+1) (reprSet (plan I r t))) m ∧
      m+1 ≤ scale I t ^ k

abbrev Inputs := Σ n, Instance n
def startB : Budget Inputs := ⟨fun x => scale x.2 0, fun _ => by unfold scale;omega⟩
def startC : Ctx Inputs :=
  ⟨fun x => oracle x.2,startB,fun x => input x.2,startB.self.mono (fun x => by
    change (input x.2).length ≤ scale x.2 0
    unfold scale
    omega)⟩

lemma preExists : ∃ p k, PreOK p k := by
  have h : Knows startC (fun x => x.2) := startC.id
  have hc := h.coins
  obtain ⟨p,k,hp⟩ := hc
  obtain ⟨l,hl⟩ := ((((startC.hs.times 14).add (startC.b.power k)).add
    (h.coins.small.times 15)).plus 25)
  refine ⟨initP p,l,?_⟩
  intro n I
  obtain ⟨m,hm,gm⟩ := hp ⟨n,I⟩ (duo (input I) [])
  refine ⟨_,goInit I p m gm,?_⟩
  have ht : 14*(input I).length + scale I 0 ^ k + 15*coins I + 25 ≤ scale I 0 ^ l :=
    hl ⟨n,I⟩
  change m ≤ scale I 0 ^ k at hm
  omega

structure Frame where
  n : ℕ
  hn : 0 < n
  I : Instance n
  r : Seed I
  t : ℕ

def frameB : Budget Frame := ⟨fun x => scale x.I x.t,fun _ => by unfold scale;omega⟩

lemma coins_bound : Small frameB fun x => coins x.I := by
  have h : Knows startC (fun x => x.2) := startC.id
  obtain ⟨k,hk⟩ := h.coins.small
  refine ⟨k,fun x => (hk ⟨x.n,x.I⟩).trans ?_⟩
  apply Nat.pow_le_pow_left
  change scale x.I 0 ≤ scale x.I x.t
  unfold scale
  omega

def frameC : Ctx Frame where
  o := fun x => oracle x.I
  b := frameB
  src := fun x => block x.I x.r x.t
  hs := by
    unfold block
    apply smallDuo
    · apply frameB.self.mono
      intro x
      rw [show (bits x.t).length = x.t from sz_nat _]
      change x.t ≤ scale x.I x.t
      unfold scale
      omega
    apply smallDuo
    · exact coins_bound.mono fun _ => (seed_len _ _).le
    · apply frameB.self.mono
      intro x
      change (input x.I).length ≤ scale x.I x.t
      unfold scale
      omega

lemma roundExists : ∃ p k, RoundOK p k := by
  have h : Can frameC (fun x => duo (bits x.t) (duo (seedWord x.I x.r) (input x.I))) :=
    frameC.id
  have hi : Knows frameC (fun x => x.I) := h.snd.snd
  have ht : Comp frameC Frame.t := h.fst
  have hg := hi.plan (r := Frame.r) Frame.hn (fun _ => rfl) h.snd.fst.toList ht
  obtain ⟨p,k,hp⟩ := hg.repr.toRaw.pair (ht.succ.raw.pair h.snd)
  obtain ⟨l,hl⟩ := (((hi.num.small.times 15).add (frameC.b.power k)).plus 10)
  refine ⟨roundP p,l,?_⟩
  intro n I hn r t v hv
  let x : Frame := ⟨n,hn,I,r,t⟩
  obtain ⟨m,hm,gm⟩ := hp x []
  refine ⟨_,goRound I r t v p m gm,?_⟩
  have hx : 15*n + scale I t ^ k + 10 ≤ scale I t ^ l := hl x
  change m ≤ scale I t ^ k at hm
  omega

/- The driver has three deterministic subprograms, a sampling state, and an
   emitting state. During sampling it uses exactly one fresh bit per clock tick. -/
abbrev Label (p q : P) := Pos p ⊕ Option (Pos setupP) ⊕ Option (Pos q)

def launch (p q : P) : Label p q := .inl (entry p)
def sampling (p q : P) : Label p q := .inr (.inl none)
def loadingAt (p q : P) (x : Pos setupP) : Label p q := .inr (.inl (some x))
def roundAt (p q : P) (x : Pos q) : Label p q := .inr (.inr (some x))
def writing (p q : P) : Label p q := .inr (.inr none)

def invoke {Z : Type} (p : P) (f : Pos p → Z) (z : Z) (x : Pos p) (e : Eye) :=
  (jump f z (instr p x e).1,(instr p x e).2,false)

def drive (p q : P) : Ctrl (Label p q)
  | .inl x, e, _ => invoke p Sum.inl (sampling p q) x e
  | .inr (.inl none), e, b =>
    if e.c.isSome then (sampling p q,(.keep,.keep,.pop,.push b),false)
    else (loadingAt p q (entry setupP),nop,false)
  | .inr (.inl (some x)), e, _ => invoke setupP (loadingAt p q) (roundAt p q (entry q)) x e
  | .inr (.inr (some x)), e, _ => invoke q (roundAt p q) (writing p q) x e
  | .inr (.inr none), _, _ => (roundAt p q (entry q),nop,true)

def engine (p q : P) := machine (drive p q) (launch p q)

variable {n : ℕ} (p q : P) (I : Instance n)

def exec (z : Label p q) (s : St) (l : List (Sub n)) (w : W) :=
  w.foldl (advance (engine p q) I) (cfg (drive p q) (launch p q) z s l)

lemma load_chain (w v t : W) :
    exec p q I (sampling p q) (loading I w.length v) [] (w++t) =
      exec p q I (sampling p q) (loading I 0 (w.reverse ++ v)) [] t := by
  induction w generalizing v with
  | nil => rfl
  | cons b w ih =>
    have h : drive p q (sampling p q) (see (oracle I) (loading I (b::w).length v)) b =
        (sampling p q,(.keep,.keep,.pop,.push b),false) := by rfl
    unfold exec engine
    rw [List.cons_append,List.foldl_cons,tick_cfg _ _ _ _ h]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::v)

lemma load_finish (r : Seed I) (w : W) (hw : 1+(11*coins I+13) ≤ w.length) :
    exec p q I (sampling p q) (loading I (coins I) []) [] (seedWord I r ++ w) =
      exec p q I (roundAt p q (entry q)) (frame I r 0 []) [] (w.drop (1+(11*coins I+13))) := by
  have h := load_chain p q I (seedWord I r) [] w
  rw [seed_len,List.append_nil] at h
  rw [h]
  cases w with
  | nil => simp at hw
  | cons b t =>
    have he : drive p q (sampling p q) (see (oracle I) (loading I 0 (seedWord I r).reverse)) b =
        (loadingAt p q (entry setupP),nop,false) := rfl
    have hl : Link (drive p q) setupP (loadingAt p q) (roundAt p q (entry q)) :=
      fun _ _ _ => rfl
    unfold exec engine
    rw [List.foldl_cons,tick_cfg _ _ _ _ he]
    rw [← List.drop_drop]
    exact ((goSetup I r).compile hl).run (launch p q) [] t (by rw [List.length_cons] at hw;omega)

lemma init_eq :
    (⟨(engine p q).start,fun j => if j = 0 then input I else [],[]⟩ : Config (engine p q) n) =
    cfg (drive p q) (launch p q) (launch p q) (blank I) [] := by
  have h : (fun j : Fin 4 => if j = 0 then input I else []) = reg (blank I) := by
    funext j
    fin_cases j <;> rfl
  rw [h]
  rfl

def part (I : Instance n) (r : Seed I) (t k : ℕ) :=
  (List.range' t k).map (plan I r)

lemma scale_mono {i j : ℕ} (h : i ≤ j) : scale I i ≤ scale I j := by
  unfold scale
  omega

lemma run_rounds {a : ℕ} (hq : RoundOK q a) (hn : 0 < n) (r : Seed I) (T : ℕ)
    (k t : ℕ) (ht : t+k ≤ T) (v : W) (hv : v.length ≤ n) (l : List (Sub n)) (w : W)
    (hw : k * scale I T ^ a ≤ w.length) :
    ∃ f, (exec p q I (roundAt p q (entry q)) (frame I r t v) l w).rounds =
      l ++ (part I r t k ++ f) := by
  induction k generalizing t v l w with
  | zero =>
    have h := rounds_append (engine p q) I
      (cfg (drive p q) (launch p q) (roundAt p q (entry q)) (frame I r t v) l) w
    simpa [exec,part,cfg] using h
  | succ k ih =>
    obtain ⟨m,gm,hm⟩ := hq I hn r t v hv
    have hcost : m+1 ≤ scale I T ^ a :=
      hm.trans (Nat.pow_le_pow_left (scale_mono I (by omega)) a)
    rw [Nat.succ_mul] at hw
    have hl : Link (drive p q) q (roundAt p q) (writing p q) := fun _ _ _ => rfl
    have hs := (gm.compile hl).run (launch p q) l w (by omega)
    unfold exec engine
    rw [hs]
    have hd := List.length_drop (i := m) (l := w)
    cases he : w.drop m with
    | nil => rw [he,List.length_nil] at hd;omega
    | cons b u =>
      rw [he,List.length_cons] at hd
      let R := reprSet (plan I r t)
      have hwrite : drive p q (writing p q) (see (oracle I) (frame I r (t+1) R)) b =
          (roundAt p q (entry q),nop,true) := rfl
      rw [List.foldl_cons,tick_cfg _ _ _ _ hwrite]
      obtain ⟨f,hf⟩ := ih (t+1) (by omega) R (repr_len _).le (l++[plan I r t]) u (by omega)
      refine ⟨f,?_⟩
      change (exec p q I (roundAt p q (entry q)) (frame I r (t+1) R)
        (l ++ [mask n (reprSet (plan I r t))]) u).rounds = _
      rw [mask_repr,hf]
      simp [part,List.range'_succ,List.append_assoc]

def Implements (A : Machine) (k : ℕ) :=
  ∀ {n} (I : Instance n), 0 < n → ∀ T : ℕ, ∃ m,
    m + coins I ≤ scale I T ^ k ∧
    ∀ (r : Seed I) (a b : W), a.length = m →
      (a ++ (seedWord I r ++ b)).length = scale I T ^ k →
      ∃ u, ((a ++ (seedWord I r ++ b)).foldl (advance A I)
        ⟨A.start,fun j => if j = 0 then input I else [],[]⟩).rounds = part I r 0 T ++ u

lemma power_budget (i j : ℕ) :
    ∃ k : ℕ, ∀ (s T : ℕ), 2 ≤ s → T ≤ s → s ^ i + T * s ^ j ≤ s ^ k := by
  refine ⟨max i j + 2,?_⟩
  intro s T hs hT
  have hp : 0 < s := by omega
  have hi := Nat.pow_le_pow_right hp (show i ≤ max i j + 1 by omega)
  have hj := (Nat.mul_le_mul hT (Nat.pow_le_pow_right hp (le_max_right i j)))
  rw [← pow_succ'] at hj
  rw [show max i j + 2 = max i j + 1 + 1 by omega, pow_succ']
  have hb := Nat.mul_le_mul_right (s ^ (max i j+1)) hs
  omega

lemma implements : ∃ A k, Implements A k := by
  obtain ⟨p,i,hp⟩ := preExists
  obtain ⟨q,j,hq⟩ := roundExists
  obtain ⟨k,hk⟩ := power_budget i j
  refine ⟨engine p q,k,?_⟩
  intro n I hn T
  obtain ⟨m,hm,ht⟩ := hp I
  have htotal := hk (scale I T) T (by unfold scale;omega) (by unfold scale;omega)
  have hpre := ht.trans (Nat.pow_le_pow_left (scale_mono I (Nat.zero_le T)) i)
  refine ⟨m,by omega,?_⟩
  intro r a b ha hb
  rw [List.length_append,List.length_append,seed_len] at hb
  have he : Link (drive p q) p Sum.inl (sampling p q) := fun _ _ _ => rfl
  rw [init_eq]
  have hrun := (hm.compile he).initialRun (launch p q) [] a (seedWord I r ++ b) ha
  unfold engine
  unfold launch at hrun ⊢
  rw [hrun]
  have hf := load_finish p q I r b (by omega)
  change ∃ u, (exec p q I (sampling p q) (loading I (coins I) []) []
    (seedWord I r ++ b)).rounds = _
  rw [hf]
  exact run_rounds p q I hq hn r T T 0 (by omega) [] (by simp) []
    _ (by rw [List.length_drop];omega)

/- Uniform averages. The resampling identity is a permutation of the finite
   sample space with one auxiliary uniform coordinate. -/
def av {α : Type} [Fintype α] (f : α → ℝ) := (∑ x, f x) / (Fintype.card α : ℝ)

section
variable {α β : Type} [Fintype α] [Fintype β] {f g : α → ℝ}

lemma av_eq (h : ∀ x, f x = g x) : av f = av g := congrArg av (funext h)
lemma av_le (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)
lemma av_nonneg (h : ∀ x, 0 ≤ f x) : 0 ≤ av f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)
@[simp] lemma av_const [Nonempty α] (x : ℝ) : av (fun _ : α => x) = x := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [av, nsmul_eq_mul, mul_div_cancel_left₀,h]
lemma av_add (f g : α → ℝ) : av (fun x => f x + g x) = av f + av g := by
  simp only [av,Finset.sum_add_distrib,add_div]
lemma av_sub (f g : α → ℝ) : av (fun x => f x - g x) = av f - av g := by
  simp only [av,Finset.sum_sub_distrib,sub_div]
lemma av_mul (a : ℝ) (f : α → ℝ) : av (fun x => a*f x) = a*av f := by
  simp only [av,← Finset.mul_sum, mul_div_assoc]
lemma av_mul' (a : ℝ) (f : α → ℝ) : av (fun x => f x*a) = av f*a := by
  simp only [av,← Finset.sum_mul]
  ring
lemma av_sum {γ : Type} (s : Finset γ) (f : α → γ → ℝ) :
    av (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, av (fun x => f x i) := by
  unfold av
  rw [Finset.sum_comm,Finset.sum_div]
lemma av_comm (f : α → β → ℝ) :
    av (fun x => av (f x)) = av (fun y => av fun x => f x y) := by
  simp only [av,← Finset.sum_div]
  rw [Finset.sum_comm]
  ring
lemma av_prod (f : α × β → ℝ) :
    av f = av (fun x => av fun y => f (x,y)) := by
  unfold av
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma av_equiv (e : α ≃ β) (g : β → ℝ) : av (fun x => g (e x)) = av g := by
  unfold av
  rw [Equiv.sum_comp e g, Fintype.card_congr e]

lemma av_update [DecidableEq α] [Nonempty β] (i : α) (h : (α → β) → ℝ) :
    av (fun u : α → β => av fun z => h (Function.update u i z)) = av h := by
  let e : (α → β) × β ≃ (α → β) × β :=
    { toFun := fun a => (Function.update a.1 i a.2,a.1 i)
      invFun := fun a => (Function.update a.1 i a.2,a.1 i)
      left_inv := fun a => by simp
      right_inv := fun a => by simp }
  have he := av_equiv e (fun a => h a.1)
  rw [av_prod,av_prod (fun a : (α → β) × β => h a.1)] at he
  simpa [e] using he

lemma av_single [DecidableEq α] (a : α) (x : ℝ) :
    av (fun z => if z = a then x else 0) = x / (Fintype.card α : ℝ) := by
  simp [av]

end

/- The machine has no access to the length of the random tape. Any ignored
   bits on either side of the seed block average out exactly. -/
abbrev Tape (m : ℕ) := Fin m → Bool

variable {n : ℕ}

section
variable (I : Instance n)

def packTape (m d : ℕ) (x : Tape m × Seed I × Tape d) :=
  List.ofFn x.1 ++ (seedWord I x.2.1 ++ List.ofFn x.2.2)

lemma pack_len (m d : ℕ) (x : Tape m × Seed I × Tape d) :
    (packTape I m d x).length = m + (coins I + d) := by simp [packTape]

lemma pack_inj (m d : ℕ) : Function.Injective (packTape I m d) := by
  rintro ⟨x,r,y⟩ ⟨a,s,b⟩ h
  unfold packTape at h
  dsimp only at h
  obtain ⟨hx,hr⟩ := List.append_inj h (by simp)
  obtain ⟨hr,hy⟩ := List.append_inj hr (by simp)
  rw [List.ofFn_injective hx,seed_inj I hr,List.ofFn_injective hy]

def tapeEquiv (m d B : ℕ) (h : m + (coins I + d) = B) :
    (Tape m × Seed I × Tape d) ≃ Tape B :=
  Equiv.ofBijective (fun x => vector (packTape I m d x) ((pack_len I m d x).trans h))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y e => pack_inj I m d (by simpa using congrArg List.ofFn e),
        by
          rw [Fintype.card_prod,Fintype.card_prod,seed_card]
          simp only [Tape,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← h,pow_add]⟩)

lemma part_len (r : Seed I) (T : ℕ) : (part I r 0 T).length = T :=
  by simp [part]

def sched (T : ℕ) (r : Seed I) (t : Fin T) := plan I r t.val

lemma part_prefix (r : Seed I) (T : ℕ) (u : List (Sub n)) :
    firstRounds T (part I r 0 T ++ u) = sched I T r := by
  funext t
  have ht : t.val < (part I r 0 T).length := by rw [part_len];exact t.isLt
  rw [firstRounds,List.getD_append _ _ _ _ ht]
  simp [sched,List.getD,part,t.isLt]

end

lemma machine_law {A : Machine} {k : ℕ} (ha : Implements A k) (I : Instance n)
    (hn : 0 < n) (T : ℕ) :
    let B := scale I T ^ k
    (∀ w : Tape B, ∃ r, T ≤ (run A I w).length ∧ firstRounds T (run A I w) = sched I T r) ∧
      av (fun w : Tape B => reward I (firstRounds T (run A I w))) =
      av (fun r => reward I (sched I T r)) := by
  intro B
  obtain ⟨m,hm,hp⟩ := ha I hn T
  let d := B - (m + coins I)
  have hd : m + (coins I + d) = B := by unfold d B;omega
  let e := tapeEquiv I m d B hd
  have h (x : Tape m × Seed I × Tape d) :
      T ≤ (run A I (e x)).length ∧ firstRounds T (run A I (e x)) = sched I T x.2.1 := by
    have hw : List.ofFn (e x) = packTape I m d x := vec_list _ ((pack_len I m d x).trans hd)
    obtain ⟨u,hu⟩ := hp x.2.1 (List.ofFn x.1) (List.ofFn x.2.2) List.length_ofFn
      ((pack_len I m d x).trans hd)
    unfold run
    rw [hw,packTape,hu,List.length_append,part_len,part_prefix]
    exact ⟨by omega,rfl⟩
  constructor
  · intro w
    obtain ⟨x,rfl⟩ := e.surjective w
    exact ⟨_,h x⟩
  · rw [← av_equiv e]
    calc
      _ = av (fun x : Tape m × Seed I × Tape d => reward I (sched I T x.2.1)) :=
        av_eq fun x => by rw [(h x).2]
      _ = _ := by simp only [av_prod,av_const]

/- All the rank facts needed below follow from finite augmentation. A blocked
   element is either already selected or cannot be added independently. -/
variable {n : ℕ}

section
variable (I : Instance n)

def ok (s : Sub n) := I.M.Indep (s : Set (Fin n))
def blocked (s : Sub n) (i : Fin n) :=
  i ∈ s ∨ ¬ok I (insert i s)
def cap (l : List (Fin n)) (s : Sub n) : ℝ :=
  (greedy I l s).card
def gain (l : List (Fin n)) (i : Fin n) (s : Sub n) :=
  cap I l (insert i s) - cap I l s
def spare (l : List (Fin n)) (s : Sub n) :=
  s \ greedy I l s

end


section
variable {I : Instance n} {l v : List (Fin n)} {s r a d : Sub n} {i : Fin n}

lemma ok.subset (h : ok I s) (ha : a ⊆ s) : ok I a :=
  Matroid.Indep.subset h (Finset.coe_subset.mpr ha)

lemma blocked.mono (h : blocked I a i) (ha : a ⊆ d) : blocked I d i := by
  rcases h with h|h
  · exact Or.inl (ha h)
  · exact Or.inr fun hd => h (hd.subset (Finset.insert_subset_insert i ha))

lemma ok.block_card (ha : ok I a) (hd : ok I d) (h : ∀ i ∈ d, blocked I a i) :
    d.card ≤ a.card := by
  by_contra! hl
  obtain ⟨j,hj,hja,hk⟩ := Matroid.Indep.augment_finset ha hd hl
  exact ((h j hj).resolve_left hja) (by simpa [ok] using hk)

lemma gr_extend (I : Instance n) (l : List (Fin n)) (s : Sub n) (i : Fin n) :
    greedy I l s ⊆ greedy I (l ++ [i]) s := by
  rw [gr_last,tryAdd]
  split
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.refl _

lemma gr_ok (I : Instance n) (l : List (Fin n)) (s : Sub n) :
    ok I (greedy I l s) := by
  induction l using List.reverseRecOn with
  | nil => simp [ok]
  | append_singleton l i ih =>
    rw [gr_last,tryAdd]
    split
    · exact (by assumption : i ∈ s ∧ I.M.Indep (↑(insert i (greedy I l s) : Sub n) : Set (Fin n))).2
    · exact ih

lemma gr_mem (hi : i ∈ greedy I l s) : i ∈ s ∧ i ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton l j ih =>
    rw [gr_last,tryAdd] at hi
    simp only [List.mem_append,List.mem_singleton]
    grind

lemma gr_block (I : Instance n) (hi : i ∈ l) (hs : i ∈ s) :
    blocked I (greedy I l s) i := by
  induction l using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton l j ih =>
    rcases List.mem_append.mp hi with hm | hm
    · exact (ih hm).mono (gr_extend _ _ _ _)
    have he := List.mem_singleton.mp hm
    subst j
    rw [gr_last,tryAdd]
    split
    · exact Or.inl (Finset.mem_insert_self _ _)
    · rename_i h
      exact Or.inr fun ho => h ⟨hs,ho⟩

lemma gr_max (ha : ok I a) (h : ∀ i ∈ a, i ∈ s ∧ i ∈ l) :
    a.card ≤ (greedy I l s).card :=
  (gr_ok _ _ _).block_card ha fun i hi => gr_block _ (h i hi).2 (h i hi).1

lemma gr_agree (I : Instance n) (h : ∀ i ∈ l, i ∈ r ↔ i ∈ s) :
    greedy I l r = greedy I l s := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l j ih =>
    rw [gr_last,gr_last, ih (fun i hi => h i (List.mem_append_left _ hi))]
    simp only [tryAdd,h j (by simp)]

lemma gr_miss (h : i ∉ greedy I l (insert i s)) :
    greedy I l (insert i s) = greedy I l s := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l j ih =>
    have prev := ih (fun e => h (gr_extend _ _ _ _ e))
    rw [gr_last,tryAdd] at h
    rw [gr_last,gr_last]
    unfold tryAdd
    grind

lemma gr_prefix (I : Instance n) (s : Sub n) (hl : (l++v).Nodup) (hi : i ∈ l) :
    i ∈ greedy I (l++v) s ↔ i ∈ greedy I l s := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v j ih =>
    rw [← List.append_assoc] at hl ⊢
    have hpair := List.nodup_append.mp hl
    have hne : i ≠ j := by
      intro he
      exact hpair.2.2 i (List.mem_append_left v hi) j (by simp) he
    rw [gr_last,tryAdd]
    split <;> simp [hne,ih hpair.1]

lemma cap_nonneg (I : Instance n) (l : List (Fin n)) (s : Sub n) : 0 ≤ cap I l s :=
  Nat.cast_nonneg _

@[simp] lemma cap_empty (I : Instance n) (l : List (Fin n)) : cap I l ∅ = 0 := by
  have he : greedy I l ∅ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ h =>
    Finset.notMem_empty _ (gr_mem h).1
  simp [cap,he]

lemma cap_mono (I : Instance n) (l : List (Fin n)) (h : r ⊆ s) :
    cap I l r ≤ cap I l s := by
  apply Nat.cast_le.mpr
  exact gr_max (gr_ok _ _ _) fun i hi => ⟨h (gr_mem hi).1,(gr_mem hi).2⟩

lemma gain_nonneg (I : Instance n) (l : List (Fin n)) (i : Fin n) (s : Sub n) :
    0 ≤ gain I l i s := sub_nonneg.mpr (cap_mono _ _ (Finset.subset_insert _ _))

lemma gain_mem (I : Instance n) (l : List (Fin n)) (hi : i ∈ s) :
    gain I l i s = 0 := by rw [gain,Finset.insert_eq_of_mem hi,sub_self]

lemma gain_le (I : Instance n) (l : List (Fin n)) (i : Fin n) (s : Sub n) :
    gain I l i s ≤ 1 := by
  let a := greedy I l (insert i s)
  have h : (a.erase i).card ≤ (greedy I l s).card := by
    apply gr_max ((gr_ok I l (insert i s)).subset (Finset.erase_subset i a))
    intro j hj
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
    exact ⟨(Finset.mem_insert.mp (gr_mem hm).1).resolve_left hne,(gr_mem hm).2⟩
  have ha : a.card ≤ 1 + (greedy I l s).card := by
    have he := Finset.pred_card_le_card_erase (s := a) (a := i)
    omega
  rw [gain,sub_le_iff_le_add,cap,cap]
  exact_mod_cast ha

lemma gain_full (hi : i ∈ l) (hu : ¬blocked I (greedy I l s) i) :
    1 ≤ gain I l i s := by
  unfold blocked at hu
  push Not at hu
  have h : (insert i (greedy I l s)).card ≤ (greedy I l (insert i s)).card := by
    apply gr_max hu.2
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hm
    · exact ⟨Finset.mem_insert_self _ _,hi⟩
    · exact ⟨Finset.mem_insert_of_mem (gr_mem hm).1,(gr_mem hm).2⟩
  rw [Finset.card_insert_of_notMem hu.1] at h
  rw [gain,le_sub_iff_add_le,add_comm,cap,cap]
  exact_mod_cast h

def hit (s : Sub n) (i : Fin n) : ℝ := if i ∈ s then 1 else 0

lemma hit_nonneg (s : Sub n) (i : Fin n) : 0 ≤ hit s i := by unfold hit; split <;> norm_num
lemma hit_mem (hi : i ∈ s) : hit s i = 1 := if_pos hi
lemma hit_not (hi : i ∉ s) : hit s i = 0 := if_neg hi

/- Force i into the offer. Either greedy takes it or its first pass does not
   change. The latter alternative lets us run the same argument on the rejects. -/
def doubleHit (I : Instance n) (l : List (Fin n)) (s : Sub n) (i : Fin n) :=
  hit (greedy I l s) i + hit (greedy I l (spare I l s)) i

lemma double_nonneg (I : Instance n) (l : List (Fin n)) (s : Sub n) (i : Fin n) :
    0 ≤ doubleHit I l s i := add_nonneg (hit_nonneg _ _) (hit_nonneg _ _)

lemma double_full (hi : i ∈ l) (hu : ¬blocked I (greedy I l (spare I l s)) i) :
    1 ≤ doubleHit I l (insert i s) i := by
  by_cases h : i ∈ greedy I l (insert i s)
  · rw [doubleHit,hit_mem h]
    exact le_add_of_nonneg_right (hit_nonneg _ _)
  have he := gr_miss h
  have hj : i ∉ greedy I l s := he ▸ h
  have hs : spare I l (insert i s) = insert i (spare I l s) := by
    unfold spare
    rw [he]
    ext; simp; grind
  have hk : i ∈ greedy I l (insert i (spare I l s)) := by
    by_contra hg
    apply hu
    rw [← gr_miss hg]
    exact gr_block I hi (Finset.mem_insert_self _ _)
  rw [doubleHit,hs,hit_mem hk]
  exact le_add_of_nonneg_left (hit_nonneg _ _)
end

/- Spacing is deterministic for every seed, even across pair boundaries. -/
variable {n : ℕ}

lemma due_gap {I : Instance n} {b : Bool} {u : Off I} {t v : ℕ} {i : Fin n}
    (ht : i ∈ due I b u t) (hv : i ∈ due I b u v) (h : t < v) :
    t + period I b i ≤ v := by
  rw [mem_due] at ht hv
  have he : t ≡ v [MOD period I b i] := ht.symm.trans hv
  exact he.add_le_of_lt h

section
variable (I : Instance n)

lemma due_disjoint (u : Off I) (t : ℕ) :
    Disjoint (due I true u t) (due I true u (t+1)) := by
  apply Finset.disjoint_left.mpr
  intro i ha hb
  have h := due_gap ha hb (by omega)
  have hi := I.hd i
  simp only [period,Bool.toNat_true] at h
  omega

lemma play_simple (u : Off I) (t : ℕ) :
    play I false u t = greedy I (priority I) (due I false u t) := by
  simp [play,pool]

lemma play_even (u : Off I) (t : ℕ) (ht : t%2 = 0) :
    play I true u t = greedy I (priority I) (due I true u t) := by
  simp [play,pool,ht]

lemma play_odd (u : Off I) (t : ℕ) (ht : t%2 = 0) :
    play I true u (t+1) =
      greedy I (priority I) (due I true u (t+1) ∪ spare I (priority I) (due I true u t)) := by
  have hh : (t+1)%2 = 1 := by omega
  simp [play,pool,hh,spare]

lemma original {I : Instance n} {u : Off I} {t : ℕ} {i : Fin n}
    (h : i ∈ play I true u t) :
    i ∈ due I true u t ∨
      t%2 = 1 ∧ i ∈ due I true u (t-1) ∧ i ∉ play I true u (t-1) := by
  have hp := (gr_mem h).1
  by_cases ht : t%2 = 1
  · have he : (t-1)%2 = 0 := by omega
    rw [play_even _ _ _ he]
    simpa [pool,ht] using hp
  · left
    simpa [pool,ht] using hp

lemma play_gap {I : Instance n} {b : Bool} {u : Off I} {i : Fin n} {t v : ℕ}
    (h : t < v) (ht : i ∈ play I b u t) (hv : i ∈ play I b u v) :
    t + I.d i ≤ v := by
  cases b with
  | false =>
    rw [play_simple] at ht hv
    exact due_gap (gr_mem ht).1 (gr_mem hv).1 h
  | true =>
    have use {x y : ℕ} (hx : i ∈ due I true u x) (hy : i ∈ due I true u y)
        (hxy : x < y) : x + (I.d i+1) ≤ y := due_gap hx hy hxy
    rcases original hv with h1|⟨h1,h2,h3⟩
    · rcases original ht with h4|⟨_,h4,_⟩
      · have := use h4 h1 h; omega
      · have := use h4 h1 (by omega); omega
    · have hne : t ≠ v-1 := by intro he; rw [he] at ht;exact h3 ht
      rcases original ht with h4|⟨_,h4,_⟩ <;>
        have := use h4 h2 (by omega) <;> omega

lemma plan_feasible (T : ℕ) (r : Seed I) :
    feasible I (sched I T r) := by
  constructor
  · intro t
    unfold sched plan
    split
    · exact gr_ok _ _ _
    · simp
  · intro t v h i ht hv
    unfold sched plan at ht hv
    split at ht
    · split at hv
      · have hl : t.val < v.val := h
        have hg := play_gap (t := t.val-D I) (v := v.val-D I) (by omega) ht hv
        omega
      · simp at hv
    · simp at ht

end

/- Benchmark frequencies, normalized by T+D. Each selected occurrence
   owns d distinct clock positions. This also treats a delay crossing the horizon. -/
variable {n T : ℕ}

section
variable (I : Instance n)

def wt (s : Sub n) : ℝ := ∑ i ∈ s, (I.w i : ℝ)

lemma wt_nonneg (s : Sub n) : 0 ≤ wt I s :=
  Finset.sum_nonneg fun i _ => by exact_mod_cast (I.hw i).1

lemma wt_le {I : Instance n} {s : Sub n} (hs : ok I s) :
    wt I s ≤ (rank I : ℝ) := by
  have h : s.card ≤ rank I := Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ s,hs⟩)
  calc
    _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ => by exact_mod_cast (I.hw i).2
    _ = (s.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast h

lemma sum_hit (s a : Sub n) : ∑ i ∈ s, hit a i = ((s ∩ a).card : ℝ) := by
  simp [hit]

@[simp] lemma total_hit (a : Sub n) : ∑ i, hit a i = (a.card : ℝ) := by
  rw [sum_hit,Finset.univ_inter]

lemma wt_sum (s : Sub n) :
    ∑ i, (I.w i : ℝ) * hit s i = wt I s := by
  simp [wt,hit]

def norm (T : ℕ) : ℝ := (T : ℝ) + D I

lemma norm_pos (hT : 0 < T) : 0 < norm I T := by
  unfold norm
  positivity

structure Load (I : Instance n) where
  x : Fin n → ℝ
  nn : ∀ i, 0 ≤ x i
  limit : ∀ i, x i * I.d i ≤ 1
  block : ∀ (a b : Sub n), ok I a → (∀ i ∈ b, blocked I a i) →
    ∑ i ∈ b, x i ≤ (a.card : ℝ)

def vol {I : Instance n} (X : Load I) (s : Sub n) := ∑ i ∈ s, X.x i

lemma uses (S : Fin T → Sub n) (hs : feasible I S) (i : Fin n) :
    (∑ t, hit (S t) i) * I.d i ≤ norm I T := by
  let U := Finset.univ.filter fun t => i ∈ S t
  let f : U × Fin (I.d i) → Fin (T + D I) :=
    fun y => ⟨y.1.val.val+y.2.val,Nat.add_lt_add y.1.val.isLt (y.2.isLt.trans_le (d_le I i))⟩
  have hinj : Function.Injective f := by
    intro a b he
    have h : a.1.val.val + a.2.val = b.1.val.val + b.2.val := congrArg Fin.val he
    have space (a b : U × Fin (I.d i)) (ab : a.1.val < b.1.val) :=
      hs.2 _ _ ab i (Finset.mem_filter.mp a.1.property).2 (Finset.mem_filter.mp b.1.property).2
    rcases lt_trichotomy a.1.val b.1.val with lt|eq|gt
    · have := space _ _ lt; omega
    · exact Prod.ext (Subtype.ext eq) (Fin.ext (by rw [eq] at h; omega))
    · have := space _ _ gt; omega
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_fin] at hc
  simp only [hit,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,norm]
  exact_mod_cast hc

def bench (S : Fin T → Sub n) (hs : feasible I S) (hT : 0 < T) : Load I where
  x := fun i => (∑ t, hit (S t) i) / norm I T
  nn := fun i => div_nonneg (Finset.sum_nonneg fun t _ => hit_nonneg _ _) (norm_pos I hT).le
  limit := by
    intro i
    rw [div_mul_eq_mul_div,div_le_iff₀ (norm_pos I hT),one_mul]
    exact uses I S hs i
  block := by
    intro a b ha hb
    rw [← Finset.sum_div,div_le_iff₀ (norm_pos I hT),Finset.sum_comm]
    calc
      _ ≤ ∑ _t : Fin T, (a.card : ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        rw [sum_hit]
        apply Nat.cast_le.mpr
        apply ha.block_card
        · exact (show ok I (S t) from hs.1 t).subset Finset.inter_subset_right
        · exact fun i hi => hb i (Finset.mem_inter.mp hi).1
      _ = (a.card : ℝ) * T := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold norm; simp) (by positivity)

lemma bench_value (S : Fin T → Sub n) (hs : feasible I S) (hT : 0 < T) :
    ∑ i, (I.w i : ℝ) * (bench I S hs hT).x i = reward I S / norm I T := by
  simp only [bench,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [wt_sum,wt,reward]

lemma ratio_le_rank (S : Fin T → Sub n) (hs : feasible I S) (hT : 0 < T) :
    reward I S / norm I T ≤ rank I := by
  apply (div_le_iff₀ (norm_pos I hT)).mpr
  calc
    _ ≤ ∑ _t : Fin T, (rank I : ℝ) :=
      Finset.sum_le_sum fun t _ => wt_le (I := I) (s := S t) (hs.1 t)
    _ = (rank I : ℝ)*T := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold norm; simp) (by positivity)

def short (l : List (Fin n)) := l.toFinset.filter fun i => I.d i ≤ 100
def long (l : List (Fin n)) := l.toFinset.filter fun i => ¬I.d i ≤ 100

end

section
variable {I : Instance n} (X : Load I) (l : List (Fin n))

lemma vol_nn (s : Sub n) : 0 ≤ vol X s := Finset.sum_nonneg fun i _ => X.nn i

lemma vol_split : vol X (short I l) + vol X (long I l) = vol X l.toFinset :=
  Finset.sum_filter_add_sum_filter_not _ _ _

lemma small_long (i : Fin n) (hi : i ∈ long I l) : X.x i ≤ 1/100 := by
  have hl := (Finset.mem_filter.mp hi).2
  have ht : (100 : ℝ) ≤ I.d i := by exact_mod_cast (show 100 ≤ I.d i by omega)
  have hh := mul_le_mul_of_nonneg_left ht (X.nn i)
  linarith [X.limit i]

lemma spent (a : Sub n) :
    (∑ i ∈ long I l, X.x i * hit a i) ≤ (a.card : ℝ)/100 := by
  calc
    _ ≤ ∑ i ∈ long I l, (1/100)*hit a i :=
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (small_long X l i hi) (hit_nonneg _ _)
    _ = 1/100*((long I l ∩ a).card : ℝ) := by rw [← Finset.mul_sum,sum_hit]
    _ ≤ _ := by
      have h : ((long I l ∩ a).card : ℝ) ≤ a.card :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
      linarith

lemma charge (b a : Sub n) (ha : ok I a) (g : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hf : ∀ i ∈ b, ¬blocked I a i → 1 ≤ g i) :
    vol X b ≤ (a.card : ℝ) + ∑ i ∈ b, X.x i * g i := by
  let u := b.filter (blocked I a)
  have h := X.block a u ha fun i hi => (Finset.mem_filter.mp hi).2
  apply le_trans _ (add_le_add_left h (∑ i ∈ b, X.x i * g i))
  unfold u
  rw [Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  split
  · exact le_add_of_nonneg_right (mul_nonneg (X.nn _) (hg _))
  · rename_i hu
    rw [zero_add]
    exact le_mul_of_one_le_right (X.nn i) (hf i hi hu)

lemma rank_charge (b : Sub n) (hb : ∀ i ∈ b, i ∈ l) (s : Sub n) :
    vol X b ≤ cap I l s + ∑ i ∈ b, X.x i * gain I l i s :=
  charge X b _ (gr_ok I l s) _ (fun _ => gain_nonneg _ _ _ _)
    fun i hi => gain_full (hb i hi)

lemma double_charge (s : Sub n) :
    vol X (long I l) ≤ cap I l (spare I l s) +
      ∑ i ∈ long I l, X.x i * doubleHit I l (insert i s) i :=
  charge X _ _ (gr_ok I l (spare I l s)) _ (fun _ => double_nonneg _ _ _ _)
    fun _ hi => double_full (List.mem_toFinset.mp (Finset.mem_filter.mp hi).1)
end

/- Exact finite offset laws. We need only lower bounds on residue frequencies.
   All resampling arguments below are identities of finite sums. -/
variable {n : ℕ}

def c₀ : ℝ := 1 - 1/100000000000000
def c₁ : ℝ := 99/100
lemma c₀_pos : 0 < c₀ := by norm_num [c₀]
lemma c₀_le : c₀ ≤ 1 := by norm_num [c₀]
lemma c₁_pos : 0 < c₁ := by norm_num [c₁]
lemma c₁_le : c₁ ≤ 1 := by norm_num [c₁]

def residue (q p t : ℕ) := av (fun z : Fin q => if z.val % p = t % p then 1 else 0)

lemma residue_lower (q p t : ℕ) (hp : 0 < p) (hq : p * 2^48 ≤ q) :
    c₀ ≤ residue q p t * p := by
  let k := q.count (· ≡ t [MOD p])
  have hcard : q/p ≤ k := by
    unfold k
    rw [Nat.count_modEq_card q hp t]
    omega
  have hl : q ≤ k * p + p := by
    have := Nat.div_add_mod' q p
    have := Nat.mul_le_mul_right p hcard
    have := Nat.mod_lt q hp
    omega
  have hq' : 0 < q := (Nat.mul_pos hp (by positivity : 0 < 2^48)).trans_le hq
  have h1 : (q : ℝ) ≤ (k : ℝ)*p+p := by exact_mod_cast hl
  have h2 : (p : ℝ)*2^48 ≤ q := by exact_mod_cast hq
  have he : residue q p t = (k : ℝ)/q := by
    unfold residue av k
    rw [Fin.sum_univ_eq_sum_range (fun z => if z%p=t%p then (1:ℝ) else 0),
      ← Finset.sum_filter,Nat.count_eq_card_filter_range]
    simp [Nat.ModEq]
    rfl
  rw [he,div_mul_eq_mul_div,le_div_iff₀ (by positivity : (0:ℝ) < q)]
  unfold c₀
  linarith

section
variable (I : Instance n)

def prob (b : Bool) (t : ℕ) (i : Fin n) := residue (Q I) (period I b i) t

lemma prob_nn (b : Bool) (t : ℕ) (i : Fin n) : 0 ≤ prob I b t i := by
  apply av_nonneg
  intro z
  split <;> norm_num

lemma prob_lower (b : Bool) (t : ℕ) (i : Fin n) :
    c₀ ≤ prob I b t i * period I b i := by
  apply residue_lower _ _ _ (per_pos I b i)
  apply le_trans _ (width_lo I i)
  apply Nat.mul_le_mul_right
  cases b <;> simp [period]

lemma single_lower {I : Instance n} (X : Load I) (t : ℕ) (i : Fin n) :
    c₀ * X.x i ≤ prob I false t i := by
  have hd : 0 < (I.d i : ℝ) := by exact_mod_cast I.hd i
  apply le_of_mul_le_mul_right _ hd
  rw [mul_assoc]
  exact (mul_le_of_le_one_right c₀_pos.le (X.limit i)).trans (prob_lower I false t i)

lemma short_lower {I : Instance n} (t : ℕ) (i : Fin n) (h : I.d i ≤ 100) :
    1/200 ≤ prob I false t i := by
  have hd : (I.d i : ℝ) ≤ 100 := by exact_mod_cast h
  have hp : c₀ ≤ prob I false t i * (I.d i : ℝ) := prob_lower I false t i
  have hh := hp.trans (mul_le_mul_of_nonneg_left hd (prob_nn I false t i))
  unfold c₀ at hh
  linarith

lemma pair_lower {I : Instance n} (X : Load I) (t : ℕ) (i : Fin n) (h : ¬I.d i ≤ 100) :
    c₁ * X.x i ≤ prob I true t i := by
  have hd : (101 : ℝ) ≤ I.d i := by exact_mod_cast (show 101 ≤ I.d i by omega)
  have hx := (mul_le_mul_of_nonneg_left hd (X.nn i)).trans (X.limit i)
  apply le_of_mul_le_mul_right _ (show 0 < (period I true i : ℝ) by exact_mod_cast per_pos I true i)
  apply le_trans _ (prob_lower I true t i)
  simp only [period,Bool.toNat_true,Nat.cast_add,Nat.cast_one,c₀,c₁]
  linarith [X.limit i]

def refresh (b : Bool) (t : ℕ) (i : Fin n) (z : Fin (Q I)) (s : Sub n) :=
  if z.val % period I b i = t % period I b i then insert i s else s

lemma due_update (b : Bool) (t : ℕ) (i : Fin n) (u : Off I) (z : Fin (Q I)) :
    due I b (Function.update u i z) t = refresh I b t i z ((due I b u t).erase i) := by
  ext j
  rw [mem_due,refresh]
  by_cases he : j=i <;> split <;> simp_all [mem_due]

lemma av_if (q p t : ℕ) (a : ℝ) :
    av (fun z : Fin q => if z.val % p = t % p then a else 0) = residue q p t * a := by
  unfold residue
  rw [← av_mul']
  exact av_eq fun z => by split <;> simp

lemma av_force (b : Bool) (t : ℕ) (i : Fin n) (g : Sub n → ℝ)
    (h : ∀ s, i ∉ s → g s = 0) :
    av (fun u : Off I => g (due I b u t)) =
      prob I b t i * av (fun u : Off I => g (insert i (due I b u t))) := by
  rw [← av_update i (fun u : Off I => g (due I b u t)), ← av_mul]
  apply av_eq
  intro u
  rw [prob,← av_if]
  apply av_eq
  intro z
  rw [due_update,refresh]
  split
  · congr 1; ext; simp; tauto
  · exact h _ (Finset.notMem_erase _ _)

lemma double_zero (l : List (Fin n)) (s : Sub n) (i : Fin n) (hi : i ∉ s) :
    doubleHit I l s i = 0 := by
  have hf : i ∉ greedy I l s := fun h => hi (gr_mem h).1
  have hg : i ∉ greedy I l (spare I l s) :=
    fun h => hi (Finset.mem_sdiff.mp (gr_mem h).1).1
  rw [doubleHit,hit_not hf,hit_not hg,add_zero]

lemma double_sum (l : List (Fin n)) (s : Sub n) :
    ∑ i, doubleHit I l s i = cap I l s + cap I l (spare I l s) := by
  simp only [doubleHit,Finset.sum_add_distrib,total_hit,cap]

end

lemma residual_estimate {I : Instance n} (X : Load I) (l : List (Fin n)) (t : ℕ) :
    c₁ * vol X (long I l) ≤
      av (fun u : Off I => cap I l (due I true u t)) +
      2 * av (fun u : Off I => cap I l (spare I l (due I true u t))) := by
  let R := fun u : Off I => due I true u t
  let H := fun u : Off I => cap I l (spare I l (R u))
  let g := fun (u : Off I) (i : Fin n) => doubleHit I l (insert i (R u)) i
  have hc : vol X (long I l) ≤ av H +
      ∑ i ∈ long I l, X.x i * av (fun u => g u i) := by
    have hh := av_le (fun u : Off I => double_charge X l (R u))
    rw [av_const,av_add,av_sum] at hh
    simp only [av_mul] at hh
    exact hh
  have hf : (∑ i ∈ long I l, c₁ * (X.x i * av (fun u => g u i))) ≤
      ∑ i, av (fun u : Off I => doubleHit I l (R u) i) := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (long I l)) (fun i _ _ => av_nonneg (fun _ => double_nonneg _ _ _ _)))
    apply Finset.sum_le_sum
    intro i hi
    have he := av_force I true t i (fun s => doubleHit I l s i) (fun s hs => double_zero I l s i hs)
    unfold R
    rw [he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pair_lower X t i (Finset.mem_filter.mp hi).2)
      (av_nonneg fun _ => double_nonneg _ _ _ _)
  rw [← Finset.mul_sum,← av_sum] at hf
  simp only [double_sum,av_add] at hf
  have hh : c₁ * av H ≤ av H := mul_le_of_le_one_left
    (av_nonneg fun _ => cap_nonneg _ _ _) c₁_le
  have hm := mul_le_mul_of_nonneg_left hc c₁_pos.le
  unfold H R at *
  linarith

/- Independent thinning. This is a finite polynomial. Its derivative is a
   sum of gains computed with one coordinate suppressed. -/
variable {n : ℕ}

def thin (s : Sub n) (t : ℝ) (f : Sub n → ℝ) :=
  ∑ a ∈ s.powerset, t^a.card * (1-t)^(s.card-a.card) * f a

section
variable {s : Sub n} {i : Fin n} {t : ℝ} {f g : Sub n → ℝ}

@[simp] lemma thin_empty (t : ℝ) (f : Sub n → ℝ) : thin ∅ t f = f ∅ := by
  simp [thin]

lemma thin_insert (hi : i ∉ s) (t : ℝ) (f : Sub n → ℝ) :
    thin (insert i s) t f =
    (1-t)*thin s t f + t*thin s t (fun a => f (insert i a)) := by
  unfold thin
  rw [Finset.sum_powerset_insert hi, Finset.card_insert_of_notMem hi,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    have hh := Finset.card_le_card (Finset.mem_powerset.mp ha)
    rw [show s.card+1-a.card = s.card-a.card+1 by omega, pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.card_insert_of_notMem (Finset.notMem_of_mem_powerset_of_notMem ha hi),
      Nat.add_sub_add_right,pow_succ]
    ring

@[simp] lemma thin_zero (s : Sub n) (f : Sub n → ℝ) : thin s 0 f = f ∅ := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih => simp [thin_insert hi,ih]

@[simp] lemma thin_one (s : Sub n) (f : Sub n → ℝ) : thin s 1 f = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih => simp [thin_insert hi,ih]

@[simp] lemma thin_const (s : Sub n) (t v : ℝ) : thin s t (fun _ => v) = v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [thin_insert hi]
    simp only [ih]
    ring

lemma thin_eq (h : ∀ a, f a = g a) : thin s t f = thin s t g := by rw [funext h]

lemma thin_le (ht : t ∈ Set.Icc (0:ℝ) 1) (h : ∀ a, f a ≤ g a) :
    thin s t f ≤ thin s t g := by
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  apply Finset.sum_le_sum
  exact fun a _ => mul_le_mul_of_nonneg_left (h a) (by positivity)

lemma thin_nn (s : Sub n) (ht : t ∈ Set.Icc (0:ℝ) 1) (h : ∀ a, 0 ≤ f a) :
    0 ≤ thin s t f := by
  simpa only [thin_const] using (thin_le (s := s) (f := fun _ => 0) ht h)

lemma thin_add (s : Sub n) (t : ℝ) (f g : Sub n → ℝ) :
    thin s t (fun a => f a + g a) = thin s t f + thin s t g := by
  simp only [thin,mul_add,Finset.sum_add_distrib]
lemma thin_sub (s : Sub n) (t : ℝ) (f g : Sub n → ℝ) :
    thin s t (fun a => f a - g a) = thin s t f - thin s t g := by
  simp only [thin,mul_sub,Finset.sum_sub_distrib]
lemma thin_mul (s : Sub n) (t d : ℝ) (f : Sub n → ℝ) :
    thin s t (fun a => d*f a) = d*thin s t f := by
  unfold thin
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
lemma thin_sum (s : Sub n) (t : ℝ) (v : Sub n) (f : Sub n → Fin n → ℝ) :
    thin s t (fun a => ∑ i ∈ v, f a i) = ∑ i ∈ v, thin s t (fun a => f a i) := by
  simp only [thin,Finset.mul_sum]
  rw [Finset.sum_comm]

end

def delta (f : Sub n → ℝ) (i : Fin n) (a : Sub n) := f (insert i a) - f a
def slope (s : Sub n) (t : ℝ) (f : Sub n → ℝ) :=
  ∑ i ∈ s, thin (s.erase i) t (delta f i)

lemma slope_insert {s : Sub n} {i : Fin n} (hi : i ∉ s) (t : ℝ) (f : Sub n → ℝ) :
    slope (insert i s) t f =
    thin s t (fun a => f (insert i a)) - thin s t f +
    ((1-t)*slope s t f + t*slope s t (fun a => f (insert i a))) := by
  unfold slope
  rw [Finset.sum_insert hi,Finset.erase_insert hi,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  · exact thin_sub s t (fun a => f (insert i a)) f
  · apply Finset.sum_congr rfl
    intro j hj
    have he : i ≠ j := by rintro rfl;contradiction
    rw [Finset.erase_insert_of_ne he,
      thin_insert (show i ∉ s.erase j from fun h => hi (Finset.mem_erase.mp h).2)]
    simp only [delta,Finset.insert_comm j i]
    rfl

lemma thin_deriv (s : Sub n) (t : ℝ) (f : Sub n → ℝ) :
    HasDerivAt (fun u => thin s u f) (slope s t f) t := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    simp only [thin_empty,slope,Finset.sum_empty]
    exact hasDerivAt_const _ _
  | @insert i s hi ih =>
    have h := (((hasDerivAt_id' t).const_sub 1).mul (ih f)).add
      ((hasDerivAt_id' t).mul (ih fun a => f (insert i a)))
    simp only [thin_insert hi,slope_insert hi]
    convert h using 1 <;> first | rfl | ring

lemma av_deriv {α : Type} [Fintype α] {f : α → ℝ → ℝ} {g : α → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (f i) (g i) t) :
    HasDerivAt (fun u => av (fun i => f i u)) (av g) t := by
  have hh : HasDerivAt (fun u => ∑ i, f i u) (∑ i, g i) t :=
    HasDerivAt.fun_sum (A := f) (A' := g) (fun i _ => h i)
  exact hh.div_const _

lemma thin_skip {s : Sub n} {i : Fin n} (hi : i ∈ s) (t : ℝ)
    (f : Sub n → ℝ) (h : ∀ a, i ∈ a → f a = 0) :
    thin s t f = (1-t)*thin (s.erase i) t f := by
  have hh := thin_insert (Finset.notMem_erase i s) t f
  rw [Finset.insert_erase hi] at hh
  rw [hh, show (fun a => f (insert i a)) = (fun _ => 0) by
    funext a;exact h _ (Finset.mem_insert_self _ _),thin_const,mul_zero,add_zero]

def flow (s : Sub n) (t : ℝ) (f : Sub n → ℝ) (i : Fin n) :=
  if i ∈ s then thin (s.erase i) t (delta f i) else 0

lemma slope_sum (s : Sub n) (t : ℝ) (f : Sub n → ℝ) :
    slope s t f = ∑ i, flow s t f i := by
  simp [slope,flow]

lemma flow_nn (s : Sub n) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (f : Sub n → ℝ)
    (h : ∀ i a, 0 ≤ delta f i a) (i : Fin n) :
    0 ≤ flow s t f i := by
  unfold flow
  split
  · exact thin_nn _ ht (h i)
  · exact le_rfl

/- Interpolate the second due set by independent thinning with probability t.
   At t=0 the value is the rank of the initial set. At t=1 all offers are used. -/
variable {n : ℕ}

section
variable (I : Instance n) (l : List (Fin n))

def pay (b s : Sub n) := cap I l (s ∪ b)

lemma pay_delta (b : Sub n) (i : Fin n) (s : Sub n) :
    delta (pay I l b) i s = gain I l i (s ∪ b) := by
  simp only [delta,pay,gain,Finset.insert_union]

variable (R B : Off I → Sub n)

def value (t : ℝ) :=
  av fun u => thin (R u) t (pay I l (B u))

def rate (t : ℝ) :=
  av fun u => slope (R u) t (pay I l (B u))

def impulse (t : ℝ) (i : Fin n) :=
  av fun u => flow (R u) t (pay I l (B u)) i

def marg (t : ℝ) (i : Fin n) :=
  av fun u => thin (R u) t (delta (pay I l (B u)) i)

def offers (b : Bool) (k : ℕ) (u : Off I) := due I b u k

end

section
variable (I : Instance n) (l : List (Fin n)) (R B : Off I → Sub n) {t : ℝ}

lemma value_deriv (t : ℝ) :
    HasDerivAt (value I l R B) (rate I l R B t) t :=
  av_deriv (f := fun u x => thin (R u) x (pay I l (B u)))
    (fun u => thin_deriv (R u) t _)

lemma value_nn (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ value I l R B t :=
  av_nonneg fun _ => thin_nn _ ht fun _ => cap_nonneg _ _ _

lemma value_zero : value I l R B 0 = av (fun u => cap I l (B u)) := by
  simp only [value,thin_zero,pay,Finset.empty_union]

lemma value_one : value I l R B 1 = av (fun u => cap I l (R u ∪ B u)) := by
  simp only [value,thin_one,pay]

lemma rate_sum (t : ℝ) : rate I l R B t = ∑ i, impulse I l R B t i := by
  simp only [rate,slope_sum,av_sum,impulse]

lemma impulse_nn (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Fin n) :
    0 ≤ impulse I l R B t i := by
  exact av_nonneg fun u => flow_nn _ ht _ (fun j a => by rw [pay_delta]; exact gain_nonneg _ _ _ _) i

lemma marg_nn (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Fin n) : 0 ≤ marg I l R B t i := by
  exact av_nonneg fun u => thin_nn _ ht fun a => by rw [pay_delta]; exact gain_nonneg _ _ _ _

lemma rate_ge (ht : t ∈ Set.Icc (0:ℝ) 1) (s : Sub n) :
    ∑ i ∈ s, impulse I l R B t i ≤ rate I l R B t := by
  rw [rate_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    fun i _ _ => impulse_nn I l R B ht i

lemma value_charge (X : Load I) (ht : t ∈ Set.Icc (0:ℝ) 1) (s : Sub n)
    (hs : ∀ i ∈ s, i ∈ l) :
    vol X s ≤ value I l R B t + ∑ i ∈ s, X.x i * marg I l R B t i := by
  have h (u : Off I) :
      vol X s ≤ thin (R u) t (pay I l (B u)) +
        ∑ i ∈ s, X.x i * thin (R u) t (delta (pay I l (B u)) i) := by
    have hc : thin (R u) t (fun _ => vol X s) ≤
        thin (R u) t (fun a => pay I l (B u) a + ∑ i ∈ s, X.x i * delta (pay I l (B u)) i a) := by
      apply thin_le ht
      intro a
      simp only [pay_delta]
      exact rank_charge X l s hs (a ∪ B u)
    rw [thin_const,thin_add,thin_sum] at hc
    simp only [thin_mul] at hc
    exact hc
  have hh := av_le h
  rw [av_const,av_add,av_sum] at hh
  simp only [av_mul] at hh
  exact hh

lemma value_charge_scaled (X : Load I) (ht : t ∈ Set.Icc (0:ℝ) 1) (s : Sub n)
    (hs : ∀ i ∈ s, i ∈ l) (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    d * vol X s - value I l R B t ≤ ∑ i ∈ s, d * X.x i * marg I l R B t i := by
  simp only [mul_assoc, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left (value_charge I l R B X ht s hs) hd,
    mul_le_of_le_one_left (value_nn I l R B ht) hd']

end

lemma flow_pairing {n : ℕ} (s : Sub n) (i : Fin n) (t : ℝ) (f : Sub n → ℝ) :
    thin (s.erase i) t (delta f i) =
      thin s t (delta f i) + t * flow s t f i := by
  by_cases hi : i ∈ s
  · have he (a : Sub n) (ha : i ∈ a) : delta f i a = 0 := by
      rw [delta,Finset.insert_eq_of_mem ha,sub_self]
    rw [thin_skip hi t _ he,flow,if_pos hi]
    ring
  · rw [flow,if_neg hi,Finset.erase_eq_of_notMem hi,mul_zero,add_zero]

lemma first_eq (I : Instance n) (l : List (Fin n)) (b : Bool) (k : ℕ) (t : ℝ) (i : Fin n) :
    impulse I l (offers I b k) (fun _ => ∅) t i =
      prob I b k i * (marg I l (offers I b k) (fun _ => ∅) t i +
        t * impulse I l (offers I b k) (fun _ => ∅) t i) := by
  let f := pay I l ∅
  have h := av_force I b k i (fun s => flow s t f i) (fun s hs => by rw [flow,if_neg hs])
  have hg (s : Sub n) : flow (insert i s) t f i = thin s t (delta f i) + t * flow s t f i := by
    rw [← flow_pairing,flow,if_pos (Finset.mem_insert_self _ _),Finset.erase_insert_eq_erase]
  simp only [hg,av_add,av_mul] at h
  exact h

lemma local_gain {p e m t a : ℝ} (hp : a ≤ p) (hn : 0 ≤ p) (he : 0 ≤ e)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (h : e = p * (m + t*e)) :
    a*m ≤ e ∧ a*m + t*p*(a*m) ≤ e := by
  have h0 := mul_le_mul_of_nonneg_right hp hm
  have h1 : a*m + t*p*e ≤ e := by linarith
  have hl : a*m ≤ e := by linarith [mul_nonneg (mul_nonneg ht hn) he]
  exact ⟨hl,(add_le_add_right (mul_le_mul_of_nonneg_left hl (mul_nonneg ht hn)) _).trans h1⟩

section
variable {I : Instance n} (X : Load I) (l : List (Fin n)) (k : ℕ)
variable {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)

lemma first_basic (b : Bool) (s : Sub n) (hs : ∀ i ∈ s, i ∈ l)
    (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hp : ∀ i ∈ s, d * X.x i ≤ prob I b k i) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    d * vol X s ≤ rate I l (offers I b k) (fun _ => ∅) t +
      value I l (offers I b k) (fun _ => ∅) t := by
  apply sub_le_iff_le_add.mp
  apply (value_charge_scaled _ l _ _ X ht s hs d hd hd').trans
  apply le_trans _ (rate_ge _ _ _ _ ht s)
  exact Finset.sum_le_sum fun i hi =>
    (local_gain (hp i hi) (prob_nn _ _ _ _) (impulse_nn _ _ _ _ ht _)
      (marg_nn _ _ _ _ ht _) ht.1 (first_eq _ _ _ _ _ _)).1

lemma first_short (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let F := value I l (offers I false k) (fun _ => ∅) t
    c₀ * vol X l.toFinset + (t/200) * (c₀ * vol X (short I l) - F) ≤
      rate I l (offers I false k) (fun _ => ∅) t + F := by
  let R := offers I false k
  let B := fun _ : Off I => (∅ : Sub n)
  let z := fun i => c₀ * X.x i * marg I l R B t i
  have h1 := value_charge_scaled I l R B X ht l.toFinset
    (fun _ hi => List.mem_toFinset.mp hi) c₀ c₀_pos.le c₀_le
  have h2 := value_charge_scaled I l R B X ht (short I l)
    (fun _ hi => List.mem_toFinset.mp (Finset.mem_filter.mp hi).1) c₀ c₀_pos.le c₀_le
  have hh : (∑ i ∈ l.toFinset, z i) + (t/200) * (∑ i ∈ short I l, z i) ≤
      rate I l R B t := by
    apply le_trans _ (rate_ge _ _ _ _ ht l.toFinset)
    unfold short
    rw [Finset.mul_sum,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have he := local_gain (single_lower X k i) (prob_nn _ _ _ _)
      (impulse_nn I l R B ht i) (marg_nn I l R B ht i) ht.1 (first_eq _ _ _ _ _ _)
    split
    · rename_i hs
      apply le_trans _ he.2
      have ht' : t / 200 ≤ t * prob I false k i := by
        linarith [mul_le_mul_of_nonneg_left (short_lower (I := I) k i hs) ht.1]
      exact add_le_add_right (mul_le_mul_of_nonneg_right ht'
        (mul_nonneg (mul_nonneg c₀_pos.le (X.nn i)) (marg_nn I l R B ht i))) _
    · rw [add_zero]; exact he.1
  have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg ht.1 (by norm_num : (0:ℝ) ≤ 200))
  dsimp only
  unfold z at hh
  unfold R B at h1 h3 hh
  linarith
end

/- The two residues of one element are mutually exclusive. Resample that
   one coordinate, leaving all other elements fixed. If it was selected in
   round one we pay its benchmark mass. A rejected item is already in B. -/
variable {n : ℕ}

def carry (I : Instance n) (l : List (Fin n)) (k : ℕ) (u : Off I) :=
  spare I l (due I true u k)

lemma spare_delta {I : Instance n} {l : List (Fin n)} {i : Fin n} {s : Sub n}
    (hi : i ∈ s) (a : Sub n) :
    delta (pay I l (spare I l s)) i a ≤ hit (greedy I l s) i := by
  rw [pay_delta]
  by_cases h : i ∈ greedy I l s
  · rw [hit_mem h]
    exact gain_le _ _ _ _
  · have hh : i ∈ a ∪ spare I l s := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
    rw [hit_not h,gain_mem _ _ hh]

-- Erasing one coordinate on both dates gives a reference marginal
-- independent of the fresh offset. On the first date we need to
-- subtract only the indicator that greedy actually accepted the item.
lemma second_resample {I : Instance n} (l : List (Fin n)) (k : ℕ) (i : Fin n)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) {a : ℝ} (ha : 0 ≤ a) (hp : a ≤ prob I true (k+1) i) :
    a * (marg I l (offers I true (k+1)) (carry I l k) t i -
      av (fun u : Off I => hit (greedy I l (due I true u k)) i)) ≤
    impulse I l (offers I true (k+1)) (carry I l k) t i := by
  let D := fun (u : Off I) j => due I true u j
  let F := fun s => pay I l (spare I l s)
  let G (u : Off I) := thin ((D u (k+1)).erase i) t (delta (F ((D u k).erase i)) i)
  have nn (s : Sub n) (j : Fin n) (b : Sub n) : 0 ≤ delta (F s) j b := by
    unfold F
    rw [pay_delta]
    exact gain_nonneg _ _ _ _
  have nonneg (u) : 0 ≤ G u := thin_nn _ ht (nn _ _)
  apply le_trans (b := a * av G)
  · apply mul_le_mul_of_nonneg_left _ ha
    rw [marg,← av_sub]
    apply av_le
    intro u
    by_cases h : i ∈ D u k
    · apply le_trans _ (nonneg u)
      apply sub_nonpos.mpr
      exact (thin_le (s:=D u (k+1)) (f:=delta (F (D u k)) i)
        (g:=fun _ => hit (greedy I l (D u k)) i) ht (fun b => spare_delta h b)).trans_eq
          (thin_const _ _ _)
    unfold G
    rw [Finset.erase_eq_of_notMem h,flow_pairing]
    exact (sub_le_self _ (hit_nonneg _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg ht.1 (flow_nn _ ht _ (nn _) _)))
  apply le_trans (mul_le_mul_of_nonneg_right hp (av_nonneg nonneg))
  rw [impulse,← av_update i (fun u => flow (offers I true (k+1) u) t (pay I l (carry I l k u)) i),← av_mul]
  refine av_le fun u => ?_
  rw [prob,← av_if]
  apply av_le
  intro z
  let v := Function.update u i z
  have hi : i ∈ D v (k+1) ↔ z.val % period I true i = (k+1) % period I true i := by
    simp [D,v,mem_due]
  change _ ≤ flow (D v (k+1)) t (F (D v k)) i
  simp only [flow,hi]
  split
  · rename_i hz
    have no : i ∉ due I true v k := fun h => Finset.disjoint_left.mp (due_disjoint I v k) h (hi.mpr hz)
    rw [mem_due] at no
    simp only [v,Function.update_self] at no
    unfold D v
    rw [due_update,due_update,refresh,if_pos hz,Finset.erase_insert (Finset.notMem_erase _ _),
      refresh,if_neg no]
  exact le_rfl


lemma second_drift {I : Instance n} (X : Load I) (l : List (Fin n)) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let R := offers I true (k+1)
    let B := carry I l k
    let A := av (fun u : Off I => cap I l (due I true u k))
    c₁ * vol X (long I l) - A / 100 ≤ rate I l R B t + value I l R B t := by
  intro R B A
  let L := long I l
  let h := fun (u : Off I) (i : Fin n) => hit (greedy I l (due I true u k)) i
  have hs : (∑ i ∈ L, c₁ * X.x i * av (fun u => h u i)) ≤ A / 100 := by
    simp only [mul_assoc, ← Finset.mul_sum]
    have he := av_le (fun u : Off I => spent X l (greedy I l (due I true u k)))
    simp only [av_sum,av_mul] at he
    rw [show av (fun u : Off I => ((greedy I l (due I true u k)).card : ℝ) / 100) = A / 100 by
      simp only [div_eq_mul_inv,av_mul']; rfl] at he
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ =>
      mul_nonneg (X.nn i) (av_nonneg fun _ => hit_nonneg _ _)) c₁_le).trans he
  have hh : (∑ i ∈ L, c₁ * X.x i * (marg I l R B t i - av (fun u => h u i))) ≤
      rate I l R B t := by
    apply le_trans _ (rate_ge _ _ _ _ ht L)
    exact Finset.sum_le_sum fun i hi => second_resample l k i ht
      (mul_nonneg c₁_pos.le (X.nn i)) (pair_lower X _ i (Finset.mem_filter.mp hi).2)
  simp only [mul_sub,Finset.sum_sub_distrib] at hh
  have hc := value_charge_scaled I l R B X ht L
    (fun i hi => List.mem_toFinset.mp (Finset.mem_filter.mp hi).1) c₁ c₁_pos.le c₁_le
  unfold L at hc hh hs
  linarith

/- Scalar comparison. The only analytic input is monotonicity from a
   nonnegative derivative. All strict numerical margins use rational bounds. -/
def a₀ : ℝ := 1 - Real.exp (-1)
def tol : ℝ := 1 / 100000000000000
def bonus : ℝ := 29 / 100000000000
def eps : ℝ := 1 / 10000000000000
def mix : ℝ := 1 / 4294967296

lemma rho_bounds : 367/1000 ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ 368/1000 := by
  rw [Real.exp_neg,← one_div]
  constructor
  · rw [le_div_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_lt_d9]
  · rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]

lemma a_bounds : 632/1000 ≤ a₀ ∧ a₀ ≤ 633/1000 := by
  unfold a₀
  constructor <;> linarith [rho_bounds.1,rho_bounds.2]

lemma eps_pos : 0 < eps := by norm_num [eps]
lemma mix_pos : 0 < mix := by norm_num [mix]
lemma mix_le : mix ≤ 1 := by norm_num [mix]

lemma ratio_bounds : 0 ≤ a₀ + eps ∧ a₀ + eps ≤ 2/3 := by
  unfold eps
  constructor <;> linarith [a_bounds.1,a_bounds.2]

section
variable {F G : ℝ → ℝ} {s v d k : ℝ}

lemma advance_bound (hd : ∀ t, HasDerivAt F (G t) t)
    (hs : 0 ≤ s) (hv : s ≤ v) (hk : 0 ≤ k)
    (hg : ∀ t ∈ Set.Icc s v, d + k*t ≤ G t + F t) :
    Real.exp s * (F s - d) + (k/2)*(v^2-s^2) ≤ Real.exp v * (F v - d) := by
  let f := fun x => Real.exp x * (F x - d) - (k/2)*x^2
  have h (t : ℝ) : HasDerivAt f (Real.exp t * (G t + F t - d) - k*t) t := by
    have hh := ((Real.hasDerivAt_exp t).mul ((hd t).sub_const d)).sub
      (((hasDerivAt_id' t).pow 2).const_mul (k/2))
    convert hh using 1 <;> first | rfl | (simp; ring)
  have hmon : MonotoneOn f (Set.Icc s v) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (h t).continuousAt.continuousWithinAt)
      (fun t _ => (h t).hasDerivWithinAt) ?_
    intro t ht
    have mem : t ∈ Set.Icc s v := interior_subset ht
    have hn := hs.trans mem.1
    exact sub_nonneg.mpr ((le_mul_of_one_le_left (mul_nonneg hk hn)
      (Real.one_le_exp_iff.mpr hn)).trans
        (mul_le_mul_of_nonneg_left (by linarith [hg t mem]) (Real.exp_pos _).le))
  have hm := hmon (Set.left_mem_Icc.mpr hv) (Set.right_mem_Icc.mpr hv) hv
  unfold f at hm
  linarith

lemma finish_bound (hd : ∀ t, HasDerivAt F (G t) t)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 1, d ≤ G t + F t)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hh : v-d ≤ Real.exp s * (F s - d)) :
    a₀*d + Real.exp (-1)*v ≤ F 1 := by
  have hb := advance_bound (s := s) (v := 1) (k := 0) (d := d)
    hd hs.1 hs.2 le_rfl (fun t ht => by
      rw [zero_mul,add_zero]
      exact hg t ⟨hs.1.trans ht.1,ht.2⟩)
  rw [zero_div,zero_mul,add_zero] at hb
  have hc := mul_le_mul_of_nonneg_left (hh.trans hb) (Real.exp_pos (-1)).le
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at hc
  unfold a₀
  linarith

lemma basic_bound (hd : ∀ t, HasDerivAt F (G t) t)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 1, d ≤ G t + F t) :
    a₀*d + Real.exp (-1)*F 0 ≤ F 1 :=
  finish_bound (s := 0) hd hg ⟨le_rfl,zero_le_one⟩ (by rw [Real.exp_zero,one_mul])

lemma head_start {V : ℝ} (hV : 0 ≤ V) (hs : s ∈ Set.Icc (0:ℝ) (1/100))
    (hx : (12/1000)*V ≤ F s) :
    V/1000000000 - c₀*V ≤ Real.exp s * (F s - c₀*V) := by
  rw [mul_comm (Real.exp s),← div_le_iff₀ (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg,sub_mul]
  have lo := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-s)) (mul_nonneg c₀_pos.le hV)
  have hi := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))
    (div_nonneg hV (by norm_num : (0:ℝ) ≤ 1000000000))
  have h := mul_le_mul_of_nonneg_right hs.2 (mul_nonneg c₀_pos.le hV)
  unfold c₀ at *
  linarith

lemma strong_bound {V H : ℝ} (hV : 0 ≤ V) (hH : V/50 ≤ H)
    (hd : ∀ t, HasDerivAt F (G t) t)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 1, c₀*V ≤ G t + F t)
    (hx : ∀ t ∈ Set.Icc (0:ℝ) 1, c₀*V + (t/200)*(c₀*H-F t) ≤ G t + F t)
    (h0 : F 0 = 0) : (a₀ + bonus)*V ≤ F 1 := by
  have he : ∃ s ∈ Set.Icc (0:ℝ) 1,
      V/1000000000 - c₀*V ≤ Real.exp s * (F s - c₀*V) := by
    by_cases hh : ∃ s ∈ Set.Icc (0:ℝ) (1/100), (12/1000)*V ≤ F s
    · obtain ⟨s,hs,hh⟩ := hh
      exact ⟨s,⟨hs.1,by linarith [hs.2]⟩,head_start hV hs hh⟩
    push Not at hh
    have hlow (t) (ht : t ∈ Set.Icc (0:ℝ) (1/100)) :
        c₀*V + (7/200000 * V)*t ≤ G t + F t := by
      have hu : (7/1000)*V ≤ c₀*H - F t := by
        have := hh t ht
        unfold c₀
        linarith
      apply le_trans _ (hx t ⟨ht.1,by linarith [ht.2]⟩)
      linarith [mul_le_mul_of_nonneg_left hu ht.1]
    have hn := advance_bound hd le_rfl (by norm_num : (0:ℝ) ≤ 1/100)
      (mul_nonneg (by norm_num) hV) hlow
    rw [h0,Real.exp_zero] at hn
    exact ⟨1/100,by constructor <;> norm_num,by linarith⟩
  obtain ⟨s,hs,hcredit⟩ := he
  apply le_trans _ (finish_bound hd hg hs hcredit)
  have h1 := mul_le_mul_of_nonneg_right rho_bounds.1 hV
  have h2 := mul_le_mul_of_nonneg_right a_bounds.2 hV
  unfold bonus c₀
  linarith
end

/- Numerical guarantees on an arbitrary weight prefix. -/
variable {n : ℕ}

section
variable (I : Instance n)

def primary (l : List (Fin n)) (b : Bool) (k : ℕ) :=
  av fun u : Off I => cap I l (due I b u k)
def secondary (l : List (Fin n)) (k : ℕ) :=
  av fun u : Off I => cap I l (due I true u (k+1) ∪ carry I l k u)
def rejected (l : List (Fin n)) (k : ℕ) :=
  av fun u : Off I => cap I l (carry I l k u)

end

lemma primary_bound {I : Instance n} (X : Load I) (l : List (Fin n)) (k : ℕ)
    (b : Bool) (s : Sub n) (hs : ∀ i ∈ s, i ∈ l)
    (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1) (hp : ∀ i ∈ s, d * X.x i ≤ prob I b k i) :
    a₀ * (d * vol X s) ≤ primary I l b k := by
  have h := basic_bound
    (value_deriv I l (offers I b k) (fun _ => ∅))
    (fun _ ht => first_basic X l k b s hs d hd hd' hp ht)
  rw [value_zero,value_one] at h
  simp only [cap_empty, av_const,mul_zero,add_zero,Finset.union_empty] at h
  exact h

lemma ordinary_bound {I : Instance n} (X : Load I) (l : List (Fin n)) (k : ℕ) :
    (a₀ - tol) * vol X l.toFinset ≤ primary I l false k := by
  have h := primary_bound X l k false l.toFinset (fun i hi => List.mem_toFinset.mp hi)
    c₀ c₀_pos.le c₀_le (fun i _ => single_lower X k i)
  have hu := mul_le_mul_of_nonneg_right a_bounds.2 (vol_nn X l.toFinset)
  unfold c₀ at h
  unfold tol
  linarith [vol_nn X l.toFinset]

lemma ordinary_strong {I : Instance n} (X : Load I) (l : List (Fin n)) (k : ℕ)
    (hH : vol X l.toFinset / 50 ≤ vol X (short I l)) :
    (a₀ + bonus) * vol X l.toFinset ≤ primary I l false k := by
  have h := strong_bound (vol_nn X l.toFinset) hH
    (value_deriv I l (offers I false k) (fun _ => ∅))
    (fun _ ht => first_basic X l k false _ (fun _ => List.mem_toFinset.mp)
      c₀ c₀_pos.le c₀_le (fun i _ => single_lower X k i) ht)
    (fun _ ht => first_short X l k ht) (by simp [value_zero,cap_empty])
  simpa only [value_one,Finset.union_empty,primary,offers] using h

lemma first_pair_bound {I : Instance n} (X : Load I) (l : List (Fin n)) (k : ℕ) :
    62/100 * vol X (long I l) ≤ primary I l true k := by
  apply le_trans _ (primary_bound X l k true (long I l)
    (fun i hi => List.mem_toFinset.mp (Finset.mem_filter.mp hi).1)
    c₁ c₁_pos.le c₁_le (fun i hi => pair_lower X k i (Finset.mem_filter.mp hi).2))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold c₁;linarith [a_bounds.1]) (vol_nn _ _)

lemma second_pair_bound {I : Instance n} (X : Load I) (l : List (Fin n)) (k : ℕ) :
    62/100 * vol X (long I l) - primary I l true k / 100 +
      36/100 * rejected I l k ≤ secondary I l k := by
  have h := basic_bound
    (value_deriv I l (offers I true (k+1)) (carry I l k))
    (d := c₁ * vol X (long I l) - primary I l true k/100)
    (fun _ ht => second_drift X l k ht)
  rw [value_zero,value_one] at h
  change a₀ * _ + Real.exp (-1) * rejected I l k ≤ secondary I l k at h
  have hn : 0 ≤ primary I l true k := av_nonneg fun _ => cap_nonneg _ _ _
  have hr : 0 ≤ rejected I l k := av_nonneg fun _ => cap_nonneg _ _ _
  have h1 := mul_le_mul_of_nonneg_right a_bounds.1 (vol_nn X (long I l))
  have h2 := mul_le_mul_of_nonneg_right a_bounds.2 hn
  have h3 := mul_le_mul_of_nonneg_right rho_bounds.1 hr
  unfold c₁ at h
  linarith [vol_nn X (long I l)]

lemma pair_bound {I : Instance n} (X : Load I) (l : List (Fin n)) (k : ℕ) :
    13/10 * vol X (long I l) ≤ primary I l true k + secondary I l k := by
  have h : c₁ * vol X (long I l) ≤ primary I l true k + 2 * rejected I l k :=
    residual_estimate X l k
  unfold c₁ at h
  linarith [first_pair_bound X l k,second_pair_bound X l k,vol_nn X (long I l)]

lemma mix_ineq {V H L U P : ℝ} (hn : 0 ≤ V) (hl : 0 ≤ L)
    (h : H + L = V) (hu : 2*(a₀ - tol)*V ≤ U)
    (hh : V/50 ≤ H → 2*(a₀ + bonus)*V ≤ U) (hp : 13/10 * L ≤ P) :
    2*(a₀ + eps)*V ≤ (1-mix)*U + mix*P := by
  have ha := mul_le_mul_of_nonneg_right a_bounds.2 hn
  have hm := mul_le_mul_of_nonneg_left hp mix_pos.le
  have hb := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr mix_le)
  by_cases hs : V/50 ≤ H
  · replace hb := mul_le_mul_of_nonneg_left (hh hs) (sub_nonneg.mpr mix_le)
    unfold mix bonus eps at *
    linarith
  · unfold mix tol eps at *
    linarith

lemma combined_bound {I : Instance n} (X : Load I) (l : List (Fin n)) (k : ℕ) :
    2*(a₀ + eps)*vol X l.toFinset ≤
    (1-mix)*(primary I l false k + primary I l false (k+1)) +
    mix*(primary I l true k + secondary I l k) := by
  apply mix_ineq (vol_nn _ _) (vol_nn _ _) (vol_split X l) _ _ (pair_bound X l k)
  · linarith [ordinary_bound X l k, ordinary_bound X l (k+1)]
  · intro h
    linarith [ordinary_strong X l k h, ordinary_strong X l (k+1) h]

/- Prefix counts and weighted rewards. Zero weights and ties are allowed.
   A nonnegative linear combination of prefix inequalities suffices. -/
variable {n : ℕ}

lemma mix_identity (I : Instance n) (f : Bool → Off I → ℝ) :
    av (fun r : Seed I => f (decide (r.1.val = 0)) r.2) =
      (1-mix)*av (f false) + mix*av (f true) := by
  have he (j : Fin modes) :
      av (fun u => f (decide (j.val = 0)) u) =
        av (f false) + (if j = 0 then av (f true) - av (f false) else 0) := by
    by_cases h : j = 0
    · subst j; simp
    · have hn : j.val ≠ 0 := fun he => h (Fin.ext he)
      simp [h,hn]
  rw [av_prod]
  simp only [he]
  rw [av_add,av_const,av_single,Fintype.card_fin]
  norm_num [mix,modes]
  ring

lemma count_first {I : Instance n} {l v : List (Fin n)}
    (he : l ++ v = priority I) (s : Sub n) :
    (∑ i ∈ l.toFinset, hit (greedy I (priority I) s) i) = cap I l s := by
  have hn := prio_nodup I
  rw [← he] at hn
  have h : l.toFinset ∩ greedy I (priority I) s = greedy I l s := by
    rw [← he]
    ext i
    rw [Finset.mem_inter,List.mem_toFinset]
    constructor
    · exact fun ⟨hi,hg⟩ => (gr_prefix I s hn hi).mp hg
    · intro hi
      have hm := (gr_mem hi).2
      exact ⟨hm,(gr_prefix I s hn hm).mpr hi⟩
  rw [sum_hit,h]
  rfl

lemma count_second {I : Instance n} {l v : List (Fin n)}
    (he : l ++ v = priority I) (s r : Sub n) :
    (∑ i ∈ l.toFinset, hit (greedy I (priority I) (r ∪ spare I (priority I) s)) i) =
      cap I l (r ∪ spare I l s) := by
  rw [count_first he]
  unfold cap
  have hn := prio_nodup I
  rw [← he] at hn
  have hg : greedy I l (r ∪ spare I (priority I) s) =
      greedy I l (r ∪ spare I l s) := by
    apply gr_agree
    intro i hi
    rw [← he]
    simp only [Finset.mem_union,spare,Finset.mem_sdiff,gr_prefix I s hn hi]
  rw [hg]

def freq (I : Instance n) (k : ℕ) (i : Fin n) : ℝ :=
  av fun r : Seed I => hit (play I (decide (r.1.val = 0)) r.2 k) i

lemma average_prefix {I : Instance n} {l v : List (Fin n)}
    (he : l ++ v = priority I) (k : ℕ) :
    (∑ i ∈ l.toFinset, freq I k i) =
      (1-mix)*primary I l false k +
       mix*av (fun u : Off I => cap I l (pool I true u k)) := by
  unfold freq
  rw [← av_sum]
  rw [mix_identity I (fun b u => ∑ i ∈ l.toFinset, hit (play I b u k) i)]
  simp only [play,count_first he]
  simp only [pool,Bool.false_and,Bool.false_eq_true,if_false,primary]

lemma pool_odd {I : Instance n} {l v : List (Fin n)} (he : l ++ v = priority I)
    (k : ℕ) (hk : k%2 = 0) (u : Off I) :
    cap I l (pool I true u (k+1)) = cap I l (due I true u (k+1) ∪ carry I l k u) := by
  rw [← count_first he]
  have hh : (k+1)%2 = 1 := by omega
  have hp : pool I true u (k+1) = due I true u (k+1) ∪ spare I (priority I) (due I true u k) :=
    by simp [pool,spare,hh]
  rw [hp,count_second he]
  rfl

lemma pair_prefix {I : Instance n} (X : Load I) {l v : List (Fin n)}
    (he : l ++ v = priority I) (k : ℕ) (hk : k%2 = 0) :
    2*(a₀+eps)*vol X l.toFinset ≤
      (∑ i ∈ l.toFinset, freq I k i) + ∑ i ∈ l.toFinset, freq I (k+1) i := by
  rw [average_prefix he,average_prefix he]
  have hp (u : Off I) : pool I true u k = due I true u k := by simp [pool,hk]
  simp only [pool_odd he k hk,hp]
  have h := combined_bound X l k
  unfold primary secondary at *
  linarith

lemma abel {I : Instance n} {x : Fin n → ℝ} {l : List (Fin n)}
    (hn : l.Nodup) (hs : l.Pairwise (higher I))
    (hp : ∀ u v, u ++ v = l → 0 ≤ ∑ i ∈ u.toFinset, x i)
    (r : ℝ) (hr : ∀ i ∈ l, r ≤ (I.w i : ℝ)) :
    r * (∑ i ∈ l.toFinset, x i) ≤ ∑ i ∈ l.toFinset, (I.w i : ℝ)*x i := by
  induction l using List.reverseRecOn generalizing r with
  | nil => simp
  | append_singleton l j ih =>
    have hd := List.nodup_append.mp hn
    have ht := List.pairwise_append.mp hs
    have hj : j ∉ l.toFinset := fun h => hd.2.2 _ (List.mem_toFinset.mp h) _ (List.mem_singleton_self _) rfl
    have hineq := ih hd.1 ht.1
      (fun u v e => hp u (v++[j]) (by simp [← List.append_assoc,e])) (I.w j : ℝ)
      fun i hi => by exact_mod_cast (show I.w j ≤ I.w i from ht.2.2 i hi j (by simp))
    apply le_trans (mul_le_mul_of_nonneg_right (hr j (by simp)) (hp _ [] (List.append_nil _)))
    have hl : (l ++ [j]).toFinset = insert j l.toFinset := by ext; simp
    rw [hl,Finset.sum_insert hj,Finset.sum_insert hj,mul_add]
    exact add_le_add_right hineq _

section
variable (I : Instance n)

lemma prio_all : (priority I).toFinset = Finset.univ := by
  ext i
  simp [prio_mem]

def income (k : ℕ) := av fun r : Seed I =>
  wt I (play I (decide (r.1.val = 0)) r.2 k)

lemma weighted_mean (k : ℕ) :
    (∑ i, (I.w i : ℝ) * freq I k i) = income I k := by
  unfold freq income
  simp only [← av_mul,← av_sum,wt_sum]

lemma weighted_pair {I : Instance n} (X : Load I) (k : ℕ) (hk : k%2 = 0) :
    2*(a₀+eps)*(∑ i, (I.w i : ℝ) * X.x i) ≤ income I k + income I (k+1) := by
  let x := fun i => freq I k i + freq I (k+1) i - (2*(a₀+eps))*X.x i
  have hpre (u v) (he : u ++ v = priority I) : 0 ≤ ∑ i ∈ u.toFinset, x i := by
    simp only [x,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    exact sub_nonneg.mpr (pair_prefix X he k hk)
  have h := abel (prio_nodup I) (prio_pair I) hpre 0
    (fun i _ => by exact_mod_cast (I.hw i).1)
  rw [zero_mul,prio_all] at h
  simp only [x,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib] at h
  rw [weighted_mean,weighted_mean] at h
  apply le_trans _ (sub_nonneg.mp h)
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by ring)

end

/- Account for the warmup and the incomplete final pair. -/
variable {n T : ℕ}

section
variable (I : Instance n)

def revenue (t : ℕ) := av fun r : Seed I => wt I (plan I r t)

lemma revenue_nn (t : ℕ) : 0 ≤ revenue I t :=
  av_nonneg fun _ => wt_nonneg _ _

lemma revenue_active (t : ℕ) : revenue I (D I + t) = income I t := by
  unfold revenue income
  apply av_eq
  intro r
  rw [plan,if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

lemma revenue_sum (T : ℕ) :
    av (fun r => reward I (sched I T r)) = ∑ t ∈ Finset.range T, revenue I t := by
  change av (fun r : Seed I => ∑ t : Fin T, wt I (plan I r t.val)) = _
  rw [av_sum]
  exact Fin.sum_univ_eq_sum_range (revenue I) T

lemma complete_pairs {I : Instance n} (X : Load I) (m : ℕ) :
    ((2*m : ℕ) : ℝ) * ((a₀+eps) * ∑ i, (I.w i : ℝ)*X.x i) ≤
      ∑ t ∈ Finset.range (2*m), income I t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp := weighted_pair X (2*m) (by omega)
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_add,Nat.cast_ofNat]
    linarith

lemma active_window (T : ℕ) :
    (∑ t ∈ Finset.range (2*((T-D I)/2)), income I t) ≤
      ∑ t ∈ Finset.range T, revenue I t := by
  by_cases h : D I ≤ T
  · apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show D I + 2*((T-D I)/2) ≤ T by omega))
      (fun _ _ _ => revenue_nn I _))
    rw [Finset.sum_range_add]
    simp only [revenue_active]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => revenue_nn I _)
  · simpa [Nat.sub_eq_zero_of_le (le_of_not_ge h)] using
      (Finset.sum_nonneg (s:=Finset.range T) fun i _ => revenue_nn I i)

end

lemma horizon_bound {D T R V : ℝ} (hd : 1 ≤ D)
    (hv : 0 ≤ V) (hvr : V ≤ R) {m : ℝ} (hm : T + D ≤ m + 3*D) :
    (a₀+eps)*((T+D)*V) - 2*D*R ≤ m*((a₀+eps)*V) := by
  have h0 := mul_nonneg ratio_bounds.1 hv
  have h1 := mul_le_mul_of_nonneg_right hm h0
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul ratio_bounds.2 hvr hv (by norm_num)) (by linarith : 0 ≤ D)
  linarith

lemma reward_bound (I : Instance n) (hn : 0 < n) (hT : 0 < T)
    (S : Fin T → Sub n) (hs : feasible I S) :
    (a₀+eps) * reward I S - 2 * (D I : ℝ) * (rank I : ℝ) ≤
      av (fun r => reward I (sched I T r)) := by
  let m := 2*((T-D I)/2)
  let V := reward I S / norm I T
  have hv : 0 ≤ V := div_nonneg
    (Finset.sum_nonneg fun t _ => wt_nonneg I (S t)) (norm_pos I hT).le
  have hd : 1 ≤ D I := Dpos I hn
  have hm : T + D I ≤ m + 3*D I := by unfold m;omega
  have he : reward I S = ((T:ℝ)+D I)*V := (mul_div_cancel₀ _ (norm_pos I hT).ne').symm
  have h := complete_pairs (bench I S hs hT) ((T-D I)/2)
  rw [bench_value] at h
  rw [revenue_sum]
  apply le_trans _ (h.trans (active_window I T))
  conv_lhs => rw [he]
  apply horizon_bound (R := (rank I : ℝ)) (m := (m:ℝ))
    (by exact_mod_cast hd) hv (ratio_le_rank I S hs hT)
  exact_mod_cast hm

theorem done : ∃ (ε C : ℝ) (A : Machine) (k : ℕ), 0 < ε ∧ 0 ≤ C ∧
    ∀ (n : ℕ), 0 < n → ∀ (I : Instance n) (T : ℕ), 0 < T →
      guarantee A I T ((T + (input I).length + 2) ^ k) ε C := by
  obtain ⟨A,k,ha⟩ := implements
  refine ⟨eps,2,A,k,eps_pos,by norm_num,?_⟩
  intro n hn I T hT
  obtain ⟨hp,he⟩ := machine_law ha I hn T
  constructor
  · intro w
    obtain ⟨r,hl,hr⟩ := hp w
    exact ⟨hl,hr.symm ▸ plan_feasible I T r⟩
  · intro S hS
    unfold av at he
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at he
    exact (reward_bound I hn hT S hS).trans he.ge

end MB
end

theorem OMA.solution : type_of% @OMA.S_matroid_blocking_approximation_ratio.main := MB.done
