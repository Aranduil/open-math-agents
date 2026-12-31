import OMAReductions.R_maximum_clique_disk_graphs_complexity_R1
import Mathlib

-- Credit: @Qwert-ly
-- The simulation and bounded run arguments adapt the shared-stack and
-- counter techniques of e-planar-3ec.R1.H3 and e-telephone-broadcast-approx.R1.H2.
-- Credit: @charlesbreeze and the authors of the Mathlib TM2 interface.

namespace DiskLoop
open OMA.S_maximum_clique_disk_graphs_complexity
open Turing Turing.TM2
open Function (update)

noncomputable section
open Classical

abbrev Word := List Bool
abbrev Cert (B : Word → Bool) :=
  TM2ComputableInPolyTime (id : Word → Word) Computability.encodeBool B

def un (n : ℕ) : Word := List.replicate n true

-- Read the unary length and discard that many bits. A pop on an empty
-- stack is harmless. In particular, no binary field controls a loop bound.
def skipField : Word → Word
  | [] => []
  | false :: w => w
  | true :: w => (skipField w).tail

lemma skip_le (w : Word) : (skipField w).length ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons b w h => cases b <;> simp only [skipField, List.length_tail, List.length_cons] <;> omega

lemma skip_un (n : ℕ) (w : Word) :
    skipField (un n ++ false :: w) = w.drop n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (skipField (un n ++ false :: w)).tail = _
    rw [ih, ← List.drop_one, List.drop_drop]

lemma skip_code (n : ℕ) (w : Word) : skipField (code n ++ w) = w := by
  change skipField ((un n.bits.length ++ false :: n.bits) ++ w) = w
  rw [List.append_assoc, List.cons_append, skip_un, List.drop_left]

lemma code_full (n : ℕ) : code n ≠ [] := by simp [code]

-- The sign of the numerator precedes each pair of fields.
def rat (w : Word) : Word := skipField (skipField w.tail)
def rest (w : Word) : Word := rat (rat (rat w))

lemma rat_le (w : Word) : (rat w).length ≤ w.tail.length :=
  (skip_le _).trans (skip_le _)

lemma rest_le (w : Word) : (rest w).length ≤ w.tail.length := by
  have a := rat_le w
  have b := rat_le (rat w)
  have c := rat_le (rat (rat w))
  simp only [List.length_tail] at *
  unfold rest
  omega

lemma rat_code (q : ℚ) (w : Word) : rat (ratCode q ++ w) = w := by
  simp only [rat, ratCode, intCode, List.append_assoc, List.cons_append, List.tail_cons,
    skip_code]

lemma end_field (k : ℕ) (h : k ≠ 0) :
    (code k).tail ≠ [] ∧ rest (code k) = [] := by
  have ne : k.bits ≠ [] := by
    induction k using Nat.binaryRec' with
    | zero => contradiction
    | bit b n hb _ => rw [Nat.bits_append_bit n b hb]; simp
  obtain ⟨b,w,hw⟩ := List.exists_cons_of_ne_nil ne
  have e : (code k).tail = un w.length ++ false :: b :: w := by
    unfold code
    rw [hw]; rfl
  rw [show rest (code k) = rat (rat (skipField (skipField (code k).tail))) from rfl, e, skip_un]
  have s : (skipField ((b :: w).drop w.length)) = [] := by
    have l : ((b :: w).drop w.length).length = 1 := by
      rw [List.length_drop, List.length_cons]
      omega
    generalize (b :: w).drop w.length = v at l ⊢
    cases v with
    | nil => rfl
    | cons d v =>
      have hv : v = [] := by simpa using l
      subst v
      cases d <;> rfl
  rw [s]
  exact ⟨by simp, rfl⟩

-- At a row boundary a single remaining bit denotes zero. If attempting
-- another row exhausts the string, it was the final positive field.
inductive Rows : Word → ℕ → Bool → Prop where
  | short (x : Word) (h : x.tail = []) : Rows x 0 true
  | last (x : Word) (h : x.tail ≠ []) (e : rest x = []) : Rows x 0 false
  | more (x : Word) {n : ℕ} {b : Bool} (h : x.tail ≠ []) (e : rest x ≠ [])
      (r : Rows (rest x) n b) : Rows x (n+1) b

lemma parseRows (x : Word) : ∃ n b, Rows x n b := by
  by_cases h : x.tail = []
  · exact ⟨_,_,.short x h⟩
  by_cases e : rest x = []
  · exact ⟨_,_,.last x h e⟩
  obtain ⟨n,b,r⟩ := parseRows (rest x)
  exact ⟨_,_,.more x h e r⟩
termination_by x.length
decreasing_by
  have a := rest_le x
  have z : 0 < x.tail.length := List.length_pos_iff.mpr h
  rw [List.length_tail] at a z
  omega

lemma Rows.small {x : Word} {n : ℕ} {b : Bool} (r : Rows x n b) : n ≤ x.length := by
  induction r with
  | short => exact Nat.zero_le _
  | last => exact Nat.zero_le _
  | @more x n b h e r ih =>
    have a := rest_le x
    rw [List.length_tail] at a
    have z := List.length_pos_iff.mpr h
    rw [List.length_tail] at z
    omega

lemma canonical (l : List Word) (k : ℕ)
    (h : ∀ w ∈ l, ∃ u v t : ℚ, w = ratCode u ++ ratCode v ++ ratCode t) :
    Rows (l.flatten ++ code k) l.length (decide (k = 0)) := by
  induction l with
  | nil =>
    simp only [List.flatten_nil, List.nil_append, List.length_nil]
    by_cases e : k = 0
    · subst k
      exact .short _ (by simp [code])
    · rw [decide_eq_false e]
      exact .last _ (end_field k e).1 (end_field k e).2
  | cons w l ih =>
    obtain ⟨u,v,t,rfl⟩ := h w (by simp)
    let y := l.flatten ++ code k
    have ne : y ≠ [] := by simp [y, code_full]
    have er : rest ((ratCode u ++ ratCode v ++ ratCode t) ++ y) = y := by
      simp only [rest, List.append_assoc, rat_code]
    rw [List.flatten_cons, List.append_assoc, List.length_cons]
    apply Rows.more
    · intro eq
      have a := rest_le ((ratCode u ++ ratCode v ++ ratCode t) ++ y)
      change ((ratCode u ++ ratCode v ++ ratCode t) ++ y).tail = [] at eq
      rw [eq, er, List.length_nil] at a
      exact ne (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero a))
    · rw [er]; exact ne
    · rw [er]; exact ih fun a ha => h a (by simp [ha])

-- The wrapper has its own stacks. During the subroutine every one of
-- these stacks is framed out, including the saved reversed input.
inductive Key where
  | X | Z | R | A | D | Y | U
  deriving DecidableEq

instance : Fintype Key where
  elems := {.X, .Z, .R, .A, .D, .Y, .U}
  complete := by intro x; cases x <;> simp

inductive Field where
  | size | xn | xd | yn | yd | rn | rd
  deriving DecidableEq

instance : Fintype Field where
  elems := {.size, .xn, .xd, .yn, .yd, .rn, .rd}
  complete := by intro x; cases x <;> simp

inductive PC where
  | save | restore | read (f : Field) | digits (f : Field)
  | row | sign (f : Field) | check | loop
  | marks | back | bits | again | copy | rewind | feed | result
  | carry | zeros | clearR (b : Bool) | clearA (b : Bool) | clearZ (b : Bool)
  | rev1 | rev2 | rev3
  deriving DecidableEq

instance : Fintype PC where
  elems := {.save, .restore, .row, .check, .loop, .marks, .back, .bits, .again,
      .copy, .rewind, .feed, .result, .carry, .zeros, .rev1, .rev2, .rev3} ∪
    (Finset.univ.image fun f : Field => .read f) ∪
    (Finset.univ.image fun f : Field => .digits f) ∪
    (Finset.univ.image fun f : Field => .sign f) ∪
    (Finset.univ.image fun b : Bool => .clearR b) ∪
    (Finset.univ.image fun b : Bool => .clearA b) ∪
    (Finset.univ.image fun b : Bool => .clearZ b)
  complete := by
    intro x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and]
    cases x <;> simp_all

def nextField : Field → PC
  | .size => .row
  | .xn => .read .xd
  | .xd => .sign .yn
  | .yn => .read .yd
  | .yd => .sign .rn
  | .rn => .read .rd
  | .rd => .check

abbrev Alpha (M : FinTM2) : Key ⊕ M.K → Type
  | .inl _ => Bool
  | .inr k => M.Γ k
abbrev Lab (M : FinTM2) := PC ⊕ M.Λ
abbrev Reg (M : FinTM2) := Bool × M.σ
abbrev Instr (M : FinTM2) := Stmt (Alpha M) (Lab M) (Reg M)
abbrev Config (M : FinTM2) := Cfg (Alpha M) (Lab M) (Reg M)
abbrev Stack (M : FinTM2) := ∀ i, List (M.Γ i)
abbrev Local := Key → Word

section
variable (M : FinTM2)

def merge (s : Local) (t : Stack M) : ∀ i, List (Alpha M i)
  | .inl k => s k
  | .inr k => t k

lemma writeRight (s : Local) (t : Stack M) (k : M.K) (w : List (M.Γ k)) :
    update (merge M s t) (.inr k) w = merge M s (update t k w) := by
  funext i
  cases i with
  | inl j => rfl
  | inr j =>
    by_cases e : j = k
    · subst j
      rw [Function.update_self]
      exact (Function.update_self k w t).symm
    · rw [Function.update_of_ne (show (Sum.inr j : Key ⊕ M.K) ≠ .inr k by simpa using e)]
      exact (Function.update_of_ne e w t).symm

def enterLabel : Option M.Λ → Option (Lab M)
  | some l => some (.inr l)
  | none => some (.inl .result)

def embed (s : Local) (c : M.Cfg) : Config M :=
  ⟨enterLabel M c.l, (false,c.var), merge M s c.stk⟩

def liftStmt : Stmt M.Γ M.Λ M.σ → Instr M
  | .push k f q => .push (.inr k) (fun v => f v.2) (liftStmt q)
  | .peek k f q => .peek (.inr k) (fun v w => (false,f v.2 w)) (liftStmt q)
  | .pop k f q => .pop (.inr k) (fun v w => (false,f v.2 w)) (liftStmt q)
  | .load f q => .load (fun v => (false,f v.2)) (liftStmt q)
  | .branch f q r => .branch (fun v => f v.2) (liftStmt q) (liftStmt r)
  | .goto f => .goto (fun v => .inr (f v.2))
  | .halt => .goto (fun _ => .inl .result)

lemma liftStep (s : Local) (q : Stmt M.Γ M.Λ M.σ) (v : M.σ) (t : Stack M) :
    stepAux (liftStmt M q) (false,v) (merge M s t) = embed M s (stepAux q v t) := by
  induction q generalizing v t with
  | push k f q ih =>
    rw [liftStmt, stepAux, writeRight, stepAux]
    exact ih _ _
  | peek k f q ih =>
    rw [liftStmt, stepAux, stepAux]
    exact ih _ _
  | pop k f q ih =>
    rw [liftStmt, stepAux, writeRight, stepAux]
    exact ih _ _
  | load f q ih =>
    rw [liftStmt, stepAux, stepAux]
    exact ih _ _
  | branch f q r ih ir =>
    simp only [liftStmt, stepAux]
    cases f v <;> simp only [cond_false, cond_true, ih, ir]
  | goto f => rfl
  | halt => rfl

def run {X : Type} (F : X → Option X) (n : ℕ) (x : X) :=
  (fun a : Option X => a.bind F)^[n] (some x)

lemma runSucc {X : Type} (F : X → Option X) (n : ℕ) (x : X) :
    run F (n+1) x = (run F n x).bind F := by
  unfold run
  rw [Function.iterate_succ_apply']

lemma liftRun (P : Lab M → Instr M)
    (hp : ∀ l, P (.inr l) = liftStmt M (M.m l)) (s : Local)
    (n : ℕ) (c d : M.Cfg) (h : run M.step n c = some d) :
    run (step P) n (embed M s c) = some (embed M s d) := by
  induction n generalizing d with
  | zero =>
    change some c = some d at h
    rw [← Option.some.inj h]
    rfl
  | succ n ih =>
    rw [runSucc] at h ⊢
    cases ha : run M.step n c with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h
      rw [ih a ha]
      rcases a with ⟨_ | l,v,t⟩
      · cases h
      · change some (stepAux (M.m l) v t) = some d at h
        rw [← Option.some.inj h]
        change some (stepAux (P (.inr l)) (false,v) (merge M s t)) = _
        rw [hp, liftStep]

def blank : Stack M := fun _ => []
def solo (k : M.K) (x : List (M.Γ k)) := update (blank M) k x

lemma init_eq (xs : List (M.Γ M.k₀)) :
    initList M xs = (⟨some M.main, M.initialState, solo M M.k₀ xs⟩ : M.Cfg) := by
  unfold initList
  congr 1
  funext j
  by_cases h : j = M.k₀
  · subst j; simp [solo]
  · simp [solo, blank, h]

lemma halt_eq (xs : List (M.Γ M.k₁)) :
    haltList M xs = (⟨none, M.initialState, solo M M.k₁ xs⟩ : M.Cfg) := by
  unfold haltList
  congr 1
  funext j
  by_cases h : j = M.k₁
  · subst j; simp [solo]
  · simp [solo, blank, h]

lemma solo_nil (k : M.K) : solo M k [] = blank M := by
  funext j
  by_cases e : j = k
  · subst j; simp [solo, blank]
  · simp [solo, e]

end

variable {B : Word → Bool} (p : Cert B)

def jump (l : PC) : Instr p.tm :=
  .load (fun _ => (false,p.tm.initialState)) (.goto (fun _ => .inl l))

def has (k : Key) (y n : Instr p.tm) : Instr p.tm :=
  .peek (.inl k) (fun v o => (o.isSome,v.2)) (.branch Prod.fst y n)

def grab (k : Key) (q : Instr p.tm) : Instr p.tm :=
  .pop (.inl k) (fun v o => (o.getD false,v.2)) q

def put (k : Key) (b : Bool) (q : Instr p.tm) : Instr p.tm :=
  .push (.inl k) (fun _ => b) q

def send (k : Key) (q : Instr p.tm) : Instr p.tm := .push (.inl k) Prod.fst q

def moveTo (i j : Key) (l t : PC) : Instr p.tm :=
  has p i (grab p i (send p j (jump p l))) (jump p t)

def wipe (k : Key) (l : PC) (q : Instr p.tm) : Instr p.tm :=
  has p k (grab p k (jump p l)) q

def afterCall (b : Bool) : PC := if b then .clearR true else .carry

def outer : PC → Instr p.tm
  | .save => has p .X (grab p .X (send p .Z (send p .D (jump p .save)))) (jump p .restore)
  | .restore => moveTo p .D .X .restore .rev1
  | .read f => grab p .X (.branch Prod.fst (put p .U true (jump p (.read f)))
      (jump p (.digits f)))
  | .digits f => has p .U (grab p .U (grab p .X (jump p (.digits f))))
      (jump p (nextField f))
  | .row => grab p .X (has p .X (jump p (.read .xn)) (jump p (.clearR true)))
  | .sign f => grab p .X (jump p (.read f))
  | .check => has p .X (put p .R true (jump p .row)) (jump p .loop)
  | .loop => has p .R (grab p .R (jump p .marks)) (jump p (.clearR false))
  | .marks => has p .A (grab p .A (send p .D (put p .Y true (jump p .marks))))
      (put p .Y false (jump p .back))
  | .back => moveTo p .D .A .back .bits
  | .bits => has p .A (grab p .A (send p .D (send p .Y (jump p .bits)))) (jump p .again)
  | .again => moveTo p .D .A .again .copy
  | .copy => has p .Z (grab p .Z (send p .X (send p .Y (jump p .copy)))) (jump p .rewind)
  | .rewind => moveTo p .X .Z .rewind .feed
  | .feed => has p .Y (grab p .Y
      (.push (.inr p.tm.k₀) (fun v => p.inputAlphabet.symm v.1) (jump p .feed)))
      (.load (fun _ => (false,p.tm.initialState)) (.goto (fun _ => .inr p.tm.main)))
  | .result => .pop (.inr p.tm.k₁)
      (fun v o => ((o.map p.outputAlphabet).getD false,v.2))
      (.branch Prod.fst (jump p (.clearR true)) (jump p .carry))
  | .carry => grab p .A (.branch Prod.fst (put p .U true (jump p .carry))
      (put p .A true (jump p .zeros)))
  | .zeros => has p .U (grab p .U (put p .A false (jump p .zeros))) (jump p .loop)
  | .clearR b => wipe p .R (.clearR b) (jump p (.clearA b))
  | .clearA b => wipe p .A (.clearA b) (jump p (.clearZ b))
  | .clearZ b => wipe p .Z (.clearZ b)
      (put p .X b (.load (fun _ => (false,p.tm.initialState)) .halt))
  | .rev1 => moveTo p .Z .D .rev1 .rev2
  | .rev2 => moveTo p .D .Y .rev2 .rev3
  | .rev3 => moveTo p .Y .Z .rev3 (.read .size)

def prog : Lab p.tm → Instr p.tm
  | .inl l => outer p l
  | .inr l => liftStmt p.tm (p.tm.m l)

abbrev machine (p : Cert B) : FinTM2 where
  K := Key ⊕ p.tm.K
  kFin := by letI := p.tm.kFin; infer_instance
  k₀ := .inl .X
  k₁ := .inl .X
  Γ := Alpha p.tm
  Λ := Lab p.tm
  main := .inl .save
  ΛFin := by letI := p.tm.ΛFin; exact inferInstanceAs (Fintype (PC ⊕ p.tm.Λ))
  σ := Reg p.tm
  initialState := (false,p.tm.initialState)
  σFin := by letI := p.tm.σFin; exact inferInstanceAs (Fintype (Bool × p.tm.σ))
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := prog p

def store (x z : Word) (r : ℕ) (a d y : Word) (u : ℕ) : Local
  | .X => x
  | .Z => z
  | .R => un r
  | .A => a
  | .D => d
  | .Y => y
  | .U => un u

def atPC (l : PC) (s : Local) (t : Stack p.tm) : Config p.tm :=
  ⟨some (.inl l), (false,p.tm.initialState), merge p.tm s t⟩

def C (l : PC) (x z : Word) (r : ℕ) (a d y : Word) (u : ℕ) : Config p.tm :=
  atPC p l (store x z r a d y u) (blank p.tm)

def halted (b : Bool) : Config p.tm :=
  ⟨none, (false,p.tm.initialState), merge p.tm (store [b] [] 0 [] [] [] 0) (blank p.tm)⟩

def Run (a b : Config p.tm) (m : ℕ) : Prop :=
  ∃ i, run (step (prog p)) i a = some b ∧ i ≤ m

lemma Run.join {p : Cert B} {a b c : Config p.tm} {m n : ℕ}
    (h : Run p a b m) (g : Run p b c n) : Run p a c (m+n) := by
  obtain ⟨i,hi,li⟩ := h
  obtain ⟨j,hj,lj⟩ := g
  unfold run at hi hj
  exact ⟨j+i, by unfold run; rw [Function.iterate_add_apply, hi, hj], by omega⟩

lemma Run.up {p : Cert B} {a b : Config p.tm} {m n : ℕ}
    (h : Run p a b m) (le : m ≤ n) : Run p a b n := by
  obtain ⟨i,hi,li⟩ := h
  exact ⟨i,hi,li.trans le⟩

lemma cfgEq {M : FinTM2} {a b : Config M} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : ∀ k, a.stk k = b.stk k) : a = b := by
  cases a
  cases b
  rw [Cfg.mk.injEq]
  exact ⟨hl,hv,funext hs⟩

lemma tick {p : Cert B} {l : PC} {s : Local} {t : Stack p.tm} {b : Config p.tm}
    (e : stepAux (outer p l) (false,p.tm.initialState) (merge p.tm s t) = b) :
    Run p (atPC p l s t) b 1 := ⟨1,congrArg some e,le_rfl⟩

lemma initial (x : Word) : initList (machine p) x = C p .save x [] 0 [] [] [] 0 := by
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma terminal (b : Bool) : haltList (machine p) [b] = halted p b := by
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

-- Instruction equations on the bit stacks.
section
variable (x z : Word) (r : ℕ) (a d y : Word) (u : ℕ) (b : Bool) (f : Field)

lemma saveS : Run p (C p .save (b :: x) z 0 [] d [] 0)
    (C p .save x (b :: z) 0 [] (b :: d) [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma saveE : Run p (C p .save [] z 0 [] d [] 0)
    (C p .restore [] z 0 [] d [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma restoreS : Run p (C p .restore x z 0 [] (b :: d) [] 0)
    (C p .restore (b :: x) z 0 [] d [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma restoreE : Run p (C p .restore x z 0 [] [] [] 0)
    (C p .rev1 x z 0 [] [] [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma rev1S : Run p (C p .rev1 x (b :: z) r a d y u)
    (C p .rev1 x z r a (b :: d) y u) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma rev1E : Run p (C p .rev1 x [] r a d y u)
    (C p .rev2 x [] r a d y u) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma rev2S : Run p (C p .rev2 x [] r a (b :: d) y u)
    (C p .rev2 x [] r a d (b :: y) u) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma rev2E : Run p (C p .rev2 x [] r a [] y u)
    (C p .rev3 x [] r a [] y u) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma rev3S : Run p (C p .rev3 x z r a d (b :: y) u)
    (C p .rev3 x (b :: z) r a d y u) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma rev3E : Run p (C p .rev3 x z r a d [] u)
    (C p (.read .size) x z r a d [] u) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma readS : Run p (C p (.read f) (true :: x) z r [] [] [] u)
    (C p (.read f) x z r [] [] [] (u+1)) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma readF : Run p (C p (.read f) (false :: x) z r [] [] [] u)
    (C p (.digits f) x z r [] [] [] u) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma readE : Run p (C p (.read f) [] z r [] [] [] u)
    (C p (.digits f) [] z r [] [] [] u) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma digitS : Run p (C p (.digits f) x z r [] [] [] (u+1))
    (C p (.digits f) x.tail z r [] [] [] u) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma digitE : Run p (C p (.digits f) x z r [] [] [] 0)
    (C p (nextField f) x z r [] [] [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma signS : Run p (C p (.sign f) x z r [] [] [] 0)
    (C p (.read f) x.tail z r [] [] [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma checkE : Run p (C p .check [] z r [] [] [] 0)
    (C p .loop [] z r [] [] [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma checkS : Run p (C p .check (b :: x) z r [] [] [] 0)
    (C p .row (b :: x) z (r+1) [] [] [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma loopE : Run p (C p .loop [] z 0 a [] [] 0)
    (C p (.clearR false) [] z 0 a [] [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma loopS : Run p (C p .loop [] z (r+1) a [] [] 0)
    (C p .marks [] z r a [] [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma marksS : Run p (C p .marks [] z r (b :: a) d y 0)
    (C p .marks [] z r a (b :: d) (true :: y) 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma marksE : Run p (C p .marks [] z r [] d y 0)
    (C p .back [] z r [] d (false :: y) 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma backS : Run p (C p .back [] z r a (b :: d) y 0)
    (C p .back [] z r (b :: a) d y 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma backE : Run p (C p .back [] z r a [] y 0)
    (C p .bits [] z r a [] y 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma bitsS : Run p (C p .bits [] z r (b :: a) d y 0)
    (C p .bits [] z r a (b :: d) (b :: y) 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma bitsE : Run p (C p .bits [] z r [] d y 0)
    (C p .again [] z r [] d y 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma againS : Run p (C p .again [] z r a (b :: d) y 0)
    (C p .again [] z r (b :: a) d y 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma againE : Run p (C p .again [] z r a [] y 0)
    (C p .copy [] z r a [] y 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma copyS : Run p (C p .copy x (b :: z) r a [] y 0)
    (C p .copy (b :: x) z r a [] (b :: y) 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma copyE : Run p (C p .copy x [] r a [] y 0)
    (C p .rewind x [] r a [] y 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma rewindS : Run p (C p .rewind (b :: x) z r a [] y 0)
    (C p .rewind x (b :: z) r a [] y 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma rewindE : Run p (C p .rewind [] z r a [] y 0)
    (C p .feed [] z r a [] y 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma carryS : Run p (C p .carry [] z r (true :: a) [] [] u)
    (C p .carry [] z r a [] [] (u+1)) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma carryF : Run p (C p .carry [] z r (false :: a) [] [] u)
    (C p .zeros [] z r (true :: a) [] [] u) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma carryE : Run p (C p .carry [] z r [] [] [] u)
    (C p .zeros [] z r [true] [] [] u) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma zerosS : Run p (C p .zeros [] z r a [] [] (u+1))
    (C p .zeros [] z r (false :: a) [] [] u) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma zerosE : Run p (C p .zeros [] z r a [] [] 0)
    (C p .loop [] z r a [] [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma clearRS : Run p (C p (.clearR b) [] z (r+1) a [] [] 0)
    (C p (.clearR b) [] z r a [] [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma clearRE : Run p (C p (.clearR b) [] z 0 a [] [] 0)
    (C p (.clearA b) [] z 0 a [] [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma clearAS (c : Bool) : Run p (C p (.clearA b) [] z 0 (c :: a) [] [] 0)
    (C p (.clearA b) [] z 0 a [] [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma clearAE : Run p (C p (.clearA b) [] z 0 [] [] [] 0)
    (C p (.clearZ b) [] z 0 [] [] [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma clearZS (c : Bool) : Run p (C p (.clearZ b) [] (c :: z) 0 [] [] [] 0)
    (C p (.clearZ b) [] z 0 [] [] [] 0) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma clearZE : Run p (C p (.clearZ b) [] [] 0 [] [] [] 0)
    (halted p b) 1 := by
  unfold C
  apply tick
  apply cfgEq (M := p.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma rowE (h : x.tail = []) : Run p (C p .row x z r [] [] [] 0)
    (C p (.clearR true) [] z r [] [] [] 0) 1 := by
  cases x with
  | nil =>
    unfold C
    apply tick
    apply cfgEq (M := p.tm)
    · rfl
    · rfl
    intro k
    cases k with
    | inl i => cases i <;> rfl
    | inr i => rfl
  | cons c x =>
    change x = [] at h
    subst x
    unfold C
    apply tick
    apply cfgEq (M := p.tm)
    · rfl
    · rfl
    intro k
    cases k with
    | inl i => cases i <;> rfl
    | inr i => rfl

lemma rowS (h : x.tail ≠ []) : Run p (C p .row x z r [] [] [] 0)
    (C p (.read .xn) x.tail z r [] [] [] 0) 1 := by
  cases x with
  | nil => exact (h rfl).elim
  | cons c x =>
    cases x with
    | nil => exact (h rfl).elim
    | cons b x =>
      unfold C
      apply tick
      apply cfgEq (M := p.tm)
      · rfl
      · rfl
      intro k
      cases k with
      | inl i => cases i <;> rfl
      | inr i => rfl

end

def rev (w y : Word) := w.reverse ++ y
@[simp] lemma rev_nil (y : Word) : rev [] y = y := rfl
@[simp] lemma rev_cons (b : Bool) (w y : Word) :
    rev (b :: w) y = rev w (b :: y) := by simp [rev]

section
variable (x z : Word) (r : ℕ) (a d y : Word)

lemma saving : Run p (C p .save x z 0 [] d [] 0)
    (C p .restore [] (rev x z) 0 [] (rev x d) [] 0) (x.length+1) := by
  induction x generalizing z d with
  | nil => exact saveE p z d
  | cons b x ih =>
    rw [rev_cons, rev_cons]
    exact ((saveS p x z d b).join (ih (b :: z) (b :: d))).up (by simp only [List.length_cons]; omega)

lemma restoring : Run p (C p .restore x z 0 [] d [] 0)
    (C p .rev1 (rev d x) z 0 [] [] [] 0) (d.length+1) := by
  induction d generalizing x with
  | nil => exact restoreE p x z
  | cons b d ih =>
    rw [rev_cons]
    exact ((restoreS p x z d b).join (ih (b :: x))).up (by simp only [List.length_cons]; omega)

lemma rev1Run :
    Run p (C p .rev1 x z r a d y 0)
      (C p .rev2 x [] r a (rev z d) y 0) (z.length+1) := by
  induction z generalizing d with
  | nil => exact rev1E p x r a d y 0
  | cons b z ih =>
    rw [rev_cons]
    exact ((rev1S p x z r a d y 0 b).join (ih (b :: d))).up
      (by simp only [List.length_cons]; omega)

lemma rev2Run :
    Run p (C p .rev2 x [] r a d y 0)
      (C p .rev3 x [] r a [] (rev d y) 0) (d.length+1) := by
  induction d generalizing y with
  | nil => exact rev2E p x r a y 0
  | cons b d ih =>
    rw [rev_cons]
    exact ((rev2S p x r a d y 0 b).join (ih (b :: y))).up
      (by simp only [List.length_cons]; omega)

lemma rev3Run :
    Run p (C p .rev3 x z r a d y 0)
      (C p (.read .size) x (rev y z) r a d [] 0) (y.length+1) := by
  induction y generalizing z with
  | nil => exact rev3E p x z r a d 0
  | cons b y ih =>
    rw [rev_cons]
    exact ((rev3S p x z r a d y 0 b).join (ih (b :: z))).up
      (by simp only [List.length_cons]; omega)

lemma prepare : Run p (C p .save x [] 0 [] [] [] 0)
    (C p (.read .size) x x 0 [] [] [] 0) (5*x.length+5) := by
  have h := saving p x [] []
  have g := restoring p [] x.reverse x.reverse
  have t1 := rev1Run p x x.reverse 0 [] [] []
  have t2 := rev2Run p x 0 [] x []
  have t3 := rev3Run p x [] 0 [] [] x.reverse
  simp only [rev, List.append_nil, List.reverse_reverse, List.length_reverse] at h g t1 t2 t3
  exact (((h.join g).join t1).join (t2.join t3)).up (by omega)

lemma reading (u : ℕ) (f : Field) :
    Run p (C p (.read f) x z r [] [] [] u)
      (C p (.digits f) (skipField x) z r [] [] [] u) (2*x.length+1) := by
  induction x generalizing u with
  | nil => exact readE p z r u f
  | cons b x ih =>
    cases b
    · exact (readF p x z r u f).up (by omega)
    · exact (((readS p x z r u f).join (ih (u+1))).join
        (digitS p (skipField x) z r u f)).up (by simp only [List.length_cons]; omega)

lemma fieldRun (f : Field) :
    Run p (C p (.read f) x z r [] [] [] 0)
      (C p (nextField f) (skipField x) z r [] [] [] 0) (2*x.length+2) :=
  ((reading p x z r 0 f).join (digitE p (skipField x) z r f)).up (by omega)

lemma pairRun (f g : Field) (h : nextField f = .read g) :
    Run p (C p (.read f) x.tail z r [] [] [] 0)
      (C p (nextField g) (rat x) z r [] [] [] 0) (4*x.length+4) := by
  have a₁ := fieldRun p x.tail z r f
  rw [h] at a₁
  refine (a₁.join (fieldRun p (skipField x.tail) z r g)).up ?_
  have t := skip_le x.tail
  rw [List.length_tail] at t ⊢
  omega

lemma recordRun (h : x.tail ≠ []) :
    Run p (C p .row x z r [] [] [] 0)
      (C p .check (rest x) z r [] [] [] 0) (12*x.length+15) := by
  have t := (rowS p x z r h).join (pairRun p x z r .xn .xd rfl)
  have v := (signS p (rat x) z r .yn).join (pairRun p (rat x) z r .yn .yd rfl)
  have w := (signS p (rat (rat x)) z r .rn).join
    (pairRun p (rat (rat x)) z r .rn .rd rfl)
  refine ((t.join v).join w).up ?_
  have t₁ := rat_le x
  have t₂ := rat_le (rat x)
  simp only [List.length_tail] at t₁ t₂
  omega

end

def start (b : Bool) : PC := if b then .clearR true else .loop

lemma rowRun {x : Word} {n : ℕ} {b : Bool} (h : Rows x n b) (z : Word) (r : ℕ) :
    Run p (C p .row x z r [] [] [] 0)
      (C p (start b) [] z (r+n) [] [] [] 0) ((12*x.length+16)*(n+1)) := by
  induction h generalizing r with
  | short x h =>
    exact (rowE p x z r h).up (by rw [Nat.mul_one]; omega)
  | last x h e =>
    have g := recordRun p x z r h
    rw [e] at g
    exact (g.join (checkE p z r)).up (by rw [Nat.mul_one])
  | @more x n b h e g ih =>
    have t : Run p (C p .check (rest x) z r [] [] [] 0)
        (C p .row (rest x) z (r+1) [] [] [] 0) 1 := by
      obtain ⟨c,w,hw⟩ := List.exists_cons_of_ne_nil e
      rw [hw]
      exact checkS p w z r c
    rw [show r+(n+1) = r+1+n by omega]
    refine (((recordRun p x z r h).join t).join (ih (r+1))).up ?_
    have l := rest_le x
    rw [List.length_tail] at l
    have le := Nat.mul_le_mul_right (n+1)
      (show 12*(rest x).length+16 ≤ 12*x.length+16 by omega)
    rw [Nat.mul_succ (12*x.length+16) (n+1)]
    omega

-- Two traversals of the counter contribute the length prefix and the
-- low-to-high digits. The last traversal contributes the saved input.
section
variable (x z : Word) (r : ℕ) (a d y : Word)

lemma marking : Run p (C p .marks [] z r a d y 0)
    (C p .back [] z r [] (rev a d) (false :: rev (un a.length) y) 0) (a.length+1) := by
  induction a generalizing d y with
  | nil => exact marksE p z r d y
  | cons b a ih =>
    rw [show un (b :: a).length = true :: un a.length from rfl, rev_cons, rev_cons]
    exact ((marksS p z r a d y b).join (ih (b :: d) (true :: y))).up
      (by simp only [List.length_cons]; omega)

lemma backing : Run p (C p .back [] z r a d y 0)
    (C p .bits [] z r (rev d a) [] y 0) (d.length+1) := by
  induction d generalizing a with
  | nil => exact backE p z r a y
  | cons b d ih =>
    rw [rev_cons]
    exact ((backS p z r a d y b).join (ih (b :: a))).up
      (by simp only [List.length_cons]; omega)

lemma writing : Run p (C p .bits [] z r a d y 0)
    (C p .again [] z r [] (rev a d) (rev a y) 0) (a.length+1) := by
  induction a generalizing d y with
  | nil => exact bitsE p z r d y
  | cons b a ih =>
    rw [rev_cons, rev_cons]
    exact ((bitsS p z r a d y b).join (ih (b :: d) (b :: y))).up
      (by simp only [List.length_cons]; omega)

lemma returning : Run p (C p .again [] z r a d y 0)
    (C p .copy [] z r (rev d a) [] y 0) (d.length+1) := by
  induction d generalizing a with
  | nil => exact againE p z r a y
  | cons b d ih =>
    rw [rev_cons]
    exact ((againS p z r a d y b).join (ih (b :: a))).up
      (by simp only [List.length_cons]; omega)

lemma copying : Run p (C p .copy x z r a [] y 0)
    (C p .rewind (rev z x) [] r a [] (rev z y) 0) (z.length+1) := by
  induction z generalizing x y with
  | nil => exact copyE p x r a y
  | cons b z ih =>
    rw [rev_cons, rev_cons]
    exact ((copyS p x z r a y b).join (ih (b :: x) (b :: y))).up
      (by simp only [List.length_cons]; omega)

lemma rewinding : Run p (C p .rewind x z r a [] y 0)
    (C p .feed [] (rev x z) r a [] y 0) (x.length+1) := by
  induction x generalizing z with
  | nil => exact rewindE p z r a y
  | cons b x ih =>
    rw [rev_cons]
    exact ((rewindS p x z r a y b).join (ih (b :: z))).up
      (by simp only [List.length_cons]; omega)

lemma makeCode (i : ℕ) :
    Run p (C p .marks [] z r i.bits [] [] 0)
      (C p .copy [] z r i.bits [] (code i).reverse 0) (4*i.bits.length+4) := by
  let v := false :: (un i.bits.length).reverse
  have h₁ := marking p z r i.bits [] []
  have h₂ := backing p z r [] i.bits.reverse v
  have h₃ := writing p z r i.bits [] v
  have h₄ := returning p z r [] i.bits.reverse (i.bits.reverse ++ v)
  simp only [rev, List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂ h₃ h₄
  have eq : (code i).reverse = i.bits.reverse ++ v := by
    simp [code, v, un, List.reverse_append]
  rw [eq]
  exact (((h₁.join h₂).join h₃).join h₄).up (by omega)

lemma makeQuery (i : ℕ) :
    Run p (C p .marks [] x r i.bits [] [] 0)
      (C p .feed [] x r i.bits [] (code i ++ x).reverse 0)
      (4*i.bits.length+2*x.length+6) := by
  have h := copying p [] x r i.bits (code i).reverse
  have g := rewinding p x.reverse [] r i.bits (x.reverse ++ (code i).reverse)
  simp only [rev, List.append_nil, List.reverse_reverse, List.length_reverse] at h g
  rw [List.reverse_append]
  exact (((makeCode p x r i).join h).join g).up (by omega)

lemma increment (i u : ℕ) :
    Run p (C p .carry [] z r i.bits [] [] u)
      (C p .zeros [] z r (i+1).bits [] [] u) (2*i.bits.length+1) := by
  induction i using Nat.binaryRec' generalizing u with
  | zero =>
    rw [Nat.zero_bits, show (0+1 : ℕ).bits = [true] from Nat.one_bits]
    exact carryE p z r u
  | bit b i hb ih =>
    rw [Nat.bits_append_bit i b hb]
    cases b
    · rw [show Nat.bit false i + 1 = 2*i+1 from rfl, Nat.bit1_bits]
      exact (carryF p z r i.bits u).up (by omega)
    · rw [show Nat.bit true i + 1 = 2*(i+1) by rw [Nat.bit_true_apply]; omega,
        Nat.bit0_bits (i+1) (by omega)]
      exact (((carryS p z r i.bits u).join (ih (u+1))).join
        (zerosS p z r (i+1).bits u)).up (by simp only [List.length_cons]; omega)

lemma clearR (b : Bool) : Run p (C p (.clearR b) [] z r a [] [] 0)
    (C p (.clearA b) [] z 0 a [] [] 0) (r+1) := by
  induction r with
  | zero => exact clearRE p z a b
  | succ r ih => exact ((clearRS p z r a b).join ih).up (by omega)

lemma clearA (b : Bool) : Run p (C p (.clearA b) [] z 0 a [] [] 0)
    (C p (.clearZ b) [] z 0 [] [] [] 0) (a.length+1) := by
  induction a with
  | nil => exact clearAE p z b
  | cons c a ih =>
    exact ((clearAS p z a b c).join ih).up (by simp only [List.length_cons]; omega)

lemma clearZ (b : Bool) : Run p (C p (.clearZ b) [] z 0 [] [] [] 0)
    (halted p b) (z.length+1) := by
  induction z with
  | nil => exact clearZE p b
  | cons c z ih =>
    exact ((clearZS p z b c).join ih).up (by simp only [List.length_cons]; omega)

lemma eraseAll (b : Bool) : Run p (C p (.clearR b) [] z r a [] [] 0)
    (halted p b) (r+a.length+z.length+3) :=
  (((clearR p z r a b).join (clearA p z a b)).join (clearZ p z b)).up (by omega)

end

-- The input and output ports of the given machine can coincide.
-- Both are accessed only through their own alphabet equivalences.
def loading (z : Word) (r : ℕ) (a y w : Word) : Config p.tm :=
  atPC p .feed (store [] z r a [] y 0)
    (solo p.tm p.tm.k₀ (w.map p.inputAlphabet.symm))

lemma feedS (z : Word) (r : ℕ) (a y w : Word) (b : Bool) :
    Run p (loading p z r a (b :: y) w) (loading p z r a y (b :: w)) 1 := by
  unfold loading
  apply tick
  let t := solo p.tm p.tm.k₀ (w.map p.inputAlphabet.symm)
  let s := store [] z r a [] y 0
  have popY : update (merge p.tm (store [] z r a [] (b :: y) 0) t)
      (.inl .Y) y = merge p.tm s t := by
    funext k
    cases k with
    | inl i => cases i <;> rfl
    | inr i => rfl
  have top : t p.tm.k₀ = w.map p.inputAlphabet.symm := by
    unfold t solo
    rw [Function.update_self]
  let v := update (merge p.tm (store [] z r a [] (b :: y) 0) t) (.inl .Y) y
  change (⟨some (.inl .feed), (false,p.tm.initialState),
    update v (.inr p.tm.k₀) (p.inputAlphabet.symm b :: v (.inr p.tm.k₀))⟩ : Config p.tm) = _
  unfold v
  rw [popY, writeRight]
  change atPC p .feed s (update t p.tm.k₀ (p.inputAlphabet.symm b :: t p.tm.k₀)) = _
  rw [top]
  unfold t solo
  rw [Function.update_idem]; rfl

lemma feedE (z : Word) (r : ℕ) (a w : Word) :
    Run p (loading p z r a [] w)
      (embed p.tm (store [] z r a [] [] 0)
        (initList p.tm (w.map p.inputAlphabet.symm))) 1 := by
  rw [init_eq]
  exact ⟨1,rfl,le_rfl⟩

lemma feeding (z : Word) (r : ℕ) (a y w : Word) :
    Run p (loading p z r a y w)
      (embed p.tm (store [] z r a [] [] 0)
        (initList p.tm ((rev y w).map p.inputAlphabet.symm))) (y.length+1) := by
  induction y generalizing w with
  | nil => exact feedE p z r a w
  | cons b y ih =>
    rw [rev_cons]
    exact ((feedS p z r a y w b).join (ih (b :: w))).up
      (by simp only [List.length_cons]; omega)

lemma receive (z : Word) (r : ℕ) (a : Word) (b : Bool) :
    Run p (embed p.tm (store [] z r a [] [] 0)
      (haltList p.tm [p.outputAlphabet.symm b]))
      (C p (afterCall b) [] z r a [] [] 0) 1 := by
  rw [halt_eq]
  let s := store [] z r a [] [] 0
  let t := solo p.tm p.tm.k₁ [p.outputAlphabet.symm b]
  change Run p (atPC p .result s t) _ _
  apply tick
  have top : t p.tm.k₁ = [p.outputAlphabet.symm b] := by
    unfold t solo
    rw [Function.update_self]
  have reset : update t p.tm.k₁ [] = blank p.tm := by
    unfold t solo
    rw [Function.update_idem]
    exact solo_nil p.tm p.tm.k₁
  change stepAux (.branch Prod.fst (jump p (.clearR true)) (jump p .carry))
    ((((t p.tm.k₁).head?).map p.outputAlphabet).getD false,p.tm.initialState)
    (update (merge p.tm s t) (.inr p.tm.k₁) (t p.tm.k₁).tail) = _
  rw [top, writeRight, List.tail_cons, reset]
  simp only [List.head?_cons, Option.map_some, Equiv.apply_symm_apply, Option.getD_some]
  cases b <;> rfl

lemma invoke (z : Word) (r : ℕ) (a w : Word) :
    Run p (C p .feed [] z r a [] w.reverse 0)
      (C p (afterCall (B w)) [] z r a [] [] 0)
      (w.length+1+p.time.eval w.length+1) := by
  have h := feeding p z r a w.reverse []
  simp only [rev, List.reverse_reverse, List.append_nil, List.length_reverse] at h
  have init : loading p z r a w.reverse [] = C p .feed [] z r a [] w.reverse 0 := by
    unfold loading C
    rw [List.map_nil, solo_nil]
  rw [init] at h
  have t := p.outputsFun w
  have g : Run p (embed p.tm (store [] z r a [] [] 0)
      (initList p.tm (w.map p.inputAlphabet.symm)))
      (embed p.tm (store [] z r a [] [] 0)
        (haltList p.tm [p.outputAlphabet.symm (B w)])) (p.time.eval w.length) :=
    ⟨t.steps, liftRun p.tm (prog p) (fun _ => rfl) _ _ _ _ t.evals_in_steps, t.steps_le_m⟩
  exact (h.join g).join (receive p z r a (B w))

lemma bitBound (i : ℕ) : i.bits.length ≤ i := by
  induction i using Nat.binaryRec' with
  | zero => simp
  | bit b i hb ih =>
    rw [Nat.bits_append_bit i b hb, List.length_cons]
    cases b <;> simp [Nat.bit] at hb ⊢ <;> omega

lemma queryBound (x : Word) (i : ℕ) (h : i ≤ x.length) :
    (code i ++ x).length ≤ 3*x.length+1 := by
  simp only [code, List.length_append, List.length_replicate, List.length_cons]
  have a := bitBound i
  omega

lemma polyMono (P : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) :
    P.eval x ≤ P.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

def scanRange (B : Word → Bool) (x : Word) : ℕ → ℕ → Bool
  | _, 0 => false
  | i, r+1 => B (code i ++ x) || scanRange B x (i+1) r

lemma search_ok (x : Word) (i r : ℕ) :
    scanRange B x i r = true ↔
      ∃ j : ℕ, i ≤ j ∧ j < i+r ∧ B (code j ++ x) = true := by
  induction r generalizing i with
  | zero =>
    simp only [scanRange, Bool.false_eq_true, Nat.add_zero]
    constructor
    · simp
    · rintro ⟨j,h,g,_⟩
      omega
  | succ r ih =>
    rw [scanRange, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨j,h,g,e⟩)
      · exact ⟨i,le_rfl,by omega,h⟩
      · exact ⟨j,by omega,by omega,e⟩
    · rintro ⟨j,h,g,e⟩
      by_cases eq : i = j
      · subst j; exact Or.inl e
      · exact Or.inr ⟨j,by omega,by omega,e⟩

def price (p : Cert B) (n : ℕ) := p.time.eval (3*n+1) + 20*n + 20

lemma oneCall (x : Word) (i r : ℕ) (h : i ≤ x.length) :
    Run p (C p .loop [] x (r+1) i.bits [] [] 0)
      (C p (afterCall (B (code i ++ x))) [] x r i.bits [] [] 0)
      (p.time.eval (3*x.length+1) + 10*x.length + 12) := by
  have t := (loopS p x r i.bits).join (makeQuery p x r i)
  refine (t.join (invoke p x r i.bits (code i ++ x))).up ?_
  have q := queryBound x i h
  have m := polyMono p.time q
  have a := bitBound i
  omega

lemma loopRun (x : Word) (i r : ℕ) (h : i+r ≤ x.length) :
    Run p (C p .loop [] x r i.bits [] [] 0)
      (halted p (scanRange B x i r)) (price p x.length * (r+1)) := by
  induction r generalizing i with
  | zero =>
    rw [scanRange, Nat.mul_one]
    refine ((loopE p x i.bits).join (eraseAll p x 0 i.bits false)).up ?_
    have a := bitBound i
    unfold price
    omega
  | succ r ih =>
    have t := oneCall p x i r (by omega)
    rw [scanRange, Nat.mul_succ (price p x.length) (r+1)]
    have a := bitBound i
    cases e : B (code i ++ x) with
    | true =>
      rw [e] at t
      rw [Bool.true_or]
      refine (t.join (eraseAll p x r i.bits true)).up ?_
      unfold price
      omega
    | false =>
      rw [e] at t
      rw [Bool.false_or]
      have j := (increment p x r i 0).join (zerosE p x r (i+1).bits)
      refine ((t.join j).join (ih (i+1) (by omega))).up ?_
      unfold price
      omega

-- The parser is deterministic even on strings outside the promise.
lemma Rows.unique {x : Word} {n m : ℕ} {b c : Bool} (h : Rows x n b)
    (g : Rows x m c) : n = m ∧ b = c := by
  induction h generalizing m c with
  | short x h => cases g <;> first | contradiction | exact ⟨rfl,rfl⟩
  | last x h e => cases g <;> first | contradiction | exact ⟨rfl,rfl⟩
  | @more x n b h e r ih =>
    cases g with
    | short => contradiction
    | last => contradiction
    | more =>
      rename_i s
      have t := ih s
      exact ⟨congrArg Nat.succ t.1,t.2⟩

def countRows (x : Word) := (parseRows (skipField x)).choose
def zeroTest (x : Word) := (parseRows (skipField x)).choose_spec.choose

lemma parsed (x : Word) : Rows (skipField x) (countRows x) (zeroTest x) :=
  (parseRows (skipField x)).choose_spec.choose_spec

def answer (B : Word → Bool) (x : Word) : Bool :=
  zeroTest x || scanRange B x 0 (countRows x)

def budget (p : Cert B) : Polynomial ℕ :=
  let X := (Polynomial.X : Polynomial ℕ)
  let c : ℕ → Polynomial ℕ := fun n => Polynomial.C n
  c 7 * X + c 7 + (c 12 * X + c 16) * (X + c 1) +
    (p.time.comp (c 3 * X + c 1) + c 20 * X + c 20) * (X + c 1)

lemma eval_budget (n : ℕ) : (budget p).eval n =
    7*n+7 + (12*n+16)*(n+1) + price p n * (n+1) := by
  simp only [budget, price, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_C, Polynomial.eval_X]

lemma finish (x : Word) (n : ℕ) (b : Bool) (h : n ≤ x.length) :
    Run p (C p (start b) [] x n [] [] [] 0)
      (halted p (b || scanRange B x 0 n)) (price p x.length * (x.length+1)) := by
  cases b
  · rw [Bool.false_or]
    have t := loopRun p x 0 n (by omega)
    rw [Nat.zero_bits] at t
    exact t.up (Nat.mul_le_mul_left _ (by omega))
  · rw [Bool.true_or]
    refine (eraseAll p x n [] true).up ?_
    rw [List.length_nil, Nat.mul_succ (price p x.length)]
    unfold price
    omega

lemma execution (x : Word) : Run p (C p .save x [] 0 [] [] [] 0)
    (halted p (answer B x)) ((budget p).eval x.length) := by
  have h := parsed x
  have sl := skip_le x
  have le := h.small.trans sl
  have a := (prepare p x).join (fieldRun p x x 0 .size)
  have b := rowRun p h x 0
  rw [Nat.zero_add] at b
  have g := finish p x (countRows x) (zeroTest x) le
  refine ((a.join b).join g).up ?_
  rw [eval_budget]
  have bound := Nat.mul_le_mul (show 12*(skipField x).length+16 ≤ 12*x.length+16 by omega)
    (show countRows x + 1 ≤ x.length+1 by omega)
  omega

lemma timed (x : Word) :
    Nonempty (TM2OutputsInTime (machine p) x (some [answer B x])
      ((budget p).eval x.length)) := by
  obtain ⟨i,e,h⟩ := execution p x
  refine ⟨{ steps := i, evals_in_steps := ?_, steps_le_m := h }⟩
  change run (step (prog p)) i (initList (machine p) x) =
    some (haltList (machine p) [answer B x])
  rw [initial, terminal]
  exact e

def certificate (p : Cert B) : Cert (answer B) where
  tm := machine p
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := budget p
  outputsFun x := by
    have h := Classical.choice (timed p x)
    simpa [Computability.encodeBool] using h

lemma valid (n k : ℕ) (c : Fin n → ℚ × ℚ) (r : Fin n → ℚ) :
    Rows (skipField (instCode c r k)) n (decide (k = 0)) := by
  let l := List.ofFn fun i => ratCode (c i).1 ++ ratCode (c i).2 ++ ratCode (r i)
  have h := canonical l k (by
    intro w hw
    unfold l at hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact ⟨(c i).1,(c i).2,r i,rfl⟩)
  have hl : l.length = n := by simp [l]
  rw [hl] at h
  unfold instCode
  rw [List.append_assoc, skip_code]
  exact h

lemma correct (B : Word → Bool) (n k : ℕ) (c : Fin n → ℚ × ℚ) (r : Fin n → ℚ) :
    answer B (instCode c r k) = true ↔
      k = 0 ∨ ∃ a : Fin n, B (code a.val ++ instCode c r k) = true := by
  obtain ⟨hn,hk⟩ := (parsed _).unique (valid n k c r)
  rw [answer, hn, hk, Bool.or_eq_true, decide_eq_true_eq, search_ok, Nat.zero_add]
  apply or_congr_right
  constructor
  · rintro ⟨j,_,hj,e⟩
    exact ⟨⟨j,hj⟩,e⟩
  · rintro ⟨j,e⟩
    exact ⟨j.val,Nat.zero_le _,j.isLt,e⟩

end
end DiskLoop

theorem OMA.solution : OMA.R_maximum_clique_disk_graphs_complexity_R1.H3 := by
  rintro B ⟨p⟩
  exact ⟨DiskLoop.answer B, ⟨DiskLoop.certificate p⟩, DiskLoop.correct B⟩
