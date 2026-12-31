import OMAReductions.R_np_intersecting_proof_complexity_generator_R1
import Mathlib

-- Credit: @Qwert-ly
-- Reduction by @MonMothma1ABY, statement by @nlhoahiep.
-- The configuration and bounded run proofs adapt e-planar-3ec.R1.H1
-- and maximum-clique-disk-graphs-complexity.R1.H3.
-- Credit: @charlesbreeze and the Mathlib TM2 authors, including
-- Pim Spelier and Daan van Gent.

namespace PairOperations
open Turing
open OMA.S_np_intersecting_proof_complexity_generator

noncomputable section

abbrev Bits := List Bool

-- Stop at the first unequal pair or at the end of the input.
def unpack : Bits → Bits × Bits
  | [] => ([], [])
  | [_] => ([], [])
  | a :: b :: x =>
    if a = b then (a :: (unpack x).1, (unpack x).2) else ([], x)

lemma unpack_pair (u v : Bits) : unpack (pair u v) = (u, v) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    change unpack (b :: b :: pair u v) = _
    rw [unpack, if_pos rfl, ih]

lemma unpack_size (x : Bits) :
    (unpack x).1.length ≤ x.length ∧ (unpack x).2.length ≤ x.length := by
  induction x using List.twoStepInduction with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | singleton => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons_cons a b x ih _ =>
    rw [unpack]
    split
    · simp only [List.length_cons]
      omega
    · simp only [List.length_nil, List.length_cons]
      omega

def rev (u v : Bits) := u.reverse ++ v

lemma rev_cons (b : Bool) (u v : Bits) : rev (b :: u) v = rev u (b :: v) := by
  simp [rev]

def unary (n : ℕ) : Bits := List.replicate n true

inductive Key where
  | io | left | tmp | acc | prod | ops
  deriving DecidableEq

instance : Fintype Key :=
  ⟨{.io, .left, .tmp, .acc, .prod, .ops}, by intro x; cases x <;> simp⟩

inductive PC where
  | read
  | drain | emit | erase
  | turn | check (ok : Bool) | judge (ok : Bool)
  | boot | dispatchOp | times | copy | restore | transfer | clearLeft | limit
  deriving DecidableEq

instance : Fintype PC :=
  ⟨{.read, .drain, .emit, .erase, .turn, .check false, .check true,
    .judge false, .judge true, .boot, .dispatchOp, .times, .copy,
    .restore, .transfer, .clearLeft, .limit}, by
    intro x
    cases x with
    | check b => cases b <;> simp
    | judge b => cases b <;> simp
    | _ => simp⟩

structure Program where
  entry : PC
  ops : Bits

abbrev Alphabet (_ : Key) := Bool
abbrev Instr := TM2.Stmt Alphabet PC (Option Bool)
abbrev Config := TM2.Cfg Alphabet PC (Option Bool)

open TM2.Stmt

def jump (q : PC) : Instr := load (fun _ => none) (goto (fun _ => q))

def stop : Instr := load (fun _ => none) halt

def takeBit (k : Key) (s : Instr) : Instr := pop k (fun _ o => o) s

def test (k : Key) (yes no : Instr) : Instr :=
  takeBit k (branch Option.isSome yes no)

def send (k : Key) (s : Instr) : Instr := push k (fun o => o.getD false) s

def mark (k : Key) (s : Instr) : Instr := push k (fun _ => true) s

-- A fixed string of opcodes is part of the machine description.
def install : Bits → Instr → Instr
  | [], s => s
  | b :: w, s => install w (push .ops (fun _ => b) s)

def code (d : Program) : PC → Instr
  | .read =>
    test .io
      (branch (fun o => o.getD false)
        (takeBit .io (branch (fun o => o.getD false)
          (mark .left (jump .read)) (jump d.entry)))
        (takeBit .io (branch (fun o => o.getD true)
          (jump d.entry) (push .left (fun _ => false) (jump .read)))))
      (jump d.entry)
  | .drain => test .io (jump .drain) (jump .emit)
  | .emit => test .left (send .io (jump .emit)) stop
  | .erase => test .left (jump .erase) stop
  | .turn => test .left (send .tmp (jump .turn)) (jump (.check true))
  | .check ok =>
    test .tmp
      (pop .io (fun a b => some (a == b))
        (branch (fun o => o.getD false) (jump (.check ok)) (jump (.check false))))
      (jump (.judge ok))
  | .judge ok =>
    test .io (jump (.judge false)) (if ok then mark .io stop else stop)
  | .boot => install d.ops (jump .dispatchOp)
  | .dispatchOp =>
    test .ops (branch (fun o => o.getD false)
      (mark .acc (jump .dispatchOp)) (jump .times)) (jump .clearLeft)
  | .times => test .acc (jump .copy) (jump .transfer)
  | .copy => test .left (send .tmp (mark .prod (jump .copy))) (jump .restore)
  | .restore => test .tmp (send .left (jump .restore)) (jump .times)
  | .transfer => test .prod (mark .acc (jump .transfer)) (jump .dispatchOp)
  | .clearLeft => test .left (jump .clearLeft) (jump .limit)
  | .limit => test .acc (takeBit .io (jump .limit)) (jump (.judge true))

abbrev machine (d : Program) : FinTM2 where
  K := Key
  k₀ := .io
  k₁ := .io
  Γ := Alphabet
  Λ := PC
  main := .read
  σ := Option Bool
  initialState := none
  m := code d

def mkStk (x y z : Bits) (a b : ℕ) (w : Bits) : Key → Bits
  | .io => x
  | .left => y
  | .tmp => z
  | .acc => unary a
  | .prod => unary b
  | .ops => w

def cfg (q : PC) (x y z : Bits) (a b : ℕ) (w : Bits) : Config :=
  ⟨some q, none, mkStk x y z a b w⟩

def stopped (x : Bits) : Config := ⟨none, none, mkStk x [] [] 0 0 []⟩

lemma cfgEq {a b : Config} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : ∀ k, a.stk k = b.stk k) : a = b := by
  cases a
  cases b
  rw [TM2.Cfg.mk.injEq]
  exact ⟨hl, hv, funext hs⟩

variable (d : Program)

lemma initial (x : Bits) : initList (machine d) x = cfg .read x [] [] 0 0 [] := by
  apply cfgEq
  · rfl
  · rfl
  intro k
  cases k <;> rfl

lemma terminal (x : Bits) : haltList (machine d) x = stopped x := by
  apply cfgEq
  · rfl
  · rfl
  intro k
  cases k <;> rfl

def run (i : ℕ) (a : Config) : Option Config :=
  (fun v : Option Config => v.bind (TM2.step (code d)))^[i] (some a)

def Run (a b : Config) (t : ℕ) : Prop :=
  ∃ i, run d i a = some b ∧ i ≤ t

lemma Run.join {d : Program} {a b c : Config} {s t : ℕ}
    (h : Run d a b s) (g : Run d b c t) : Run d a c (s+t) := by
  obtain ⟨i, hi, li⟩ := h
  obtain ⟨j, hj, lj⟩ := g
  unfold run at hi hj
  exact ⟨j+i, by unfold run; rw [Function.iterate_add_apply, hi, hj], by omega⟩

lemma Run.up {d : Program} {a b : Config} {s t : ℕ}
    (h : Run d a b s) (e : s ≤ t) : Run d a b t := by
  obtain ⟨i, hi, li⟩ := h
  exact ⟨i, hi, li.trans e⟩

lemma tick {d : Program} {q : PC} {x y z : Bits} {a b : ℕ} {w : Bits} {c : Config}
    (h : TM2.stepAux (code d q) none (mkStk x y z a b w) = c) :
    Run d (cfg q x y z a b w) c 1 :=
  ⟨1, congrArg some h, le_rfl⟩

lemma read_same (x y : Bits) (b : Bool) :
    Run d (cfg .read (b :: b :: x) y [] 0 0 [])
      (cfg .read x (b :: y) [] 0 0 []) 1 := by
  cases b <;> apply tick <;> apply cfgEq
  all_goals first | rfl | intro k; cases k <;> rfl

lemma read_diff (x y : Bits) (a b : Bool) (h : a ≠ b) :
    Run d (cfg .read (a :: b :: x) y [] 0 0 [])
      (cfg d.entry x y [] 0 0 []) 1 := by
  cases a <;> cases b <;> try contradiction
  all_goals apply tick
  all_goals apply cfgEq
  all_goals first | rfl | intro k; cases k <;> rfl

lemma reading (x y : Bits) :
    Run d (cfg .read x y [] 0 0 [])
      (cfg d.entry (unpack x).2 (rev (unpack x).1 y) [] 0 0 [])
      (x.length + 1) := by
  induction x using List.twoStepInduction generalizing y with
  | nil =>
    apply tick
    apply cfgEq
    · rfl
    · rfl
    intro k
    cases k <;> rfl
  | singleton b =>
    refine Run.up (s := 1) ?_ (by simp)
    cases b <;> apply tick <;> apply cfgEq
    all_goals first | rfl | intro k; cases k <;> rfl
  | cons_cons a b x ih _ =>
    by_cases h : a = b
    · subst b
      simp only [unpack, ↓reduceIte, rev_cons, List.length_cons]
      exact ((read_same d x y a).join (ih (a :: y))).up (by omega)
    · simp only [unpack, if_neg h, List.length_cons]
      exact (read_diff d x y a b h).up (by omega)

-- A common interface for the four continuations of the parser.
def result (f : Bits → Bits → Bits) (x : Bits) : Bits :=
  f (unpack x).1 (unpack x).2

def budget (p : Polynomial ℕ) : Polynomial ℕ :=
  p + Polynomial.X + Polynomial.X + Polynomial.C 1

def Completes (d : Program) (f : Bits → Bits → Bits) (p : Polynomial ℕ) : Prop :=
  ∀ u v : Bits, Run d (cfg d.entry v u.reverse [] 0 0 [])
    (stopped (f u v)) (p.eval u.length + v.length)

section
variable {d} {f : Bits → Bits → Bits} {p : Polynomial ℕ}

lemma execution (h : Completes d f p) (x : Bits) :
    Run d (cfg .read x [] [] 0 0 []) (stopped (result f x))
      ((budget p).eval x.length) := by
  have r := reading d x []
  simp only [rev, List.append_nil] at r
  refine (r.join (h (unpack x).1 (unpack x).2)).up ?_
  obtain ⟨hu, hv⟩ := unpack_size x
  have hp := OMA.R_np_intersecting_proof_complexity_generator_R1.eval_le p hu
  simp only [budget, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

lemma timed (h : Completes d f p) (x : Bits) :
    Nonempty (TM2OutputsInTime (machine d) x (some (result f x))
      ((budget p).eval x.length)) := by
  obtain ⟨i, hi, ht⟩ := execution h x
  refine ⟨{ steps := i, evals_in_steps := ?_, steps_le_m := ht }⟩
  change run d i (initList (machine d) x) = some (haltList (machine d) (result f x))
  rw [initial, terminal]
  exact hi

def witness (h : Completes d f p) :
    TM2ComputableInPolyTime (id : Bits → Bits) (id : Bits → Bits) (result f) where
  tm := machine d
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := budget p
  outputsFun x := by
    change TM2OutputsInTime (machine d) (x.map id) (some ((result f x).map id))
      ((budget p).eval x.length)
    simp only [List.map_id]
    exact Classical.choice (timed h x)

lemma realize (h : Completes d f p) :
    ∃ g : Bits → Bits, PolyTime g ∧ ∀ u v, g (pair u v) = f u v := by
  refine ⟨result f, ⟨witness h, ?_⟩, ?_⟩
  · intro k
    exact inferInstanceAs (Finite Bool)
  · intro u v
    rw [result, unpack_pair]

end

-- Projections. For the second projection the suffix is already in place.
lemma drain_run (x y : Bits) :
    Run d (cfg .drain x y [] 0 0 []) (cfg .emit [] y [] 0 0 []) (x.length+1) := by
  induction x with
  | nil =>
    apply tick
    apply cfgEq
    · rfl
    · rfl
    intro k
    cases k <;> rfl
  | cons b x ih =>
    have s : Run d (cfg .drain (b :: x) y [] 0 0 []) (cfg .drain x y [] 0 0 []) 1 := by
      apply tick
      apply cfgEq
      · rfl
      · rfl
      intro k
      cases k <;> rfl
    exact (s.join ih).up (by rw [List.length_cons]; omega)

lemma emit_run (x y : Bits) :
    Run d (cfg .emit x y [] 0 0 []) (stopped (rev y x)) (y.length+1) := by
  induction y generalizing x with
  | nil =>
    apply tick
    apply cfgEq
    · rfl
    · rfl
    intro k
    cases k <;> rfl
  | cons b y ih =>
    have s : Run d (cfg .emit x (b :: y) [] 0 0 []) (cfg .emit (b :: x) y [] 0 0 []) 1 := by
      apply tick
      apply cfgEq
      · rfl
      · rfl
      intro k
      cases k <;> rfl
    rw [rev_cons]
    exact (s.join (ih (b :: x))).up (by rw [List.length_cons]; omega)

lemma erase_run (x y : Bits) :
    Run d (cfg .erase x y [] 0 0 []) (stopped x) (y.length+1) := by
  induction y with
  | nil =>
    apply tick
    apply cfgEq
    · rfl
    · rfl
    intro k
    cases k <;> rfl
  | cons b y ih =>
    have s : Run d (cfg .erase x (b :: y) [] 0 0 []) (cfg .erase x y [] 0 0 []) 1 := by
      apply tick
      apply cfgEq
      · rfl
      · rfl
      intro k
      cases k <;> rfl
    exact (s.join ih).up (by rw [List.length_cons]; omega)

open Polynomial

lemma first_done : Completes ⟨.drain, []⟩ (fun u _ => u) (X + C 2) := by
  intro u v
  let m : Program := ⟨.drain, []⟩
  have h := (drain_run m v u.reverse).join (emit_run m [] u.reverse)
  simp only [rev, List.reverse_reverse, List.append_nil, List.length_reverse] at h
  exact h.up (by simp only [eval_add, eval_X, eval_C]; omega)

lemma second_done : Completes ⟨.erase, []⟩ (fun _ v => v) (X + C 1) := by
  intro u v
  exact (erase_run ⟨.erase, []⟩ v u.reverse).up
    (by simp only [eval_add, eval_X, eval_C, List.length_reverse]; omega)

-- Equality compares the words in forward order. Both tests use judge
-- to reject and discard any remaining input once the other stack is empty.
def verdict (ok : Bool) (x : Bits) : Bits :=
  if ok = true ∧ x = [] then [true] else []

lemma judge_run (ok : Bool) (x : Bits) :
    Run d (cfg (.judge ok) x [] [] 0 0 []) (stopped (verdict ok x)) (x.length+1) := by
  induction x generalizing ok with
  | nil =>
    cases ok <;> apply tick <;> apply cfgEq
    all_goals first | rfl | intro k; cases k <;> rfl
  | cons b x ih =>
    have s : Run d (cfg (.judge ok) (b :: x) [] [] 0 0 [])
        (cfg (.judge false) x [] [] 0 0 []) 1 := by
      apply tick
      apply cfgEq
      · rfl
      · rfl
      intro k
      cases k <;> rfl
    have e : verdict ok (b :: x) = verdict false x := by simp [verdict]
    rw [e]
    exact (s.join (ih false)).up (by rw [List.length_cons]; omega)

lemma turn_run (x y z : Bits) :
    Run d (cfg .turn x y z 0 0 []) (cfg (.check true) x [] (rev y z) 0 0 [])
      (y.length+1) := by
  induction y generalizing z with
  | nil =>
    apply tick
    apply cfgEq
    · rfl
    · rfl
    intro k
    cases k <;> rfl
  | cons b y ih =>
    have s : Run d (cfg .turn x (b :: y) z 0 0 [])
        (cfg .turn x y (b :: z) 0 0 []) 1 := by
      apply tick
      apply cfgEq
      · rfl
      · rfl
      intro k
      cases k <;> rfl
    rw [rev_cons]
    exact (s.join (ih (b :: z))).up (by rw [List.length_cons]; omega)

def matchesHead (ok b : Bool) (x : Bits) : Bool :=
  if x.head? = some b then ok else false

lemma check_step (ok b : Bool) (x z : Bits) :
    Run d (cfg (.check ok) x [] (b :: z) 0 0 [])
      (cfg (.check (matchesHead ok b x)) x.tail [] z 0 0 []) 1 := by
  cases x with
  | nil =>
    apply tick
    apply cfgEq
    · rfl
    · rfl
    intro k
    cases k <;> rfl
  | cons c x =>
    cases b <;> cases c <;> apply tick <;> apply cfgEq
    all_goals first | rfl | intro k; cases k <;> rfl

def same (ok : Bool) (z x : Bits) : Bits :=
  if ok = true ∧ z = x then [true] else []

lemma same_cons (ok b : Bool) (z x : Bits) :
    same ok (b :: z) x = same (matchesHead ok b x) z x.tail := by
  cases x with
  | nil => simp [same, matchesHead]
  | cons c x => cases b <;> cases c <;> simp [same, matchesHead]

lemma check_run (ok : Bool) (x z : Bits) :
    Run d (cfg (.check ok) x [] z 0 0 []) (stopped (same ok z x))
      (z.length + x.length + 2) := by
  induction z generalizing ok x with
  | nil =>
    have s : Run d (cfg (.check ok) x [] [] 0 0 []) (cfg (.judge ok) x [] [] 0 0 []) 1 := by
      apply tick
      apply cfgEq
      · rfl
      · rfl
      intro k
      cases k <;> rfl
    have e : same ok [] x = verdict ok x := by simp [same, verdict, eq_comm]
    rw [e]
    exact (s.join (judge_run d ok x)).up (by rw [List.length_nil]; omega)
  | cons b z ih =>
    rw [same_cons]
    exact ((check_step d ok b x z).join (ih (matchesHead ok b x) x.tail)).up
      (by rw [List.length_cons, List.length_tail]; omega)

lemma equal_done : Completes ⟨.turn, []⟩ (same true) (X + X + C 3) := by
  intro u v
  let m : Program := ⟨.turn, []⟩
  have h := turn_run m v u.reverse []
  simp only [rev, List.reverse_reverse, List.append_nil, List.length_reverse] at h
  exact (h.join (check_run m true v u)).up (by simp only [eval_add, eval_X, eval_C]; omega)

-- Each false opcode replaces the unary accumulator by its product
-- with the length of the left word. The copy pass adds to the product
-- and the return pass restores the left word for the next iteration.
lemma copy_run (x y z : Bits) (a b : ℕ) (w : Bits) :
    Run d (cfg .copy x y z a b w)
      (cfg .restore x [] (rev y z) a (b+y.length) w) (y.length+1) := by
  induction y generalizing z b with
  | nil =>
    apply tick
    apply cfgEq
    · rfl
    · rfl
    intro k
    cases k <;> rfl
  | cons c y ih =>
    have s : Run d (cfg .copy x (c :: y) z a b w)
        (cfg .copy x y (c :: z) a (b+1) w) 1 := by
      apply tick
      apply cfgEq
      · rfl
      · rfl
      intro k
      cases k <;> rfl
    rw [rev_cons, List.length_cons, show b+(y.length+1) = b+1+y.length by omega]
    exact (s.join (ih (c :: z) (b+1))).up (by omega)

lemma restore_run (x y z : Bits) (a b : ℕ) (w : Bits) :
    Run d (cfg .restore x y z a b w)
      (cfg .times x (rev z y) [] a b w) (z.length+1) := by
  induction z generalizing y with
  | nil =>
    apply tick
    apply cfgEq
    · rfl
    · rfl
    intro k
    cases k <;> rfl
  | cons c z ih =>
    have s : Run d (cfg .restore x y (c :: z) a b w)
        (cfg .restore x (c :: y) z a b w) 1 := by
      apply tick
      apply cfgEq
      · rfl
      · rfl
      intro k
      cases k <;> rfl
    rw [rev_cons]
    exact (s.join (ih (c :: y))).up (by rw [List.length_cons]; omega)

lemma times_run (x y : Bits) (a b : ℕ) (w : Bits) :
    Run d (cfg .times x y [] a b w)
      (cfg .transfer x y [] 0 (b + a*y.length) w)
      (a * (y.length + y.length + 3) + 1) := by
  induction a generalizing b with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero]
    apply tick
    apply cfgEq
    · rfl
    · rfl
    intro k
    cases k <;> rfl
  | succ a ih =>
    have s : Run d (cfg .times x y [] (a+1) b w) (cfg .copy x y [] a b w) 1 := by
      apply tick
      apply cfgEq
      · rfl
      · rfl
      intro k
      cases k <;> rfl
    have t := copy_run d x y [] a b w
    have r := restore_run d x [] y.reverse a (b+y.length) w
    simp only [rev, List.append_nil, List.reverse_reverse, List.length_reverse] at t r
    simp only [Nat.succ_mul]
    rw [show b + (a*y.length + y.length) = b + y.length + a*y.length by omega]
    exact (((s.join t).join r).join (ih (b+y.length))).up (by omega)

lemma transfer_run (x y : Bits) (a b : ℕ) (w : Bits) :
    Run d (cfg .transfer x y [] a b w)
      (cfg .dispatchOp x y [] (a+b) 0 w) (b+1) := by
  induction b generalizing a with
  | zero =>
    apply tick
    apply cfgEq
    · rfl
    · rfl
    intro k
    cases k <;> rfl
  | succ b ih =>
    have s : Run d (cfg .transfer x y [] a (b+1) w)
        (cfg .transfer x y [] (a+1) b w) 1 := by
      apply tick
      apply cfgEq
      · rfl
      · rfl
      intro k
      cases k <;> rfl
    rw [show a+(b+1) = a+1+b by omega]
    exact (s.join (ih (a+1))).up (by omega)

lemma multiply (x y : Bits) (a : ℕ) (w : Bits) :
    Run d (cfg .dispatchOp x y [] a 0 (false :: w))
      (cfg .dispatchOp x y [] (a*y.length) 0 w)
      (a * (y.length + y.length + 3) + a*y.length + 3) := by
  have s : Run d (cfg .dispatchOp x y [] a 0 (false :: w))
      (cfg .times x y [] a 0 w) 1 := by
    apply tick
    apply cfgEq
    · rfl
    · rfl
    intro k
    cases k <;> rfl
  have t := times_run d x y a 0 w
  have r := transfer_run d x y 0 (a*y.length) w
  rw [Nat.zero_add] at t r
  exact ((s.join t).join r).up (by omega)

lemma add_run (x y : Bits) (a n : ℕ) (w : Bits) :
    Run d (cfg .dispatchOp x y [] a 0 (unary n ++ w))
      (cfg .dispatchOp x y [] (a+n) 0 w) n := by
  induction n generalizing a with
  | zero => exact ⟨0, rfl, le_rfl⟩
  | succ n ih =>
    have s : Run d (cfg .dispatchOp x y [] a 0 (unary (n+1) ++ w))
        (cfg .dispatchOp x y [] (a+1) 0 (unary n ++ w)) 1 := by
      apply tick
      apply cfgEq
      · rfl
      · rfl
      intro k
      cases k <;> rfl
    rw [show a+(n+1) = a+1+n by omega]
    exact (s.join (ih (a+1))).up (by omega)

-- Quantifying over the unexecuted suffix permits appending an
-- instruction while keeping the polynomial time bound explicit.
lemma compile (p : Polynomial ℕ) :
    ∃ (ops : Bits) (t : Polynomial ℕ), ∀ (d : Program) (x y w : Bits),
      Run d (cfg .dispatchOp x y [] 0 0 (ops ++ w))
        (cfg .dispatchOp x y [] (p.eval y.length) 0 w) (t.eval y.length) := by
  induction p using Polynomial.recOnHorner with
  | M0 =>
    refine ⟨[], 0, fun d x y w => ?_⟩
    rw [eval_zero]
    exact ⟨0, rfl, le_rfl⟩
  | MC p n _ _ ih =>
    obtain ⟨ops, t, h⟩ := ih
    refine ⟨ops ++ unary n, t + C n, fun d x y w => ?_⟩
    simp only [List.append_assoc, eval_add, eval_C]
    exact (h d x y (unary n ++ w)).join (add_run d x y (p.eval y.length) n w)
  | MX p _ ih =>
    obtain ⟨ops, t, h⟩ := ih
    refine ⟨ops ++ [false], t + (p * (X + X + C 3) + p * X + C 3),
      fun d x y w => ?_⟩
    simp only [List.append_assoc, eval_add, eval_mul, eval_X, eval_C]
    exact (h d x y (false :: w)).join (multiply d x y (p.eval y.length) w)

lemma install_step (x y w : Bits) (s : Instr) :
    TM2.stepAux (install w s) none (mkStk x y [] 0 0 []) =
      TM2.stepAux s none (mkStk x y [] 0 0 w) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    rw [install, ih, TM2.stepAux]
    apply congrArg (TM2.stepAux s none)
    funext k
    cases k <;> rfl

lemma boot_run (x y : Bits) :
    Run d (cfg .boot x y [] 0 0 []) (cfg .dispatchOp x y [] 0 0 d.ops) 1 := by
  apply tick
  exact install_step x y d.ops (jump .dispatchOp)

lemma clear_run (x y : Bits) (a : ℕ) :
    Run d (cfg .clearLeft x y [] a 0 []) (cfg .limit x [] [] a 0 [])
      (y.length+1) := by
  induction y with
  | nil =>
    apply tick
    apply cfgEq
    · rfl
    · rfl
    intro k
    cases k <;> rfl
  | cons c y ih =>
    have s : Run d (cfg .clearLeft x (c :: y) [] a 0 [])
        (cfg .clearLeft x y [] a 0 []) 1 := by
      apply tick
      apply cfgEq
      · rfl
      · rfl
      intro k
      cases k <;> rfl
    exact (s.join ih).up (by rw [List.length_cons]; omega)

-- A pop on an empty stack leaves it empty, so all remaining marks
-- can be consumed even when the suffix is strictly shorter.
lemma limit_run (x : Bits) (a : ℕ) :
    Run d (cfg .limit x [] [] a 0 [])
      (stopped (if x.length ≤ a then [true] else [])) (a + x.length + 2) := by
  induction a generalizing x with
  | zero =>
    have s : Run d (cfg .limit x [] [] 0 0 []) (cfg (.judge true) x [] [] 0 0 []) 1 := by
      apply tick
      apply cfgEq
      · rfl
      · rfl
      intro k
      cases k <;> rfl
    have e : (if x.length ≤ 0 then [true] else []) = verdict true x := by
      cases x <;> simp [verdict]
    rw [e]
    exact (s.join (judge_run d true x)).up (by omega)
  | succ a ih =>
    have s : Run d (cfg .limit x [] [] (a+1) 0 [])
        (cfg .limit x.tail [] [] a 0 []) 1 := by
      apply tick
      apply cfgEq
      · rfl
      · rfl
      intro k
      cases k <;> rfl
    have e : x.length ≤ a+1 ↔ x.tail.length ≤ a := by
      rw [List.length_tail]
      omega
    rw [if_congr e rfl rfl]
    exact (s.join (ih x.tail)).up (by rw [List.length_tail]; omega)

lemma finish_run (x y : Bits) (a : ℕ) :
    Run d (cfg .dispatchOp x y [] a 0 [])
      (stopped (if x.length ≤ a then [true] else []))
      (y.length + a + x.length + 4) := by
  have s : Run d (cfg .dispatchOp x y [] a 0 []) (cfg .clearLeft x y [] a 0 []) 1 := by
    apply tick
    apply cfgEq
    · rfl
    · rfl
    intro k
    cases k <;> rfl
  exact ((s.join (clear_run d x y a)).join (limit_run d x a)).up (by omega)

lemma length_test (p : Polynomial ℕ) :
    ∃ g : Bits → Bits, PolyTime g ∧ ∀ u v,
      g (pair u v) = if v.length ≤ p.eval u.length then [true] else [] := by
  obtain ⟨ops, t, h⟩ := compile p
  let m : Program := ⟨.boot, ops⟩
  refine realize (d := m) (p := t + X + p + C 5)
    (f := fun u v => if v.length ≤ p.eval u.length then [true] else []) ?_
  intro u v
  have mid := h m v u.reverse []
  rw [List.append_nil, List.length_reverse] at mid
  have last := finish_run m v u.reverse (p.eval u.length)
  rw [List.length_reverse] at last
  refine (((boot_run m v u.reverse).join mid).join last).up ?_
  simp only [eval_add, eval_X, eval_C]
  omega

end
end PairOperations

open PairOperations in
theorem OMA.solution : OMA.R_np_intersecting_proof_complexity_generator_R1.H3 := by
  obtain ⟨l, pl, hl⟩ := realize first_done
  obtain ⟨r, pr, hr⟩ := realize second_done
  obtain ⟨e, pe, he⟩ := realize equal_done
  refine ⟨⟨l, r, pl, pr, fun u v => ⟨hl u v, hr u v⟩⟩, ⟨e, pe, ?_⟩, length_test⟩
  intro u v
  rw [he]
  by_cases h : u = v <;> simp [same, h]
