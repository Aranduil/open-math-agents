import OMAReductions.R_e_planar_3ec_R1
import Mathlib

-- Credit: @Qwert-ly

namespace PlanarRowTM
open Turing OMA.S_e_planar_3ec

abbrev Bits := List Bool

def ones (n : ℕ) : Bits := List.replicate n true

def header (n : ℕ) : Bits := ones n ++ [false]

-- The empty input also ends the header. Missing matrix entries read as zero.
def parse : Bits → ℕ × Bits
  | [] => (0, [])
  | false :: x => (0, x)
  | true :: x => ((parse x).1 + 1, (parse x).2)

lemma parse_bound (x : Bits) : (parse x).1 ≤ x.length ∧ (parse x).2.length ≤ x.length := by
  induction x with
  | nil => simp [parse]
  | cons b x ih => cases b <;> simp only [parse, List.length_cons] <;> omega

lemma parse_header (n : ℕ) (x : Bits) : parse (header n ++ x) = (n, x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun p => (p.1 + 1, p.2)) ih

def bit (x : Bits) := x.head?.getD false

def wt (a : Bits) : ℕ := a.countP id

def pass (d : ℕ) : Bool := decide (d ≤ 3)

def keep (d : ℕ) : Bool := decide (d = 3)

def clean (a : Bits) := a.map (keep (wt a) && ·)

-- The flag records whether the entire block can be returned.
def block (n : ℕ) : ℕ → Bits → Bool × Bits
  | 0, _ => (true, [])
  | k + 1, x =>
    (pass (wt (x.takeD n false)) && (block n k (x.drop n)).1,
     clean (x.takeD n false) ++ (block n k (x.drop n)).2)

lemma block_length (n k : ℕ) (x : Bits) : (block n k x).2.length = k * n := by
  induction k generalizing x <;> simp [block, clean, *, Nat.succ_mul, Nat.add_comm]

def answer (n : ℕ) (x : Bits) : Bits :=
  if (block n n x).1 then ((block n n x).2.reverseAux (false :: ones n)).reverse else []

def transform (x : Bits) : Bits := answer (parse x).1 (parse x).2

-- Four is the overflow state.
def cap (t : ℕ) : Fin 5 := ⟨min t 4, by omega⟩

lemma cap_next (t : ℕ) : cap ((cap t).val + 1) = cap (t + 1) :=
  Fin.ext (by simp only [cap]; omega)

lemma pass_cap (t : ℕ) : pass (cap t).val = pass t := by simp [pass, cap]

lemma keep_cap (t : ℕ) : keep (cap t).val = keep t :=
  decide_eq_decide.2 (by simp only [cap]; omega)

inductive PC
  | start
  | nextRow (ok : Bool)
  | scan (ok : Bool) (c : Fin 5)
  | turn (ok save : Bool)
  | emit (ok : Bool)
  | clearWidth (ok : Bool)
  | drain (ok : Bool)
  | finish (ok : Bool)
  deriving DecidableEq, Fintype

abbrev Alphabet (_ : Fin 6) := Bool
abbrev Instr := TM2.Stmt Alphabet PC (Option Bool)
abbrev Config := TM2.Cfg Alphabet PC (Option Bool)

open TM2.Stmt

def jump (q : PC) : Instr := load (fun _ => none) (goto (fun _ => q))

def popBit (k : Fin 6) (s : Instr) : Instr := pop k (fun _ o => o) s

def mark (k : Fin 6) (s : Instr) : Instr := push k (fun _ => true) s

def code : PC → Instr
  | .start =>
    popBit 0 (branch (fun o => o.getD false)
      (mark 1 (mark 2 (mark 5 (jump .start))))
      (push 5 (fun _ => false) (jump (.nextRow true))))
  | .nextRow ok =>
    popBit 1 (branch Option.isSome
      (jump (.scan ok (cap 0))) (jump (.clearWidth ok)))
  | .scan ok c =>
    popBit 2 (branch Option.isSome
      (popBit 0 (push 3 (fun o => o.getD false)
        (branch (fun o => o.getD false)
          (jump (.scan ok (cap (c.val + 1)))) (jump (.scan ok c)))))
      (jump (.turn (ok && pass c.val) (keep c.val))))
  | .turn ok save =>
    popBit 3 (branch Option.isSome
      (push 4 (fun o => save && o.getD false) (jump (.turn ok save)))
      (jump (.emit ok)))
  | .emit ok =>
    popBit 4 (branch Option.isSome
      (push 5 (fun o => o.getD false) (mark 2 (jump (.emit ok))))
      (jump (.nextRow ok)))
  | .clearWidth ok =>
    popBit 2 (branch Option.isSome (jump (.clearWidth ok)) (jump (.drain ok)))
  | .drain ok =>
    popBit 0 (branch Option.isSome (jump (.drain ok)) (jump (.finish ok)))
  | .finish ok =>
    popBit 5 (branch Option.isSome
      (if ok then push 0 (fun o => o.getD false) (jump (.finish ok))
       else jump (.finish ok))
      (load (fun _ => none) halt))

abbrev machine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 0
  Γ := Alphabet
  Λ := PC
  main := .start
  σ := Option Bool
  initialState := none
  m := code

-- Stacks: input and output, rows left, row width, row buffer, restored row, output so far.
def cfg (p : PC) (x r w a b y : Bits) : Config := ⟨some p, none, ![x, r, w, a, b, y]⟩

def Run (a b : Config) (t : ℕ) : Prop :=
  (flip bind (TM2.step code))^[t] (some a) = some b

lemma Run.trans {a b c : Config} {s t : ℕ} (h : Run a b s) (g : Run b c t) :
    Run a c (t + s) :=
  (Function.iterate_add_apply ..).trans <| (congrArg _ h).trans g

def exec (p : PC) (x r w a b y : Bits) :=
  TM2.stepAux (code p) none (cfg p x r w a b y).stk

lemma tick {p x r w a b y z}
    (h : ∀ k, (exec p x r w a b y).stk k = z.stk k := by intro k; fin_cases k <;> rfl)
    (e : z = ⟨(exec p x r w a b y).l, (exec p x r w a b y).var, z.stk⟩ := by rfl) :
    Run (cfg p x r w a b y) z 1 :=
  congrArg some <| (congrArg (TM2.Cfg.mk _ _) (funext h)).trans e.symm

lemma start_run (x : Bits) (i : ℕ) :
    Run (cfg .start x (ones i) (ones i) [] [] (ones i))
      (cfg (.nextRow true) (parse x).2 (ones (i + (parse x).1))
        (ones (i + (parse x).1)) [] [] (false :: ones (i + (parse x).1)))
      ((parse x).1 + 1) := by
  induction x generalizing i with
  | nil => exact tick
  | cons u x ih =>
    cases u
    · exact tick
    · have h := ih (i+1)
      rw [Nat.add_right_comm] at h
      exact Run.trans tick h

lemma read_one (ok : Bool) (x r a y : Bits) (n t : ℕ) :
    Run (cfg (.scan ok (cap t)) x r (ones (n+1)) a [] y)
      (cfg (.scan ok (cap (t + if bit x then 1 else 0))) x.tail r (ones n)
        (bit x :: a) [] y) 1 := by
  rcases x with _ | ⟨_ | _, x⟩
  iterate 2 exact tick
  change Run _ (cfg (.scan _ (cap (t+1))) _ _ _ _ _ _) _
  rw [← cap_next]
  exact tick

lemma scan_run (ok : Bool) (x r a y : Bits) (n t : ℕ) :
    Run (cfg (.scan ok (cap t)) x r (ones n) a [] y)
      (cfg (.turn (ok && pass (t + wt (x.takeD n false))) (keep (t + wt (x.takeD n false))))
        (x.drop n) r [] ((x.takeD n false).reverseAux a) [] y) (n+1) := by
  induction n generalizing x a t with
  | zero =>
    rw [← pass_cap, ← keep_cap]
    exact tick
  | succ n ih =>
    have h := Run.trans (read_one ok x r a y n t)
      (ih x.tail (bit x :: a) (t + if bit x then 1 else 0))
    simp [bit, wt, List.countP_cons, Nat.add_comm, Nat.add_left_comm] at h ⊢
    exact h

-- The second pass restores forward order, applying the row mask.
lemma turn_run (ok save : Bool) (x r a b y : Bits) :
    Run (cfg (.turn ok save) x r [] a b y)
      (cfg (.emit ok) x r [] [] ((a.map (save && ·)).reverseAux b) y)
      (a.length + 1) := by
  induction a generalizing b with
  | nil => exact tick
  | cons u a ih => exact Run.trans tick (ih _)

-- The third pass restores the width stack while appending to the reversed output.
lemma emit_run (ok : Bool) (x r b y : Bits) (i : ℕ) :
    Run (cfg (.emit ok) x r (ones i) [] b y)
      (cfg (.nextRow ok) x r (ones (i + b.length)) [] [] (b.reverseAux y))
      (b.length + 1) := by
  induction b generalizing i y with
  | nil => exact tick
  | cons u b ih =>
    have h := ih (u :: y) (i+1)
    rw [Nat.add_right_comm] at h
    exact Run.trans tick h

lemma row_run (ok : Bool) (n k : ℕ) (x y : Bits) :
    Run (cfg (.nextRow ok) x (ones (k+1)) (ones n) [] [] y)
      (cfg (.nextRow (ok && pass (wt (x.takeD n false)))) (x.drop n) (ones k) (ones n)
        [] [] ((clean (x.takeD n false)).reverseAux y)) (n+1 + (n+1) + (n+1) + 1) := by
  have h := Run.trans (scan_run ok x (ones k) [] y n 0)
    (Run.trans (turn_run _ _ _ _ _ _ _) (emit_run _ _ _ _ _ 0))
  simp [clean, List.reverseAux_eq] at h ⊢
  exact Run.trans tick h

lemma block_run (n k : ℕ) (ok : Bool) (x y : Bits) :
    Run (cfg (.nextRow ok) x (ones k) (ones n) [] [] y)
      (cfg (.nextRow (ok && (block n k x).1)) (x.drop (k*n)) [] (ones n)
        [] [] ((block n k x).2.reverseAux y)) (k * (n+1 + (n+1) + (n+1) + 1)) := by
  induction k generalizing ok x y with
  | zero => simp [block, Run, ones]
  | succ k ih =>
    have h := Run.trans (row_run ok n k x y) (ih _ _ _)
    simpa [block, Bool.and_assoc, List.reverseAux_eq, add_one_mul, Nat.add_comm] using h

lemma width_run (ok : Bool) (x y : Bits) (n : ℕ) :
    Run (cfg (.clearWidth ok) x [] (ones n) [] [] y)
      (cfg (.drain ok) x [] [] [] [] y) (n+1) := by
  induction n with
  | zero => exact tick
  | succ n ih => exact Run.trans tick ih

lemma drain_run (ok : Bool) (x y : Bits) :
    Run (cfg (.drain ok) x [] [] [] [] y)
      (cfg (.finish ok) [] [] [] [] [] y) (x.length+1) := by
  induction x with
  | nil => exact tick
  | cons u x ih => exact Run.trans tick ih

lemma finish_run (ok : Bool) (x y : Bits) :
    Run (cfg (.finish ok) x [] [] [] [] y)
      (haltList machine (if ok then y.reverseAux x else x)) (y.length+1) := by
  induction y generalizing x with
  | nil => cases ok <;> exact tick
  | cons u y ih => cases ok <;> exact Run.trans tick (ih _)

lemma close_run (ok : Bool) (n : ℕ) (x y : Bits) :
    Run (cfg (.nextRow ok) x [] (ones n) [] [] y)
      (haltList machine (if ok then y.reverse else []))
      (y.length+1 + (x.length+1) + (n+1) + 1) :=
  Run.trans tick <| Run.trans (width_run ok x y n) <|
    Run.trans (drain_run ok x y) (finish_run ok [] y)

noncomputable def witness : TM2ComputableInPolyTime
    (id : Bits → Bits) (id : Bits → Bits) transform where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 9 * (Polynomial.X + 1) ^ 2
  outputsFun z := by
    have hs := start_run z 0
    rw [Nat.zero_add] at hs
    have h := Run.trans hs <| Run.trans (block_run _ _ _ _ _) (close_run _ _ _ _)
    have hi : initList machine z = cfg .start z [] [] [] [] [] :=
      congrArg (TM2.Cfg.mk _ _) (funext fun k => by fin_cases k <;> rfl)
    simp [TM2OutputsInTime]
    rw [hi]
    refine ⟨⟨_, h⟩, ?_⟩
    obtain ⟨hn, hx⟩ := parse_bound z
    have := Nat.mul_le_mul hn hn
    simp [block_length, ones]
    nlinarith [Nat.sub_le (parse z).2.length ((parse z).1 * (parse z).1)]

variable {n : ℕ} (A : Fin n → Fin n → Bool)

def deg (i : Fin n) := (Finset.univ.filter fun j => A i j = true).card

def row (i : Fin n) := (List.finRange n).map (A i)

def erased (i j : Fin n) := if deg A i = 3 then A i j else false

lemma wt_row (i : Fin n) : wt (row A i) = deg A i := by
  have h := (List.nodup_finRange n).card_eq_countP (P := fun j => A i j = true)
  simpa [wt, row, deg, Function.comp_def, Bool.decide_coe] using h.symm

lemma clean_row (i : Fin n) : clean (row A i) = row (erased A) i := by
  rw [clean, wt_row]
  simp [row, Function.comp_def, keep, erased]

lemma block_rows (idx : List (Fin n)) :
    ((block n idx.length (idx.flatMap (row A))).1 = true ↔ ∀ i ∈ idx, deg A i ≤ 3) ∧
    (block n idx.length (idx.flatMap (row A))).2 = idx.flatMap (row (erased A)) := by
  induction idx with
  | nil => simp [block]
  | cons i idx ih =>
    have hl : (row A i).length = n := by simp [row]
    simp [block, List.takeD_left' hl, List.drop_left' hl, clean_row, wt_row, pass, ih.1, ih.2]

lemma on_matrix :
    ((∀ i, deg A i ≤ 3) → transform (encode n A) = encode n (erased A)) ∧
    (¬ (∀ i, deg A i ≤ 3) → transform (encode n A) = []) := by
  have h := block_rows A (List.finRange n)
  simp only [List.length_finRange, List.mem_finRange, true_implies] at h
  have he (B : Fin n → Fin n → Bool) :
      encode n B = header n ++ (List.finRange n).flatMap (row B) := rfl
  simp only [he, transform, parse_header, answer, h.1, h.2]
  constructor <;> intro ha <;> simp [ha, header, ones, List.reverseAux_eq]

end PlanarRowTM

theorem OMA.solution : OMA.R_e_planar_3ec_R1.H1 := by
  exact ⟨_, ⟨PlanarRowTM.witness, fun _ => inferInstanceAs (Finite Bool)⟩,
    fun _ => PlanarRowTM.on_matrix⟩
