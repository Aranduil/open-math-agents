import OMAReductions.R_mo_515583_R1

open Turing Turing.TM2
namespace ResidueScan

/-- 对剩余高位的每种可能余数，记录整体的余数。 -/
abbrev Acc := Fin 3 → Fin 3

def res (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

def readBit (a : Acc) (b : Bool) : Acc := fun i => a (res (Nat.bit b i.val))

theorem readBit_spec (a : Acc) (b : Bool) (n : ℕ) :
    readBit a b (res n) = a (res (Nat.bit b n)) := by
  unfold readBit
  apply congrArg a
  apply Fin.ext
  simp only [res, Nat.bit_val]
  cases b <;> simp
  omega

section Simulation
variable {K Λ σ : Type} {Γ : K → Type}

abbrev NewState (σ : Type) := σ × Acc × Bool

/-- 把原来的停止指令改成跳往扫描程序，保留其他指令对栈的作用。 -/
def translate : Stmt Γ Λ σ → Stmt Γ (Option Λ) (NewState σ)
  | .push k f q => .push k (fun s => f s.1) (translate q)
  | .pop k f q => .pop k (fun s v => (f s.1 v, s.2)) (translate q)
  | .peek k f q => .peek k (fun s v => (f s.1 v, s.2)) (translate q)
  | .load f q => .load (fun s => (f s.1, s.2)) (translate q)
  | .branch f p q => .branch (fun s => f s.1) (translate p) (translate q)
  | .goto f => .goto (fun s => some (f s.1))
  | .halt => .goto (fun _ => none)

def embed (q : Cfg Γ Λ σ) : Cfg Γ (Option Λ) (NewState σ) :=
  ⟨some q.l, (q.var, id, true), q.stk⟩

variable [DecidableEq K]

theorem translate_step (p : Stmt Γ Λ σ) (v : σ) (s : ∀ k, List (Γ k)) :
    stepAux (translate p) (v, id, true) s = embed (stepAux p v s) := by
  induction p generalizing v s with
  | branch f p q ip iq => cases h : f v <;> simp [translate, h, ip, iq]
  | _ => simp_all [translate, embed]

end Simulation

abbrev Machine := TM2ComputableAux Bool Bool
variable (M : Machine)

abbrev Prog := Stmt M.tm.Γ (Option M.tm.Λ) (NewState M.tm.σ)
abbrev Conf := Cfg M.tm.Γ (Option M.tm.Λ) (NewState M.tm.σ)

def stop : Prog M := .load (fun _ => (M.tm.initialState, id, true)) .halt

def writeBit (b : Bool) (q : Prog M) : Prog M :=
  .push M.tm.k₁ (fun _ => M.outputAlphabet.symm b) q

def scan : Prog M :=
  .pop M.tm.k₁ (fun s o =>
    match o with
    | some x => (s.1, readBit s.2.1 (M.outputAlphabet x), true)
    | none => (s.1, s.2.1, false))
    (.branch (fun s => s.2.2) (.goto (fun _ => none))
      (.branch (fun s => decide (s.2.1 0 = 0)) (stop M)
        (.branch (fun s => decide (s.2.1 0 = 1)) (writeBit M true (stop M))
          (writeBit M true (writeBit M false (stop M))))))

def machine : Machine where
  tm := {
    K := M.tm.K
    kDecidableEq := M.tm.kDecidableEq
    kFin := M.tm.kFin
    k₀ := M.tm.k₀
    k₁ := M.tm.k₁
    Γ := M.tm.Γ
    Λ := Option M.tm.Λ
    main := some M.tm.main
    ΛFin := by letI := M.tm.ΛFin; infer_instance
    σ := NewState M.tm.σ
    initialState := (M.tm.initialState, id, true)
    σFin := by letI := M.tm.σFin; unfold NewState Acc; infer_instance
    Γk₀Fin := M.tm.Γk₀Fin
    m := fun l => match l with
      | some i => translate (M.tm.m i)
      | none => scan M }
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet

def run {α : Type} (f : α → Option α) (n : ℕ) (u : Option α) :=
  (flip bind f)^[n] u

theorem run_next {α : Type} (f : α → Option α) (n : ℕ) (u : α) :
    run f (n+1) (some u) = run f n (f u) := by
  rw [run, Function.iterate_succ_apply]
  rfl

theorem run_empty {α : Type} (f : α → Option α) (n : ℕ) : run f n none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, Function.iterate_succ_apply]
    exact ih

abbrev tick : Conf M → Option (Conf M) := (machine M).tm.step

theorem simulate (n : ℕ) (u v : Cfg M.tm.Γ M.tm.Λ M.tm.σ)
    (h : run (step M.tm.m) n (some u) = some v) :
    run (tick M) n (some (embed u)) = some (embed v) := by
  induction n generalizing u with
  | zero =>
    change some u = some v at h
    rw [Option.some.inj h]
    rfl
  | succ n ih =>
    rw [run_next] at h ⊢
    rcases u with ⟨_ | i, w, S⟩
    · change run (step M.tm.m) n none = some v at h
      rw [run_empty] at h
      contradiction
    · change run (tick M) n
        (some (stepAux (translate (M.tm.m i)) (w, id, true) S)) = _
      rw [translate_step]
      exact ih _ h

def outputStore (w : List Bool) : ∀ k, List (M.tm.Γ k) :=
  (haltList M.tm (w.map M.outputAlphabet.symm)).stk

theorem top (w : List Bool) :
    outputStore M w M.tm.k₁ = w.map M.outputAlphabet.symm := by
  simp [outputStore, haltList]

theorem replace (u w : List Bool) :
    Function.update (outputStore M u) M.tm.k₁ (w.map M.outputAlphabet.symm) = outputStore M w := by
  funext k
  by_cases h : k = M.tm.k₁
  · subst k
    rw [Function.update_self, top]
  · rw [Function.update_of_ne h]
    simp [outputStore, haltList, h]

theorem push (u : List Bool) (b : Bool) :
    Function.update (outputStore M u) M.tm.k₁
      (M.outputAlphabet.symm b :: outputStore M u M.tm.k₁) = outputStore M (b :: u) := by
  rw [top]
  exact replace M u (b :: u)

def reading (a : Acc) (w : List Bool) : Conf M :=
  ⟨some none, (M.tm.initialState, a, true), outputStore M w⟩

def done (w : List Bool) : Conf M :=
  ⟨none, (M.tm.initialState, id, true), outputStore M w⟩

theorem consume (a : Acc) (b : Bool) (w : List Bool) :
    tick M (reading M a (b :: w)) = some (reading M (readBit a b) w) := by
  change some (stepAux (scan M) (M.tm.initialState, a, true) (outputStore M (b :: w))) = _
  simp only [scan, stepAux, top, List.map_cons, List.head?_cons, List.tail_cons,
    Equiv.apply_symm_apply, replace, cond_true]
  rfl

theorem finish (a : Acc) :
    tick M (reading M a []) = some (done M (Nat.bits (a 0).val)) := by
  change some (stepAux (scan M) (M.tm.initialState, a, true) (outputStore M [])) = _
  have e : Function.update (outputStore M []) M.tm.k₁ [] = outputStore M [] := replace M [] []
  simp only [scan, stepAux, top, List.map_nil, List.head?_nil, List.tail_nil, e, cond_false]
  have tri : a 0 = 0 ∨ a 0 = 1 ∨ a 0 = 2 := by
    have h := (a 0).isLt
    omega
  rcases tri with h|h|h <;>
    simp only [h, decide_true, cond_true, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      decide_false, cond_false, stop, writeBit, stepAux, push] <;> rfl

theorem scan_ok (n : ℕ) (a : Acc) :
    run (tick M) (n.bits.length + 1) (some (reading M a n.bits)) =
      some (done M (Nat.bits (a (res n)).val)) := by
  induction n using Nat.binaryRec' generalizing a with
  | zero => exact finish M a
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h, List.length_cons, run_next, consume, ih, readBit_spec]

end ResidueScan

open ResidueScan in
theorem OMA.solution : OMA.R_mo_515583_R1.H2 := by
  intro M
  refine ⟨machine M, ?_⟩
  rintro w n t ⟨p⟩
  refine ⟨⟨⟨n.bits.length + 1 + p.steps, ?_⟩, Nat.add_le_add_left p.steps_le_m _⟩⟩
  rw [Function.iterate_add_apply]
  have sim := simulate M p.steps
    (initList M.tm (w.map M.inputAlphabet.symm))
    (haltList M.tm (n.bits.map M.outputAlphabet.symm)) p.evals_in_steps
  change run (tick M) (n.bits.length + 1)
      (run (tick M) p.steps (some (embed (initList M.tm (w.map M.inputAlphabet.symm))))) =
    some (done M (Nat.bits (n % 3)))
  rw [sim]
  exact scan_ok M n id
