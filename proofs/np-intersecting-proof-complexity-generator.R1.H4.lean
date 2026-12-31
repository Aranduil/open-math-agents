import OMAReductions.R_np_intersecting_proof_complexity_generator_R1
import Mathlib

-- Step np-intersecting-proof-complexity-generator.R1.H4
-- Credit: @Qwert-ly
-- Statement by @nlhoahiep and reduction by @MonMothma1ABY.
-- Adapted from e-planar-3ec.R1.H3 for composition and stack bounds.
-- The local control and run proofs follow e-planar-3ec.R1.H1 and
-- maximum-clique-disk-graphs-complexity.R1.H3 by @Qwert-ly.
-- Credit: @charlesbreeze and the authors of the Mathlib TM2 interface.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/e-telephone-broadcast-approx.R1.H3.lean
-- Original credits and sources for e-telephone-broadcast-approx.R1.H3 follow.
-- Credit: @charlesbreeze
-- Credit: @nlhoahiep for the statement, @csjune for model checks.
-- Credit: @thatoneguy006 for the split and the transducer formulation.
-- Source: https://lefttosolve.com/r/187180#reductions/e-telephone-broadcast-approx.R1.lean
-- Source: https://lefttosolve.com/p/e-telephone-broadcast-approx
-- Source: M. Elkin and G. Kortsarz, Sublogarithmic approximation for telephone multicast,
-- J. Comput. System Sci. 72 (2006). TCS500 catalogue https://vaclavrozhon.github.io/TCS500/
-- Source: https://doi.org/10.4230/LIPIcs.ICALP.2025.10
-- Credit: Pim Spelier and Daan van Gent for Mathlib's bundled machine interface.
-- Source: https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Computability/TuringMachine/Computable.lean
-- Credit: GPT-6 for the shared-stack construction, simulation proof and cost analysis.

namespace OMA.BitClosure

open OMA.S_np_intersecting_proof_complexity_generator
open Turing Turing.TM2 StateTransition
open Function (update)

noncomputable section
open Classical

/- A single output stack of the first computation becomes the input stack of
the second computation. The encodings need not agree on the names of letters.
Both simulations store an idle register at its own machine's initial value. -/

structure Port (A : FinTM2) {I : Type} (G : I → Type) (L V : Type) where
  addr : A.K → I
  inj : Function.Injective addr
  letters : ∀ k, A.Γ k ≃ G (addr k)
  lab : A.Λ → L
  done : Option L
  put : A.σ → V
  get : V → A.σ
  read_put : ∀ v, get (put v) = v

section
variable {A : FinTM2} {I L V : Type} {G : I → Type} [DecidableEq I]
variable (p : Port A G L V)

-- The other stacks are unchanged throughout a subroutine call.
variable (frame : ∀ j, List (G j))

def Port.tapes (s : ∀ k, List (A.Γ k)) (j : I) : List (G j) := by
  classical
  exact if h : ∃ k, p.addr k = j then
    h.choose_spec ▸ (s h.choose).map (p.letters h.choose)
  else frame j

omit [DecidableEq I] in
theorem Port.at_addr (s : ∀ k, List (A.Γ k)) (k : A.K) :
    p.tapes frame s (p.addr k) = (s k).map (p.letters k) := by
  let h : ∃ i, p.addr i = p.addr k := ⟨k,rfl⟩
  unfold tapes
  rw [dif_pos h]
  have aux (i : A.K) (e : p.addr i = p.addr k) :
      (e ▸ (s i).map (p.letters i) : List (G (p.addr k))) = (s k).map (p.letters k) := by
    have hi := p.inj e
    subst i
    rfl
  exact aux h.choose h.choose_spec

omit [DecidableEq I] in
theorem Port.blank (s : ∀ k, List (A.Γ k)) (j : I)
    (h : ¬ ∃ k, p.addr k = j) : p.tapes frame s j = frame j := by
  simp [tapes, h]

theorem Port.write (s : ∀ k, List (A.Γ k)) (k : A.K) (w : List (A.Γ k)) :
    p.tapes frame (update s k w) = update (p.tapes frame s) (p.addr k) (w.map (p.letters k)) := by
  funext j
  by_cases h : ∃ i, p.addr i = j
  · obtain ⟨i,rfl⟩ := h
    by_cases e : i = k
    · subst i
      simp only [at_addr, Function.update_self]
    · rw [Function.update_of_ne (p.inj.ne e), at_addr, at_addr, Function.update_of_ne e]
  · have e : j ≠ p.addr k := fun he => h ⟨k,he.symm⟩
    rw [Function.update_of_ne e, blank p frame _ _ h, blank p frame _ _ h]

def single {K : Type} (D : K → Type) [DecidableEq K]
    (k : K) (x : List (D k)) : ∀ i, List (D i) :=
  update (fun _ => []) k x

theorem Port.frameSolo (hz : ∀ i, frame (p.addr i) = []) (k : A.K) (w : List (A.Γ k)) :
    p.tapes frame (single A.Γ k w) = update frame (p.addr k) (w.map (p.letters k)) := by
  unfold single
  rw [p.write]
  have h : p.tapes frame (fun _ => []) = frame := by
    funext j
    by_cases hj : ∃ i, p.addr i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [at_addr, hz, List.map_nil]
    · exact p.blank frame _ _ hj
  rw [h]

theorem Port.solo (k : A.K) (w : List (A.Γ k)) :
    p.tapes (fun _ => []) (single A.Γ k w) = single G (p.addr k) (w.map (p.letters k)) :=
  p.frameSolo (fun _ => []) (fun _ => rfl) k w

def Port.lab' : Option A.Λ → Option L
  | none => p.done
  | some l => some (p.lab l)

def Port.cfg (c : A.Cfg) : Cfg G L V :=
  ⟨p.lab' c.l, p.put c.var, p.tapes frame c.stk⟩

def Port.lift (p : Port A G L V) : Stmt A.Γ A.Λ A.σ → Stmt G L V
  | .push k f q => .push (p.addr k) (fun v => p.letters k (f (p.get v))) (p.lift q)
  | .peek k f q => .peek (p.addr k)
      (fun v w => p.put (f (p.get v) (w.map (p.letters k).symm))) (p.lift q)
  | .pop k f q => .pop (p.addr k)
      (fun v w => p.put (f (p.get v) (w.map (p.letters k).symm))) (p.lift q)
  | .load f q => .load (fun v => p.put (f (p.get v))) (p.lift q)
  | .branch f q r => .branch (fun v => f (p.get v)) (p.lift q) (p.lift r)
  | .goto f => .goto (fun v => p.lab (f (p.get v)))
  | .halt => match p.done with
    | none => .halt
    | some l => .goto (fun _ => l)

theorem unmapHead {X Y : Type} (e : X ≃ Y) (xs : List X) :
    (xs.map e).head?.map e.symm = xs.head? := by
  cases xs <;> simp

theorem Port.sim (q : Stmt A.Γ A.Λ A.σ) (v : A.σ) (s : ∀ k, List (A.Γ k)) :
    stepAux (p.lift q) (p.put v) (p.tapes frame s) = p.cfg frame (stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
    simp only [lift, stepAux, read_put, at_addr]
    rw [← ih, p.write frame, List.map_cons]
  | peek k f q ih =>
    simp only [lift, stepAux, read_put, at_addr, unmapHead, ih]
  | pop k f q ih =>
    simp only [lift, stepAux, read_put, at_addr, unmapHead]
    rw [← ih, p.write frame, List.map_tail]
  | load f q ih => simp only [lift, stepAux, read_put, ih]
  | branch f q r ih ir =>
    simp only [lift, stepAux, read_put]
    cases f v <;> simp only [cond_false, cond_true, ih, ir]
  | goto f => simp [lift, cfg, lab', read_put]
  | halt =>
    cases h : p.done <;> simp [lift, h, cfg, lab']

def run {X : Type} (F : X → Option X) (n : ℕ) (x : X) : Option X :=
  (fun a : Option X => a.bind F)^[n] (some x)

theorem succ_run {X : Type} (F : X → Option X) (n : ℕ) (x : X) :
    run F (n+1) x = (run F n x).bind F := by
  unfold run
  rw [Function.iterate_succ_apply']

theorem Port.simRun (P : L → Stmt G L V)
    (hP : ∀ l, P (p.lab l) = p.lift (A.m l)) (n : ℕ) (c d : A.Cfg)
    (h : run A.step n c = some d) :
    run (step P) n (p.cfg frame c) = some (p.cfg frame d) := by
  induction n generalizing d with
  | zero =>
    change some c = some d at h
    rw [← Option.some.inj h]
    rfl
  | succ n ih =>
    rw [succ_run] at h ⊢
    cases ha : run A.step n c with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h
      rw [ih a ha]
      rcases a with ⟨_ | l,v,s⟩
      · cases h
      · change some (stepAux (A.m l) v s) = some d at h
        rw [← Option.some.inj h]
        change some (stepAux (P (p.lab l)) (p.put v) (p.tapes frame s)) = _
        rw [hP, p.sim frame]

end

/- A TM2 instruction may contain several pushes in one step. Count all
pushes on the longest branch, then maximize over the finite program. -/

section
variable {A : FinTM2} {I L V : Type} {G : I → Type} [DecidableEq I]

def cap : Stmt G L V → ℕ
  | .push _ _ q => cap q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => cap q
  | .branch _ q r => max (cap q) (cap r)
  | .goto _ | .halt => 0

theorem cap_bound (q : Stmt G L V) (v : V) (s : ∀ k, List (G k)) (k : I) :
    ((stepAux q v s).stk k).length ≤ (s k).length + cap q := by
  induction q generalizing v s with
  | push j f q ih =>
    rw [stepAux, cap]
    apply (ih v (update s j (f v :: s j))).trans
    by_cases e : k = j
    · subst k
      rw [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne e]
      omega
  | peek j f q ih => exact ih _ _
  | pop j f q ih =>
    rw [stepAux, cap]
    apply (ih _ (update s j (s j).tail)).trans
    by_cases e : k = j
    · subst k
      rw [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne e]
  | load f q ih => exact ih _ _
  | branch f q r ih ir =>
    rw [stepAux, cap]
    cases f v
    · exact (ir v s).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih v s).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => exact le_rfl
  | halt => exact le_rfl

def width (M : FinTM2) : ℕ :=
  letI := M.ΛFin
  Finset.univ.sup fun i => cap (M.m i)

theorem bound_run (n : ℕ) (c d : A.Cfg) (k : A.K) (h : run A.step n c = some d) :
    (d.stk k).length ≤ (c.stk k).length + width A * n := by
  induction n generalizing d with
  | zero =>
    change some c = some d at h
    rw [← Option.some.inj h, Nat.mul_zero, Nat.add_zero]
  | succ n ih =>
    rw [succ_run] at h
    cases ha : run A.step n c with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h
      have prev := ih a ha
      rcases a with ⟨_ | l,v,s⟩
      · cases h
      · change some (stepAux (A.m l) v s) = some d at h
        change (s k).length ≤ _ at prev
        have hw : cap (A.m l) ≤ width A := by
          let _ := A.ΛFin
          exact Finset.le_sup (f := fun i => cap (A.m i)) (Finset.mem_univ l)
        rw [← Option.some.inj h, Nat.mul_succ, ← Nat.add_assoc]
        exact (cap_bound (A.m l) v s k).trans (Nat.add_le_add prev hw)

theorem init_eq (M : FinTM2) (xs : List (M.Γ M.k₀)) :
    initList M xs = (⟨some M.main, M.initialState, single M.Γ M.k₀ xs⟩ : M.Cfg) := by
  unfold initList
  congr 1
  funext j
  by_cases h : j = M.k₀
  · subst j
    simp [single]
  · simp [single, h]

theorem halt_eq (M : FinTM2) (xs : List (M.Γ M.k₁)) :
    haltList M xs = (⟨none, M.initialState, single M.Γ M.k₁ xs⟩ : M.Cfg) := by
  unfold haltList
  congr 1
  funext j
  by_cases h : j = M.k₁
  · subst j
    simp [single]
  · simp [single, h]

theorem bound_io (M : FinTM2) (x : List (M.Γ M.k₀)) (y : List (M.Γ M.k₁))
    (n : ℕ) (h : run M.step n (initList M x) = some (haltList M y)) :
    y.length ≤ x.length + width M * n := by
  have p := bound_run n _ _ M.k₁ h
  rw [halt_eq, init_eq] at p
  change (single M.Γ M.k₁ y M.k₁).length ≤ (single M.Γ M.k₀ x M.k₁).length + _ at p
  unfold single at p
  rw [Function.update_self] at p
  apply p.trans
  apply Nat.add_le_add_right
  generalize M.k₁ = j
  by_cases hj : j = M.k₀
  · subst j
    rw [Function.update_self]
  · rw [Function.update_of_ne hj]
    exact Nat.zero_le _

theorem polyMono (P : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) :
    P.eval x ≤ P.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

end

section Link
variable (A B : FinTM2)

abbrev Cells : A.K ⊕ B.K → Type := Sum.elim A.Γ B.Γ
abbrev Labels := A.Λ ⊕ B.Λ
abbrev Reg := A.σ × B.σ

def first : Port A (Cells A B) (Labels A B) (Reg A B) where
  addr := Sum.inl
  inj := fun _ _ h => Sum.inl.inj h
  letters _ := Equiv.refl _
  lab := Sum.inl
  done := some (.inr B.main)
  put v := (v,B.initialState)
  get := Prod.fst
  read_put _ := rfl

variable (e : B.Γ B.k₀ ≃ A.Γ A.k₁)

def place (j : B.K) : Σ i, B.Γ j ≃ Cells A B i :=
  if h : j = B.k₀ then
    ⟨Sum.inl A.k₁, (Equiv.cast (congrArg B.Γ h)).trans e⟩
  else ⟨Sum.inr j, Equiv.refl _⟩

def slot (j : B.K) : A.K ⊕ B.K := (place A B e j).1

theorem slot_inj : Function.Injective (slot A B e) := by
  intro j k eq
  by_cases hj : j = B.k₀ <;> by_cases hk : k = B.k₀ <;>
    simp_all [slot, place]

def slotEquiv (j : B.K) : B.Γ j ≃ Cells A B (slot A B e j) :=
  (place A B e j).2

def second : Port B (Cells A B) (Labels A B) (Reg A B) where
  addr := slot A B e
  inj := slot_inj A B e
  letters := slotEquiv A B e
  lab := Sum.inr
  done := none
  put v := (A.initialState,v)
  get := Prod.snd
  read_put _ := rfl

def code : Labels A B → Stmt (Cells A B) (Labels A B) (Reg A B)
  | .inl l => (first A B).lift (A.m l)
  | .inr l => (second A B e).lift (B.m l)

def joint : FinTM2 where
  K := A.K ⊕ B.K
  kFin := by letI := A.kFin; letI := B.kFin; infer_instance
  k₀ := .inl A.k₀
  k₁ := slot A B e B.k₁
  Γ := Cells A B
  Λ := Labels A B
  main := .inl A.main
  ΛFin := by letI := A.ΛFin; letI := B.ΛFin; exact inferInstanceAs (Fintype (A.Λ ⊕ B.Λ))
  σ := Reg A B
  initialState := (A.initialState,B.initialState)
  σFin := by letI := A.σFin; letI := B.σFin; exact inferInstanceAs (Fintype (A.σ × B.σ))
  Γk₀Fin := A.Γk₀Fin
  m := code A B e

theorem jointFinite (a : ∀ k, Finite (A.Γ k)) (b : ∀ k, Finite (B.Γ k)) :
    ∀ k, Finite ((joint A B e).Γ k) := by
  rintro (i|j)
  · exact a i
  · exact b j

theorem enter (x : List (A.Γ A.k₀)) :
    (first A B).cfg (fun _ => []) (initList A x) = initList (joint A B e) x := by
  rw [init_eq (joint A B e) x, init_eq A x]
  unfold Port.cfg
  dsimp only
  rw [Port.solo]
  have he : x.map ((first A B).letters A.k₀) = x := by
    change x.map id = x
    exact List.map_id _
  rw [he]
  rfl

theorem leave (z : List (B.Γ B.k₁)) :
    (second A B e).cfg (fun _ => []) (haltList B z) =
      haltList (joint A B e) (z.map (slotEquiv A B e B.k₁)) := by
  rw [halt_eq, halt_eq]
  unfold Port.cfg
  dsimp only
  rw [Port.solo]
  rfl

theorem slot_init (x : List (B.Γ B.k₀)) :
    single (Cells A B) (slot A B e B.k₀) (x.map (slotEquiv A B e B.k₀)) =
    single (Cells A B) (.inl A.k₁) (x.map e) := by
  unfold slotEquiv slot place
  rw [dif_pos (rfl : B.k₀ = B.k₀)]
  rfl

theorem link (x : List (B.Γ B.k₀)) :
    (second A B e).cfg (fun _ => []) (initList B x) =
    (first A B).cfg (fun _ => []) (haltList A (x.map e)) := by
  rw [init_eq, halt_eq]
  unfold Port.cfg
  dsimp only
  rw [Port.solo, Port.solo]
  have he : (x.map e).map ((first A B).letters A.k₁) = x.map e := by
    change (x.map e).map id = x.map e
    exact List.map_id _
  rw [he]
  exact congrArg (fun s => (⟨some (.inr B.main), (A.initialState,B.initialState), s⟩ :
    Cfg (Cells A B) (Labels A B) (Reg A B))) (slot_init A B e x)

theorem combined_run (x : List (A.Γ A.k₀)) (y : List (B.Γ B.k₀))
    (z : List (B.Γ B.k₁)) (n m : ℕ)
    (h : run A.step n (initList A x) = some (haltList A (y.map e)))
    (g : run B.step m (initList B y) = some (haltList B z)) :
    run (joint A B e).step (m+n) (initList (joint A B e) x) =
      some (haltList (joint A B e) (z.map (slotEquiv A B e B.k₁))) := by
  have h1 := (first A B).simRun (fun _ => []) (code A B e) (fun _ => rfl) n _ _ h
  have h2 := (second A B e).simRun (fun _ => []) (code A B e) (fun _ => rfl) m _ _ g
  rw [enter A B e, ← link A B e] at h1
  rw [leave A B e] at h2
  change run (step (code A B e)) _ _ = _
  unfold run at h1 h2 ⊢
  rw [Function.iterate_add_apply, h1, h2]
  rfl

end Link

open Polynomial (C X eval_add eval_mul eval_C eval_X eval_comp)

def budget (A : FinTM2) (P Q : Polynomial ℕ) : Polynomial ℕ :=
  Q.comp (X + C (width A) * P) + P

theorem budget_bound (A : FinTM2) (P Q : Polynomial ℕ) (a b n m : ℕ)
    (h : b ≤ a + width A * n) (hn : n ≤ P.eval a) (hm : m ≤ Q.eval b) :
    m + n ≤ (budget A P Q).eval a := by
  simp only [budget, eval_add, eval_mul, eval_C, eval_X, eval_comp]
  exact Nat.add_le_add (hm.trans (polyMono Q (h.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left (width A) hn) a)))) hn

abbrev Trans (f : List Bool → List Bool) :=
  TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f

def compose {f : List Bool → List Bool} {g : List Bool → List Bool}
    (p : Trans f) (q : Trans g) : Trans (g ∘ f) :=
  let e := q.inputAlphabet.trans p.outputAlphabet.symm
  let u := slotEquiv p.tm q.tm e q.tm.k₁
  { tm := joint p.tm q.tm e
    inputAlphabet := p.inputAlphabet
    outputAlphabet := u.symm.trans q.outputAlphabet
    time := budget p.tm p.time q.time
    outputsFun := fun x => by
      let hp := p.outputsFun x
      let hq := q.outputsFun (f x)
      let a := x.map p.inputAlphabet.invFun
      let b := (f x).map q.inputAlphabet.invFun
      let c := (g (f x)).map q.outputAlphabet.invFun
      have h₁ : run p.tm.step hp.steps (initList p.tm a) =
          some (haltList p.tm (b.map e)) := by
        have he : b.map e = (f x).map p.outputAlphabet.invFun := by
          change ((f x).map q.inputAlphabet.symm).map e = (f x).map p.outputAlphabet.symm
          rw [List.map_map]
          apply List.map_congr_left
          intro i _
          simp [e]
        rw [he]
        exact hp.evals_in_steps
      have h₂ : run q.tm.step hq.steps (initList q.tm b) = some (haltList q.tm c) :=
        hq.evals_in_steps
      have hout := combined_run p.tm q.tm e a b c hp.steps hq.steps h₁ h₂
      have hsize := bound_io p.tm a (b.map e) hp.steps h₁
      simp only [a, b, List.length_map] at hsize
      refine { steps := hq.steps + hp.steps
               evals_in_steps := ?_
               steps_le_m := budget_bound _ _ _ x.length (f x).length _ _ hsize
                 hp.steps_le_m hq.steps_le_m }
      unfold c at hout
      have hmap : ((g (f x)).map q.outputAlphabet.invFun).map u =
          (g (f x)).map (u.symm.trans q.outputAlphabet).invFun := List.map_map
      exact hout.trans (congrArg (fun out => some (haltList (joint p.tm q.tm e) out)) hmap) }

lemma compTime {f g : List Bool → List Bool} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (g ∘ f) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨compose p q, jointFinite p.tm q.tm (q.inputAlphabet.trans p.outputAlphabet.symm) hp hq⟩

abbrev Word := List Bool

def sizePoly {f : Word → Word} (p : Trans f) : Polynomial ℕ :=
  X + C (width p.tm) * p.time

lemma sizeBound {f : Word → Word} (p : Trans f) (x : Word) :
    (f x).length ≤ (sizePoly p).eval x.length := by
  let h := p.outputsFun x
  have r : run p.tm.step h.steps (initList p.tm (x.map p.inputAlphabet.symm)) =
      some (haltList p.tm ((f x).map p.outputAlphabet.symm)) := h.evals_in_steps
  have hs := bound_io p.tm _ _ _ r
  simp only [List.length_map] at hs
  simp only [sizePoly, eval_add, eval_X, eval_mul, eval_C]
  exact hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.steps_le_m) _)

namespace Wrapper

-- Both programs have private stacks. The local stacks hold the input,
-- two reversed arguments, and the reversed output under construction.
inductive Key where
  | io | arg | saved | acc
  deriving DecidableEq

instance : Fintype Key :=
  ⟨{.io, .arg, .saved, .acc}, by intro x; cases x <;> simp⟩

inductive PC where
  | selectBit | copy | leftArg | rightArg
  | feedP | feedQ | readP | readQ | separate | finish
  deriving DecidableEq

instance : Fintype PC :=
  ⟨{.selectBit, .copy, .leftArg, .rightArg,
    .feedP, .feedQ, .readP, .readQ, .separate, .finish}, by
    intro x; cases x <;> simp⟩

abbrev Local := Key → Word

def store (x a z y : Word) : Local
  | .io => x
  | .arg => a
  | .saved => z
  | .acc => y

section
variable (A B : FinTM2)

abbrev PrivateKey := A.K ⊕ B.K
abbrev Alpha : Key ⊕ PrivateKey A B → Type
  | .inl _ => Bool
  | .inr k => Cells A B k

abbrev Lab := PC ⊕ A.Λ ⊕ B.Λ
abbrev Vars := Option Bool × A.σ × B.σ
abbrev Instr := Stmt (Alpha A B) (Lab A B) (Vars A B)
abbrev Config := Cfg (Alpha A B) (Lab A B) (Vars A B)
abbrev Stacks := ∀ i, List (Alpha A B i)

def idle : Vars A B := (none,A.initialState,B.initialState)

def portP : Port A (Alpha A B) (Lab A B) (Vars A B) where
  addr k := .inr (.inl k)
  inj := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  letters _ := Equiv.refl _
  lab l := .inr (.inl l)
  done := some (.inl .readP)
  put v := (none,v,B.initialState)
  get v := v.2.1
  read_put _ := rfl

def portQ : Port B (Alpha A B) (Lab A B) (Vars A B) where
  addr k := .inr (.inr k)
  inj := fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  letters _ := Equiv.refl _
  lab l := .inr (.inr l)
  done := some (.inl .readQ)
  put v := (none,A.initialState,v)
  get v := v.2.2
  read_put _ := rfl

def base (s : Local) : Stacks A B
  | .inl i => s i
  | .inr _ => []

def loaded (s : Local) (k : PrivateKey A B) (w : List (Cells A B k)) : Stacks A B :=
  update (base A B s) (.inr k) w

lemma getLocal (s : Local) (k : PrivateKey A B) (w : List (Cells A B k)) (i : Key) :
    loaded A B s k w (.inl i) = s i := rfl

lemma getPrivate (s : Local) (k : PrivateKey A B) (w : List (Cells A B k)) :
    loaded A B s k w (.inr k) = w := by
  unfold loaded
  rw [Function.update_self]

lemma writeLocal (s : Local) (k : PrivateKey A B) (w : List (Cells A B k))
    (i : Key) (v : Word) :
    update (loaded A B s k w) (.inl i) v = loaded A B (update s i v) k w := by
  funext j
  cases j with
  | inl u =>
    by_cases h : u = i
    · subst u
      rw [Function.update_self, getLocal, Function.update_self]
    · rw [Function.update_of_ne (show (Sum.inl u : Key ⊕ PrivateKey A B) ≠ .inl i
        from fun e => h (Sum.inl.inj e)), getLocal, getLocal, Function.update_of_ne h]
  | inr u =>
    by_cases h : u = k
    · subst u
      rw [Function.update_of_ne (show (Sum.inr k : Key ⊕ PrivateKey A B) ≠ .inl i by simp),
        getPrivate, getPrivate]
    · have ne : (Sum.inr u : Key ⊕ PrivateKey A B) ≠ .inr k :=
        fun e => h (Sum.inr.inj e)
      unfold loaded
      rw [Function.update_of_ne (show (Sum.inr u : Key ⊕ PrivateKey A B) ≠ .inl i by simp),
        Function.update_of_ne ne, Function.update_of_ne ne]
      rfl

lemma writePrivate (s : Local) (k : PrivateKey A B) (w v : List (Cells A B k)) :
    update (loaded A B s k w) (.inr k) v = loaded A B s k v := by
  unfold loaded
  rw [Function.update_idem]

lemma unloaded (s : Local) (k : PrivateKey A B) : loaded A B s k [] = base A B s := by
  unfold loaded
  exact Function.update_eq_self (.inr k) (base A B s)

def state (l : Lab A B) (t : Stacks A B) : Config A B :=
  ⟨some l, idle A B, t⟩

def localState (l : PC) (s : Local) := state A B (.inl l) (base A B s)

def stop (x : Word) : Config A B :=
  ⟨none, idle A B, base A B (store x [] [] [])⟩

def jump (l : Lab A B) : Instr A B :=
  .load (fun _ => idle A B) (.goto (fun _ => l))

def go (l : PC) := jump A B (.inl l)

def send (i : Key) (r : Instr A B) : Instr A B :=
  .push (.inl i) (fun v => v.1.getD false) r

lemma sendAcc (r : Instr A B) (b : Bool) (z y : Word) (k : PrivateKey A B)
    (w : List (Cells A B k)) :
    stepAux (send A B .acc r) (some b,A.initialState,B.initialState)
        (loaded A B (store [] [] z y) k w) =
    stepAux r (some b,A.initialState,B.initialState)
        (loaded A B (store [] [] z (b :: y)) k w) := by
  have hw : update (store [] [] z y) .acc (b :: y) = store [] [] z (b :: y) := by
    funext j
    cases j <;> rfl
  rw [send, stepAux, getLocal, writeLocal]
  change stepAux r (some b,A.initialState,B.initialState)
    (loaded A B (update (store [] [] z y) .acc (b :: y)) k w) = _
  rw [hw]

def takeBit (i : Key) (yes no : Instr A B) : Instr A B :=
  .pop (.inl i) (fun v b => (b,v.2)) (.branch (fun v => v.1.isSome) yes no)

def feed (l : PC) (i : Key) (k : PrivateKey A B) (enc : Cells A B k ≃ Bool)
    (dest : Lab A B) : Instr A B :=
  takeBit A B i
    (.push (.inr k) (fun v => enc.symm (v.1.getD false)) (go A B l))
    (jump A B dest)

def collect (l : PC) (k : PrivateKey A B) (enc : Cells A B k ≃ Bool)
    (twice : Bool) (dest : PC) : Instr A B :=
  .pop (.inr k) (fun v b => (b.map enc,v.2))
    (.branch (fun v => v.1.isSome)
      (send A B .acc (if twice then send A B .acc (go A B l) else go A B l))
      (go A B dest))

-- Compile the constant into one finite statement, pushing the tail first.
def emit : Word → Instr A B → Instr A B
  | [], r => r
  | b :: x, r => emit x (.push (.inl .io) (fun _ => b) r)

lemma emitStep (x : Word) (r : Instr A B) (t : Stacks A B) :
    stepAux (emit A B x r) (idle A B) t =
    stepAux r (idle A B) (update t (.inl .io) (x ++ t (.inl .io))) := by
  induction x generalizing r with
  | nil => rw [emit, List.nil_append, Function.update_eq_self]
  | cons b x ih =>
    rw [emit, ih, stepAux, Function.update_self, Function.update_idem, List.cons_append]

end

variable {f g : Word → Word} (p : Trans f) (q : Trans g) (both : Bool) (e : Word)

def outer : PC → Instr p.tm q.tm
  | .selectBit => takeBit p.tm q.tm .io
      (.branch (fun v => v.1.getD false) (go p.tm q.tm .leftArg) (go p.tm q.tm .rightArg))
      (.load (fun _ => idle p.tm q.tm) (emit p.tm q.tm e .halt))
  | .copy => takeBit p.tm q.tm .io
      (send p.tm q.tm .arg (send p.tm q.tm .saved (go p.tm q.tm .copy)))
      (go p.tm q.tm .feedP)
  | .leftArg => takeBit p.tm q.tm .io
      (send p.tm q.tm .arg (go p.tm q.tm .leftArg)) (go p.tm q.tm .feedP)
  | .rightArg => takeBit p.tm q.tm .io
      (send p.tm q.tm .saved (go p.tm q.tm .rightArg)) (go p.tm q.tm .feedQ)
  | .feedP => feed p.tm q.tm .feedP .arg (.inl p.tm.k₀) p.inputAlphabet
      (.inr (.inl p.tm.main))
  | .feedQ => feed p.tm q.tm .feedQ .saved (.inr q.tm.k₀) q.inputAlphabet
      (.inr (.inr q.tm.main))
  | .readP => collect p.tm q.tm .readP (.inl p.tm.k₁) p.outputAlphabet both
      (if both then .separate else .finish)
  | .readQ => collect p.tm q.tm .readQ (.inr q.tm.k₁) q.outputAlphabet false .finish
  | .separate => .push (.inl .acc) (fun _ => false)
      (.push (.inl .acc) (fun _ => true) (go p.tm q.tm .feedQ))
  | .finish => takeBit p.tm q.tm .acc
      (send p.tm q.tm .io (go p.tm q.tm .finish))
      (.load (fun _ => idle p.tm q.tm) .halt)

def prog : Lab p.tm q.tm → Instr p.tm q.tm
  | .inl l => outer p q both e l
  | .inr (.inl l) => (portP p.tm q.tm).lift (p.tm.m l)
  | .inr (.inr l) => (portQ p.tm q.tm).lift (q.tm.m l)

def start (both : Bool) : PC := if both then .copy else .selectBit

abbrev machine (p : Trans f) (q : Trans g) (both : Bool) (e : Word) : FinTM2 where
  K := Key ⊕ (p.tm.K ⊕ q.tm.K)
  kFin := by letI := p.tm.kFin; letI := q.tm.kFin; infer_instance
  k₀ := .inl .io
  k₁ := .inl .io
  Γ := Alpha p.tm q.tm
  Λ := Lab p.tm q.tm
  main := .inl (start both)
  ΛFin := by
    letI := p.tm.ΛFin
    letI := q.tm.ΛFin
    exact inferInstanceAs (Fintype (PC ⊕ p.tm.Λ ⊕ q.tm.Λ))
  σ := Vars p.tm q.tm
  initialState := idle p.tm q.tm
  σFin := by
    letI := p.tm.σFin
    letI := q.tm.σFin
    exact inferInstanceAs (Fintype (Option Bool × p.tm.σ × q.tm.σ))
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := prog p q both e

def Run (a b : Config p.tm q.tm) (m : ℕ) : Prop :=
  ∃ i, run (step (prog p q both e)) i a = some b ∧ i ≤ m

section
variable {p q both e}
variable {a b c : Config p.tm q.tm} {m n : ℕ}

lemma Run.join (h : Run p q both e a b m) (j : Run p q both e b c n) :
    Run p q both e a c (m+n) := by
  obtain ⟨i,hi,li⟩ := h
  obtain ⟨k,hk,lk⟩ := j
  unfold run at hi hk
  exact ⟨k+i, by unfold run; rw [Function.iterate_add_apply, hi, hk], by omega⟩

lemma Run.up (h : Run p q both e a b m) (le : m ≤ n) : Run p q both e a b n := by
  obtain ⟨i,hi,li⟩ := h
  exact ⟨i,hi,li.trans le⟩

lemma tick {l : PC} {t : Stacks p.tm q.tm}
    (h : stepAux (outer p q both e l) (idle p.tm q.tm) t = b) :
    Run p q both e (state p.tm q.tm (.inl l) t) b 1 :=
  ⟨1,congrArg some h,le_rfl⟩

end

lemma cfgEq {A B : FinTM2} {a b : Config A B} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : ∀ k, a.stk k = b.stk k) : a = b := by
  cases a
  cases b
  rw [Cfg.mk.injEq]
  exact ⟨hl,hv,funext hs⟩

def loc (l : PC) (x a z y : Word) : Config p.tm q.tm :=
  localState p.tm q.tm l (store x a z y)

-- A feed instruction transfers a reversed argument into a private stack.
-- The local layout may retain other data throughout the transfer.
def rev (x a : Word) := x.reverse ++ a

lemma rev_cons (b : Bool) (x a : Word) : rev (b :: x) a = rev x (b :: a) := by
  simp [rev]

lemma feedLoop (l : PC) (i : Key) (k : PrivateKey p.tm q.tm)
    (enc : Cells p.tm q.tm k ≃ Bool) (dest : Lab p.tm q.tm)
    (hl : outer p q both e l = feed p.tm q.tm l i k enc dest)
    (s : Word → Local) (hs : ∀ y, s y i = y)
    (hw : ∀ y z, update (s y) i z = s z) (y w : Word) :
    Run p q both e
      (state p.tm q.tm (.inl l) (loaded p.tm q.tm (s y) k (w.map enc.symm)))
      (state p.tm q.tm dest (loaded p.tm q.tm (s []) k ((rev y w).map enc.symm)))
      (y.length+1) := by
  induction y generalizing w with
  | nil =>
    simp only [List.length_nil, Nat.zero_add]
    apply tick
    rw [hl, feed, takeBit, stepAux, getLocal, hs, writeLocal, hw]
    rfl
  | cons b y ih =>
    have t : Run p q both e
        (state p.tm q.tm (.inl l) (loaded p.tm q.tm (s (b :: y)) k (w.map enc.symm)))
        (state p.tm q.tm (.inl l) (loaded p.tm q.tm (s y) k ((b :: w).map enc.symm))) 1 := by
      apply tick
      rw [hl, feed, takeBit, stepAux, getLocal, hs, writeLocal, hw]
      let u := loaded p.tm q.tm (s y) k (w.map enc.symm)
      change state p.tm q.tm (.inl l)
        (update u (.inr k) (enc.symm b :: u (.inr k))) = _
      unfold u
      rw [getPrivate, writePrivate, List.map_cons]
    rw [rev_cons]
    exact (t.join (ih (b :: w))).up (by rw [List.length_cons]; omega)

def expand (twice : Bool) (x : Word) : Word :=
  if twice then x.flatMap fun b => [b,b] else x

def prepend (twice b : Bool) (y : Word) : Word :=
  if twice then b :: b :: y else b :: y

lemma expand_cons (twice b : Bool) (x y : Word) :
    rev (expand twice (b :: x)) y = rev (expand twice x) (prepend twice b y) := by
  cases twice <;> simp [expand, prepend, rev]

-- Collect an output in reverse order. Only the first component of a pair
-- uses the two-push version of the instruction.
lemma collectLoop (l : PC) (k : PrivateKey p.tm q.tm)
    (enc : Cells p.tm q.tm k ≃ Bool) (twice : Bool) (dest : PC)
    (hl : outer p q both e l = collect p.tm q.tm l k enc twice dest)
    (z x y : Word) :
    Run p q both e
      (state p.tm q.tm (.inl l)
        (loaded p.tm q.tm (store [] [] z y) k (x.map enc.symm)))
      (loc p q dest [] [] z (rev (expand twice x) y))
      (x.length+1) := by
  induction x generalizing y with
  | nil =>
    simp only [List.length_nil, Nat.zero_add]
    apply tick
    rw [hl, collect, stepAux, getPrivate, writePrivate]
    change state p.tm q.tm (.inl dest)
      (loaded p.tm q.tm (store [] [] z y) k []) = _
    rw [unloaded]
    cases twice <;> rfl
  | cons b x ih =>
    have t : Run p q both e
        (state p.tm q.tm (.inl l)
          (loaded p.tm q.tm (store [] [] z y) k ((b :: x).map enc.symm)))
        (state p.tm q.tm (.inl l)
          (loaded p.tm q.tm (store [] [] z (prepend twice b y)) k (x.map enc.symm))) 1 := by
      apply tick
      rw [hl, collect, stepAux, getPrivate, writePrivate]
      simp only [List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
        Equiv.apply_symm_apply]
      let r := go p.tm q.tm l
      change stepAux (send p.tm q.tm .acc
        (if twice then send p.tm q.tm .acc r else r))
        (some b,p.tm.initialState,q.tm.initialState)
        (loaded p.tm q.tm (store [] [] z y) k (x.map enc.symm)) = _
      rw [sendAcc]
      cases twice
      · rfl
      · change stepAux (send p.tm q.tm .acc r) (some b,p.tm.initialState,q.tm.initialState)
          (loaded p.tm q.tm (store [] [] z (b :: y)) k (x.map enc.symm)) = _
        rw [sendAcc]
        rfl
    rw [expand_cons]
    exact (t.join (ih (prepend twice b y))).up (by rw [List.length_cons]; omega)

lemma simulateP (s : Local) (x : Word) :
    Run p q both e
      (state p.tm q.tm (.inr (.inl p.tm.main))
        (loaded p.tm q.tm s (.inl p.tm.k₀) (x.map p.inputAlphabet.symm)))
      (state p.tm q.tm (.inl .readP)
        (loaded p.tm q.tm s (.inl p.tm.k₁) ((f x).map p.outputAlphabet.symm)))
      (p.time.eval x.length) := by
  let h := p.outputsFun x
  let a := x.map p.inputAlphabet.symm
  let b := (f x).map p.outputAlphabet.symm
  obtain ⟨n, hn, r⟩ : ∃ n ≤ p.time.eval x.length,
      run p.tm.step n (initList p.tm a) = some (haltList p.tm b) :=
    ⟨h.steps, h.steps_le_m, h.evals_in_steps⟩
  let u := portP p.tm q.tm
  have hz : ∀ i, base p.tm q.tm s (u.addr i) = [] := fun _ => rfl
  have v := u.simRun (base p.tm q.tm s) (prog p q both e) (fun _ => rfl) n _ _ r
  rw [init_eq, halt_eq] at v
  unfold Port.cfg at v
  dsimp only at v
  have ha : a.map (u.letters p.tm.k₀) = a := by
    change a.map id = a
    exact List.map_id _
  have hb : b.map (u.letters p.tm.k₁) = b := by
    change b.map id = b
    exact List.map_id _
  rw [u.frameSolo _ hz, u.frameSolo _ hz, ha, hb] at v
  exact ⟨n,v,hn⟩

lemma invokeP (x z : Word) :
    Run p q both e (loc p q .feedP [] x.reverse z [])
      (loc p q (if both then .separate else .finish) [] [] z (rev (expand both (f x)) []))
      (x.length+1+p.time.eval x.length+((f x).length+1)) := by
  have t := feedLoop p q both e .feedP .arg (.inl p.tm.k₀) p.inputAlphabet
    (.inr (.inl p.tm.main)) rfl (fun a => store [] a z []) (fun _ => rfl)
    (by intro a b; funext i; cases i <;> rfl) x.reverse []
  simp only [List.map_nil, unloaded, rev, List.reverse_reverse, List.append_nil,
    List.length_reverse] at t
  have v := simulateP p q both e (store [] [] z []) x
  have w := collectLoop p q both e .readP (.inl p.tm.k₁) p.outputAlphabet both
    (if both then .separate else .finish) rfl z (f x) []
  exact (t.join v).join w

lemma simulateQ (s : Local) (x : Word) :
    Run p q both e
      (state p.tm q.tm (.inr (.inr q.tm.main))
        (loaded p.tm q.tm s (.inr q.tm.k₀) (x.map q.inputAlphabet.symm)))
      (state p.tm q.tm (.inl .readQ)
        (loaded p.tm q.tm s (.inr q.tm.k₁) ((g x).map q.outputAlphabet.symm)))
      (q.time.eval x.length) := by
  let h := q.outputsFun x
  let a := x.map q.inputAlphabet.symm
  let b := (g x).map q.outputAlphabet.symm
  obtain ⟨n, hn, r⟩ : ∃ n ≤ q.time.eval x.length,
      run q.tm.step n (initList q.tm a) = some (haltList q.tm b) :=
    ⟨h.steps, h.steps_le_m, h.evals_in_steps⟩
  let u := portQ p.tm q.tm
  have hz : ∀ i, base p.tm q.tm s (u.addr i) = [] := fun _ => rfl
  have v := u.simRun (base p.tm q.tm s) (prog p q both e) (fun _ => rfl) n _ _ r
  rw [init_eq, halt_eq] at v
  unfold Port.cfg at v
  dsimp only at v
  have ha : a.map (u.letters q.tm.k₀) = a := by
    change a.map id = a
    exact List.map_id _
  have hb : b.map (u.letters q.tm.k₁) = b := by
    change b.map id = b
    exact List.map_id _
  rw [u.frameSolo _ hz, u.frameSolo _ hz, ha, hb] at v
  exact ⟨n,v,hn⟩

lemma invokeQ (x y : Word) :
    Run p q both e (loc p q .feedQ [] [] x.reverse y)
      (loc p q .finish [] [] [] (rev (expand false (g x)) y))
      (x.length+1+q.time.eval x.length+((g x).length+1)) := by
  have t := feedLoop p q both e .feedQ .saved (.inr q.tm.k₀) q.inputAlphabet
    (.inr (.inr q.tm.main)) rfl (fun a => store [] [] a y) (fun _ => rfl)
    (by intro a b; funext i; cases i <;> rfl) x.reverse []
  simp only [List.map_nil, unloaded, rev, List.reverse_reverse, List.append_nil,
    List.length_reverse] at t
  have v := simulateQ p q both e (store [] [] [] y) x
  have w := collectLoop p q both e .readQ (.inr q.tm.k₁) q.outputAlphabet false
    .finish rfl [] (g x) y
  exact (t.join v).join w

lemma copyStep (x a z : Word) (b : Bool) :
    Run p q both e (loc p q .copy (b :: x) a z [])
      (loc p q .copy x (b :: a) (b :: z) []) 1 := by
  unfold loc localState
  apply tick
  apply cfgEq (A := p.tm) (B := q.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma copyEnd (a z : Word) :
    Run p q both e (loc p q .copy [] a z [])
      (loc p q .feedP [] a z []) 1 := by
  unfold loc localState
  apply tick
  apply cfgEq (A := p.tm) (B := q.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma copyRun (x a z : Word) :
    Run p q both e (loc p q .copy x a z [])
      (loc p q .feedP [] (rev x a) (rev x z) []) (x.length+1) := by
  induction x generalizing a z with
  | nil => exact copyEnd p q both e a z
  | cons b x ih =>
    rw [rev_cons, rev_cons]
    exact ((copyStep p q both e x a z b).join (ih (b :: a) (b :: z))).up
      (by rw [List.length_cons]; omega)

lemma leftArgStep (x a : Word) (b : Bool) :
    Run p q both e (loc p q .leftArg (b :: x) a [] [])
      (loc p q .leftArg x (b :: a) [] []) 1 := by
  unfold loc localState
  apply tick
  apply cfgEq (A := p.tm) (B := q.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma leftArgEnd (a : Word) :
    Run p q both e (loc p q .leftArg [] a [] [])
      (loc p q .feedP [] a [] []) 1 := by
  unfold loc localState
  apply tick
  apply cfgEq (A := p.tm) (B := q.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma leftArgRun (x a : Word) :
    Run p q both e (loc p q .leftArg x a [] [])
      (loc p q .feedP [] (rev x a) [] []) (x.length+1) := by
  induction x generalizing a with
  | nil => exact leftArgEnd p q both e a
  | cons b x ih =>
    rw [rev_cons]
    exact ((leftArgStep p q both e x a b).join (ih (b :: a))).up
      (by rw [List.length_cons]; omega)

lemma rightArgStep (x z : Word) (b : Bool) :
    Run p q both e (loc p q .rightArg (b :: x) [] z [])
      (loc p q .rightArg x [] (b :: z) []) 1 := by
  unfold loc localState
  apply tick
  apply cfgEq (A := p.tm) (B := q.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma rightArgEnd (z : Word) :
    Run p q both e (loc p q .rightArg [] [] z [])
      (loc p q .feedQ [] [] z []) 1 := by
  unfold loc localState
  apply tick
  apply cfgEq (A := p.tm) (B := q.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma rightArgRun (x z : Word) :
    Run p q both e (loc p q .rightArg x [] z [])
      (loc p q .feedQ [] [] (rev x z) []) (x.length+1) := by
  induction x generalizing z with
  | nil => exact rightArgEnd p q both e z
  | cons b x ih =>
    rw [rev_cons]
    exact ((rightArgStep p q both e x z b).join (ih (b :: z))).up
      (by rw [List.length_cons]; omega)

lemma finishStep (x y : Word) (b : Bool) :
    Run p q both e (loc p q .finish x [] [] (b :: y))
      (loc p q .finish (b :: x) [] [] y) 1 := by
  unfold loc localState
  apply tick
  apply cfgEq (A := p.tm) (B := q.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma finishEnd (x : Word) :
    Run p q both e (loc p q .finish x [] [] [])
      (stop p.tm q.tm x) 1 := by
  unfold loc localState
  apply tick
  apply cfgEq (A := p.tm) (B := q.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma finishRun (x y : Word) :
    Run p q both e (loc p q .finish x [] [] y)
      (stop p.tm q.tm (rev y x)) (y.length+1) := by
  induction y generalizing x with
  | nil => exact finishEnd p q both e x
  | cons b y ih =>
    rw [rev_cons]
    exact ((finishStep p q both e x y b).join (ih (b :: x))).up
      (by rw [List.length_cons]; omega)

lemma outputRun (w : Word) :
    Run p q both e (loc p q .finish [] [] [] w.reverse)
      (stop p.tm q.tm w) (w.length+1) := by
  simpa only [rev, List.reverse_reverse, List.append_nil, List.length_reverse] using
    finishRun p q both e [] w.reverse

lemma separateStep (z y : Word) :
    Run p q true e (loc p q .separate [] [] z y)
      (loc p q .feedQ [] [] z (true :: false :: y)) 1 := by
  unfold loc localState
  apply tick
  apply cfgEq (A := p.tm) (B := q.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma trueStep (x : Word) :
    Run p q false e (loc p q .selectBit (true :: x) [] [] [])
      (loc p q .leftArg x [] [] []) 1 := by
  unfold loc localState
  apply tick
  apply cfgEq (A := p.tm) (B := q.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma falseStep (x : Word) :
    Run p q false e (loc p q .selectBit (false :: x) [] [] [])
      (loc p q .rightArg x [] [] []) 1 := by
  unfold loc localState
  apply tick
  apply cfgEq (A := p.tm) (B := q.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma emptyStep :
    Run p q false e (loc p q .selectBit [] [] [] []) (stop p.tm q.tm e) 1 := by
  unfold loc localState
  apply tick
  let t := base p.tm q.tm (store [] [] [] [])
  change stepAux (emit p.tm q.tm e .halt) (idle p.tm q.tm)
    (update t (.inl .io) []) = _
  rw [emitStep, Function.update_self, List.append_nil, Function.update_idem]
  apply cfgEq (A := p.tm) (B := q.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma initial (x : Word) :
    initList (machine p q both e) x = loc p q (start both) x [] [] [] := by
  apply cfgEq (A := p.tm) (B := q.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

lemma terminal (x : Word) :
    haltList (machine p q both e) x = stop p.tm q.tm x := by
  apply cfgEq (A := p.tm) (B := q.tm)
  · rfl
  · rfl
  intro k
  cases k with
  | inl i => cases i <;> rfl
  | inr i => rfl

-- The final reversal costs one step per output bit. Each call additionally
-- reads its own result once. The same polynomial covers either single call.
def work : Polynomial ℕ :=
  C 3 * X + C 10 + p.time + q.time + C 3 * sizePoly p + C 2 * sizePoly q

lemma workBound (x : Word) :
    3*x.length+10+p.time.eval x.length+q.time.eval x.length+
      3*(f x).length+2*(g x).length ≤ (work p q).eval x.length := by
  have a := sizeBound p x
  have b := sizeBound q x
  simp only [work, eval_add, eval_C, eval_mul, eval_X]
  omega

lemma pairRev (u v : Word) :
    rev (expand false v) (true :: false :: rev (expand true u) []) = (pair u v).reverse := by
  simp [pair, expand, rev, List.reverse_append]

lemma pairRun (x : Word) :
    Run p q true e (loc p q .copy x [] [] []) (stop p.tm q.tm (pair (f x) (g x)))
      ((work p q).eval x.length) := by
  have t := copyRun p q true e x [] []
  simp only [rev, List.append_nil] at t
  have a := invokeP p q true e x x.reverse
  let y := rev (expand true (f x)) []
  have b := separateStep p q e x.reverse y
  have c := invokeQ p q true e x (true :: false :: rev (expand true (f x)) [])
  rw [pairRev] at c
  have d := outputRun p q true e (pair (f x) (g x))
  refine ((((t.join a).join b).join c).join d).up ?_
  rw [OMA.R_np_intersecting_proof_complexity_generator_R1.pair_size]
  have bound := workBound p q x
  omega

lemma leftRun (x : Word) :
    Run p q false e (loc p q .selectBit (true :: x) [] [] []) (stop p.tm q.tm (f x))
      ((work p q).eval (true :: x).length) := by
  have t := leftArgRun p q false e x []
  have a := invokeP p q false e x []
  simp only [rev, List.append_nil] at t a
  have b := outputRun p q false e (f x)
  refine (((trueStep p q e x).join t).join (a.join b)).up ?_
  rw [List.length_cons]
  refine le_trans ?_ (polyMono (work p q) (Nat.le_succ x.length))
  have bound := workBound p q x
  omega

lemma rightRun (x : Word) :
    Run p q false e (loc p q .selectBit (false :: x) [] [] []) (stop p.tm q.tm (g x))
      ((work p q).eval (false :: x).length) := by
  have t := rightArgRun p q false e x []
  have a := invokeQ p q false e x []
  simp only [rev, List.append_nil] at t a
  have b := outputRun p q false e (g x)
  refine (((falseStep p q e x).join t).join (a.join b)).up ?_
  rw [List.length_cons]
  refine le_trans ?_ (polyMono (work p q) (Nat.le_succ x.length))
  have bound := workBound p q x
  omega

def answer (f g : Word → Word) (both : Bool) (e : Word) : Word → Word :=
  if both then fun x => pair (f x) (g x)
  else fun
    | [] => e
    | b :: x => if b then f x else g x

lemma execution (x : Word) :
    Run p q both e (loc p q (start both) x [] [] [])
      (stop p.tm q.tm (answer f g both e x)) ((work p q).eval x.length) := by
  cases both with
  | true => exact pairRun p q e x
  | false =>
    cases x with
    | nil =>
      refine (emptyStep p q e).up ?_
      have bound := workBound p q []
      omega
    | cons b x =>
      cases b
      · exact rightRun p q e x
      · exact leftRun p q e x

lemma timed (x : Word) :
    Nonempty (TM2OutputsInTime (machine p q both e) x (some (answer f g both e x))
      ((work p q).eval x.length)) := by
  obtain ⟨i,h,le⟩ := execution p q both e x
  refine ⟨{ steps := i, evals_in_steps := ?_, steps_le_m := le }⟩
  change run (step (prog p q both e)) i (initList (machine p q both e) x) =
    some (haltList (machine p q both e) (answer f g both e x))
  rw [initial, terminal]
  exact h

def witness : Trans (answer f g both e) where
  tm := machine p q both e
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := work p q
  outputsFun x := by
    change TM2OutputsInTime (machine p q both e) (x.map id)
      (some ((answer f g both e x).map id)) ((work p q).eval x.length)
    rw [List.map_id, List.map_id]
    exact Classical.choice (timed p q both e x)

lemma closed (hf : PolyTime f) (hg : PolyTime g) : PolyTime (answer f g both e) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨witness a b both e, ?_⟩
  rintro (i | (j | k))
  · exact inferInstanceAs (Finite Bool)
  · exact ha j
  · exact hb k

end Wrapper
end
end OMA.BitClosure

theorem OMA.solution : OMA.R_np_intersecting_proof_complexity_generator_R1.H4 := by
  intro p q hp hq
  exact ⟨OMA.BitClosure.compTime hq hp, OMA.BitClosure.Wrapper.closed true [] hp hq,
    fun e => OMA.BitClosure.Wrapper.closed false e hp hq⟩
