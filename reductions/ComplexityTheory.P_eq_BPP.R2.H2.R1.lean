import OMAReductions.R_ComplexityTheory_P_eq_BPP_R2
import Mathlib.Algebra.Polynomial.Degree.Lemmas

-- Author: Xavier Butler (with AI research assistance).
-- Reduction ComplexityTheory.P_eq_BPP.R2.H2.R1 of ComplexityTheory.P_eq_BPP.R2.H2
--
-- Unconditionally closes three substantive regimes of BPP-to-P separation of NP pairs:
--   1. A in P (take D = A directly),
--   2. B in P (take D = !B via output-alphabet involution boolNotEquiv),
--   3. Constant-randomness BPP separators (p.natDegree = 0, arbitrary constant c = p.coeff 0),
--      by proving unconditionally that every constant-randomness BPP language belongs to P via
--      an explicit polynomial-time FinTM2 threshold-majority circuit over all 2^c strings in
--      allBitstrings c (built from constFalseTM, boolNotEquiv, evalSndTM, orTM, and De Morgan and).
-- Decomposes the remaining non-trivial frontier (A not in P, B not in P, non-constant BPP
-- separator with 1 <= p.natDegree) cleanly into linear (natDegree = 1), quadratic
-- (natDegree = 2), and higher-degree (3 <= natDegree) randomness.

namespace OMA.R_ComplexityTheory_P_eq_BPP_R2_H2_R1

open Computability Turing BitstringEncoding ComplexityTheory

private def evalsToInTime_step {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m : ℕ}
    (hab : f a = some b) (hbc : StateTransition.EvalsToInTime f b c m) :
    StateTransition.EvalsToInTime f a c (m + 1) :=
  ⟨⟨hbc.steps + 1, by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hbc.steps] (f a) = c
    rw [hab]
    exact hbc.evals_in_steps⟩,
   Nat.add_le_add_right hbc.steps_le_m 1⟩

private def evalsToInTime_mono {α : Type*} {f : α → Option α} {a : α} {c : Option α} {m₁ m₂ : ℕ}
    (h : StateTransition.EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) :
    StateTransition.EvalsToInTime f a c m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private def pushList {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k : K) : List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], cont => cont
  | a :: rest, cont => pushList k rest (TM2.Stmt.push k (fun _ => a) cont)

private lemma stepAux_pushList {K : Type} {dK : DecidableEq K} {Γ : K → Type} {Λ σ : Type}
    (k : K) (l : List (Γ k)) (cont : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    @TM2.stepAux K _ _ _ dK (pushList k l cont) v S =
      @TM2.stepAux K _ _ _ dK cont v (@Function.update K _ dK S k (l ++ S k)) := by
  induction l generalizing cont S with
  | nil => simp [pushList]
  | cons a rest ih =>
    simp only [pushList]
    rw [ih (TM2.Stmt.push k (fun _ => a) cont) S]
    simp only [TM2.stepAux, Function.update_idem, Function.update_self, List.cons_append]

private def liftStmt {K K' : Type} {Γ : K → Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (castΓ : ∀ k, Γ k → Γ' (injK k)) (uncastΓ : ∀ k, Γ' (injK k) → Γ k)
    (getS : σ' → σ) (setS : σ' → σ → σ')
    (injL : Λ → Λ') (onHalt : TM2.Stmt Γ' Λ' σ') :
    TM2.Stmt Γ Λ σ → TM2.Stmt Γ' Λ' σ'
  | TM2.Stmt.push k f q =>
    TM2.Stmt.push (injK k) (fun v => castΓ k (f (getS v)))
      (liftStmt injK castΓ uncastΓ getS setS injL onHalt q)
  | TM2.Stmt.peek k f q =>
    TM2.Stmt.peek (injK k) (fun v o => setS v (f (getS v) (o.map (uncastΓ k))))
      (liftStmt injK castΓ uncastΓ getS setS injL onHalt q)
  | TM2.Stmt.pop k f q =>
    TM2.Stmt.pop (injK k) (fun v o => setS v (f (getS v) (o.map (uncastΓ k))))
      (liftStmt injK castΓ uncastΓ getS setS injL onHalt q)
  | TM2.Stmt.load f q =>
    TM2.Stmt.load (fun v => setS v (f (getS v)))
      (liftStmt injK castΓ uncastΓ getS setS injL onHalt q)
  | TM2.Stmt.branch f q₁ q₂ =>
    TM2.Stmt.branch (fun v => f (getS v))
      (liftStmt injK castΓ uncastΓ getS setS injL onHalt q₁)
      (liftStmt injK castΓ uncastΓ getS setS injL onHalt q₂)
  | TM2.Stmt.goto f =>
    TM2.Stmt.goto (fun v => injL (f (getS v)))
  | TM2.Stmt.halt => onHalt

private lemma liftStmt_stepAux_sim {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ : K → Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (hinjK : Function.Injective injK)
    (castΓ : ∀ k, Γ k → Γ' (injK k)) (uncastΓ : ∀ k, Γ' (injK k) → Γ k)
    (huncast : ∀ k a, uncastΓ k (castΓ k a) = a)
    (getS : σ' → σ) (setS : σ' → σ → σ') (restS : σ' → Prop)
    (hget : ∀ v s, getS (setS v s) = s) (hrest : ∀ v s, restS v → restS (setS v s))
    (injL : Λ → Λ') (onHalt : TM2.Stmt Γ' Λ' σ')
    (invOther : (∀ j : K', List (Γ' j)) → Prop)
    (hinv_upd : ∀ (S' : ∀ j, List (Γ' j)) (k : K) (l : List (Γ' (injK k))),
      invOther S' → invOther (Function.update S' (injK k) l))
    (q : TM2.Stmt Γ Λ σ) :
    ∀ (v : σ) (v' : σ') (S : ∀ k, List (Γ k)) (S' : ∀ j, List (Γ' j)),
      getS v' = v → restS v' → invOther S' →
      (∀ k, S' (injK k) = (S k).map (castΓ k)) →
      let c := TM2.stepAux q v S
      let c' := TM2.stepAux (liftStmt injK castΓ uncastΓ getS setS injL onHalt q) v' S'
      match c.l with
      | some l =>
        c'.l = some (injL l) ∧ getS c'.var = c.var ∧ restS c'.var ∧ invOther c'.stk ∧
          ∀ k, c'.stk (injK k) = (c.stk k).map (castΓ k)
      | none =>
        ∃ v'' S'',
          getS v'' = c.var ∧ restS v'' ∧ invOther S'' ∧
          (∀ k, S'' (injK k) = (c.stk k).map (castΓ k)) ∧
          c' = TM2.stepAux onHalt v'' S'' := by
  induction q with
  | push k f q ih =>
    intro v v' S S' hv hrv hinv hS
    dsimp only [liftStmt, TM2.stepAux]
    refine ih v v' (Function.update S k (f v :: S k))
      (Function.update S' (injK k) (castΓ k (f (getS v')) :: S' (injK k)))
      hv hrv (hinv_upd S' k _ hinv) (fun j => ?_)
    by_cases hj : j = k
    · subst hj
      simp [Function.update_self, hv, hS]
    · have hne : injK j ≠ injK k := fun h => hj (hinjK h)
      simp [Function.update_of_ne hj, Function.update_of_ne hne, hS]
  | peek k f q ih =>
    intro v v' S S' hv hrv hinv hS
    dsimp only [liftStmt, TM2.stepAux]
    have hhead : (S' (injK k)).head?.map (uncastΓ k) = (S k).head? := by
      rw [hS k]
      cases S k with
      | nil => rfl
      | cons a t => simp [huncast]
    refine ih (f v (S k).head?) (setS v' (f (getS v') ((S' (injK k)).head?.map (uncastΓ k))))
      S S' (by rw [hget, hv, hhead]) (hrest v' _ hrv) hinv hS
  | pop k f q ih =>
    intro v v' S S' hv hrv hinv hS
    dsimp only [liftStmt, TM2.stepAux]
    have hhead : (S' (injK k)).head?.map (uncastΓ k) = (S k).head? := by
      rw [hS k]
      cases S k with
      | nil => rfl
      | cons a t => simp [huncast]
    refine ih (f v (S k).head?) (setS v' (f (getS v') ((S' (injK k)).head?.map (uncastΓ k))))
      (Function.update S k (S k).tail) (Function.update S' (injK k) (S' (injK k)).tail)
      (by rw [hget, hv, hhead]) (hrest v' _ hrv) (hinv_upd S' k _ hinv) (fun j => ?_)
    by_cases hj : j = k
    · subst hj
      simp [Function.update_self, hS, List.map_tail]
    · have hne : injK j ≠ injK k := fun h => hj (hinjK h)
      simp [Function.update_of_ne hj, Function.update_of_ne hne, hS]
  | load f q ih =>
    intro v v' S S' hv hrv hinv hS
    dsimp only [liftStmt, TM2.stepAux]
    exact ih (f v) (setS v' (f (getS v'))) S S' (by rw [hget, hv]) (hrest v' _ hrv) hinv hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v v' S S' hv hrv hinv hS
    dsimp only [liftStmt, TM2.stepAux]
    rw [hv]
    cases f v
    · exact ih₂ v v' S S' hv hrv hinv hS
    · exact ih₁ v v' S S' hv hrv hinv hS
  | goto f =>
    intro v v' S S' hv hrv hinv hS
    dsimp only [liftStmt, TM2.stepAux]
    exact ⟨by rw [hv], hv, hrv, hinv, hS⟩
  | halt =>
    intro v v' S S' hv hrv hinv hS
    dsimp only [liftStmt, TM2.stepAux]
    exact ⟨v', S', hv, hrv, hinv, hS, rfl⟩

private lemma iterate_bind_none {α : Type*} (f : α → Option α) (k : ℕ) :
    (flip bind f)^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma simulate_lifted_tm {tm : FinTM2} {K' : Type} [DecidableEq K']
    {Γ' : K' → Type} {Λ' σ' : Type}
    (step' : TM2.Cfg Γ' Λ' σ' → Option (TM2.Cfg Γ' Λ' σ'))
    (injK : tm.K → K') (hinjK : Function.Injective injK)
    (castΓ : ∀ k, tm.Γ k → Γ' (injK k)) (uncastΓ : ∀ k, Γ' (injK k) → tm.Γ k)
    (huncast : ∀ k a, uncastΓ k (castΓ k a) = a)
    (getS : σ' → tm.σ) (setS : σ' → tm.σ → σ') (restS : σ' → Prop)
    (hget : ∀ v s, getS (setS v s) = s) (hrest : ∀ v s, restS v → restS (setS v s))
    (injL : tm.Λ → Λ') (onHalt : TM2.Stmt Γ' Λ' σ')
    (invOther : (∀ j : K', List (Γ' j)) → Prop)
    (hinv_upd : ∀ (S' : ∀ j, List (Γ' j)) (k : tm.K) (l : List (Γ' (injK k))),
      invOther S' → invOther (Function.update S' (injK k) l))
    (hstep_lifted : ∀ (l : tm.Λ) (v' : σ') (S' : ∀ j, List (Γ' j)),
      step' ⟨some (injL l), v', S'⟩ =
        some (TM2.stepAux (liftStmt injK castΓ uncastΓ getS setS injL onHalt (tm.m l)) v' S'))
    (cEnd : tm.Cfg) (hcEnd : cEnd.l = none) :
    ∀ (steps : ℕ) (c : tm.Cfg) (v' : σ') (S' : ∀ j, List (Γ' j)),
      (flip bind tm.step)^[steps] (some c) = some cEnd →
      c.l.isSome = true →
      getS v' = c.var → restS v' → invOther S' →
      (∀ k, S' (injK k) = (c.stk k).map (castΓ k)) →
      ∃ (v'' : σ') (S'' : ∀ j, List (Γ' j)),
        getS v'' = cEnd.var ∧ restS v'' ∧ invOther S'' ∧
        (∀ k, S'' (injK k) = (cEnd.stk k).map (castΓ k)) ∧
        (flip bind step')^[steps] (some ⟨c.l.map injL, v', S'⟩) =
          some (TM2.stepAux onHalt v'' S'') := by
  intro steps
  induction steps with
  | zero =>
    intro c _ _ hiter hsome _ _ _ _
    simp only [Function.iterate_zero_apply, Option.some.injEq] at hiter
    rw [hiter, hcEnd] at hsome
    simp at hsome
  | succ n ih =>
    intro c v' S' hiter hsome hv hrv hinv hS
    cases hcl : c.l with
    | none => rw [hcl] at hsome; simp at hsome
    | some l =>
      rw [Function.iterate_succ_apply] at hiter
      have hsim := liftStmt_stepAux_sim injK hinjK castΓ uncastΓ huncast getS setS restS hget hrest
        injL onHalt invOther hinv_upd (tm.m l) c.var v' c.stk S' hv hrv hinv hS
      dsimp only at hsim
      set c1 : TM2.Cfg tm.Γ tm.Λ tm.σ := TM2.stepAux (tm.m l) c.var c.stk
      set c1' := TM2.stepAux (liftStmt injK castΓ uncastΓ getS setS injL onHalt (tm.m l)) v' S'
      have hcstep : tm.step c = some c1 := by
        rcases c with ⟨cl, cv, cstk⟩
        simp only at hcl
        subst hcl
        rfl
      change (flip bind tm.step)^[n] (tm.step c) = some cEnd at hiter
      rw [hcstep] at hiter
      cases hc1l : c1.l with
      | none =>
        have hn0 : n = 0 := by
          cases n with
          | zero => rfl
          | succ m =>
            have hiter' : (flip bind tm.step)^[m] (tm.step c1) = some cEnd := by
              have hstep_m : (flip bind tm.step)^[m + 1] (some c1) = (flip bind tm.step)^[m] (tm.step c1) :=
                Function.iterate_succ_apply (flip bind tm.step) m (some c1)
              exact hstep_m.symm.trans hiter
            have hnone : tm.step c1 = none := by
              rcases c1 with ⟨l1, v1, s1⟩
              simp only at hc1l
              subst hc1l
              rfl
            rw [hnone, iterate_bind_none] at hiter'
            simp at hiter'
        subst hn0
        have hc1eq : c1 = cEnd := by
          have h0 : some c1 = some cEnd := hiter
          exact Option.some.inj h0
        rw [hc1l] at hsim
        rcases hsim with ⟨v'', S'', hv'', hrv'', hinv'', hS'', hc1'eq⟩
        refine ⟨v'', S'', hc1eq ▸ hv'', hrv'', hinv'', fun k => hc1eq ▸ hS'' k, ?_⟩
        rw [Function.iterate_succ_apply, Function.iterate_zero_apply]
        change step' ⟨some (injL l), v', S'⟩ = some (TM2.stepAux onHalt v'' S'')
        rw [hstep_lifted, ← hc1'eq]
      | some l1 =>
        rw [hc1l] at hsim
        rcases hsim with ⟨hl1', hv1', hrv1', hinv1', hS1'⟩
        obtain ⟨v'', S'', hv'', hrv'', hinv'', hS'', hrec⟩ :=
          ih c1 c1'.var c1'.stk hiter (by simp [hc1l]) hv1' hrv1' hinv1' hS1'
        refine ⟨v'', S'', hv'', hrv'', hinv'', hS'', ?_⟩
        rw [Function.iterate_succ_apply]
        change (flip bind step')^[n] (step' ⟨some (injL l), v', S'⟩) = _
        rw [hstep_lifted]
        have hc1'cfg : c1' = ⟨c1.l.map injL, c1'.var, c1'.stk⟩ := by
          rcases c1' with ⟨l', v1', s1'⟩
          simp only at hl1'
          rw [hl1', hc1l]
          rfl
        rw [← hc1'cfg] at hrec
        exact hrec

private def constFalseStmt :
    Unit → TM2.Stmt (fun _ : Fin 2 => Bool) Unit (Option Bool)
  | () =>
    TM2.Stmt.pop 0 (fun _ o => o)
      (TM2.Stmt.branch Option.isSome
        (TM2.Stmt.goto (fun _ => ()))
        (TM2.Stmt.push 1 (fun _ => false) TM2.Stmt.halt))

private def constFalseTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := constFalseStmt

private def mkStk2 (s0 s1 : List Bool) : Fin 2 → List Bool
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1

private def mkCfg2 (l : Option Unit) (st : Option Bool) (s0 s1 : List Bool) : constFalseTM.Cfg :=
  ⟨l, st, mkStk2 s0 s1⟩

private lemma update_mkStk2_0 [DecidableEq (Fin 2)] (s0 s1 s0' : List Bool) :
    Function.update (mkStk2 s0 s1) 0 s0' = mkStk2 s0' s1 := by
  funext k; fin_cases k <;> simp [Function.update, mkStk2]

private lemma update_mkStk2_1 [DecidableEq (Fin 2)] (s0 s1 s1' : List Bool) :
    Function.update (mkStk2 s0 s1) 1 s1' = mkStk2 s0 s1' := by
  funext k; fin_cases k <;> simp [Function.update, mkStk2]

private def constFalse_drain (l : List Bool) (st : Option Bool) :
    StateTransition.EvalsToInTime constFalseTM.step
      (mkCfg2 (some ()) st l [])
      (some (mkCfg2 none none [] [false]))
      (l.length + 1) := by
  induction l generalizing st with
  | nil =>
    have hstep : constFalseTM.step (mkCfg2 (some ()) st [] []) =
        some (mkCfg2 none none [] [false]) := by
      change some (TM2.stepAux (constFalseStmt ()) st (mkStk2 [] [])) = _
      simp [constFalseStmt, TM2.stepAux, mkCfg2, mkStk2, update_mkStk2_0, update_mkStk2_1]
      rfl
    exact evalsToInTime_step hstep (StateTransition.EvalsToInTime.refl _ _)
  | cons b l ih =>
    have hstep : constFalseTM.step (mkCfg2 (some ()) st (b :: l) []) =
        some (mkCfg2 (some ()) (some b) l []) := by
      change some (TM2.stepAux (constFalseStmt ()) st (mkStk2 (b :: l) [])) = _
      simp [constFalseStmt, TM2.stepAux, mkCfg2, mkStk2, update_mkStk2_0]
      rfl
    simpa [List.length_cons] using evalsToInTime_step hstep (ih (some b))

private lemma initList_constFalseTM (s : List Bool) :
    initList constFalseTM s = mkCfg2 (some ()) none s [] := by
  unfold initList constFalseTM mkCfg2
  congr 1; funext k; fin_cases k <;> rfl

private lemma haltList_constFalseTM (out : List Bool) :
    haltList constFalseTM out = mkCfg2 none none [] out := by
  unfold haltList constFalseTM mkCfg2
  congr 1; funext k; fin_cases k <;> rfl

private lemma constFalse_outputsInTime {α : Type} [BitstringEncoding α] (a : α) :
    Nonempty (TM2OutputsInTime constFalseTM
      (List.map (Equiv.refl Bool).invFun (bitEncode a))
      (some (List.map (Equiv.refl Bool).invFun (bitEncode false)))
      ((Polynomial.X + Polynomial.C 1).eval (bitEncode a).length)) := by
  have hinit : initList constFalseTM (List.map (Equiv.refl Bool).invFun (bitEncode a)) =
      mkCfg2 (some ()) none (bitEncode a) [] :=
    (congrArg (initList constFalseTM) (List.map_id (bitEncode a))).trans (initList_constFalseTM _)
  have hhalt : Option.map (haltList constFalseTM)
      (some (List.map (Equiv.refl Bool).invFun (bitEncode false))) =
      some (mkCfg2 none none [] [false]) :=
    (congrArg (fun l => some (haltList constFalseTM l)) (List.map_id (bitEncode false))).trans
      (congrArg some (haltList_constFalseTM [false]))
  unfold TM2OutputsInTime
  rw [hinit, hhalt]
  exact ⟨by
    simpa [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] using
      constFalse_drain (bitEncode a) none⟩

private lemma isPolyTime_const_false {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun _ : α => false) :=
  ⟨{
    tm := constFalseTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun a => Classical.choice (constFalse_outputsInTime a)
  }⟩

private abbrev evalΓ (M : FinTM2) : Fin 2 ⊕ M.K → Type
  | Sum.inl _ => Bool
  | Sum.inr k => M.Γ k

private def evalSndStmt (r : List Bool) {Q : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime (bitEncode (α := List Bool × List Bool))
      (bitEncode (α := Bool)) Q) :
    Fin 2 ⊕ M.tm.Λ →
      TM2.Stmt (evalΓ M.tm) (Fin 2 ⊕ M.tm.Λ) (M.tm.σ × Option Bool)
  | Sum.inl ⟨0, _⟩ =>
    TM2.Stmt.pop (Sum.inl 0) (fun st o => (st.1, o))
      (TM2.Stmt.branch (fun st => st.2.isSome)
        (TM2.Stmt.push (Sum.inl 1) (fun st => st.2.getD false)
          (TM2.Stmt.goto (fun _ => Sum.inl 0)))
        (pushList (Sum.inr M.tm.k₀)
          ((false :: bitEncode r).map M.inputAlphabet.invFun)
          (TM2.Stmt.goto (fun _ => Sum.inl 1))))
  | Sum.inl ⟨1, _⟩ =>
    TM2.Stmt.pop (Sum.inl 1) (fun st o => (st.1, o))
      (TM2.Stmt.branch (fun st => st.2.isSome)
        (TM2.Stmt.push (Sum.inr M.tm.k₀) (fun st => M.inputAlphabet.invFun (st.2.getD false))
          (TM2.Stmt.push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.invFun true)
            (TM2.Stmt.goto (fun _ => Sum.inl 1))))
        (TM2.Stmt.load (fun _ => (M.tm.initialState, none))
          (TM2.Stmt.goto (fun _ => Sum.inr M.tm.main))))
  | Sum.inr l =>
    liftStmt Sum.inr (fun _ a => a) (fun _ a => a)
      Prod.fst (fun st s => (s, st.2)) Sum.inr TM2.Stmt.halt (M.tm.m l)

private def evalSndTM (r : List Bool) {Q : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime (bitEncode (α := List Bool × List Bool))
      (bitEncode (α := Bool)) Q) : FinTM2 where
  K := Fin 2 ⊕ M.tm.K
  kDecidableEq := @instDecidableEqSum _ _ (instDecidableEqFin 2) M.tm.kDecidableEq
  kFin := @instFintypeSum _ _ inferInstance M.tm.kFin
  k₀ := Sum.inl 0
  k₁ := Sum.inr M.tm.k₁
  Γ := evalΓ M.tm
  Λ := Fin 2 ⊕ M.tm.Λ
  main := Sum.inl 0
  ΛFin := @instFintypeSum _ _ inferInstance M.tm.ΛFin
  σ := M.tm.σ × Option Bool
  initialState := (M.tm.initialState, none)
  σFin := @instFintypeProd _ _ M.tm.σFin inferInstance
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := evalSndStmt r M

private def mkEvalStk {M : FinTM2} (s0 s1 : List Bool) (sm : ∀ k : M.K, List (M.Γ k)) :
    ∀ k : Fin 2 ⊕ M.K, List (evalΓ M k)
  | Sum.inl ⟨0, _⟩ => s0
  | Sum.inl ⟨1, _⟩ => s1
  | Sum.inr k => sm k

private lemma mkEvalStk_0 {M : FinTM2} (s0 s1 : List Bool) (sm : ∀ k : M.K, List (M.Γ k)) :
    mkEvalStk s0 s1 sm (Sum.inl 0) = s0 := rfl

private lemma mkEvalStk_1 {M : FinTM2} (s0 s1 : List Bool) (sm : ∀ k : M.K, List (M.Γ k)) :
    mkEvalStk s0 s1 sm (Sum.inl 1) = s1 := rfl

private lemma mkEvalStk_inr {M : FinTM2} (s0 s1 : List Bool) (sm : ∀ k : M.K, List (M.Γ k))
    (k : M.K) : mkEvalStk s0 s1 sm (Sum.inr k) = sm k := rfl

private def mkEvalCfg (r : List Bool) {Q : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime (bitEncode (α := List Bool × List Bool))
      (bitEncode (α := Bool)) Q)
    (l : Option (Fin 2 ⊕ M.tm.Λ)) (st : M.tm.σ × Option Bool)
    (s0 s1 : List Bool) (sm : ∀ k : M.tm.K, List (M.tm.Γ k)) : (evalSndTM r M).Cfg :=
  ⟨l, st, mkEvalStk s0 s1 sm⟩

private lemma evalSnd_phase0 (r : List Bool) {Q : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime (bitEncode (α := List Bool × List Bool))
      (bitEncode (α := Bool)) Q)
    (s0 s1 : List Bool) (st : M.tm.σ × Option Bool) :
    ∃ st',
      Nonempty (StateTransition.EvalsToInTime (evalSndTM r M).step
        (mkEvalCfg r M (some (Sum.inl 0)) st s0 s1 (fun _ => []))
        (some (mkEvalCfg r M (some (Sum.inl 1)) st' [] (s0.reverse ++ s1)
          (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
            (fun _ => []) M.tm.k₀ ((false :: bitEncode r).map M.inputAlphabet.invFun))))
        (s0.length + 1)) := by
  induction s0 generalizing s1 st with
  | nil =>
    refine ⟨(st.1, none), ⟨?_⟩⟩
    have hstep : (evalSndTM r M).step (mkEvalCfg r M (some (Sum.inl 0)) st [] s1 (fun _ => [])) =
        some (mkEvalCfg r M (some (Sum.inl 1)) (st.1, none) [] s1
          (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
            (fun _ => []) M.tm.k₀ ((false :: bitEncode r).map M.inputAlphabet.invFun))) := by
      change some (@TM2.stepAux (Fin 2 ⊕ M.tm.K) (evalΓ M.tm) (Fin 2 ⊕ M.tm.Λ) (M.tm.σ × Option Bool)
        (@instDecidableEqSum _ _ (instDecidableEqFin 2) M.tm.kDecidableEq)
        (evalSndStmt r M (Sum.inl ⟨0, by decide⟩)) st (mkEvalStk [] s1 (fun _ => []))) = _
      simp only [evalSndStmt, TM2.stepAux, mkEvalCfg, mkEvalStk_0, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      rw [stepAux_pushList]
      simp only [TM2.stepAux]
      congr 1; congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> simp [Function.update, mkEvalStk]
      | inr k =>
        by_cases hk : k = M.tm.k₀
        · subst hk; simp [Function.update, mkEvalStk]
        · simp [Function.update, hk, mkEvalStk]
    simpa using evalsToInTime_step hstep (StateTransition.EvalsToInTime.refl _ _)
  | cons b l ih =>
    have hstep : (evalSndTM r M).step (mkEvalCfg r M (some (Sum.inl 0)) st (b :: l) s1 (fun _ => [])) =
        some (mkEvalCfg r M (some (Sum.inl 0)) (st.1, some b) l (b :: s1) (fun _ => [])) := by
      change some (@TM2.stepAux (Fin 2 ⊕ M.tm.K) (evalΓ M.tm) (Fin 2 ⊕ M.tm.Λ) (M.tm.σ × Option Bool) (evalSndTM r M).kDecidableEq
        (evalSndStmt r M (Sum.inl ⟨0, by decide⟩)) st (mkEvalStk (b :: l) s1 (fun _ => []))) = _
      simp only [evalSndStmt, TM2.stepAux, mkEvalCfg, mkEvalStk_0, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some]
      congr 1; congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> simp [Function.update, mkEvalStk]
      | inr k => simp [Function.update, mkEvalStk]
    obtain ⟨st', ⟨hrest⟩⟩ := ih (b :: s1) (st.1, some b)
    refine ⟨st', ⟨?_⟩⟩
    simpa [List.reverse_cons, List.append_assoc, List.length_cons] using evalsToInTime_step hstep hrest

private def delimitPrefix : List Bool → List Bool
  | [] => []
  | b :: l => true :: b :: delimitPrefix l

private lemma delimit_eq_prefix_append (l : List Bool) :
    delimit l = delimitPrefix l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, delimitPrefix, ih]

private lemma delimitPrefix_append (l1 l2 : List Bool) :
    delimitPrefix (l1 ++ l2) = delimitPrefix l1 ++ delimitPrefix l2 := by
  induction l1 with
  | nil => rfl
  | cons b l ih => simp [delimitPrefix, ih]

private lemma evalSnd_phase1 (r : List Bool) {Q : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime (bitEncode (α := List Bool × List Bool))
      (bitEncode (α := Bool)) Q)
    (acc : List Bool) (tail : List Bool) (st : M.tm.σ × Option Bool) :
    Nonempty (StateTransition.EvalsToInTime (evalSndTM r M).step
      (mkEvalCfg r M (some (Sum.inl 1)) st [] acc
        (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
          (fun _ => []) M.tm.k₀ (tail.map M.inputAlphabet.invFun)))
      (some (mkEvalCfg r M (some (Sum.inr M.tm.main)) (M.tm.initialState, none) [] []
        (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
          (fun _ => []) M.tm.k₀ ((delimitPrefix acc.reverse ++ tail).map M.inputAlphabet.invFun))))
      (acc.length + 1)) := by
  induction acc generalizing tail st with
  | nil =>
    have hstep : (evalSndTM r M).step
        (mkEvalCfg r M (some (Sum.inl 1)) st [] []
          (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
            (fun _ => []) M.tm.k₀ (tail.map M.inputAlphabet.invFun))) =
        some (mkEvalCfg r M (some (Sum.inr M.tm.main)) (M.tm.initialState, none) [] []
          (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
            (fun _ => []) M.tm.k₀ (tail.map M.inputAlphabet.invFun))) := by
      change some (@TM2.stepAux (Fin 2 ⊕ M.tm.K) (evalΓ M.tm) (Fin 2 ⊕ M.tm.Λ) (M.tm.σ × Option Bool) (evalSndTM r M).kDecidableEq
        (evalSndStmt r M (Sum.inl ⟨1, by decide⟩)) st _) = _
      simp only [evalSndStmt, TM2.stepAux, mkEvalCfg, mkEvalStk_1, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 1; congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> simp [Function.update, mkEvalStk]
      | inr k => simp [Function.update, mkEvalStk]
    exact ⟨by simpa [delimitPrefix] using evalsToInTime_step hstep (StateTransition.EvalsToInTime.refl _ _)⟩
  | cons b acc ih =>
    have hstep : (evalSndTM r M).step
        (mkEvalCfg r M (some (Sum.inl 1)) st [] (b :: acc)
          (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
            (fun _ => []) M.tm.k₀ (tail.map M.inputAlphabet.invFun))) =
        some (mkEvalCfg r M (some (Sum.inl 1)) (st.1, some b) [] acc
          (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
            (fun _ => []) M.tm.k₀ ((true :: b :: tail).map M.inputAlphabet.invFun))) := by
      change some (@TM2.stepAux (Fin 2 ⊕ M.tm.K) (evalΓ M.tm) (Fin 2 ⊕ M.tm.Λ) (M.tm.σ × Option Bool) (evalSndTM r M).kDecidableEq
        (evalSndStmt r M (Sum.inl ⟨1, by decide⟩)) st _) = _
      simp only [evalSndStmt, TM2.stepAux, mkEvalCfg, mkEvalStk_1, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some]
      congr 1; congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> simp [Function.update, mkEvalStk]
      | inr k =>
        by_cases hk : k = M.tm.k₀
        · subst hk; simp [Function.update, mkEvalStk]
        · simp [Function.update, hk, mkEvalStk]
    obtain ⟨hrest⟩ := ih (true :: b :: tail) (st.1, some b)
    refine ⟨?_⟩
    have hcomb := evalsToInTime_step hstep hrest
    have hcat : delimitPrefix acc.reverse ++ (true :: b :: tail) =
        delimitPrefix (b :: acc).reverse ++ tail := by
      rw [List.reverse_cons, delimitPrefix_append]
      simp [delimitPrefix, List.append_assoc]
    simpa [hcat, List.length_cons] using hcomb

private lemma initList_stk_eq_update (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    (initList tm l).stk =
      @Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq (fun _ => []) tm.k₀ l := by
  funext k
  unfold initList Function.update
  dsimp only
  by_cases hk : k = tm.k₀
  · subst hk; rfl
  · rw [dif_neg hk, dif_neg hk]

private lemma haltList_stk_eq_update (tm : FinTM2) (l : List (tm.Γ tm.k₁)) :
    (haltList tm l).stk =
      @Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq (fun _ => []) tm.k₁ l := by
  funext k
  unfold haltList Function.update
  dsimp only
  by_cases hk : k = tm.k₁
  · subst hk; rfl
  · rw [dif_neg hk, dif_neg hk]

private lemma isPolyTime_eval_snd (r : List Bool) {Q : List Bool × List Bool → Bool}
    (hQ : IsPolyTime Q) : IsPolyTime (fun z : List Bool => Q (z, r)) := by
  obtain ⟨M⟩ := hQ
  let P : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 2 +
      M.time.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C (1 + (bitEncode r).length))
  have hout : ∀ z : List Bool,
      Nonempty (TM2OutputsInTime (evalSndTM r M)
        (List.map (Equiv.refl Bool).invFun (bitEncode z))
        (some (List.map M.outputAlphabet.invFun (bitEncode (Q (z, r)))))
        (P.eval (bitEncode z).length)) := by
    intro z
    have hinit : initList (evalSndTM r M) (List.map (Equiv.refl Bool).invFun (bitEncode z)) =
        mkEvalCfg r M (some (Sum.inl 0)) (M.tm.initialState, none) (bitEncode z) [] (fun _ => []) := by
      refine (congrArg (initList (evalSndTM r M)) (List.map_id (bitEncode z))).trans ?_
      unfold initList evalSndTM mkEvalCfg
      congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> rfl
      | inr k => rfl
    have hhalt : Option.map (haltList (evalSndTM r M))
        (some (List.map M.outputAlphabet.invFun (bitEncode (Q (z, r))))) =
        some (mkEvalCfg r M none (M.tm.initialState, none) [] []
          (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (Q (z, r))))).stk) := by
      rw [Option.map_some]
      congr 1; unfold haltList evalSndTM mkEvalCfg
      congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> rfl
      | inr k =>
        change (if h : Sum.inr k = (Sum.inr M.tm.k₁ : Fin 2 ⊕ M.tm.K) then _ else []) =
          (if h : k = M.tm.k₁ then _ else [])
        by_cases hk : k = M.tm.k₁
        · subst hk; simp
        · have hne : (Sum.inr k : Fin 2 ⊕ M.tm.K) ≠ Sum.inr M.tm.k₁ := fun h => hk (Sum.inr.inj h)
          rw [dif_neg hne, dif_neg hk]
    unfold TM2OutputsInTime
    rw [hinit, hhalt]
    obtain ⟨st1, ⟨h0⟩⟩ := evalSnd_phase0 r M (bitEncode z) [] (M.tm.initialState, none)
    have h0' : StateTransition.EvalsToInTime (evalSndTM r M).step
        (mkEvalCfg r M (some (Sum.inl 0)) (M.tm.initialState, none) (bitEncode z) [] (fun _ => []))
        (some (mkEvalCfg r M (some (Sum.inl 1)) st1 [] (bitEncode z).reverse
          (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
            (fun _ => []) M.tm.k₀ ((false :: bitEncode r).map M.inputAlphabet.invFun))))
        ((bitEncode z).length + 1) := by
      simpa using h0
    obtain ⟨h1⟩ := evalSnd_phase1 r M (bitEncode z).reverse (false :: bitEncode r) st1
    have hdel : delimitPrefix (bitEncode z).reverse.reverse ++ (false :: bitEncode r) =
        bitEncode (z, r) := by
      rw [List.reverse_reverse]
      change delimitPrefix (bitEncode z) ++ ([false] ++ bitEncode r) =
        delimit (bitEncode z) ++ bitEncode r
      rw [← List.append_assoc, ← delimit_eq_prefix_append]
    have h1' : StateTransition.EvalsToInTime (evalSndTM r M).step
        (mkEvalCfg r M (some (Sum.inl 1)) st1 [] (bitEncode z).reverse
          (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) M.tm.kDecidableEq
            (fun _ => []) M.tm.k₀ ((false :: bitEncode r).map M.inputAlphabet.invFun)))
        (some (mkEvalCfg r M (some (Sum.inr M.tm.main)) (M.tm.initialState, none) [] []
          (initList M.tm ((bitEncode (z, r)).map M.inputAlphabet.invFun)).stk))
        ((bitEncode z).length + 1) := by
      rw [initList_stk_eq_update]
      have h1'' := h1
      rw [hdel, List.length_reverse] at h1''
      exact h1''
    have hM := M.outputsFun (z, r)
    have hsim := @simulate_lifted_tm M.tm (Fin 2 ⊕ M.tm.K)
      (evalSndTM r M).kDecidableEq (evalSndTM r M).Γ (evalSndTM r M).Λ (evalSndTM r M).σ
      (evalSndTM r M).step
      Sum.inr Sum.inr_injective (fun _ a => a) (fun _ a => a) (fun _ _ => rfl)
      Prod.fst (fun st s => (s, st.2)) (fun st => st.2 = none) (fun _ _ => rfl) (fun _ _ h => h)
      Sum.inr TM2.Stmt.halt (fun S' => S' (Sum.inl 0) = [] ∧ S' (Sum.inl 1) = [])
      (fun S' k l h =>
        ⟨by simp only [Function.update]; exact h.1,
         by simp only [Function.update]; exact h.2⟩)
      (fun _ _ _ => rfl)
      (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (Q (z, r))))) rfl
      hM.steps (initList M.tm ((bitEncode (z, r)).map M.inputAlphabet.invFun))
      (M.tm.initialState, none)
      (mkEvalStk [] [] (initList M.tm ((bitEncode (z, r)).map M.inputAlphabet.invFun)).stk)
      hM.evals_in_steps rfl rfl rfl ⟨rfl, rfl⟩
      (fun k => (List.map_id _).symm)
    rcases hsim with ⟨v'', S'', hv'', hrv'', hinv'', hS'', hrun⟩
    have hv''eq : v'' = (M.tm.initialState, none) := by
      rcases v'' with ⟨a, b⟩
      simp only at hv'' hrv''
      exact Prod.ext hv'' hrv''
    have hS''eq : S'' = mkEvalStk [] []
        (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (Q (z, r))))).stk := by
      funext k
      cases k with
      | inl i =>
        fin_cases i
        · exact hinv''.1
        · exact hinv''.2
      | inr k =>
        exact (hS'' k).trans (List.map_id _)
    have h2 : StateTransition.EvalsToInTime (evalSndTM r M).step
        (mkEvalCfg r M (some (Sum.inr M.tm.main)) (M.tm.initialState, none) [] []
          (initList M.tm ((bitEncode (z, r)).map M.inputAlphabet.invFun)).stk)
        (some (mkEvalCfg r M none (M.tm.initialState, none) [] []
          (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (Q (z, r))))).stk))
        (M.time.eval (bitEncode (z, r)).length) := by
      refine ⟨⟨hM.steps, ?_⟩, hM.steps_le_m⟩
      have hrun' : (flip bind (evalSndTM r M).step)^[hM.steps]
          (some (mkEvalCfg r M (some (Sum.inr M.tm.main)) (M.tm.initialState, none) [] []
            (initList M.tm ((bitEncode (z, r)).map M.inputAlphabet.invFun)).stk)) =
          some ⟨none, v'', S''⟩ := hrun
      rw [hv''eq, hS''eq] at hrun'
      exact hrun'
    have h01 := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h0' h1'
    have h012 := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h01 h2
    refine ⟨evalsToInTime_mono h012 ?_⟩
    have hlen : (bitEncode (z, r)).length = 2 * (bitEncode z).length + (1 + (bitEncode r).length) := by
      have hp : bitEncode (z, r) = delimit (bitEncode z) ++ bitEncode r := rfl
      rw [hp, List.length_append, length_delimit]
      omega
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_comp, hlen]
    omega
  exact ⟨{
    tm := evalSndTM r M
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := M.outputAlphabet
    time := P
    outputsFun := fun z => Classical.choice (hout z)
  }⟩

private abbrev orΓ (Mf Mg : FinTM2) : Fin 4 ⊕ Mf.K ⊕ Mg.K → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl k) => Mf.Γ k
  | Sum.inr (Sum.inr k) => Mg.Γ k

private def orStmt {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (Mf : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) f)
    (Mg : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) g) :
    Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ →
      TM2.Stmt (orΓ Mf.tm Mg.tm)
        (Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ) (Mf.tm.σ × Mg.tm.σ × Option Bool)
  | Sum.inl ⟨0, _⟩ =>
    TM2.Stmt.pop (Sum.inl 0) (fun st o => (st.1, st.2.1, o))
      (TM2.Stmt.branch (fun st => st.2.2.isSome)
        (TM2.Stmt.push (Sum.inl 3) (fun st => st.2.2.getD false)
          (TM2.Stmt.goto (fun _ => Sum.inl 0)))
        (TM2.Stmt.goto (fun _ => Sum.inl 1)))
  | Sum.inl ⟨1, _⟩ =>
    TM2.Stmt.pop (Sum.inl 3) (fun st o => (st.1, st.2.1, o))
      (TM2.Stmt.branch (fun st => st.2.2.isSome)
        (TM2.Stmt.push (Sum.inl 2) (fun st => st.2.2.getD false)
          (TM2.Stmt.push (Sum.inr (Sum.inl Mf.tm.k₀))
            (fun st => Mf.inputAlphabet.invFun (st.2.2.getD false))
            (TM2.Stmt.goto (fun _ => Sum.inl 1))))
        (TM2.Stmt.load (fun _ => (Mf.tm.initialState, Mg.tm.initialState, none))
          (TM2.Stmt.goto (fun _ => Sum.inr (Sum.inl Mf.tm.main)))))
  | Sum.inl ⟨2, _⟩ =>
    TM2.Stmt.pop (Sum.inr (Sum.inl Mf.tm.k₁))
      (fun st o => (st.1, st.2.1, o.map Mf.outputAlphabet.toFun))
      (TM2.Stmt.branch (fun st => st.2.2 == some true)
        (TM2.Stmt.push (Sum.inl 1) (fun _ => true) (TM2.Stmt.goto (fun _ => Sum.inl 3)))
        (TM2.Stmt.goto (fun _ => Sum.inl 4)))
  | Sum.inl ⟨3, _⟩ =>
    TM2.Stmt.pop (Sum.inl 2) (fun _ o => (Mf.tm.initialState, Mg.tm.initialState, o))
      (TM2.Stmt.branch (fun st => st.2.2.isSome)
        (TM2.Stmt.goto (fun _ => Sum.inl 3))
        TM2.Stmt.halt)
  | Sum.inl ⟨4, _⟩ =>
    TM2.Stmt.pop (Sum.inl 2) (fun st o => (st.1, st.2.1, o))
      (TM2.Stmt.branch (fun st => st.2.2.isSome)
        (TM2.Stmt.push (Sum.inl 3) (fun st => st.2.2.getD false)
          (TM2.Stmt.goto (fun _ => Sum.inl 4)))
        (TM2.Stmt.goto (fun _ => Sum.inl 5)))
  | Sum.inl ⟨5, _⟩ =>
    TM2.Stmt.pop (Sum.inl 3) (fun st o => (st.1, st.2.1, o))
      (TM2.Stmt.branch (fun st => st.2.2.isSome)
        (TM2.Stmt.push (Sum.inr (Sum.inr Mg.tm.k₀))
          (fun st => Mg.inputAlphabet.invFun (st.2.2.getD false))
          (TM2.Stmt.goto (fun _ => Sum.inl 5)))
        (TM2.Stmt.load (fun _ => (Mf.tm.initialState, Mg.tm.initialState, none))
          (TM2.Stmt.goto (fun _ => Sum.inr (Sum.inr Mg.tm.main)))))
  | Sum.inl ⟨6, _⟩ =>
    TM2.Stmt.pop (Sum.inr (Sum.inr Mg.tm.k₁))
      (fun _ o => (Mf.tm.initialState, Mg.tm.initialState, o.map Mg.outputAlphabet.toFun))
      (TM2.Stmt.push (Sum.inl 1) (fun st => st.2.2.getD false)
        (TM2.Stmt.load (fun _ => (Mf.tm.initialState, Mg.tm.initialState, none))
          TM2.Stmt.halt))
  | Sum.inr (Sum.inl l) =>
    liftStmt (fun k => Sum.inr (Sum.inl k)) (fun _ a => a) (fun _ a => a)
      Prod.fst (fun st s => (s, st.2.1, st.2.2))
      (fun l => Sum.inr (Sum.inl l)) (TM2.Stmt.goto (fun _ => Sum.inl 2)) (Mf.tm.m l)
  | Sum.inr (Sum.inr l) =>
    liftStmt (fun k => Sum.inr (Sum.inr k)) (fun _ a => a) (fun _ a => a)
      (fun st => st.2.1) (fun st s => (st.1, s, st.2.2))
      (fun l => Sum.inr (Sum.inr l)) (TM2.Stmt.goto (fun _ => Sum.inl 6)) (Mg.tm.m l)

private def orTM {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (Mf : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) f)
    (Mg : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) g) : FinTM2 where
  K := Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K
  kDecidableEq :=
    @instDecidableEqSum _ _ (instDecidableEqFin 4)
      (@instDecidableEqSum _ _ Mf.tm.kDecidableEq Mg.tm.kDecidableEq)
  kFin := @instFintypeSum _ _ inferInstance (@instFintypeSum _ _ Mf.tm.kFin Mg.tm.kFin)
  k₀ := Sum.inl 0
  k₁ := Sum.inl 1
  Γ := orΓ Mf.tm Mg.tm
  Λ := Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ
  main := Sum.inl 0
  ΛFin := @instFintypeSum _ _ inferInstance (@instFintypeSum _ _ Mf.tm.ΛFin Mg.tm.ΛFin)
  σ := Mf.tm.σ × Mg.tm.σ × Option Bool
  initialState := (Mf.tm.initialState, Mg.tm.initialState, none)
  σFin := @instFintypeProd _ _ Mf.tm.σFin (@instFintypeProd _ _ Mg.tm.σFin inferInstance)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := orStmt Mf Mg

private def mkOrStk {Mf Mg : FinTM2} (s0 s1 s2 s3 : List Bool)
    (sf : ∀ k : Mf.K, List (Mf.Γ k)) (sg : ∀ k : Mg.K, List (Mg.Γ k)) :
    ∀ k : Fin 4 ⊕ Mf.K ⊕ Mg.K, List (orΓ Mf Mg k)
  | Sum.inl ⟨0, _⟩ => s0
  | Sum.inl ⟨1, _⟩ => s1
  | Sum.inl ⟨2, _⟩ => s2
  | Sum.inl ⟨3, _⟩ => s3
  | Sum.inr (Sum.inl k) => sf k
  | Sum.inr (Sum.inr k) => sg k

private lemma mkOrStk_0 {Mf Mg : FinTM2} (s0 s1 s2 s3 : List Bool)
    (sf : ∀ k : Mf.K, List (Mf.Γ k)) (sg : ∀ k : Mg.K, List (Mg.Γ k)) :
    mkOrStk s0 s1 s2 s3 sf sg (Sum.inl 0) = s0 := rfl

private lemma mkOrStk_1 {Mf Mg : FinTM2} (s0 s1 s2 s3 : List Bool)
    (sf : ∀ k : Mf.K, List (Mf.Γ k)) (sg : ∀ k : Mg.K, List (Mg.Γ k)) :
    mkOrStk s0 s1 s2 s3 sf sg (Sum.inl 1) = s1 := rfl

private lemma mkOrStk_2 {Mf Mg : FinTM2} (s0 s1 s2 s3 : List Bool)
    (sf : ∀ k : Mf.K, List (Mf.Γ k)) (sg : ∀ k : Mg.K, List (Mg.Γ k)) :
    mkOrStk s0 s1 s2 s3 sf sg (Sum.inl 2) = s2 := rfl

private lemma mkOrStk_3 {Mf Mg : FinTM2} (s0 s1 s2 s3 : List Bool)
    (sf : ∀ k : Mf.K, List (Mf.Γ k)) (sg : ∀ k : Mg.K, List (Mg.Γ k)) :
    mkOrStk s0 s1 s2 s3 sf sg (Sum.inl 3) = s3 := rfl

private lemma mkOrStk_f {Mf Mg : FinTM2} (s0 s1 s2 s3 : List Bool)
    (sf : ∀ k : Mf.K, List (Mf.Γ k)) (sg : ∀ k : Mg.K, List (Mg.Γ k)) (k : Mf.K) :
    mkOrStk s0 s1 s2 s3 sf sg (Sum.inr (Sum.inl k)) = sf k := rfl

private lemma mkOrStk_g {Mf Mg : FinTM2} (s0 s1 s2 s3 : List Bool)
    (sf : ∀ k : Mf.K, List (Mf.Γ k)) (sg : ∀ k : Mg.K, List (Mg.Γ k)) (k : Mg.K) :
    mkOrStk s0 s1 s2 s3 sf sg (Sum.inr (Sum.inr k)) = sg k := rfl

private def mkOrCfg {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (Mf : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) f)
    (Mg : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) g)
    (l : Option (Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ)) (st : Mf.tm.σ × Mg.tm.σ × Option Bool)
    (s0 s1 s2 s3 : List Bool)
    (sf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k)) (sg : ∀ k : Mg.tm.K, List (Mg.tm.Γ k)) :
    (orTM Mf Mg).Cfg :=
  ⟨l, st, mkOrStk s0 s1 s2 s3 sf sg⟩

private lemma orTM_phase0 {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (Mf : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) f)
    (Mg : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) g)
    (s0 s3 : List Bool) (st : Mf.tm.σ × Mg.tm.σ × Option Bool) :
    ∃ st',
      Nonempty (StateTransition.EvalsToInTime (orTM Mf Mg).step
        (mkOrCfg Mf Mg (some (Sum.inl 0)) st s0 [] [] s3 (fun _ => []) (fun _ => []))
        (some (mkOrCfg Mf Mg (some (Sum.inl 1)) st' [] [] [] (s0.reverse ++ s3) (fun _ => []) (fun _ => [])))
        (s0.length + 1)) := by
  induction s0 generalizing s3 st with
  | nil =>
    refine ⟨(st.1, st.2.1, none), ⟨?_⟩⟩
    have hstep : (orTM Mf Mg).step (mkOrCfg Mf Mg (some (Sum.inl 0)) st [] [] [] s3 (fun _ => []) (fun _ => [])) =
        some (mkOrCfg Mf Mg (some (Sum.inl 1)) (st.1, st.2.1, none) [] [] [] s3 (fun _ => []) (fun _ => [])) := by
      change some (@TM2.stepAux (Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K) (orΓ Mf.tm Mg.tm) (Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ) (Mf.tm.σ × Mg.tm.σ × Option Bool) (orTM Mf Mg).kDecidableEq
        (orStmt Mf Mg (Sum.inl ⟨0, by decide⟩)) st _) = _
      simp only [orStmt, TM2.stepAux, mkOrCfg, mkOrStk_0, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 1; congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> simp [Function.update, mkOrStk]
      | inr k => cases k <;> simp [Function.update, mkOrStk]
    simpa using evalsToInTime_step hstep (StateTransition.EvalsToInTime.refl _ _)
  | cons b l ih =>
    have hstep : (orTM Mf Mg).step (mkOrCfg Mf Mg (some (Sum.inl 0)) st (b :: l) [] [] s3 (fun _ => []) (fun _ => [])) =
        some (mkOrCfg Mf Mg (some (Sum.inl 0)) (st.1, st.2.1, some b) l [] [] (b :: s3) (fun _ => []) (fun _ => [])) := by
      change some (@TM2.stepAux (Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K) (orΓ Mf.tm Mg.tm) (Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ) (Mf.tm.σ × Mg.tm.σ × Option Bool) (orTM Mf Mg).kDecidableEq
        (orStmt Mf Mg (Sum.inl ⟨0, by decide⟩)) st _) = _
      simp only [orStmt, TM2.stepAux, mkOrCfg, mkOrStk_0, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some]
      congr 1; congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> simp [Function.update, mkOrStk]
      | inr k => cases k <;> simp [Function.update, mkOrStk]
    obtain ⟨st', ⟨hrest⟩⟩ := ih (b :: s3) (st.1, st.2.1, some b)
    refine ⟨st', ⟨?_⟩⟩
    simpa [List.reverse_cons, List.append_assoc, List.length_cons] using evalsToInTime_step hstep hrest

private lemma orTM_phase1 {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (Mf : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) f)
    (Mg : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) g)
    (s3 s2 : List Bool) (st : Mf.tm.σ × Mg.tm.σ × Option Bool) :
    Nonempty (StateTransition.EvalsToInTime (orTM Mf Mg).step
      (mkOrCfg Mf Mg (some (Sum.inl 1)) st [] [] s2 s3
        (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          (fun _ => []) Mf.tm.k₀ (s2.map Mf.inputAlphabet.invFun)) (fun _ => []))
      (some (mkOrCfg Mf Mg (some (Sum.inr (Sum.inl Mf.tm.main))) (Mf.tm.initialState, Mg.tm.initialState, none)
        [] [] (s3.reverse ++ s2) []
        (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          (fun _ => []) Mf.tm.k₀ ((s3.reverse ++ s2).map Mf.inputAlphabet.invFun)) (fun _ => [])))
      (s3.length + 1)) := by
  induction s3 generalizing s2 st with
  | nil =>
    have hstep : (orTM Mf Mg).step
        (mkOrCfg Mf Mg (some (Sum.inl 1)) st [] [] s2 []
          (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
            (fun _ => []) Mf.tm.k₀ (s2.map Mf.inputAlphabet.invFun)) (fun _ => [])) =
        some (mkOrCfg Mf Mg (some (Sum.inr (Sum.inl Mf.tm.main))) (Mf.tm.initialState, Mg.tm.initialState, none)
          [] [] s2 []
          (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
            (fun _ => []) Mf.tm.k₀ (s2.map Mf.inputAlphabet.invFun)) (fun _ => [])) := by
      change some (@TM2.stepAux (Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K) (orΓ Mf.tm Mg.tm) (Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ) (Mf.tm.σ × Mg.tm.σ × Option Bool) (orTM Mf Mg).kDecidableEq
        (orStmt Mf Mg (Sum.inl ⟨1, by decide⟩)) st _) = _
      simp only [orStmt, TM2.stepAux, mkOrCfg, mkOrStk_3, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 1; congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> simp [Function.update, mkOrStk]
      | inr k => cases k <;> simp [Function.update, mkOrStk]
    exact ⟨by simpa using evalsToInTime_step hstep (StateTransition.EvalsToInTime.refl _ _)⟩
  | cons b l ih =>
    have hstep : (orTM Mf Mg).step
        (mkOrCfg Mf Mg (some (Sum.inl 1)) st [] [] s2 (b :: l)
          (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
            (fun _ => []) Mf.tm.k₀ (s2.map Mf.inputAlphabet.invFun)) (fun _ => [])) =
        some (mkOrCfg Mf Mg (some (Sum.inl 1)) (st.1, st.2.1, some b) [] [] (b :: s2) l
          (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
            (fun _ => []) Mf.tm.k₀ ((b :: s2).map Mf.inputAlphabet.invFun)) (fun _ => [])) := by
      change some (@TM2.stepAux (Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K) (orΓ Mf.tm Mg.tm) (Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ) (Mf.tm.σ × Mg.tm.σ × Option Bool) (orTM Mf Mg).kDecidableEq
        (orStmt Mf Mg (Sum.inl ⟨1, by decide⟩)) st _) = _
      simp only [orStmt, TM2.stepAux, mkOrCfg, mkOrStk_3, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some]
      congr 1; congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> simp [Function.update, mkOrStk]
      | inr k =>
        cases k with
        | inl kf =>
          by_cases hk : kf = Mf.tm.k₀
          · subst hk; simp [Function.update, mkOrStk]
          · simp [Function.update, hk, mkOrStk]
        | inr kg => simp [Function.update, mkOrStk]
    obtain ⟨hrest⟩ := ih (b :: s2) (st.1, st.2.1, some b)
    exact ⟨by simpa [List.reverse_cons, List.append_assoc, List.length_cons] using evalsToInTime_step hstep hrest⟩

private lemma orTM_phase3 {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (Mf : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) f)
    (Mg : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) g)
    (s2 : List Bool) (st : Mf.tm.σ × Mg.tm.σ × Option Bool) :
    Nonempty (StateTransition.EvalsToInTime (orTM Mf Mg).step
      (mkOrCfg Mf Mg (some (Sum.inl 3)) st [] [true] s2 [] (fun _ => []) (fun _ => []))
      (some (mkOrCfg Mf Mg none (Mf.tm.initialState, Mg.tm.initialState, none)
        [] [true] [] [] (fun _ => []) (fun _ => [])))
      (s2.length + 1)) := by
  induction s2 generalizing st with
  | nil =>
    have hstep : (orTM Mf Mg).step (mkOrCfg Mf Mg (some (Sum.inl 3)) st [] [true] [] [] (fun _ => []) (fun _ => [])) =
        some (mkOrCfg Mf Mg none (Mf.tm.initialState, Mg.tm.initialState, none)
          [] [true] [] [] (fun _ => []) (fun _ => [])) := by
      change some (@TM2.stepAux (Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K) (orΓ Mf.tm Mg.tm) (Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ) (Mf.tm.σ × Mg.tm.σ × Option Bool) (orTM Mf Mg).kDecidableEq
        (orStmt Mf Mg (Sum.inl ⟨3, by decide⟩)) st _) = _
      simp only [orStmt, TM2.stepAux, mkOrCfg, mkOrStk_2, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 1; congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> simp [Function.update, mkOrStk]
      | inr k => cases k <;> simp [Function.update, mkOrStk]
    exact ⟨evalsToInTime_step hstep (StateTransition.EvalsToInTime.refl _ _)⟩
  | cons b l ih =>
    have hstep : (orTM Mf Mg).step (mkOrCfg Mf Mg (some (Sum.inl 3)) st [] [true] (b :: l) [] (fun _ => []) (fun _ => [])) =
        some (mkOrCfg Mf Mg (some (Sum.inl 3)) (Mf.tm.initialState, Mg.tm.initialState, some b)
          [] [true] l [] (fun _ => []) (fun _ => [])) := by
      change some (@TM2.stepAux (Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K) (orΓ Mf.tm Mg.tm) (Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ) (Mf.tm.σ × Mg.tm.σ × Option Bool) (orTM Mf Mg).kDecidableEq
        (orStmt Mf Mg (Sum.inl ⟨3, by decide⟩)) st _) = _
      simp only [orStmt, TM2.stepAux, mkOrCfg, mkOrStk_2, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true]
      congr 1; congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> simp [Function.update, mkOrStk]
      | inr k => cases k <;> simp [Function.update, mkOrStk]
    obtain ⟨hrest⟩ := ih (Mf.tm.initialState, Mg.tm.initialState, some b)
    exact ⟨by simpa [List.length_cons] using evalsToInTime_step hstep hrest⟩

private lemma orTM_phase4 {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (Mf : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) f)
    (Mg : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) g)
    (s2 s3 : List Bool) (st : Mf.tm.σ × Mg.tm.σ × Option Bool) :
    ∃ st',
      Nonempty (StateTransition.EvalsToInTime (orTM Mf Mg).step
        (mkOrCfg Mf Mg (some (Sum.inl 4)) st [] [] s2 s3 (fun _ => []) (fun _ => []))
        (some (mkOrCfg Mf Mg (some (Sum.inl 5)) st' [] [] [] (s2.reverse ++ s3) (fun _ => []) (fun _ => [])))
        (s2.length + 1)) := by
  induction s2 generalizing s3 st with
  | nil =>
    refine ⟨(st.1, st.2.1, none), ⟨?_⟩⟩
    have hstep : (orTM Mf Mg).step (mkOrCfg Mf Mg (some (Sum.inl 4)) st [] [] [] s3 (fun _ => []) (fun _ => [])) =
        some (mkOrCfg Mf Mg (some (Sum.inl 5)) (st.1, st.2.1, none) [] [] [] s3 (fun _ => []) (fun _ => [])) := by
      change some (@TM2.stepAux (Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K) (orΓ Mf.tm Mg.tm) (Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ) (Mf.tm.σ × Mg.tm.σ × Option Bool) (orTM Mf Mg).kDecidableEq
        (orStmt Mf Mg (Sum.inl ⟨4, by decide⟩)) st _) = _
      simp only [orStmt, TM2.stepAux, mkOrCfg, mkOrStk_2, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 1; congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> simp [Function.update, mkOrStk]
      | inr k => cases k <;> simp [Function.update, mkOrStk]
    simpa using evalsToInTime_step hstep (StateTransition.EvalsToInTime.refl _ _)
  | cons b l ih =>
    have hstep : (orTM Mf Mg).step (mkOrCfg Mf Mg (some (Sum.inl 4)) st [] [] (b :: l) s3 (fun _ => []) (fun _ => [])) =
        some (mkOrCfg Mf Mg (some (Sum.inl 4)) (st.1, st.2.1, some b) [] [] l (b :: s3) (fun _ => []) (fun _ => [])) := by
      change some (@TM2.stepAux (Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K) (orΓ Mf.tm Mg.tm) (Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ) (Mf.tm.σ × Mg.tm.σ × Option Bool) (orTM Mf Mg).kDecidableEq
        (orStmt Mf Mg (Sum.inl ⟨4, by decide⟩)) st _) = _
      simp only [orStmt, TM2.stepAux, mkOrCfg, mkOrStk_2, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some]
      congr 1; congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> simp [Function.update, mkOrStk]
      | inr k => cases k <;> simp [Function.update, mkOrStk]
    obtain ⟨st', ⟨hrest⟩⟩ := ih (b :: s3) (st.1, st.2.1, some b)
    refine ⟨st', ⟨?_⟩⟩
    simpa [List.reverse_cons, List.append_assoc, List.length_cons] using evalsToInTime_step hstep hrest

private lemma orTM_phase5 {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (Mf : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) f)
    (Mg : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := Bool)) g)
    (s3 acc : List Bool) (st : Mf.tm.σ × Mg.tm.σ × Option Bool) :
    Nonempty (StateTransition.EvalsToInTime (orTM Mf Mg).step
      (mkOrCfg Mf Mg (some (Sum.inl 5)) st [] [] [] s3 (fun _ => [])
        (@Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq
          (fun _ => []) Mg.tm.k₀ (acc.map Mg.inputAlphabet.invFun)))
      (some (mkOrCfg Mf Mg (some (Sum.inr (Sum.inr Mg.tm.main))) (Mf.tm.initialState, Mg.tm.initialState, none)
        [] [] [] [] (fun _ => [])
        (@Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq
          (fun _ => []) Mg.tm.k₀ ((s3.reverse ++ acc).map Mg.inputAlphabet.invFun))))
      (s3.length + 1)) := by
  induction s3 generalizing acc st with
  | nil =>
    have hstep : (orTM Mf Mg).step
        (mkOrCfg Mf Mg (some (Sum.inl 5)) st [] [] [] [] (fun _ => [])
          (@Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq
            (fun _ => []) Mg.tm.k₀ (acc.map Mg.inputAlphabet.invFun))) =
        some (mkOrCfg Mf Mg (some (Sum.inr (Sum.inr Mg.tm.main))) (Mf.tm.initialState, Mg.tm.initialState, none)
          [] [] [] [] (fun _ => [])
          (@Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq
            (fun _ => []) Mg.tm.k₀ (acc.map Mg.inputAlphabet.invFun))) := by
      change some (@TM2.stepAux (Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K) (orΓ Mf.tm Mg.tm) (Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ) (Mf.tm.σ × Mg.tm.σ × Option Bool) (orTM Mf Mg).kDecidableEq
        (orStmt Mf Mg (Sum.inl ⟨5, by decide⟩)) st _) = _
      simp only [orStmt, TM2.stepAux, mkOrCfg, mkOrStk_3, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 1; congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> simp [Function.update, mkOrStk]
      | inr k => cases k <;> simp [Function.update, mkOrStk]
    exact ⟨by simpa using evalsToInTime_step hstep (StateTransition.EvalsToInTime.refl _ _)⟩
  | cons b l ih =>
    have hstep : (orTM Mf Mg).step
        (mkOrCfg Mf Mg (some (Sum.inl 5)) st [] [] [] (b :: l) (fun _ => [])
          (@Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq
            (fun _ => []) Mg.tm.k₀ (acc.map Mg.inputAlphabet.invFun))) =
        some (mkOrCfg Mf Mg (some (Sum.inl 5)) (st.1, st.2.1, some b) [] [] [] l (fun _ => [])
          (@Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq
            (fun _ => []) Mg.tm.k₀ ((b :: acc).map Mg.inputAlphabet.invFun))) := by
      change some (@TM2.stepAux (Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K) (orΓ Mf.tm Mg.tm) (Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ) (Mf.tm.σ × Mg.tm.σ × Option Bool) (orTM Mf Mg).kDecidableEq
        (orStmt Mf Mg (Sum.inl ⟨5, by decide⟩)) st _) = _
      simp only [orStmt, TM2.stepAux, mkOrCfg, mkOrStk_3, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some]
      congr 1; congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> simp [Function.update, mkOrStk]
      | inr k =>
        cases k with
        | inl kf => simp [Function.update, mkOrStk]
        | inr kg =>
          by_cases hk : kg = Mg.tm.k₀
          · subst hk; simp [Function.update, mkOrStk]
          · simp [Function.update, hk, mkOrStk]
    obtain ⟨hrest⟩ := ih (b :: acc) (st.1, st.2.1, some b)
    exact ⟨by simpa [List.reverse_cons, List.append_assoc, List.length_cons] using evalsToInTime_step hstep hrest⟩

private lemma update_empty_eq_empty {K : Type} [DecidableEq K] {Γ : K → Type} (k₀ : K) :
    Function.update (fun k : K => ([] : List (Γ k))) k₀ [] = (fun _ => []) := by
  funext k
  by_cases hk : k = k₀
  · subst hk; simp [Function.update]
  · simp [Function.update, hk]

private lemma isPolyTime_or {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun a : α => f a || g a) := by
  obtain ⟨Mf⟩ := hf
  obtain ⟨Mg⟩ := hg
  let P : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 10 + Mf.time + Mg.time
  have hout : ∀ a : α,
      Nonempty (TM2OutputsInTime (orTM Mf Mg)
        (List.map (Equiv.refl Bool).invFun (bitEncode a))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode (f a || g a))))
        (P.eval (bitEncode a).length)) := by
    intro a
    set s := bitEncode a
    have hinit : initList (orTM Mf Mg) (List.map (Equiv.refl Bool).invFun s) =
        mkOrCfg Mf Mg (some (Sum.inl 0)) (Mf.tm.initialState, Mg.tm.initialState, none)
          s [] [] [] (fun _ => []) (fun _ => []) := by
      refine (congrArg (initList (orTM Mf Mg)) (List.map_id s)).trans ?_
      unfold initList orTM mkOrCfg
      congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> rfl
      | inr k => cases k <;> rfl
    have hhalt : Option.map (haltList (orTM Mf Mg))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode (f a || g a)))) =
        some (mkOrCfg Mf Mg none (Mf.tm.initialState, Mg.tm.initialState, none)
          [] [f a || g a] [] [] (fun _ => []) (fun _ => [])) := by
      refine (congrArg (fun l => some (haltList (orTM Mf Mg) l)) (List.map_id (bitEncode (f a || g a)))).trans ?_
      congr 1; unfold haltList orTM mkOrCfg
      congr 1; funext k
      cases k with
      | inl i => fin_cases i <;> rfl
      | inr k => cases k <;> rfl
    unfold TM2OutputsInTime
    rw [hinit, hhalt]
    obtain ⟨st1, ⟨h0⟩⟩ := orTM_phase0 Mf Mg s [] (Mf.tm.initialState, Mg.tm.initialState, none)
    have h0' : StateTransition.EvalsToInTime (orTM Mf Mg).step
        (mkOrCfg Mf Mg (some (Sum.inl 0)) (Mf.tm.initialState, Mg.tm.initialState, none)
          s [] [] [] (fun _ => []) (fun _ => []))
        (some (mkOrCfg Mf Mg (some (Sum.inl 1)) st1 [] [] [] s.reverse (fun _ => []) (fun _ => [])))
        (s.length + 1) := by
      simpa using h0
    obtain ⟨h1⟩ := orTM_phase1 Mf Mg s.reverse [] st1
    have h1' : StateTransition.EvalsToInTime (orTM Mf Mg).step
        (mkOrCfg Mf Mg (some (Sum.inl 1)) st1 [] [] [] s.reverse (fun _ => []) (fun _ => []))
        (some (mkOrCfg Mf Mg (some (Sum.inr (Sum.inl Mf.tm.main))) (Mf.tm.initialState, Mg.tm.initialState, none)
          [] [] s [] (initList Mf.tm (s.map Mf.inputAlphabet.invFun)).stk (fun _ => [])))
        (s.length + 1) := by
      rw [initList_stk_eq_update]
      have hemp : @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          (fun _ => []) Mf.tm.k₀ (([] : List Bool).map Mf.inputAlphabet.invFun) = (fun _ => []) :=
        @update_empty_eq_empty Mf.tm.K Mf.tm.kDecidableEq Mf.tm.Γ Mf.tm.k₀
      simpa [hemp] using h1
    have hMf := Mf.outputsFun a
    have hsimF := @simulate_lifted_tm Mf.tm (Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K)
      (orTM Mf Mg).kDecidableEq (orTM Mf Mg).Γ (orTM Mf Mg).Λ (orTM Mf Mg).σ
      (orTM Mf Mg).step
      (fun k => Sum.inr (Sum.inl k)) (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
      (fun _ x => x) (fun _ x => x) (fun _ _ => rfl)
      Prod.fst (fun st x => (x, st.2.1, st.2.2)) (fun st => st.2.1 = Mg.tm.initialState ∧ st.2.2 = none)
      (fun _ _ => rfl) (fun _ _ h => h)
      (fun l => Sum.inr (Sum.inl l)) (TM2.Stmt.goto (fun _ => Sum.inl 2))
      (fun S' => S' (Sum.inl 0) = [] ∧ S' (Sum.inl 1) = [] ∧ S' (Sum.inl 2) = s ∧ S' (Sum.inl 3) = [] ∧
        ∀ kg, S' (Sum.inr (Sum.inr kg)) = [])
      (fun S' k l h =>
        ⟨by simp only [Function.update]; exact h.1,
         by simp only [Function.update]; exact h.2.1,
         by simp only [Function.update]; exact h.2.2.1,
         by simp only [Function.update]; exact h.2.2.2.1,
         fun kg => by simp only [Function.update]; exact h.2.2.2.2 kg⟩)
      (fun _ _ _ => rfl)
      (haltList Mf.tm (List.map Mf.outputAlphabet.invFun (bitEncode (f a)))) rfl
      hMf.steps (initList Mf.tm (s.map Mf.inputAlphabet.invFun))
      (Mf.tm.initialState, Mg.tm.initialState, none)
      (mkOrStk [] [] s [] (initList Mf.tm (s.map Mf.inputAlphabet.invFun)).stk (fun _ => []))
      hMf.evals_in_steps rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
      (fun k => (List.map_id _).symm)
    rcases hsimF with ⟨vf'', Sf'', hvf'', hrvf'', hinvf'', hSf'', hrunF⟩
    have hSf''eq : Sf'' = mkOrStk [] [] s []
        (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          (fun _ => []) Mf.tm.k₁ [Mf.outputAlphabet.invFun (f a)])
        (fun _ => []) := by
      funext k
      cases k with
      | inl i =>
        fin_cases i
        · exact hinvf''.1
        · exact hinvf''.2.1
        · exact hinvf''.2.2.1
        · exact hinvf''.2.2.2.1
      | inr k =>
        cases k with
        | inl kf =>
          have h1k := (hSf'' kf).trans (List.map_id _)
          rw [haltList_stk_eq_update] at h1k
          exact h1k
        | inr kg => exact hinvf''.2.2.2.2 kg
    have h2 : StateTransition.EvalsToInTime (orTM Mf Mg).step
        (mkOrCfg Mf Mg (some (Sum.inr (Sum.inl Mf.tm.main))) (Mf.tm.initialState, Mg.tm.initialState, none)
          [] [] s [] (initList Mf.tm (s.map Mf.inputAlphabet.invFun)).stk (fun _ => []))
        (some (mkOrCfg Mf Mg (some (Sum.inl 2)) vf'' [] [] s []
          (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
            (fun _ => []) Mf.tm.k₁ [Mf.outputAlphabet.invFun (f a)])
          (fun _ => [])))
        (Mf.time.eval s.length) := by
      refine ⟨⟨hMf.steps, ?_⟩, hMf.steps_le_m⟩
      have hrunF' : (flip bind (orTM Mf Mg).step)^[hMf.steps]
          (some (mkOrCfg Mf Mg (some (Sum.inr (Sum.inl Mf.tm.main))) (Mf.tm.initialState, Mg.tm.initialState, none)
            [] [] s [] (initList Mf.tm (s.map Mf.inputAlphabet.invFun)).stk (fun _ => []))) =
          some ⟨some (Sum.inl 2), vf'', Sf''⟩ := hrunF
      rw [hSf''eq] at hrunF'
      exact hrunF'
    have h012 := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
      (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h0' h1') h2
    cases hfa : f a with
    | true =>
      have hstep2 : (orTM Mf Mg).step
          (mkOrCfg Mf Mg (some (Sum.inl 2)) vf'' [] [] s []
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
              (fun _ => []) Mf.tm.k₁ [Mf.outputAlphabet.invFun true])
            (fun _ => [])) =
          some (mkOrCfg Mf Mg (some (Sum.inl 3)) (vf''.1, vf''.2.1, some true)
            [] [true] s [] (fun _ => []) (fun _ => [])) := by
        change some (@TM2.stepAux (Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K) (orΓ Mf.tm Mg.tm) (Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ) (Mf.tm.σ × Mg.tm.σ × Option Bool) (orTM Mf Mg).kDecidableEq
          (orStmt Mf Mg (Sum.inl ⟨2, by decide⟩)) vf'' _) = _
        simp [orStmt, TM2.stepAux, mkOrCfg, mkOrStk_f]
        congr 1; congr 1; funext k
        cases k with
        | inl i => fin_cases i <;> simp [Function.update, mkOrStk]
        | inr k =>
          cases k with
          | inl kf =>
            by_cases hk : kf = Mf.tm.k₁
            · subst hk; simp [Function.update, mkOrStk]
            · simp [Function.update, hk, mkOrStk]
          | inr kg => simp [Function.update, mkOrStk]
      obtain ⟨h3⟩ := orTM_phase3 Mf Mg s (vf''.1, vf''.2.1, some true)
      have h23 := evalsToInTime_step hstep2 h3
      have htot := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ (by simpa [hfa] using h012) h23
      refine ⟨evalsToInTime_mono (by simpa [hfa] using htot) ?_⟩
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    | false =>
      have hstep2 : (orTM Mf Mg).step
          (mkOrCfg Mf Mg (some (Sum.inl 2)) vf'' [] [] s []
            (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
              (fun _ => []) Mf.tm.k₁ [Mf.outputAlphabet.invFun false])
            (fun _ => [])) =
          some (mkOrCfg Mf Mg (some (Sum.inl 4)) (vf''.1, vf''.2.1, some false)
            [] [] s [] (fun _ => []) (fun _ => [])) := by
        change some (@TM2.stepAux (Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K) (orΓ Mf.tm Mg.tm) (Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ) (Mf.tm.σ × Mg.tm.σ × Option Bool) (orTM Mf Mg).kDecidableEq
          (orStmt Mf Mg (Sum.inl ⟨2, by decide⟩)) vf'' _) = _
        simp [orStmt, TM2.stepAux, mkOrCfg, mkOrStk_f]
        congr 1; congr 1; funext k
        cases k with
        | inl i => fin_cases i <;> simp [Function.update, mkOrStk]
        | inr k =>
          cases k with
          | inl kf =>
            by_cases hk : kf = Mf.tm.k₁
            · subst hk; simp [Function.update, mkOrStk]
            · simp [Function.update, hk, mkOrStk]
          | inr kg => simp [Function.update, mkOrStk]
      obtain ⟨st4, ⟨h4⟩⟩ := orTM_phase4 Mf Mg s [] (vf''.1, vf''.2.1, some false)
      have h4' : StateTransition.EvalsToInTime (orTM Mf Mg).step
          (mkOrCfg Mf Mg (some (Sum.inl 4)) (vf''.1, vf''.2.1, some false)
            [] [] s [] (fun _ => []) (fun _ => []))
          (some (mkOrCfg Mf Mg (some (Sum.inl 5)) st4 [] [] [] s.reverse (fun _ => []) (fun _ => [])))
          (s.length + 1) := by
        simpa using h4
      obtain ⟨h5⟩ := orTM_phase5 Mf Mg s.reverse [] st4
      have hempG0 : @Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq
          (fun _ => []) Mg.tm.k₀ (([] : List Bool).map Mg.inputAlphabet.invFun) = (fun _ => []) :=
        @update_empty_eq_empty Mg.tm.K Mg.tm.kDecidableEq Mg.tm.Γ Mg.tm.k₀
      have h5' : StateTransition.EvalsToInTime (orTM Mf Mg).step
          (mkOrCfg Mf Mg (some (Sum.inl 5)) st4 [] [] [] s.reverse (fun _ => []) (fun _ => []))
          (some (mkOrCfg Mf Mg (some (Sum.inr (Sum.inr Mg.tm.main))) (Mf.tm.initialState, Mg.tm.initialState, none)
            [] [] [] [] (fun _ => []) (initList Mg.tm (s.map Mg.inputAlphabet.invFun)).stk))
          (s.length + 1) := by
        rw [initList_stk_eq_update]
        simpa [hempG0] using h5
      have hMg := Mg.outputsFun a
      have hsimG := @simulate_lifted_tm Mg.tm (Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K)
        (orTM Mf Mg).kDecidableEq (orTM Mf Mg).Γ (orTM Mf Mg).Λ (orTM Mf Mg).σ
        (orTM Mf Mg).step
        (fun k => Sum.inr (Sum.inr k)) (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))
        (fun _ x => x) (fun _ x => x) (fun _ _ => rfl)
        (fun st => st.2.1) (fun st x => (st.1, x, st.2.2))
        (fun st => st.1 = Mf.tm.initialState ∧ st.2.2 = none)
        (fun _ _ => rfl) (fun _ _ h => h)
        (fun l => Sum.inr (Sum.inr l)) (TM2.Stmt.goto (fun _ => Sum.inl 6))
        (fun S' => S' (Sum.inl 0) = [] ∧ S' (Sum.inl 1) = [] ∧ S' (Sum.inl 2) = [] ∧ S' (Sum.inl 3) = [] ∧
          ∀ kf, S' (Sum.inr (Sum.inl kf)) = [])
        (fun S' k l h =>
          ⟨by simp only [Function.update]; exact h.1,
           by simp only [Function.update]; exact h.2.1,
           by simp only [Function.update]; exact h.2.2.1,
           by simp only [Function.update]; exact h.2.2.2.1,
           fun kf => by simp only [Function.update]; exact h.2.2.2.2 kf⟩)
        (fun _ _ _ => rfl)
        (haltList Mg.tm (List.map Mg.outputAlphabet.invFun (bitEncode (g a)))) rfl
        hMg.steps (initList Mg.tm (s.map Mg.inputAlphabet.invFun))
        (Mf.tm.initialState, Mg.tm.initialState, none)
        (mkOrStk [] [] [] [] (fun _ => []) (initList Mg.tm (s.map Mg.inputAlphabet.invFun)).stk)
        hMg.evals_in_steps rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
        (fun k => (List.map_id _).symm)
      rcases hsimG with ⟨vg'', Sg'', hvg'', hrvg'', hinvg'', hSg'', hrunG⟩
      have hSg''eq : Sg'' = mkOrStk [] [] [] [] (fun _ => [])
          (@Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq
            (fun _ => []) Mg.tm.k₁ [Mg.outputAlphabet.invFun (g a)]) := by
        funext k
        cases k with
        | inl i =>
          fin_cases i
          · exact hinvg''.1
          · exact hinvg''.2.1
          · exact hinvg''.2.2.1
          · exact hinvg''.2.2.2.1
        | inr k =>
          cases k with
          | inl kf => exact hinvg''.2.2.2.2 kf
          | inr kg =>
            have h1k := (hSg'' kg).trans (List.map_id _)
            rw [haltList_stk_eq_update] at h1k
            exact h1k
      have h6a : StateTransition.EvalsToInTime (orTM Mf Mg).step
          (mkOrCfg Mf Mg (some (Sum.inr (Sum.inr Mg.tm.main))) (Mf.tm.initialState, Mg.tm.initialState, none)
            [] [] [] [] (fun _ => []) (initList Mg.tm (s.map Mg.inputAlphabet.invFun)).stk)
          (some (mkOrCfg Mf Mg (some (Sum.inl 6)) vg'' [] [] [] [] (fun _ => [])
            (@Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq
              (fun _ => []) Mg.tm.k₁ [Mg.outputAlphabet.invFun (g a)])))
          (Mg.time.eval s.length) := by
        refine ⟨⟨hMg.steps, ?_⟩, hMg.steps_le_m⟩
        have hrunG' : (flip bind (orTM Mf Mg).step)^[hMg.steps]
            (some (mkOrCfg Mf Mg (some (Sum.inr (Sum.inr Mg.tm.main))) (Mf.tm.initialState, Mg.tm.initialState, none)
              [] [] [] [] (fun _ => []) (initList Mg.tm (s.map Mg.inputAlphabet.invFun)).stk)) =
            some ⟨some (Sum.inl 6), vg'', Sg''⟩ := hrunG
        rw [hSg''eq] at hrunG'
        exact hrunG'
      have hstep6 : (orTM Mf Mg).step
          (mkOrCfg Mf Mg (some (Sum.inl 6)) vg'' [] [] [] [] (fun _ => [])
            (@Function.update Mg.tm.K (fun k => List (Mg.tm.Γ k)) Mg.tm.kDecidableEq
              (fun _ => []) Mg.tm.k₁ [Mg.outputAlphabet.invFun (g a)])) =
          some (mkOrCfg Mf Mg none (Mf.tm.initialState, Mg.tm.initialState, none)
            [] [g a] [] [] (fun _ => []) (fun _ => [])) := by
        change some (@TM2.stepAux (Fin 4 ⊕ Mf.tm.K ⊕ Mg.tm.K) (orΓ Mf.tm Mg.tm) (Fin 7 ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ) (Mf.tm.σ × Mg.tm.σ × Option Bool) (orTM Mf Mg).kDecidableEq
          (orStmt Mf Mg (Sum.inl ⟨6, by decide⟩)) vg'' _) = _
        simp [orStmt, TM2.stepAux, mkOrCfg, mkOrStk_g]
        congr 1; congr 1; funext k
        cases k with
        | inl i => fin_cases i <;> simp [Function.update, mkOrStk]
        | inr k =>
          cases k with
          | inl kf => simp [Function.update, mkOrStk]
          | inr kg =>
            by_cases hk : kg = Mg.tm.k₁
            · subst hk; simp [Function.update, mkOrStk]
            · simp [Function.update, hk, mkOrStk]
      have h6b := evalsToInTime_step hstep6 (StateTransition.EvalsToInTime.refl _ _)
      have h24 := evalsToInTime_step hstep2 h4'
      have h245 := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h24 h5'
      have h2456 := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h245
        (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h6a h6b)
      have htot := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ (by simpa [hfa] using h012) h2456
      refine ⟨evalsToInTime_mono (by simpa [hfa] using htot) ?_⟩
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  exact ⟨{
    tm := orTM Mf Mg
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := P
    outputsFun := fun a => Classical.choice (hout a)
  }⟩

private def allBitstrings : ℕ → List (List Bool)
  | 0 => [[]]
  | c + 1 => (allBitstrings c).map (false :: ·) ++ (allBitstrings c).map (true :: ·)

private lemma mem_allBitstrings_of_length {c : ℕ} :
    ∀ {r : List Bool}, r.length = c → r ∈ allBitstrings c := by
  induction c with
  | zero =>
    intro r hr
    cases r with
    | nil => simp [allBitstrings]
    | cons _ _ => simp at hr
  | succ c ih =>
    intro r hr
    cases r with
    | nil => simp at hr
    | cons b t =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
      have ht := ih hr
      cases b
      · exact List.mem_append_left _ (List.mem_map_of_mem ht)
      · exact List.mem_append_right _ (List.mem_map_of_mem ht)

private lemma length_of_mem_allBitstrings {c : ℕ} :
    ∀ {r : List Bool}, r ∈ allBitstrings c → r.length = c := by
  induction c with
  | zero =>
    intro r hr
    simp only [allBitstrings, List.mem_singleton] at hr
    rw [hr]; rfl
  | succ c ih =>
    intro r hr
    simp only [allBitstrings, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp [ih ht]

private def boolNotEquiv : Bool ≃ Bool where
  toFun := (!·)
  invFun := (!·)
  left_inv := fun b => by cases b <;> rfl
  right_inv := fun b => by cases b <;> rfl

private lemma isPolyTime_not {α : Type} [BitstringEncoding α] {f : α → Bool}
    (hf : IsPolyTime f) : IsPolyTime (fun a : α => !(f a)) := by
  obtain ⟨M⟩ := hf
  exact ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet.trans boolNotEquiv
    time := M.time
    outputsFun := fun a => by
      have h := M.outputsFun a
      have heq : List.map (M.outputAlphabet.trans boolNotEquiv).invFun (instBool.encode (!(f a))) =
          List.map M.outputAlphabet.invFun (instBool.encode (f a)) := by
        cases f a <;> rfl
      rw [heq]
      exact h
  }⟩

private lemma isPolyTime_const_true {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun _ : α => true) :=
  isPolyTime_not (isPolyTime_const_false (α := α))

private lemma isPolyTime_and {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun a : α => f a && g a) := by
  have h := isPolyTime_not (isPolyTime_or (isPolyTime_not hf) (isPolyTime_not hg))
  have heq : (fun a : α => !((!(f a)) || (!(g a)))) = (fun a : α => f a && g a) := by
    funext a
    cases f a <;> cases g a <;> rfl
  rwa [heq] at h

private def thresholdFun (R : List Bool × List Bool → Bool) :
    ℕ → List (List Bool) → List Bool → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | k + 1, r :: rest, x =>
    (R (x, r) && thresholdFun R k rest x) || thresholdFun R (k + 1) rest x

private lemma isPolyTime_threshold {R : List Bool × List Bool → Bool} (hR : IsPolyTime R) :
    ∀ (rs : List (List Bool)) (k : ℕ), IsPolyTime (thresholdFun R k rs)
  | [], 0 => isPolyTime_const_true
  | [], _ + 1 => isPolyTime_const_false
  | _ :: _, 0 => isPolyTime_const_true
  | r :: rest, k + 1 =>
    isPolyTime_or
      (isPolyTime_and (isPolyTime_eval_snd r hR) (isPolyTime_threshold hR rest k))
      (isPolyTime_threshold hR rest (k + 1))

private lemma thresholdFun_eq_true_iff (R : List Bool × List Bool → Bool) :
    ∀ (rs : List (List Bool)) (k : ℕ) (x : List Bool),
      thresholdFun R k rs x = true ↔ k ≤ (rs.filter (fun r => R (x, r))).length
  | [], 0, _ => by simp [thresholdFun]
  | [], k + 1, _ => by simp [thresholdFun]
  | _ :: _, 0, _ => by simp [thresholdFun]
  | r :: rest, k + 1, x => by
    have ihk := thresholdFun_eq_true_iff R rest k x
    have ihk1 := thresholdFun_eq_true_iff R rest (k + 1) x
    simp only [thresholdFun, List.filter_cons]
    cases hRx : R (x, r) with
    | true =>
      simp only [ite_true, Bool.true_and, Bool.or_eq_true, ihk, ihk1, List.length_cons]
      omega
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.false_and, Bool.false_or, ihk1]

private lemma allBitstrings_filter_length :
    ∀ (c : ℕ) (f : List Bool → Bool),
      ((allBitstrings c).filter f).length =
        (Finset.univ.filter fun r : Fin c → Bool => f (List.ofFn r) = true).card
  | 0, f => by
    simp only [allBitstrings, List.filter_cons, List.filter_nil]
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact Fin.elim0 i
    rw [huniv, Finset.filter_singleton]
    cases hf : f [] with
    | true => simp [List.ofFn_zero, hf]
    | false => simp [List.ofFn_zero, hf]
  | c + 1, f => by
    have ihF := allBitstrings_filter_length c (fun t => f (false :: t))
    have ihT := allBitstrings_filter_length c (fun t => f (true :: t))
    simp only [allBitstrings, List.filter_append, List.length_append, List.filter_map,
      List.length_map, Function.comp_def, ihF, ihT]
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (c + 1) => Bool))
      (fun r => if f (List.ofFn r) = true then 1 else 0)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro r _
      simp [Fin.consEquiv, List.ofFn_succ]
    · apply Finset.sum_congr rfl
      intro r _
      simp [Fin.consEquiv, List.ofFn_succ]

private lemma bpp_const_degree_zero_mem_P (S : DecisionProblem) (p : Polynomial ℕ)
    (R : List Bool × List Bool → Bool) (hdeg : p.natDegree = 0) (hR : IsPolyTime R)
    (hacc : ∀ x, (2 : ℚ) / 3 ≤
      ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
        R (x, List.ofFn r) = S x).card : ℚ) / 2 ^ p.eval x.length) :
    S ∈ ComplexityTheory.P := by
  have hp_eq : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  set c : ℕ := p.coeff 0
  have heval : ∀ n : ℕ, p.eval n = c := fun n => by rw [hp_eq, Polynomial.eval_C]
  have hpoly : IsPolyTime (thresholdFun R (2 ^ c / 2 + 1) (allBitstrings c)) :=
    isPolyTime_threshold hR (allBitstrings c) (2 ^ c / 2 + 1)
  have heq : thresholdFun R (2 ^ c / 2 + 1) (allBitstrings c) = S := by
    funext x
    have hx := hacc x
    rw [heval x.length] at hx
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ c := by positivity
    have hpow_nat : 0 < 2 ^ c := Nat.two_pow_pos c
    have hmul : (2 : ℚ) * (2 : ℚ) ^ c ≤
        3 * ((Finset.univ.filter fun r : Fin c → Bool => R (x, List.ofFn r) = S x).card : ℚ) := by
      have h1 := (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hpow_pos).mp hx
      linarith
    have hnat : 2 * 2 ^ c ≤
        3 * (Finset.univ.filter fun r : Fin c → Bool => R (x, List.ofFn r) = S x).card := by
      exact_mod_cast hmul
    have hlen : ((allBitstrings c).filter (fun r => R (x, r))).length =
        (Finset.univ.filter fun r : Fin c → Bool => R (x, List.ofFn r) = true).card :=
      allBitstrings_filter_length c (fun r => R (x, r))
    cases hSx : S x with
    | true =>
      rw [hSx] at hnat
      have hge : 2 ^ c / 2 + 1 ≤
          ((allBitstrings c).filter (fun r => R (x, r))).length := by
        rw [hlen]; omega
      exact (thresholdFun_eq_true_iff R (allBitstrings c) (2 ^ c / 2 + 1) x).mpr hge
    | false =>
      rw [hSx] at hnat
      have hsum :
          (Finset.univ.filter fun r : Fin c → Bool => R (x, List.ofFn r) = true).card +
          (Finset.univ.filter fun r : Fin c → Bool => R (x, List.ofFn r) = false).card = 2 ^ c := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin c → Bool)))
          (p := fun r : Fin c → Bool => R (x, List.ofFn r) = true)
        have hneg : (Finset.univ.filter fun r : Fin c → Bool => ¬ R (x, List.ofFn r) = true) =
            (Finset.univ.filter fun r : Fin c → Bool => R (x, List.ofFn r) = false) := by
          ext r; simp
        rw [hneg] at hpart
        simpa [Fintype.card_fin] using hpart
      have hlt : ((allBitstrings c).filter (fun r => R (x, r))).length < 2 ^ c / 2 + 1 := by
        rw [hlen]; omega
      cases hval : thresholdFun R (2 ^ c / 2 + 1) (allBitstrings c) x with
      | false => rfl
      | true =>
        have hge := (thresholdFun_eq_true_iff R (allBitstrings c) (2 ^ c / 2 + 1) x).mp hval
        omega
  change IsPolyTime S
  rw [← heq]
  exact hpoly

/-- Linear-randomness BPP separation of non-P NP pairs (`p.natDegree = 1`). -/
def H1 : Prop :=
  ∀ A B : ComplexityTheory.DecisionProblem,
    A ∈ ComplexityTheory.NP → B ∈ ComplexityTheory.NP →
    A ∉ ComplexityTheory.P → B ∉ ComplexityTheory.P →
    (∃ (S : ComplexityTheory.DecisionProblem) (p : Polynomial ℕ)
        (R : List Bool × List Bool → Bool),
      p.natDegree = 1 ∧ ComplexityTheory.IsPolyTime R ∧
      (∀ x, (2 : ℚ) / 3 ≤
        ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
          R (x, List.ofFn r) = S x).card : ℚ) / 2 ^ p.eval x.length) ∧
      (∀ x, A x = true → S x = true) ∧ (∀ x, B x = true → S x = false)) →
    ∃ D ∈ ComplexityTheory.P,
      (∀ x, A x = true → D x = true) ∧ ∀ x, B x = true → D x = false

/-- Quadratic-randomness BPP separation of non-P NP pairs (`p.natDegree = 2`). -/
def H2 : Prop :=
  ∀ A B : ComplexityTheory.DecisionProblem,
    A ∈ ComplexityTheory.NP → B ∈ ComplexityTheory.NP →
    A ∉ ComplexityTheory.P → B ∉ ComplexityTheory.P →
    (∃ (S : ComplexityTheory.DecisionProblem) (p : Polynomial ℕ)
        (R : List Bool × List Bool → Bool),
      p.natDegree = 2 ∧ ComplexityTheory.IsPolyTime R ∧
      (∀ x, (2 : ℚ) / 3 ≤
        ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
          R (x, List.ofFn r) = S x).card : ℚ) / 2 ^ p.eval x.length) ∧
      (∀ x, A x = true → S x = true) ∧ (∀ x, B x = true → S x = false)) →
    ∃ D ∈ ComplexityTheory.P,
      (∀ x, A x = true → D x = true) ∧ ∀ x, B x = true → D x = false

/-- Higher-degree BPP separation of non-P NP pairs (`3 ≤ p.natDegree`). -/
def H3 : Prop :=
  ∀ A B : ComplexityTheory.DecisionProblem,
    A ∈ ComplexityTheory.NP → B ∈ ComplexityTheory.NP →
    A ∉ ComplexityTheory.P → B ∉ ComplexityTheory.P →
    (∃ (S : ComplexityTheory.DecisionProblem) (p : Polynomial ℕ)
        (R : List Bool × List Bool → Bool),
      3 ≤ p.natDegree ∧ ComplexityTheory.IsPolyTime R ∧
      (∀ x, (2 : ℚ) / 3 ≤
        ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
          R (x, List.ofFn r) = S x).card : ℚ) / 2 ^ p.eval x.length) ∧
      (∀ x, A x = true → S x = true) ∧ (∀ x, B x = true → S x = false)) →
    ∃ D ∈ ComplexityTheory.P,
      (∀ x, A x = true → D x = true) ∧ ∀ x, B x = true → D x = false

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_eq_BPP_R2.H2 := by
  intro h1 h2 h3 A B hA hB hsep
  rcases hsep with ⟨S, hSBPP, hAS, hBS⟩
  by_cases hAP : A ∈ ComplexityTheory.P
  · refine ⟨A, hAP, fun _ h => h, fun x hBx => ?_⟩
    cases hAx : A x with
    | false => rfl
    | true =>
      have h1 := hAS x hAx
      have h2 := hBS x hBx
      rw [h1] at h2
      cases h2
  · by_cases hBP : B ∈ ComplexityTheory.P
    · refine ⟨fun x => !(B x), isPolyTime_not hBP, fun x hAx => ?_, fun x hBx => ?_⟩
      · cases hBx : B x with
        | false => simp [hBx]
        | true =>
          have h1 := hAS x hAx
          have h2 := hBS x hBx
          rw [h1] at h2
          cases h2
      · simp [hBx]
    · rcases hSBPP with ⟨p, R, hR, hacc⟩
      by_cases h0 : p.natDegree = 0
      · exact ⟨S, bpp_const_degree_zero_mem_P S p R h0 hR hacc, hAS, hBS⟩
      · by_cases h1' : p.natDegree = 1
        · exact h1 A B hA hB hAP hBP ⟨S, p, R, h1', hR, hacc, hAS, hBS⟩
        · by_cases h2' : p.natDegree = 2
          · exact h2 A B hA hB hAP hBP ⟨S, p, R, h2', hR, hacc, hAS, hBS⟩
          · exact h3 A B hA hB hAP hBP ⟨S, p, R, by omega, hR, hacc, hAS, hBS⟩

end OMA.R_ComplexityTheory_P_eq_BPP_R2_H2_R1
