import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R3_H2_R1

/-
# Unconditional Zero-Witness `p = 0 ⇒ 3-DNF-TAUT ∈ P` Reduction for `ComplexityTheory.NP_ne_coNP.R3.H2.R1.H2`

Reduces `OMA.R_ComplexityTheory_NP_ne_coNP_R3_H2_R1.H2` (explicit signed-unary `3-DNF-TAUT ∉ NP`)
by proving unconditionally on `Turing.FinTM2` that any polynomial-time verifier with zero
witness-length bound (`p = 0`) places the language directly in `P`:
1. **General `FinTM2` Auxiliary-Stack Lifting Engine (`liftStmt`, `mkExtTM_steps_lift`):**
   extends any `FinTM2` machine with one auxiliary `Bool` stack and preprocessing labels while
   preserving exact step-by-step simulation.
2. **2-Label `delimit` Preprocessor (`isPolyTime_pair_nil`):** transforms `bitEncode x` into
   `bitEncode (x, []) = delimit (bitEncode x)` in `2 * |bitEncode x| + 2` steps before invoking
   the verifier `R`, proving `IsPolyTime R → IsPolyTime (fun x => R (x, []))`.
3. **Unconditional `p = 0` Discharge:** if `D ∈ NP` via `(0, R)`, then `D x = R (x, [])` for
   all `x`, forcing `D ∈ P` and contradicting `H1`.

Splits signed-unary `3-DNF-TAUT ∉ NP` cleanly into:
- `H1`: signed-unary `3-DNF-TAUT ∉ P` (discharging `p = 0` unconditionally),
- `H2`: no nonzero witness-length polynomial `p ≠ 0` and polynomial-time verifier `R` witness
  signed-unary `3-DNF-TAUT ∈ NP`.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R3_H2_R1_H2_R1

open ComplexityTheory BitstringEncoding Turing

/- #### Part 1: General `FinTM2` Auxiliary-Stack Lifting Engine -/

private abbrev extΓ (tm : FinTM2) : Option tm.K → Type
  | none => Bool
  | some k => tm.Γ k

private def liftStmt (tm : FinTM2) (P : Type) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (extΓ tm) (Sum P tm.Λ) (tm.σ × Option Bool)
  | .push k f q => .push (some k) (fun v => f v.1) (liftStmt tm P q)
  | .peek k f q => .peek (some k) (fun v x => (f v.1 x, v.2)) (liftStmt tm P q)
  | .pop k f q => .pop (some k) (fun v x => (f v.1 x, v.2)) (liftStmt tm P q)
  | .load f q => .load (fun v => (f v.1, v.2)) (liftStmt tm P q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt tm P q₁) (liftStmt tm P q₂)
  | .goto f => .goto (fun v => Sum.inr (f v.1))
  | .halt => .halt

private def liftStk (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (aux : List Bool) :
    ∀ k : Option tm.K, List (extΓ tm k)
  | none => aux
  | some k => S k

private def liftCfg (tm : FinTM2) (P : Type) (cfg : tm.Cfg) (aux : List Bool)
    (ob : Option Bool) : TM2.Cfg (extΓ tm) (Sum P tm.Λ) (tm.σ × Option Bool) :=
  { l := cfg.l.map Sum.inr
    var := (cfg.var, ob)
    stk := liftStk tm cfg.stk aux }

private lemma liftStk_update_some (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (aux : List Bool)
    (k : tm.K) (val : List (tm.Γ k)) :
    Function.update (liftStk tm S aux) (some k) val =
      liftStk tm (Function.update S k val) aux := by
  funext x
  cases x with
  | none =>
    rw [Function.update_of_ne (Option.some_ne_none k).symm]
    rfl
  | some k' =>
    by_cases h : k' = k
    · subst h
      simp only [Function.update_self, liftStk]
    · have h' : (some k' : Option tm.K) ≠ some k := fun heq => h (Option.some.inj heq)
      rw [Function.update_of_ne h']
      dsimp only [liftStk]
      rw [Function.update_of_ne h]

private lemma stepAux_lift (tm : FinTM2) (P : Type)
    (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (S : ∀ k, List (tm.Γ k))
    (aux : List Bool) (ob : Option Bool) :
    TM2.stepAux (liftStmt tm P q) (v, ob) (liftStk tm S aux) =
      liftCfg tm P (TM2.stepAux q v S) aux ob := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [liftStk_update_some]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, liftStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, liftStk]
    rw [liftStk_update_some]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases hf : f v
    · simp only [cond_false]; exact ih₂ v S
    · simp only [cond_true]; exact ih₁ v S
  | goto f =>
    simp [liftStmt, TM2.stepAux, liftCfg]
  | halt =>
    simp [liftStmt, TM2.stepAux, liftCfg]

private abbrev mkExtTM (tm : FinTM2) (P : Type) [Fintype P] (entry : P)
    (pre : P → TM2.Stmt (extΓ tm) (Sum P tm.Λ) (tm.σ × Option Bool)) : FinTM2 where
  K := Option tm.K
  kFin := @instFintypeOption tm.K tm.kFin
  k₀ := some tm.k₀
  k₁ := some tm.k₁
  Γ := extΓ tm
  Λ := Sum P tm.Λ
  main := Sum.inl entry
  ΛFin := @instFintypeSum P tm.Λ _ tm.ΛFin
  σ := tm.σ × Option Bool
  initialState := (tm.initialState, none)
  σFin := @instFintypeProd tm.σ (Option Bool) tm.σFin inferInstance
  Γk₀Fin := tm.Γk₀Fin
  m
    | Sum.inl p => pre p
    | Sum.inr l => liftStmt tm P (tm.m l)

private lemma mkExtTM_step_lift (tm : FinTM2) (P : Type) [Fintype P] (entry : P)
    (pre : P → TM2.Stmt (extΓ tm) (Sum P tm.Λ) (tm.σ × Option Bool))
    (cfg cfg' : tm.Cfg) (aux : List Bool) (ob : Option Bool)
    (hstep : tm.step cfg = some cfg') :
    (mkExtTM tm P entry pre).step (liftCfg tm P cfg aux ob) =
      some (liftCfg tm P cfg' aux ob) := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at hstep
    | some lbl =>
      change some (TM2.stepAux (tm.m lbl) v S) = some cfg' at hstep
      injection hstep with hstep
      rw [← hstep]
      change some (TM2.stepAux (liftStmt tm P (tm.m lbl)) (v, ob) (liftStk tm S aux)) = _
      rw [stepAux_lift]

private lemma mkExtTM_steps_lift (tm : FinTM2) (P : Type) [Fintype P] (entry : P)
    (pre : P → TM2.Stmt (extΓ tm) (Sum P tm.Λ) (tm.σ × Option Bool)) :
    ∀ (n : ℕ) (cfg cfg' : tm.Cfg) (aux : List Bool) (ob : Option Bool),
      (flip bind tm.step)^[n] (some cfg) = some cfg' →
      (flip bind (mkExtTM tm P entry pre).step)^[n] (some (liftCfg tm P cfg aux ob)) =
        some (liftCfg tm P cfg' aux ob)
  | 0, cfg, cfg', aux, ob, h => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    rfl
  | n + 1, cfg, cfg', aux, ob, h => by
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind tm.step)^[n] (tm.step cfg) = some cfg' at h
    cases h1 : tm.step cfg with
    | none =>
      rw [h1] at h
      have hnone : ∀ k : ℕ, (flip bind tm.step)^[k] none = none := fun k => by
        induction k with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [hnone] at h
      cases h
    | some cfg₁ =>
      rw [h1] at h
      change (flip bind (mkExtTM tm P entry pre).step)^[n]
        ((mkExtTM tm P entry pre).step (liftCfg tm P cfg aux ob)) = _
      rw [mkExtTM_step_lift tm P entry pre cfg cfg₁ aux ob h1]
      exact mkExtTM_steps_lift tm P entry pre n cfg₁ cfg' aux ob h

private lemma liftCfg_haltList (tm : FinTM2) (P : Type) [Fintype P] (entry : P)
    (pre : P → TM2.Stmt (extΓ tm) (Sum P tm.Λ) (tm.σ × Option Bool))
    (out : List (tm.Γ tm.k₁)) :
    liftCfg tm P (Turing.haltList tm out) [] none =
      Turing.haltList (mkExtTM tm P entry pre) out := by
  dsimp only [liftCfg, Turing.haltList, mkExtTM]
  congr 1
  funext x
  cases x with
  | none =>
    simp [liftStk]
  | some k =>
    by_cases h : k = tm.k₁
    · subst h
      simp [liftStk]
    · have h' : (some k : Option tm.K) ≠ some tm.k₁ := fun heq => h (Option.some.inj heq)
      simp [liftStk, h, h']

private def preStk (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) (aux : List Bool) :
    ∀ k : Option tm.K, List (extΓ tm k)
  | none => aux
  | some k => if h : k = tm.k₀ then h ▸ inp else []

private def preCfg (tm : FinTM2) (P : Type) (p : P) (inp : List (tm.Γ tm.k₀))
    (aux : List Bool) : TM2.Cfg (extΓ tm) (Sum P tm.Λ) (tm.σ × Option Bool) :=
  { l := some (Sum.inl p)
    var := (tm.initialState, none)
    stk := preStk tm inp aux }

private lemma preStk_update_some_k0 (tm : FinTM2) (inp inp' : List (tm.Γ tm.k₀))
    (aux : List Bool) :
    Function.update (preStk tm inp aux) (some tm.k₀) inp' = preStk tm inp' aux := by
  funext x
  cases x with
  | none =>
    rw [Function.update_of_ne (Option.some_ne_none tm.k₀).symm]
    rfl
  | some k =>
    by_cases h : k = tm.k₀
    · subst h
      simp only [Function.update_self, preStk, dite_true]
    · have h' : (some k : Option tm.K) ≠ some tm.k₀ := fun heq => h (Option.some.inj heq)
      rw [Function.update_of_ne h']
      simp only [preStk, dif_neg h]

private lemma preStk_update_none (tm : FinTM2) (inp : List (tm.Γ tm.k₀))
    (aux aux' : List Bool) :
    Function.update (preStk tm inp aux) none aux' = preStk tm inp aux' := by
  funext x
  cases x with
  | none =>
    simp only [Function.update_self, preStk]
  | some k =>
    rw [Function.update_of_ne (Option.some_ne_none k)]
    rfl

private lemma preStk_eq_liftStk_init (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) :
    preStk tm inp [] = liftStk tm (Turing.initList tm inp).stk [] := by
  funext x
  cases x with
  | none => rfl
  | some k =>
    by_cases h : k = tm.k₀
    · subst h
      simp [preStk, liftStk, Turing.initList]
    · simp only [preStk, liftStk, Turing.initList, dif_neg h]

private lemma initList_mkExtTM (tm : FinTM2) (P : Type) [Fintype P] (entry : P)
    (pre : P → TM2.Stmt (extΓ tm) (Sum P tm.Λ) (tm.σ × Option Bool))
    (inp : List (tm.Γ tm.k₀)) :
    Turing.initList (mkExtTM tm P entry pre) inp = preCfg tm P entry inp [] := by
  dsimp only [Turing.initList, preCfg, mkExtTM]
  congr 1
  funext x
  cases x with
  | none => simp [preStk]
  | some k =>
    by_cases h : k = tm.k₀
    · subst h; simp [preStk]
    · have h' : (some k : Option tm.K) ≠ some tm.k₀ := fun heq => h (Option.some.inj heq)
      simp [preStk, h, h']

private lemma extTM_iter_succ (tm' : FinTM2) (n : ℕ) (c c' : tm'.Cfg)
    (h : tm'.step c = some c') :
    (flip bind tm'.step)^[n + 1] (some c) = (flip bind tm'.step)^[n] (some c') := by
  rw [Function.iterate_succ_apply]
  change (flip bind tm'.step)^[n] (tm'.step c) = _
  rw [h]

private lemma iter_trans {α : Type} (f : α → α) {a b c : α} {m n : ℕ}
    (h₁ : f^[n] a = b) (h₂ : f^[m] b = c) : f^[m + n] a = c := by
  rw [Function.iterate_add_apply, h₁, h₂]

/- #### Part 2: 2-Label `delimit` Preprocessor (`IsPolyTime R → IsPolyTime (fun x => R (x, []))`) -/

private def delimitPre (tm : FinTM2) (inp : tm.Γ tm.k₀ ≃ Bool) :
    Fin 2 → TM2.Stmt (extΓ tm) (Sum (Fin 2) tm.Λ) (tm.σ × Option Bool)
  | 0 => .pop (some tm.k₀) (fun v ox => (v.1, ox.map inp.toFun))
          (.branch (fun v => v.2.isSome)
            (.push none (fun v => v.2.getD false)
              (.load (fun v => (v.1, none)) (.goto fun _ => Sum.inl 0)))
            (.push (some tm.k₀) (fun _ => inp.invFun false)
              (.load (fun v => (v.1, none)) (.goto fun _ => Sum.inl 1))))
  | 1 => .pop none (fun v ob => (v.1, ob))
          (.branch (fun v => v.2.isSome)
            (.push (some tm.k₀) (fun v => inp.invFun (v.2.getD false))
              (.push (some tm.k₀) (fun _ => inp.invFun true)
                (.load (fun v => (v.1, none)) (.goto fun _ => Sum.inl 1))))
            (.load (fun _ => (tm.initialState, none)) (.goto fun _ => Sum.inr tm.main)))

private abbrev delimitTM (tm : FinTM2) (inp : tm.Γ tm.k₀ ≃ Bool) : FinTM2 :=
  mkExtTM tm (Fin 2) 0 (delimitPre tm inp)

private def delimitAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: bs, acc => delimitAux bs (true :: b :: acc)

private lemma delimitAux_append (t₁ t₂ acc : List Bool) :
    delimitAux (t₁ ++ t₂) acc = delimitAux t₂ (delimitAux t₁ acc) := by
  induction t₁ generalizing acc with
  | nil => rfl
  | cons b bs ih => exact ih (true :: b :: acc)

private lemma delimitAux_reverse (s : List Bool) :
    delimitAux s.reverse [false] = delimit s := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, delimitAux_append, ih]
    rfl

private lemma delimitTM_phase0 (tm : FinTM2) (inp : tm.Γ tm.k₀ ≃ Bool)
    (s acc : List Bool) :
    (flip bind (delimitTM tm inp).step)^[s.length + 1]
      (some (preCfg tm (Fin 2) 0 (List.map inp.invFun s) acc)) =
    some (preCfg tm (Fin 2) 1 (List.map inp.invFun [false]) (s.reverse ++ acc)) := by
  induction s generalizing acc with
  | nil =>
    have hstep : (delimitTM tm inp).step (preCfg tm (Fin 2) 0 [] acc) =
        some (preCfg tm (Fin 2) 1 [inp.invFun false] acc) := by
      change some (TM2.stepAux (delimitPre tm inp 0) (tm.initialState, none)
        (preStk tm [] acc)) = _
      simp only [delimitPre, TM2.stepAux, preStk, dite_true, List.head?_nil, List.tail_nil,
        Option.map_none, Option.isSome_none, cond_false, preStk_update_some_k0, preCfg]
    exact extTM_iter_succ (delimitTM tm inp) 0 _ _ hstep
  | cons b bs ih =>
    have hstep : (delimitTM tm inp).step
        (preCfg tm (Fin 2) 0 (List.map inp.invFun (b :: bs)) acc) =
        some (preCfg tm (Fin 2) 0 (List.map inp.invFun bs) (b :: acc)) := by
      change some (TM2.stepAux (delimitPre tm inp 0) (tm.initialState, none)
        (preStk tm (inp.invFun b :: List.map inp.invFun bs) acc)) = _
      simp only [delimitPre, TM2.stepAux, preStk, dite_true, List.head?_cons, List.tail_cons,
        Option.map_some, Option.isSome_some, cond_true,
        Option.getD_some, preStk_update_some_k0, preStk_update_none, preCfg]
      rw [inp.right_inv b]
    rw [List.length_cons, show bs.length + 1 + 1 = (bs.length + 1) + 1 by ring,
      extTM_iter_succ (delimitTM tm inp) _ _ _ hstep, ih (b :: acc), List.reverse_cons,
      List.append_assoc]
    rfl

private lemma delimitTM_phase1 (tm : FinTM2) (inp : tm.Γ tm.k₀ ≃ Bool)
    (t acc : List Bool) :
    (flip bind (delimitTM tm inp).step)^[t.length + 1]
      (some (preCfg tm (Fin 2) 1 (List.map inp.invFun acc) t)) =
    some (liftCfg tm (Fin 2) (Turing.initList tm (List.map inp.invFun (delimitAux t acc)))
      [] none) := by
  induction t generalizing acc with
  | nil =>
    have hstep : (delimitTM tm inp).step (preCfg tm (Fin 2) 1 (List.map inp.invFun acc) []) =
        some (liftCfg tm (Fin 2) (Turing.initList tm (List.map inp.invFun acc)) [] none) := by
      change some (TM2.stepAux (delimitPre tm inp 1) (tm.initialState, none)
        (preStk tm (List.map inp.invFun acc) [])) = _
      simp only [delimitPre, TM2.stepAux, preStk, List.head?_nil, List.tail_nil,
        Option.isSome_none, cond_false, preStk_update_none, liftCfg, Turing.initList,
        Option.map_some]
      congr 1
      exact congrArg (TM2.Cfg.mk (some (Sum.inr tm.main)) (tm.initialState, none))
        (preStk_eq_liftStk_init tm (List.map inp.invFun acc))
    exact extTM_iter_succ (delimitTM tm inp) 0 _ _ hstep
  | cons b bs ih =>
    have hstep : (delimitTM tm inp).step
        (preCfg tm (Fin 2) 1 (List.map inp.invFun acc) (b :: bs)) =
        some (preCfg tm (Fin 2) 1 (List.map inp.invFun (true :: b :: acc)) bs) := by
      change some (TM2.stepAux (delimitPre tm inp 1) (tm.initialState, none)
        (preStk tm (List.map inp.invFun acc) (b :: bs))) = _
      simp only [delimitPre, TM2.stepAux, preStk, dite_true, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some, preStk_update_none,
        preStk_update_some_k0, List.map_cons, preCfg]
    rw [List.length_cons, show bs.length + 1 + 1 = (bs.length + 1) + 1 by ring,
      extTM_iter_succ (delimitTM tm inp) _ _ _ hstep]
    exact ih (true :: b :: acc)

private lemma isPolyTime_pair_nil (g : List Bool × List Bool → Bool) (hg : IsPolyTime g) :
    IsPolyTime (fun x : List Bool => g (x, [])) := by
  rcases hg with ⟨c⟩
  refine ⟨{
    tm := delimitTM c.tm c.inputAlphabet
    inputAlphabet := c.inputAlphabet
    outputAlphabet := c.outputAlphabet
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2 +
      c.time.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1)
    outputsFun := fun x => by
      obtain ⟨⟨m, hmeval⟩, hmle⟩ := c.outputsFun (x, [])
      have henc : BitstringEncoding.bitEncode (x, ([] : List Bool)) =
          delimit (BitstringEncoding.bitEncode x) := by
        change delimit (BitstringEncoding.bitEncode x) ++ [] = _
        exact List.append_nil _
      have hlen_del : (delimit (BitstringEncoding.bitEncode x)).length =
          2 * (BitstringEncoding.bitEncode x).length + 1 := length_delimit _
      have hsteps_le :
          (BitstringEncoding.bitEncode x).length + 1 +
            ((BitstringEncoding.bitEncode x).length + 1) + m ≤
          (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 +
            c.time.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1)).eval
              (BitstringEncoding.bitEncode x).length := by
        have h1 : m ≤ c.time.eval (BitstringEncoding.bitEncode (x, ([] : List Bool))).length := hmle
        rw [henc, hlen_del] at h1
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_comp]
        omega
      refine ⟨⟨(BitstringEncoding.bitEncode x).length + 1 +
        ((BitstringEncoding.bitEncode x).length + 1) + m, ?_⟩, hsteps_le⟩
      change (flip bind (delimitTM c.tm c.inputAlphabet).step)^[
          (BitstringEncoding.bitEncode x).length + 1 +
            ((BitstringEncoding.bitEncode x).length + 1) + m]
        (some (Turing.initList (delimitTM c.tm c.inputAlphabet)
          (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode x)))) =
        Option.map (Turing.haltList (delimitTM c.tm c.inputAlphabet))
          (some (List.map c.outputAlphabet.invFun [g (x, [])]))
      have hp0 := delimitTM_phase0 c.tm c.inputAlphabet (BitstringEncoding.bitEncode x) []
      rw [List.append_nil] at hp0
      have hp1 := delimitTM_phase1 c.tm c.inputAlphabet
        (BitstringEncoding.bitEncode x).reverse [false]
      rw [delimitAux_reverse, List.length_reverse] at hp1
      have hsim := mkExtTM_steps_lift c.tm (Fin 2) 0 (delimitPre c.tm c.inputAlphabet)
        m _ _ [] none hmeval
      change (flip bind (delimitTM c.tm c.inputAlphabet).step)^[m]
        (some (liftCfg c.tm (Fin 2) (Turing.initList c.tm
          (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode (x, ([] : List Bool)))))
          [] none)) =
        some (liftCfg c.tm (Fin 2) (Turing.haltList c.tm
          (List.map c.outputAlphabet.invFun [g (x, [])])) [] none) at hsim
      rw [henc, liftCfg_haltList] at hsim
      have hchain := iter_trans (flip bind (delimitTM c.tm c.inputAlphabet).step)
        (iter_trans (flip bind (delimitTM c.tm c.inputAlphabet).step) hp0 hp1) hsim
      rw [show (BitstringEncoding.bitEncode x).length + 1 +
          ((BitstringEncoding.bitEncode x).length + 1) + m =
          m + (((BitstringEncoding.bitEncode x).length + 1) +
            ((BitstringEncoding.bitEncode x).length + 1)) by ring,
        initList_mkExtTM]
      exact hchain
  }⟩

private lemma zero_witness_np_mem_P (D : DecisionProblem) (R : List Bool × List Bool → Bool)
    (hR : IsPolyTime R)
    (hspec : ∀ x : List Bool, D x = true ↔
      ∃ w : List Bool, w.length ≤ (0 : Polynomial ℕ).eval x.length ∧ R (x, w) = true) :
    D ∈ P := by
  have hDeq : D = fun x => R (x, []) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [hspec x]
    constructor
    · rintro ⟨w, hwlen, hRw⟩
      simp only [Polynomial.eval_zero, Nat.le_zero, List.length_eq_zero_iff] at hwlen
      subst hwlen
      exact hRw
    · intro hR0
      exact ⟨[], by simp, hR0⟩
  rw [hDeq]
  exact isPolyTime_pair_nil R hR

/-- Explicit signed-unary `3-DNF-TAUT` is not in `P` (discharges zero-witness `p = 0` verifiers
unconditionally). -/
def H1 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more => bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits; let (b,rest) ← lit rest; let (c,rest) ← lit rest; some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ prev bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits; let cs ← prev rest; some (c::cs))
  let D := fun (y : List Bool) =>
    @decide (∀ w : List Bool, w.length = y.length+1 →
      (match formula y.length y with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => w[l.2]?.getD false == l.1
        cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true) (Classical.propDecidable _)
  D ∉ P

/-- Explicit signed-unary `3-DNF-TAUT` admits no `NP`-verifier with a nonzero witness-length
polynomial `p ≠ 0`. -/
def H2 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more => bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits; let (b,rest) ← lit rest; let (c,rest) ← lit rest; some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ prev bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits; let cs ← prev rest; some (c::cs))
  let D := fun (y : List Bool) =>
    @decide (∀ w : List Bool, w.length = y.length+1 →
      (match formula y.length y with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => w[l.2]?.getD false == l.1
        cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true) (Classical.propDecidable _)
  ¬ ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), p ≠ 0 ∧ IsPolyTime R ∧
    ∀ x : List Bool, D x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true

/-- Main reduction theorem: discharges `p = 0` unconditionally via `zero_witness_np_mem_P`
(`FinTM2` 2-label `delimit` preprocessor) against `H1 : D ∉ P`, and rules out `p ≠ 0` via `H2`. -/
theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R3_H2_R1.H2 := by
  rintro h₁ h₂ ⟨p, R, hR, hspec⟩
  by_cases hp0 : p = 0
  · subst hp0
    exact h₁ (zero_witness_np_mem_P _ R hR hspec)
  · exact h₂ ⟨p, R, hp0, hR, hspec⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R3_H2_R1_H2_R1
