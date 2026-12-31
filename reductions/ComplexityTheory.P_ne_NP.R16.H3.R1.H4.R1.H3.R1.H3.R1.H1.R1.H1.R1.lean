import OMAReductions.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1

/-
# `NEXP`-Completeness & Nontriviality Factoring for `ComplexityTheory.P_ne_NP.R16.H3.R1.H4.R1.H3.R1.H3.R1.H1.R1.H1` (`NEXP ≠ coNEXP`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1` (`NEXP ≠ coNEXP`)
by proving two unconditional structural complexity theorems on `Turing.FinTM2` inside `main`:
1. **Explicit Constant-Language `NEXP` Verifiers (`const_bool_mem_NEXP`):** constructs an
   explicit 1-label linear-time `FinTM2` verifier `constBoolTM b` proving that both
   `(fun _ => true)` and `(fun _ => false)` lie in `NEXP` (with witness exponent polynomial
   `p = 0`).
2. **Unconditional Nontriviality of Every `NEXP`-Complete Language (`nexp_complete_nontrivial`):**
   applying polynomial-time many-one completeness to `(fun _ => true)` and `(fun _ => false)`
   at `[]` proves that every `NEXP`-complete language `K` satisfies
   `(∃ x, K x = true) ∧ (∃ y, K y = false)`.

Factors `NEXP ≠ coNEXP` cleanly into:
- `H1` (classical `NEXP`-completeness, e.g., Succinct 3-SAT / bounded halting): existence of a
  language `K ∈ NEXP` complete for `NEXP` under polynomial-time many-one reductions;
- `H2` (open, equivalent to `NEXP ≠ coNEXP`): every nontrivial `NEXP`-complete language `K`
  satisfies `Kᶜ ∉ NEXP`.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1

open ComplexityTheory BitstringEncoding Turing

/- #### Part 1: Explicit 1-Label Linear-Time `FinTM2` Verifiers for Constant Languages -/

private def constBoolStep (b : Bool) :
    Fin 1 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 1) (Option Bool)
  | 0 => .pop 0 (fun _ ox => ox)
          (.branch (fun v => v.isSome)
            (.load (fun _ => none) (.goto fun _ => 0))
            (.push 1 (fun _ => b) (.load (fun _ => none) .halt)))

private def constBoolTM (b : Bool) : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ := fun _ => Bool
  Λ := Fin 1
  main := 0
  σ := Option Bool
  initialState := none
  m := constBoolStep b

private def constBoolCfg (b : Bool) (lbl : Option (Fin 1)) (inp out : List Bool) :
    (constBoolTM b).Cfg :=
  { l := lbl
    var := none
    stk := fun k : Fin 2 => if k = 0 then inp else out }

private lemma update_stk_0 (inp inp' out : List Bool) :
    Function.update (fun k : Fin 2 => if k = 0 then inp else out) 0 inp' =
      fun k : Fin 2 => if k = 0 then inp' else out := by
  funext k; fin_cases k <;> simp

private lemma constBoolTM_step_eq (b : Bool) (inp out : List Bool) :
    (constBoolTM b).step (constBoolCfg b (some 0) inp out) =
      some (TM2.stepAux (constBoolStep b 0) none
        (fun k : Fin 2 => if k = 0 then inp else out)) := rfl

private lemma constBoolTM_step_cons (b x : Bool) (rest out : List Bool) :
    (constBoolTM b).step (constBoolCfg b (some 0) (x :: rest) out) =
      some (constBoolCfg b (some 0) rest out) := by
  rw [constBoolTM_step_eq]
  simp only [constBoolStep, TM2.stepAux, update_stk_0]
  rfl

private lemma constBoolTM_step_nil (b : Bool) :
    (constBoolTM b).step (constBoolCfg b (some 0) [] []) =
      some (Turing.haltList (constBoolTM b) [b]) := by
  rw [constBoolTM_step_eq]
  change some (TM2.Cfg.mk none none
    (Function.update (Function.update (fun k : Fin 2 => if k = 0 then [] else []) 0 [])
      1 [b])) = some (Turing.haltList (constBoolTM b) [b])
  congr 1
  dsimp only [Turing.haltList, constBoolTM]
  congr 1
  funext k
  fin_cases k <;> rfl

private lemma constBoolTM_iter_succ (b : Bool) (n : ℕ) (c c' : (constBoolTM b).Cfg)
    (h : (constBoolTM b).step c = some c') :
    (flip bind (constBoolTM b).step)^[n + 1] (some c) =
      (flip bind (constBoolTM b).step)^[n] (some c') := by
  rw [Function.iterate_succ_apply]
  change (flip bind (constBoolTM b).step)^[n] ((constBoolTM b).step c) = _
  rw [h]

private lemma constBoolTM_drain (b : Bool) (s : List Bool) :
    (flip bind (constBoolTM b).step)^[s.length + 1]
      (some (constBoolCfg b (some 0) s [])) =
    some (Turing.haltList (constBoolTM b) [b]) := by
  induction s with
  | nil =>
    exact constBoolTM_iter_succ b 0 _ _ (constBoolTM_step_nil b)
  | cons x xs ih =>
    rw [List.length_cons, show xs.length + 1 + 1 = (xs.length + 1) + 1 by ring,
      constBoolTM_iter_succ b _ _ _ (constBoolTM_step_cons b x xs [])]
    exact ih

private noncomputable def constBoolPolyTime (b : Bool) :
    Turing.TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding :
        Computability.Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode
      (fun _ : List Bool × List Bool => b) where
  tm := constBoolTM b
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C 1
  outputsFun xw := by
    have heval : (Polynomial.X + Polynomial.C (1 : ℕ)).eval
        (BitstringEncoding.bitEncode xw).length =
        (BitstringEncoding.bitEncode xw).length + 1 := by
      simp
    refine ⟨⟨(BitstringEncoding.bitEncode xw).length + 1, ?_⟩, le_of_eq heval.symm⟩
    have hinit : Turing.initList (constBoolTM b)
        (List.map (Equiv.refl Bool).invFun (BitstringEncoding.bitEncode xw)) =
        constBoolCfg b (some 0) (BitstringEncoding.bitEncode xw) [] := by
      dsimp only [Turing.initList, constBoolCfg, constBoolTM]
      congr 1
      funext k
      fin_cases k
      · exact List.map_id _
      · rfl
    have hout : Option.map (Turing.haltList (constBoolTM b))
        (some (List.map (Equiv.refl Bool).invFun [b])) =
        some (Turing.haltList (constBoolTM b) [b]) := rfl
    change (flip bind (constBoolTM b).step)^[(BitstringEncoding.bitEncode xw).length + 1]
        (some (Turing.initList (constBoolTM b)
          (List.map (Equiv.refl Bool).invFun (BitstringEncoding.bitEncode xw)))) =
      Option.map (Turing.haltList (constBoolTM b))
        (some (List.map (Equiv.refl Bool).invFun [b]))
    rw [hinit, hout]
    exact constBoolTM_drain b (BitstringEncoding.bitEncode xw)

private lemma const_bool_mem_NEXP (b : Bool) :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      IsPolyTime R ∧ ∀ x : List Bool, b = true ↔
        ∃ w : List Bool, w.length ≤ 2 ^ (p.eval x.length) ∧ R (x, w) = true := by
  refine ⟨0, fun _ => b, ⟨constBoolPolyTime b⟩, ?_⟩
  intro x
  constructor
  · intro hb
    exact ⟨[], Nat.zero_le _, hb⟩
  · rintro ⟨_, _, hb⟩
    exact hb

private lemma nexp_complete_nontrivial (K : DecisionProblem)
    (hcomp : ∀ M : DecisionProblem,
      (∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
        IsPolyTime R ∧ ∀ x : List Bool, M x = true ↔
          ∃ w : List Bool, w.length ≤ 2 ^ (p.eval x.length) ∧ R (x, w) = true) →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x : List Bool, M x = K (f x)) :
    (∃ x : List Bool, K x = true) ∧ (∃ y : List Bool, K y = false) := by
  constructor
  · obtain ⟨f, _, hf⟩ := hcomp (fun _ => true) (const_bool_mem_NEXP true)
    exact ⟨f [], (hf []).symm⟩
  · obtain ⟨g, _, hg⟩ := hcomp (fun _ => false) (const_bool_mem_NEXP false)
    exact ⟨g [], (hg []).symm⟩

/-- Existence of a language in `NEXP` complete for `NEXP` under polynomial-time many-one
reductions. -/
def H1 : Prop :=
  ∃ (K : DecisionProblem) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ x : List Bool, K x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ (p.eval x.length) ∧ R (x, w) = true) ∧
    ∀ M : DecisionProblem,
      (∃ (p' : Polynomial ℕ) (R' : List Bool × List Bool → Bool),
        IsPolyTime R' ∧ ∀ x : List Bool, M x = true ↔
          ∃ w : List Bool, w.length ≤ 2 ^ (p'.eval x.length) ∧ R' (x, w) = true) →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x : List Bool, M x = K (f x)

/-- Every nontrivial `NEXP`-complete language has its complement outside `NEXP`. -/
def H2 : Prop :=
  ∀ (K : DecisionProblem) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R →
    (∀ x : List Bool, K x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ (p.eval x.length) ∧ R (x, w) = true) →
    (∃ x : List Bool, K x = true) → (∃ y : List Bool, K y = false) →
    (∀ M : DecisionProblem,
      (∃ (p' : Polynomial ℕ) (R' : List Bool × List Bool → Bool),
        IsPolyTime R' ∧ ∀ x : List Bool, M x = true ↔
          ∃ w : List Bool, w.length ≤ 2 ^ (p'.eval x.length) ∧ R' (x, w) = true) →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x : List Bool, M x = K (f x)) →
    Kᶜ ∉ {M : DecisionProblem | ∃ (p' : Polynomial ℕ) (R' : List Bool × List Bool → Bool),
      IsPolyTime R' ∧ ∀ x : List Bool, M x = true ↔
        ∃ w : List Bool, w.length ≤ 2 ^ (p'.eval x.length) ∧ R' (x, w) = true}

/-- Main reduction theorem: proves unconditional nontriviality of every `NEXP`-complete language
via explicit `FinTM2` verifiers for constant languages, and combines `H1` and `H2` to obtain
`NEXP ≠ coNEXP`. -/
theorem main : H1 → H2 →
    OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨K, p, R, hR, hK, hcomp⟩ h₂
  obtain ⟨hKtrue, hKfalse⟩ := nexp_complete_nontrivial K hcomp
  exact ⟨K, p, R, hR, hK, h₂ K p R hR hK hKtrue hKfalse hcomp⟩

end OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
