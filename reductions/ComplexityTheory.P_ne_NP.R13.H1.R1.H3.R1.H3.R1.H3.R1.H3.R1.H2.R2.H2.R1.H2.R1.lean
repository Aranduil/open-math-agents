import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1

/-
# `Σ₂^P`-Completeness & Nontriviality Factoring for `ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.R2.H2.R1.H2` (`Σ₂^P ≠ Π₂^P`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1.H2`
(`Σ₂^P ≠ Π₂^P`) by proving two unconditional structural complexity theorems on `Turing.FinTM2`
inside `main`:
1. **Explicit Constant-Language `Σ₂^P` Membership (`const_bool_mem_S2`):** constructs an
   explicit 1-label linear-time `FinTM2` decider `constBoolTM b` proving `(fun _ => b) ∈ P`,
   and lifts it through two quantifier alternations (`p₁ = p₂ = 0`) to prove unconditionally
   that both `(fun _ => true)` and `(fun _ => false)` lie in `Σ₂^P` (`inS2`).
2. **Unconditional Nontriviality of Every `Σ₂^P`-Complete Language (`s2_complete_nontrivial`):**
   applying polynomial-time many-one completeness to `(fun _ => true)` and `(fun _ => false)`
   at `[]` proves that every `Σ₂^P`-complete language `L` satisfies
   `(∃ x, L x = true) ∧ (∃ y, L y = false)`.

Factors `Σ₂^P ≠ Π₂^P` cleanly into:
- `H1` (classical `Σ₂^P`-completeness, e.g., `QSAT₂`): existence of a language `L ∈ inS2`
  complete for `inS2` under polynomial-time many-one reductions;
- `H2` (open, equivalent to `Σ₂^P ≠ Π₂^P`): every nontrivial `inS2`-complete language `L`
  satisfies `¬ inS2 (fun x => !L x)`.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1_H2_R1

open ComplexityTheory BitstringEncoding Turing

/- #### Part 1: Explicit 1-Label Linear-Time `FinTM2` Deciders for Constant Languages -/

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

private noncomputable def constBoolDeciderPolyTime (b : Bool) :
    Turing.TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode
      (fun _ : List Bool => b) where
  tm := constBoolTM b
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C 1
  outputsFun x := by
    have heval : (Polynomial.X + Polynomial.C (1 : ℕ)).eval
        (BitstringEncoding.bitEncode x).length =
        (BitstringEncoding.bitEncode x).length + 1 := by
      simp
    refine ⟨⟨(BitstringEncoding.bitEncode x).length + 1, ?_⟩, le_of_eq heval.symm⟩
    have hinit : Turing.initList (constBoolTM b)
        (List.map (Equiv.refl Bool).invFun (BitstringEncoding.bitEncode x)) =
        constBoolCfg b (some 0) (BitstringEncoding.bitEncode x) [] := by
      dsimp only [Turing.initList, constBoolCfg, constBoolTM]
      congr 1
      funext k
      fin_cases k
      · exact List.map_id _
      · rfl
    have hout : Option.map (Turing.haltList (constBoolTM b))
        (some (List.map (Equiv.refl Bool).invFun [b])) =
        some (Turing.haltList (constBoolTM b) [b]) := rfl
    change (flip bind (constBoolTM b).step)^[(BitstringEncoding.bitEncode x).length + 1]
        (some (Turing.initList (constBoolTM b)
          (List.map (Equiv.refl Bool).invFun (BitstringEncoding.bitEncode x)))) =
      Option.map (Turing.haltList (constBoolTM b))
        (some (List.map (Equiv.refl Bool).invFun [b]))
    rw [hinit, hout]
    exact constBoolTM_drain b (BitstringEncoding.bitEncode x)

private lemma const_bool_mem_P (b : Bool) : (fun _ : List Bool => b) ∈ P :=
  ⟨constBoolDeciderPolyTime b⟩

private def inS2Aux (L : DecisionProblem) : Prop :=
  ∃ (p₁ : Polynomial ℕ) (V₁ : DecisionProblem),
    (∃ (p₂ : Polynomial ℕ) (V₂ : DecisionProblem), V₂ ∈ P ∧
      ∀ x₁ : List Bool, V₁ x₁ = true ↔
        ∃ w₂ : List Bool, w₂.length ≤ p₂.eval x₁.length ∧ V₂ (delimit x₁ ++ w₂) = false) ∧
    ∀ x : List Bool, L x = true ↔
      ∃ w₁ : List Bool, w₁.length ≤ p₁.eval x.length ∧ V₁ (delimit x ++ w₁) = false

private lemma const_bool_mem_S2 (b : Bool) : inS2Aux (fun _ => b) := by
  refine ⟨0, fun _ => !b, ⟨0, fun _ => b, const_bool_mem_P b, ?_⟩, ?_⟩
  · intro x₁
    cases b <;> simp
  · intro x
    cases b <;> simp

private lemma s2_complete_nontrivial (L : DecisionProblem)
    (hcomp : ∀ M : DecisionProblem, inS2Aux M →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x : List Bool, M x = L (f x)) :
    (∃ x : List Bool, L x = true) ∧ (∃ y : List Bool, L y = false) := by
  constructor
  · obtain ⟨f, _, hf⟩ := hcomp (fun _ => true) (const_bool_mem_S2 true)
    exact ⟨f [], (hf []).symm⟩
  · obtain ⟨g, _, hg⟩ := hcomp (fun _ => false) (const_bool_mem_S2 false)
    exact ⟨g [], (hg []).symm⟩

/-- Existence of a language in `Σ₂^P` (`inS2`) complete for `Σ₂^P` under polynomial-time
many-one reductions. -/
def H1 : Prop :=
  let inS2 := fun (L : DecisionProblem) =>
    ∃ (p₁ : Polynomial ℕ) (V₁ : DecisionProblem),
      (∃ (p₂ : Polynomial ℕ) (V₂ : DecisionProblem), V₂ ∈ P ∧
        ∀ x₁ : List Bool, V₁ x₁ = true ↔
          ∃ w₂ : List Bool, w₂.length ≤ p₂.eval x₁.length ∧ V₂ (delimit x₁ ++ w₂) = false) ∧
      ∀ x : List Bool, L x = true ↔
        ∃ w₁ : List Bool, w₁.length ≤ p₁.eval x.length ∧ V₁ (delimit x ++ w₁) = false
  ∃ L : DecisionProblem, inS2 L ∧
    ∀ M : DecisionProblem, inS2 M →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x : List Bool, M x = L (f x)

/-- Every nontrivial `Σ₂^P`-complete language has its complement outside `Σ₂^P`. -/
def H2 : Prop :=
  let inS2 := fun (L : DecisionProblem) =>
    ∃ (p₁ : Polynomial ℕ) (V₁ : DecisionProblem),
      (∃ (p₂ : Polynomial ℕ) (V₂ : DecisionProblem), V₂ ∈ P ∧
        ∀ x₁ : List Bool, V₁ x₁ = true ↔
          ∃ w₂ : List Bool, w₂.length ≤ p₂.eval x₁.length ∧ V₂ (delimit x₁ ++ w₂) = false) ∧
      ∀ x : List Bool, L x = true ↔
        ∃ w₁ : List Bool, w₁.length ≤ p₁.eval x.length ∧ V₁ (delimit x ++ w₁) = false
  ∀ L : DecisionProblem, inS2 L →
    (∃ x : List Bool, L x = true) → (∃ y : List Bool, L y = false) →
    (∀ M : DecisionProblem, inS2 M →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x : List Bool, M x = L (f x)) →
    ¬ inS2 (fun x => !L x)

/-- Main reduction theorem: proves unconditional nontriviality of every `Σ₂^P`-complete language
via explicit `FinTM2` deciders for constant languages, and combines `H1` and `H2` to obtain
`Σ₂^P ≠ Π₂^P`. -/
theorem main : H1 → H2 →
    OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1.H2 := by
  rintro ⟨L, hL, hcomp⟩ h₂
  obtain ⟨hLtrue, hLfalse⟩ := s2_complete_nontrivial L hcomp
  exact ⟨L, hL, h₂ L hL hLtrue hLfalse hcomp⟩

end OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1_H2_R1
