import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R6

/-
# Nonemptiness & `(A, B) ↔ (B, A)` Symmetry Normalization for `ComplexityTheory.NP_ne_coNP.R6.H1` (`DisjNP`)

Reduces `OMA.R_ComplexityTheory_NP_ne_coNP_R6.H1` (Razborov's conjecture `DisjNP`: no disjoint
pair of `NP` languages is complete under polynomial-time many-one reductions of pairs) by
proving two unconditional structural theorems inside `main`:
1. **Unconditional Nonemptiness of Both Components (`complete_disjNP_nonempty`):** constructs
   an explicit 1-label linear-time `FinTM2` verifier `constBoolTM b` proving both
   `(fun _ => true) ∈ NP` and `(fun _ => false) ∈ NP`. Applying pair completeness to
   `(const true, const false)` and `(const false, const true)` at the empty string proves
   unconditionally that every complete disjoint `NP` pair `(A, B)` satisfies
   `(∃ x, A x = true) ∧ (∃ y, B y = true)`.
2. **Exact `(A, B) ↔ (B, A)` Duality Symmetry (`complete_disjNP_swap`):** proves that swapping
   the two components of a complete disjoint `NP` pair yields another complete disjoint `NP`
   pair, unconditionally eliminating the branch `B [] = true` (which swaps into `A [] = true`).

Splits the remaining normalized complete disjoint `NP` pairs into:
- `H1`: `A [] = true` (empty string lies in `A`, hence `B [] = false`, and `∃ y, B y = true`),
- `H2`: `A [] = false ∧ B [] = false` (empty string lies in the gap, with both `A` and `B`
  nonempty).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R6_H1_R1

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

private lemma const_bool_mem_NP (b : Bool) : (fun _ : List Bool => b) ∈ NP := by
  refine ⟨0, fun _ => b, ⟨constBoolPolyTime b⟩, ?_⟩
  intro x
  constructor
  · intro hb
    exact ⟨[], Nat.zero_le _, hb⟩
  · rintro ⟨_, _, hb⟩
    exact hb

/- #### Part 2: Nonemptiness and Duality Symmetry of Complete Disjoint `NP` Pairs -/

private lemma complete_disjNP_nonempty (A B : DecisionProblem)
    (hcomp : ∀ A' B' : DecisionProblem, A' ∈ NP → B' ∈ NP →
      (∀ x, ¬(A' x = true ∧ B' x = true)) →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧
        (∀ x, A' x = true → A (f x) = true) ∧ (∀ x, B' x = true → B (f x) = true)) :
    (∃ x, A x = true) ∧ (∃ y, B y = true) := by
  constructor
  · obtain ⟨f, _, hfA, _⟩ := hcomp (fun _ => true) (fun _ => false)
      (const_bool_mem_NP true) (const_bool_mem_NP false)
      (fun _ h => Bool.false_ne_true h.2)
    exact ⟨f [], hfA [] rfl⟩
  · obtain ⟨g, _, _, hgB⟩ := hcomp (fun _ => false) (fun _ => true)
      (const_bool_mem_NP false) (const_bool_mem_NP true)
      (fun _ h => Bool.false_ne_true h.1)
    exact ⟨g [], hgB [] rfl⟩

private lemma complete_disjNP_swap (A B : DecisionProblem)
    (hA : A ∈ NP) (hB : B ∈ NP) (hdisj : ∀ x, ¬(A x = true ∧ B x = true))
    (hcomp : ∀ A' B' : DecisionProblem, A' ∈ NP → B' ∈ NP →
      (∀ x, ¬(A' x = true ∧ B' x = true)) →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧
        (∀ x, A' x = true → A (f x) = true) ∧ (∀ x, B' x = true → B (f x) = true)) :
    B ∈ NP ∧ A ∈ NP ∧ (∀ x, ¬(B x = true ∧ A x = true)) ∧
      ∀ A' B' : DecisionProblem, A' ∈ NP → B' ∈ NP → (∀ x, ¬(A' x = true ∧ B' x = true)) →
        ∃ f : List Bool → List Bool, IsPolyTime f ∧
          (∀ x, A' x = true → B (f x) = true) ∧ (∀ x, B' x = true → A (f x) = true) := by
  refine ⟨hB, hA, fun x h => hdisj x ⟨h.2, h.1⟩, ?_⟩
  intro A' B' hA' hB' hdisj'
  obtain ⟨f, hf, hfB', hfA'⟩ := hcomp B' A' hB' hA' (fun x h => hdisj' x ⟨h.2, h.1⟩)
  exact ⟨f, hf, hfA', hfB'⟩

/-- No complete disjoint `NP` pair `(A, B)` has `A [] = true` (hence `B [] = false`) and
`B` nonempty. -/
def H1 : Prop :=
  ¬∃ A B : DecisionProblem, A ∈ NP ∧ B ∈ NP ∧ (∀ x, ¬(A x = true ∧ B x = true)) ∧
    A [] = true ∧ (∃ y, B y = true) ∧
    ∀ A' B' : DecisionProblem, A' ∈ NP → B' ∈ NP → (∀ x, ¬(A' x = true ∧ B' x = true)) →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧
        (∀ x, A' x = true → A (f x) = true) ∧ (∀ x, B' x = true → B (f x) = true)

/-- No complete disjoint `NP` pair `(A, B)` has `A [] = false`, `B [] = false`, and both
`A` and `B` nonempty. -/
def H2 : Prop :=
  ¬∃ A B : DecisionProblem, A ∈ NP ∧ B ∈ NP ∧ (∀ x, ¬(A x = true ∧ B x = true)) ∧
    A [] = false ∧ B [] = false ∧ (∃ x, A x = true) ∧ (∃ y, B y = true) ∧
    ∀ A' B' : DecisionProblem, A' ∈ NP → B' ∈ NP → (∀ x, ¬(A' x = true ∧ B' x = true)) →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧
        (∀ x, A' x = true → A (f x) = true) ∧ (∀ x, B' x = true → B (f x) = true)

/-- Main reduction theorem: proves unconditional nonemptiness of both components via explicit
`FinTM2` verifiers for constant languages, eliminates `B [] = true` via exact `(A, B) ↔ (B, A)`
duality symmetry, and splits `A [] = true` from `A [] = false ∧ B [] = false`. -/
theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R6.H1 := by
  rintro h₁ h₂ ⟨A, B, hA, hB, hdisj, hcomp⟩
  obtain ⟨hAne, hBne⟩ := complete_disjNP_nonempty A B hcomp
  cases hA0 : A [] with
  | true =>
    exact h₁ ⟨A, B, hA, hB, hdisj, hA0, hBne, hcomp⟩
  | false =>
    cases hB0 : B [] with
    | true =>
      obtain ⟨hB', hA', hdisj', hcomp'⟩ := complete_disjNP_swap A B hA hB hdisj hcomp
      exact h₁ ⟨B, A, hB', hA', hdisj', hB0, hAne, hcomp'⟩
    | false =>
      exact h₂ ⟨A, B, hA, hB, hdisj, hA0, hB0, hAne, hBne, hcomp⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R6_H1_R1
