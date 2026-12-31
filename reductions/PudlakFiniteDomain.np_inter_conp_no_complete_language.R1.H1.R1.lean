import OMAReductions.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1

/-
Reduction of `PudlakFiniteDomain.np_inter_conp_no_complete_language.R1.H1`
(Pudlák's conjecture `DisjCoNP`: no disjoint pair of `coNP` languages is complete under
polynomial-time many-one reductions).

Author: Xavier Butler (with AI research assistance).

Inside `main`, we unconditionally prove and eliminate:
1. Explicit 1-step `FinTM2` polytime verifiers showing `constTrue := fun _ => true` and
   `constFalse := fun _ => false` both belong to `NP` and `coNP`.
2. Unconditional nonemptiness of BOTH components of any complete disjoint `coNP` pair `(U, V)`:
   reducing `(constTrue, constFalse)` and `(constFalse, constTrue)` to `(U, V)` yields
   `∃ u, U u = true` and `∃ v, V v = true`.
3. Unconditional symmetry normalization `V [] = false`: since `¬ (U [] ∧ V [])`, if `V [] = true`
   then `U [] = false`, and swapping `(U, V) ↦ (V, U)` produces an equivalent complete disjoint
   `coNP` pair satisfying `(V, U).2 [] = false`.

The normalized complete disjoint `coNP` pair (`V [] = false`, both components nonempty) is then
split cleanly into the finite-side regime (`{x | U x = true}.Finite ∨ {x | V x = true}.Finite`,
where the finite side gives a `P`-separator) and the bi-infinite core (`H2`).
-/

namespace OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1_H1_R1

open ComplexityTheory PudlakFiniteDomain BitstringEncoding Turing

private def constBoolFinTM2 (b : Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := fun _ =>
    TM2.Stmt.pop () (fun _ a => a.isSome)
      (TM2.Stmt.branch id (TM2.Stmt.goto (fun _ => ())) (TM2.Stmt.push () (fun _ => b) TM2.Stmt.halt))

private lemma constBoolFinTM2_steps (b : Bool) (l : List Bool) (v : Bool) :
    (flip bind (constBoolFinTM2 b).step)^[l.length + 1]
      (some ({ l := some (), var := v, stk := fun _ => l } : (constBoolFinTM2 b).Cfg)) =
    some ({ l := none, var := false, stk := fun _ => [b] } : (constBoolFinTM2 b).Cfg) := by
  induction l generalizing v with
  | nil =>
    have hstk : Function.update (Function.update (fun _ : Unit => ([] : List Bool)) () []) () [b] =
        (fun _ : Unit => [b]) := by
      funext u; cases u; rfl
    exact congrArg (fun S => some ({ l := none, var := false, stk := S } : (constBoolFinTM2 b).Cfg)) hstk
  | cons a rest ih =>
    rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
    have hstk : Function.update (fun _ : Unit => a :: rest) () rest = (fun _ : Unit => rest) := by
      funext u; cases u; rfl
    have hstep : (constBoolFinTM2 b).step
        ({ l := some (), var := v, stk := fun _ => a :: rest } : (constBoolFinTM2 b).Cfg) =
        some ({ l := some (), var := true, stk := fun _ => rest } : (constBoolFinTM2 b).Cfg) :=
      congrArg (fun S => some ({ l := some (), var := true, stk := S } : (constBoolFinTM2 b).Cfg)) hstk
    change (flip bind (constBoolFinTM2 b).step)^[rest.length + 1]
      ((constBoolFinTM2 b).step ({ l := some (), var := v, stk := fun _ => a :: rest } : (constBoolFinTM2 b).Cfg)) = _
    rw [hstep]
    exact ih true

private lemma isPolyTime_const_pair_bool (b : Bool) :
    IsPolyTime (fun _ : List Bool × List Bool => b) := by
  refine ⟨{
    tm := constBoolFinTM2 b
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_ }⟩
  refine ⟨⟨(bitEncode p).length + 1, ?_⟩, ?_⟩
  · have hinit : Turing.initList (constBoolFinTM2 b) (bitEncode p) =
        ({ l := some (), var := false, stk := fun _ => bitEncode p } : (constBoolFinTM2 b).Cfg) := by
      unfold Turing.initList
      congr 1
    have hhalt : ({ l := none, var := false, stk := fun _ => [b] } : (constBoolFinTM2 b).Cfg) =
        Turing.haltList (constBoolFinTM2 b) [b] := by
      unfold Turing.haltList
      congr 1
    have hrun : (flip bind (constBoolFinTM2 b).step)^[(bitEncode p).length + 1]
        (some (Turing.initList (constBoolFinTM2 b) (bitEncode p))) =
      some (Turing.haltList (constBoolFinTM2 b) [b]) := by
      rw [hinit, ← hhalt]
      exact constBoolFinTM2_steps b (bitEncode p) false
    have hm1 : (List.map (Equiv.refl Bool).invFun (bitEncode p) :
        List ((constBoolFinTM2 b).Γ (constBoolFinTM2 b).k₀)) = bitEncode p :=
      List.map_id (bitEncode p)
    have hm2 : (List.map (Equiv.refl Bool).invFun [b] :
        List ((constBoolFinTM2 b).Γ (constBoolFinTM2 b).k₁)) = [b] := rfl
    change (flip bind (constBoolFinTM2 b).step)^[(bitEncode p).length + 1]
        (some (Turing.initList (constBoolFinTM2 b)
          (List.map (Equiv.refl Bool).invFun (bitEncode p)))) =
      Option.map (Turing.haltList (constBoolFinTM2 b))
        (some (List.map (Equiv.refl Bool).invFun [b]))
    rw [Option.map_some, hm1, hm2]
    exact hrun
  · change (bitEncode p).length + 1 ≤ (Polynomial.X + Polynomial.C 1).eval (bitEncode p).length
    simp

private lemma constTrue_mem_NP : (fun _ : List Bool => true) ∈ NP := by
  refine ⟨0, fun _ => true, isPolyTime_const_pair_bool true, fun x => ?_⟩
  simp only [true_iff]
  exact ⟨[], by simp, trivial⟩

private lemma constFalse_mem_NP : (fun _ : List Bool => false) ∈ NP := by
  refine ⟨0, fun _ => false, isPolyTime_const_pair_bool false, fun x => ?_⟩
  simp

private lemma constTrue_mem_coNP : (fun _ : List Bool => true) ∈ coNP := by
  have hcompl : (fun _ : List Bool => true)ᶜ = (fun _ : List Bool => false) := by
    funext x; rfl
  change (fun _ : List Bool => true)ᶜ ∈ NP
  rw [hcompl]
  exact constFalse_mem_NP

private lemma constFalse_mem_coNP : (fun _ : List Bool => false) ∈ coNP := by
  have hcompl : (fun _ : List Bool => false)ᶜ = (fun _ : List Bool => true) := by
    funext x; rfl
  change (fun _ : List Bool => false)ᶜ ∈ NP
  rw [hcompl]
  exact constTrue_mem_NP

/-- Normalized complete disjoint `coNP` pair (`V [] = false`, both components nonempty) where
at least one component is finite. -/
def H1 : Prop :=
  ¬ ∃ U V : DecisionProblem, U ∈ coNP ∧ V ∈ coNP ∧ (∀ x, ¬ (U x ∧ V x)) ∧
    V [] = false ∧ (∃ u, U u = true) ∧ (∃ v, V v = true) ∧
    ({x | U x = true}.Finite ∨ {x | V x = true}.Finite) ∧
    ∀ A B : DecisionProblem, A ∈ coNP → B ∈ coNP → (∀ x, ¬ (A x ∧ B x)) →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧
        (∀ x, A x → U (f x)) ∧ (∀ x, B x → V (f x))

/-- Normalized bi-infinite complete disjoint `coNP` pair (`V [] = false`, both components
infinite). -/
def H2 : Prop :=
  ¬ ∃ U V : DecisionProblem, U ∈ coNP ∧ V ∈ coNP ∧ (∀ x, ¬ (U x ∧ V x)) ∧
    V [] = false ∧ {x | U x = true}.Infinite ∧ {x | V x = true}.Infinite ∧
    ∀ A B : DecisionProblem, A ∈ coNP → B ∈ coNP → (∀ x, ¬ (A x ∧ B x)) →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧
        (∀ x, A x → U (f x)) ∧ (∀ x, B x → V (f x))

theorem main : H1 → H2 → OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1.H1 := by
  intro h1 h2
  rintro ⟨U, V, hU, hV, hdisj, hcomp⟩
  have hnorm : ∃ U' V' : DecisionProblem, U' ∈ coNP ∧ V' ∈ coNP ∧ (∀ x, ¬ (U' x ∧ V' x)) ∧
      V' [] = false ∧
      ∀ A B : DecisionProblem, A ∈ coNP → B ∈ coNP → (∀ x, ¬ (A x ∧ B x)) →
        ∃ f : List Bool → List Bool, IsPolyTime f ∧
          (∀ x, A x → U' (f x)) ∧ (∀ x, B x → V' (f x)) := by
    cases hV0 : V [] with
    | false => exact ⟨U, V, hU, hV, hdisj, hV0, hcomp⟩
    | true =>
      have hU0 : U [] = false := by
        cases hU' : U [] with
        | false => rfl
        | true => exact (hdisj [] ⟨hU', hV0⟩).elim
      refine ⟨V, U, hV, hU, fun x h => hdisj x ⟨h.2, h.1⟩, hU0, ?_⟩
      intro A B hA hB hAB
      obtain ⟨f, hf, hBU, hAV⟩ := hcomp B A hB hA (fun x h => hAB x ⟨h.2, h.1⟩)
      exact ⟨f, hf, hAV, hBU⟩
  rcases hnorm with ⟨U', V', hU', hV', hdisj', hV0', hcomp'⟩
  have hU_ne : ∃ u, U' u = true := by
    obtain ⟨f, _, hpos, _⟩ := hcomp' (fun _ => true) (fun _ => false)
      constTrue_mem_coNP constFalse_mem_coNP (fun _ h => Bool.false_ne_true h.2)
    exact ⟨f [], hpos [] rfl⟩
  have hV_ne : ∃ v, V' v = true := by
    obtain ⟨f, _, _, hneg⟩ := hcomp' (fun _ => false) (fun _ => true)
      constFalse_mem_coNP constTrue_mem_coNP (fun _ h => Bool.false_ne_true h.1)
    exact ⟨f [], hneg [] rfl⟩
  by_cases hfin : {x | U' x = true}.Finite ∨ {x | V' x = true}.Finite
  · exact h1 ⟨U', V', hU', hV', hdisj', hV0', hU_ne, hV_ne, hfin, hcomp'⟩
  · have hUinf : {x | U' x = true}.Infinite := fun hf => hfin (Or.inl hf)
    have hVinf : {x | V' x = true}.Infinite := fun hf => hfin (Or.inr hf)
    exact h2 ⟨U', V', hU', hV', hdisj', hV0', hUinf, hVinf, hcomp'⟩

end OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1_H1_R1
