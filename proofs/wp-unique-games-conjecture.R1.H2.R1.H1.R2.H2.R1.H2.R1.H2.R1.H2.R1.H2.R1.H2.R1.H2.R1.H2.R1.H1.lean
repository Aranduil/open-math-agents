import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/Computability/UniqueGames (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 skeleton block B08 H1: mods 241..259)
-/
section
open scoped Classical BigOperators
variable [_c0 : UgcCut0] [_c1 : UgcCut1] [_c2 : UgcCut2] [_c3 : UgcCut3] [_c4 : UgcCut4] [_c5 : UgcCut5] [_c6 : UgcCut6] [_c7 : UgcCut7]
namespace OAI.UniqueGamesTheorem.Reduction.ActualSource.Source
theorem sourceList_nonempty : ∀ (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source), Ne (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.sourceList S) List.nil := _c1.t26
end OAI.UniqueGamesTheorem.Reduction.ActualSource.Source
namespace OAI.UniqueGamesTheorem.Foundations.PCP.ConstraintGraph
theorem gap_eq_zero_iff : ∀ {V : Type 0} {E : Type 0} {A : Type 0} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : Fintype A] [inst_3 : Nonempty A] [Nonempty E] (G : OAI.UniqueGamesTheorem.Foundations.PCP.ConstraintGraph V E A), Iff (Eq (OAI.UniqueGamesTheorem.Foundations.PCP.ConstraintGraph.gap G) (0 : Real)) (OAI.UniqueGamesTheorem.Foundations.PCP.ConstraintGraph.Satisfiable G) := _c4.t0
end OAI.UniqueGamesTheorem.Foundations.PCP.ConstraintGraph
namespace OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle
theorem gap_eq_zero_iff : ∀ {A : Type} [inst : Fintype A] [inst_1 : Nonempty A] (G : OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle A), Iff (Eq (OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle.gap G) (0 : Real)) (OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle.Satisfiable G) := _c4.t1
end OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle
namespace OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle
theorem one_le_size_mul_gap : ∀ {A : Type} [inst : Fintype A] [inst_1 : Nonempty A] (G : OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle A), Not (OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle.Satisfiable G) → LE.le (1 : Real) (HMul.hMul (Nat.cast (OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle.size G)) (OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle.gap G)) := _c4.t2
end OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle
namespace OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle
theorem size_positive : ∀ {A : Type} (G : OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle A), LT.lt (0 : Nat) (OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle.size G) := _c4.t3
end OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle
namespace OAI.UniqueGamesTheorem.Foundations.PCP.AlphabetRetraction
theorem initial64_satisfiable_iff : ∀ (F : OAI.UniqueGamesTheorem.Foundations.Target.Formula), Iff (OAI.UniqueGamesTheorem.Foundations.PCP.ConstraintGraph.Satisfiable (OAI.UniqueGamesTheorem.Foundations.PCP.AlphabetRetraction.initial64 F)) (OAI.UniqueGamesTheorem.Foundations.Target.Formula.Satisfiable F) := _c5.t3
end OAI.UniqueGamesTheorem.Foundations.PCP.AlphabetRetraction
namespace OAI.UniqueGamesTheorem.Foundations.PCP.InitialGraph
theorem build_dart_count : ∀ (F : OAI.UniqueGamesTheorem.Foundations.Target.Formula), Eq (Fintype.card (OAI.UniqueGamesTheorem.Foundations.PCP.InitialGraph.CompactDart F)) (HAdd.hAdd (HMul.hMul (6 : Nat) (List.length (OAI.UniqueGamesTheorem.Foundations.Target.Formula.clauses F))) (1 : Nat)) := _c5.t7
end OAI.UniqueGamesTheorem.Foundations.PCP.InitialGraph
namespace OAI.UniqueGamesTheorem.Foundations.PCP.InitialGraph
theorem build_vertex_bound : ∀ (F : OAI.UniqueGamesTheorem.Foundations.Target.Formula), LE.le (Fintype.card (OAI.UniqueGamesTheorem.Foundations.PCP.InitialGraph.CompactVertex F)) (HAdd.hAdd (HMul.hMul (4 : Nat) (List.length (OAI.UniqueGamesTheorem.Foundations.Target.Formula.clauses F))) (1 : Nat)) := _c5.t8
end OAI.UniqueGamesTheorem.Foundations.PCP.InitialGraph
namespace OAI.UniqueGamesTheorem.Reduction.SourceEncoding
theorem parseEquation_encoded : ∀ {n : Nat} (e : OAI.UniqueGamesTheorem.Reduction.CloneGap.Equation (Fin n)) (rest : List Nat), Eq (OAI.UniqueGamesTheorem.Reduction.SourceEncoding.parseEquation n (HAppend.hAppend (OAI.UniqueGamesTheorem.Reduction.SourceEncoding.equationWords e) rest)) (Option.some { fst := e, snd := rest }) := _c5.t19
end OAI.UniqueGamesTheorem.Reduction.SourceEncoding
namespace OAI.UniqueGamesTheorem.Foundations.Hastad.SourceBounds
theorem fixed_parameters_source_size : ∀ (u D : Nat) (hD : LT.lt (0 : Nat) D), Exists fun (p : Polynomial Nat) => ∀ (F : OAI.UniqueGamesTheorem.Foundations.Target.Formula), LE.le (List.length (OAI.UniqueGamesTheorem.Reduction.SourceEncoding.inputBits (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.sourceInput F u D hD))) (Polynomial.eval (List.length (OAI.UniqueGamesTheorem.Foundations.Complexity.formulaBits F)) p) := _c7.t0
end OAI.UniqueGamesTheorem.Foundations.Hastad.SourceBounds
namespace OAI.UniqueGamesTheorem.Foundations.Hastad.SourceEnumeration
theorem sourceIndexEncoding_enumerate : ∀ (F : OAI.UniqueGamesTheorem.Foundations.Target.Formula) (u D : Nat), Eq (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.enumerate (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.sourceIndexEncoding F u D)) (List.flatMap (fun (c : OAI.UniqueGamesTheorem.Foundations.Hastad.SourceContexts.ClauseContext F u) => List.flatMap (fun (s : OAI.UniqueGamesTheorem.Foundations.Hastad.SourceContexts.SlotContext u) => List.flatMap (fun (f : OAI.UniqueGamesTheorem.Foundations.Hastad.SourceContexts.I u → Bool) => List.flatMap (fun (z : OAI.UniqueGamesTheorem.Foundations.Hastad.SourceContexts.J u → Fin D) => List.map (fun (g : OAI.UniqueGamesTheorem.Foundations.Hastad.SourceContexts.J u → Bool) => { fst := { fst := c, snd := s }, snd := { fst := f, snd := { fst := z, snd := g } } }) (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.enumerate (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.function (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.jEncoding u) OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.bool))) (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.enumerate (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.function (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.jEncoding u) (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.fin D)))) (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.enumerate (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.function (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.iEncoding u) OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.bool))) (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.enumerate (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.slotContextEncoding u))) (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.enumerate (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.clauseEncoding F u))) := _c7.t1
end OAI.UniqueGamesTheorem.Foundations.Hastad.SourceEnumeration
namespace OAI.UniqueGamesTheorem.Foundations.Hastad.SourceEnumeration
theorem testTapeEncoding_enumerate : ∀ (u D : Nat), Eq (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.enumerate (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.testTapeEncoding u D)) (List.flatMap (fun (f : OAI.UniqueGamesTheorem.Foundations.Hastad.SourceContexts.I u → Bool) => List.flatMap (fun (z : OAI.UniqueGamesTheorem.Foundations.Hastad.SourceContexts.J u → Fin D) => List.map (fun (g : OAI.UniqueGamesTheorem.Foundations.Hastad.SourceContexts.J u → Bool) => { fst := f, snd := { fst := z, snd := g } }) (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.enumerate (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.function (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.jEncoding u) OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.bool))) (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.enumerate (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.function (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.jEncoding u) (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.fin D)))) (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.enumerate (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.function (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.iEncoding u) OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.bool))) := _c7.t2
end OAI.UniqueGamesTheorem.Foundations.Hastad.SourceEnumeration
namespace OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding
theorem nodup_enumerate : ∀ {α : Type} (a : OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding α), List.Nodup (OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding.enumerate a) := _c7.t3
end OAI.UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding
namespace OAI.UniqueGamesTheorem.Foundations.Hastad
theorem realizedTestAcceptance_dictator : ∀ {I : Type 0} {J : Type 0} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J] [inst_3 : DecidableEq J] {D : Nat}, LT.lt (0 : Nat) D → ∀ (π : J → I) (i : I) (j : J), Eq (π j) i → Eq (OAI.UniqueGamesTheorem.Foundations.Hastad.realizedTestAcceptance D π (fun (f : OAI.UniqueGamesTheorem.Foundations.Hastad.Cube I) => f i) fun (g : OAI.UniqueGamesTheorem.Foundations.Hastad.Cube J) => g j) (HSub.hSub (1 : Real) (Inv.inv (Nat.cast D))) := _c7.t4
end OAI.UniqueGamesTheorem.Foundations.Hastad
namespace OAI.UniqueGamesTheorem.Foundations.Hastad
theorem realizedTestAcceptance_folded_conditioned_dictators : ∀ {I : Type 0} {J : Type 0} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J] [inst_3 : DecidableEq J] {D : Nat}, LT.lt (0 : Nat) D → ∀ (π : J → I) (i₀ i : I) (valid : J → Bool) (j₀ j : Subtype fun (j : J) => Eq (valid j) Bool.true), Eq (π (Subtype.val j)) i → Eq (OAI.UniqueGamesTheorem.Foundations.Hastad.realizedTestAcceptance D π (OAI.UniqueGamesTheorem.Foundations.Hastad.foldedAnswer i₀ fun (h : OAI.UniqueGamesTheorem.Foundations.Hastad.HalfCube i₀) => Subtype.val h i) (OAI.UniqueGamesTheorem.Foundations.Hastad.conditionedFoldedAnswer valid j₀ fun (h : OAI.UniqueGamesTheorem.Foundations.Hastad.HalfCube j₀) => Subtype.val h j)) (HSub.hSub (1 : Real) (Inv.inv (Nat.cast D))) := _c7.t5
end OAI.UniqueGamesTheorem.Foundations.Hastad
namespace OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationIteration
theorem run_size : ∀ {X : Type 0} (step : X → X) (size : X → Nat) (C : Nat), (∀ (x : X), LE.le (size (step x)) (HMul.hMul C (size x))) → ∀ (n : Nat) (x : X), LE.le (size (OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationIteration.run step n x)) (HMul.hMul (HPow.hPow C n) (size x)) := _c7.t6
end OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationIteration
namespace OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationIteration
theorem run_size_polynomial : ∀ {X : Type 0} (step : X → X) (size : X → Nat) {C degree n : Nat}, LT.lt (0 : Nat) n → LE.le C (HPow.hPow (2 : Nat) degree) → (∀ (x : X), LE.le (size (step x)) (HMul.hMul C (size x))) → ∀ (x : X), LE.le (size (OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationIteration.run step (OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationIteration.rounds n) x)) (HMul.hMul (HPow.hPow (HMul.hMul (2 : Nat) n) degree) (size x)) := _c7.t7
end OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationIteration
namespace OAI.UniqueGamesTheorem.Foundations.PCP.RoundSize
theorem output_total_le : ∀ {V : Type 0} {E : Type 0} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq V] [Nonempty E] (G : OAI.UniqueGamesTheorem.Foundations.PCP.ConstraintGraph V E OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationRound.Label), LE.le (HAdd.hAdd (Fintype.card (OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationRound.Vertex G)) (Fintype.card (OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationRound.Dart G))) (HMul.hMul OAI.UniqueGamesTheorem.Foundations.PCP.RoundSize.sizeFactor (HAdd.hAdd (Fintype.card V) (Fintype.card E))) := _c7.t8
end OAI.UniqueGamesTheorem.Foundations.PCP.RoundSize
-- [MOD 241] OAI.Computability.UniqueGames.PCP.SourceHonestLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Hastad.SourceHonest
open UniqueGamesTheorem.Reduction.CloneGap
open UniqueGamesTheorem.Reduction.FiniteNoise
open scoped BigOperators
@[simp] theorem taggedAssignment_left {V C I J : Type}
    (left : V → I) (right : C → J) (v : V) (f : Cube I) :
    taggedAssignment left right (.inl (v, f)) = f (left v) := rfl
@[simp] theorem taggedAssignment_right {V C I J : Type}
    (left : V → I) (right : C → J) (c : C) (g : Cube J) :
    taggedAssignment left right (.inr (.inl (c, g))) = g (right c) := rfl
theorem taggedAssignment_right_restriction {V C I J : Type}
    (left : V → I) (right : C → J) (c : C) (valid : J → Bool)
    (honest : {j : J // valid j = true}) (hright : right c = honest.val)
    (extend : Cube {j : J // valid j = true} → Cube J)
    (hextend : ∀ (g : Cube {j : J // valid j = true})
      (j : {j : J // valid j = true}), extend g j.val = g j)
    (j₀ : {j : J // valid j = true}) (h : HalfCube j₀) :
    taggedAssignment left right (.inr (.inl (c, extend h.val))) = h.val honest := by
  change extend h.val (right c) = h.val honest
  rw [hright]
  exact hextend h.val honest
section Local
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem conditioned_equation_honest_satisfied
    (valid : J → Bool) (π : J → I) (i₀ i : I)
    (j₀ j : {j : J // valid j = true}) (hπ : π j.val = i)
    (f : Cube I) (g μ : Cube J) :
    satisfied (FoldedEquation.conditionedEquation valid π i₀ j₀ f g μ)
        (FoldedEquation.storedAssignment (fun h => h.val i) (fun h => h.val j)) =
      !(μ j.val) := by
  rw [FoldedEquation.conditionedEquation_satisfied, foldedAnswer_dictator,
    conditionedFoldedAnswer_dictator, conditionedFoldedAnswer_dictator,
    dictator_test_parity π i j.val hπ]
omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem mapped_conditioned_equation_honest_satisfied {Name : Type}
    (valid : J → Bool) (π : J → I) (i₀ i : I)
    (j₀ j : {j : J // valid j = true}) (hπ : π j.val = i)
    (rename : FoldedEquation.Address i₀ j₀ → Name) (assignment : Name → Bool)
    (hleft : ∀ h, assignment (rename (.inl h)) = h.val i)
    (hright : ∀ h, assignment (rename (.inr h)) = h.val j)
    (f : Cube I) (g μ : Cube J) :
    satisfied (mapEquation rename
        (FoldedEquation.conditionedEquation valid π i₀ j₀ f g μ)) assignment =
      !(μ j.val) := by
  have hlocal : assignment ∘ rename =
      FoldedEquation.storedAssignment (fun h => h.val i) (fun h => h.val j) := by
    funext a
    cases a with
    | inl h => exact hleft h
    | inr h => exact hright h
  rw [satisfied_mapEquation, hlocal]
  exact conditioned_equation_honest_satisfied valid π i₀ i j₀ j hπ f g μ
theorem tapeAcceptance_conditioned_dictators {D : ℕ} (positive : 0 < D)
    (valid : J → Bool) (π : J → I) (i₀ i : I)
    (j₀ j : {j : J // valid j = true}) (hπ : π j.val = i) :
    SourceTape.tapeAcceptance D π
      (foldedAnswer i₀ (fun h => h.val i))
      (conditionedFoldedAnswer valid j₀ (fun h => h.val j)) =
        1 - (D : ℝ)⁻¹ := by
  rw [SourceTape.tapeAcceptance_eq_realizedTestAcceptance]
  exact realizedTestAcceptance_folded_conditioned_dictators positive π i₀ i valid j₀ j hπ
end Local
section NumberedStorage
open SourceOccurrences
variable {V C I J : Type}
theorem numbered_assignment_restriction
    (vE : Encoding V) (cE : Encoding C) (iE : Encoding I) (jE : Encoding J)
    (left : V → I) (right : C → J) (v : V) (c : C)
    (valid : J → Bool) (i₀ : I) (j₀ j : {j : J // valid j = true})
    (hright : right c = j.val) :
    assignmentOfKey vE cE iE jE (taggedAssignment left right) ∘
      localAddress vE cE iE jE v c valid i₀ j₀ =
      FoldedEquation.storedAssignment (fun h => h.val (left v)) (fun h => h.val j) := by
  funext a
  cases a with
  | inl h =>
    simp only [Function.comp_apply, localAddress, assignmentOfKey_code,
      taggedAssignment_left, FoldedEquation.storedAssignment, Sum.elim_inl]
  | inr h =>
    simp only [Function.comp_apply, localAddress, assignmentOfKey_code,
      taggedAssignment_right, hright, extendRestricted_valid,
      FoldedEquation.storedAssignment, Sum.elim_inr]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem conditionedOccurrence_honest_satisfied
    (vE : Encoding V) (cE : Encoding C) (iE : Encoding I) (jE : Encoding J)
    (left : V → I) (right : C → J) (v : V) (c : C)
    (valid : J → Bool) (π : J → I) (i₀ : I)
    (j₀ j : {j : J // valid j = true})
    (hright : right c = j.val) (hπ : π j.val = left v)
    (f : Cube I) (g μ : Cube J) :
    satisfied (conditionedOccurrence vE cE iE jE v c valid π i₀ j₀ f g μ)
      (assignmentOfKey vE cE iE jE (taggedAssignment left right)) = !(μ j.val) := by
  rw [conditionedOccurrence, satisfied_mapEquation,
    numbered_assignment_restriction vE cE iE jE left right v c valid i₀ j₀ j hright]
  exact conditioned_equation_honest_satisfied valid π i₀ (left v) j₀ j hπ f g μ
theorem conditionedOccurrenceList_honest_acceptance {D : ℕ} (positive : 0 < D)
    (vE : Encoding V) (cE : Encoding C) (iE : Encoding I) (jE : Encoding J)
    (left : V → I) (right : C → J) (v : V) (c : C)
    (valid : J → Bool) (π : J → I) (i₀ : I)
    (j₀ j : {j : J // valid j = true})
    (hright : right c = j.val) (hπ : π j.val = left v)
    (tape : Encoding (SourceTape.TestTape I J D)) :
    let equations := occurrenceList tape (fun t =>
      conditionedOccurrence vE cE iE jE v c valid π i₀ j₀
        t.1 t.2.2 (realizedNoise t.2.1))
    ((equations.countP (fun e => satisfied e
      (assignmentOfKey vE cE iE jE (taggedAssignment left right)))) : ℝ) /
        equations.length = 1 - (D : ℝ)⁻¹ := by
  dsimp only
  rw [occurrenceList_acceptance]
  calc
    _ = SourceTape.tapeAcceptance D π (fun f => f (left v)) (fun g => g j.val) := by
      unfold SourceTape.tapeAcceptance
      apply Finset.expect_congr rfl
      intro t _
      rw [conditionedOccurrence_honest_satisfied vE cE iE jE left right v c
        valid π i₀ j₀ j hright hπ, dictator_test_parity π (left v) j.val hπ]
      cases realizedNoise t.2.1 j.val <;> rfl
    _ = _ := by
      rw [SourceTape.tapeAcceptance_eq_realizedTestAcceptance]
      exact realizedTestAcceptance_dictator positive π (left v) j.val hπ
end NumberedStorage
open SourceContexts
open SourceOccurrences
theorem validJ_nonempty_of_satisfying (F : Target.Formula) {u : ℕ}
    (c : ClauseContext F u) (assignment : Fin F.variables → Bool)
    (hs : ∀ clause ∈ F.clauses, clause.eval assignment = true) :
    Nonempty {j : J u // validJ F c j = true} :=
  ⟨honestValidJ F c assignment hs⟩
theorem context_tapeAcceptance {D : ℕ} (positive : 0 < D)
    (F : Target.Formula) {u : ℕ} (c : ClauseContext F u) (s : SlotContext u)
    (assignment : Fin F.variables → Bool)
    (hs : ∀ clause ∈ F.clauses, clause.eval assignment = true)
    (i₀ : I u) (j₀ : {j : J u // validJ F c j = true}) :
    SourceTape.tapeAcceptance D (pi F c (sampledVariables F c s))
      (foldedAnswer i₀ (fun h => h.val (honestI F (sampledVariables F c s) assignment)))
      (conditionedFoldedAnswer (validJ F c) j₀
        (fun h => h.val (honestValidJ F c assignment hs))) =
      1 - (D : ℝ)⁻¹ := by
  exact tapeAcceptance_conditioned_dictators positive (validJ F c)
    (pi F c (sampledVariables F c s)) i₀ _ j₀ _
    (pi_honest_sampled F c s assignment)
theorem sourceEquation_honest_satisfied (F : Target.Formula) (u D : ℕ)
    (assignment : Fin F.variables → Bool)
    (hs : ∀ clause ∈ F.clauses, clause.eval assignment = true)
    (p : SourceIndex F u D) :
    satisfied (sourceEquation F u D p) (honestBits F u assignment) =
      !(realizedNoise p.2.2.1 (honestJ F p.1.1 assignment)) := by
  simp only [sourceEquation, contextEquation_satisfied, leftResponse_honest,
    rightResponse_honest F u assignment hs]
  rw [dictator_test_parity _ _ _ (pi_honest_sampled F p.1.1 p.1.2 assignment)]
theorem sourceList_honest_acceptance_nonempty_rat (F : Target.Formula) (u D : ℕ)
    (hD : 0 < D) (hF : F.clauses ≠ [])
    (assignment : Fin F.variables → Bool)
    (hs : ∀ clause ∈ F.clauses, clause.eval assignment = true) :
    ((sourceList F u D).countP
      (fun e => satisfied e (honestBits F u assignment)) : ℚ) /
        (sourceList F u D).length = 1 - (D : ℚ)⁻¹ := by
  apply Rat.cast_injective (α := ℝ)
  simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_inv, Rat.cast_natCast, Rat.cast_div] using
    sourceList_honest_acceptance_nonempty F u D hD hF assignment hs
end UniqueGamesTheorem.Foundations.Hastad.SourceHonest
namespace UniqueGamesTheorem.Foundations.Hastad.SourceLocalEquation
open Target SourceContexts SourceOccurrences SourceLocalSignature
open UniqueGamesTheorem.Reduction.CloneGap
open UniqueGamesTheorem.Reduction.FiniteNoise
def signatureList (u : ℕ) : List (Signature u) := (signatureEncoding u).enumerate
theorem mem_signatureList (u : ℕ) (σ : Signature u) : σ ∈ signatureList u :=
  (signatureEncoding u).mem_enumerate σ
theorem signatureList_nodup (u : ℕ) : (signatureList u).Nodup :=
  (signatureEncoding u).nodup_enumerate
theorem signatureList_length (u : ℕ) :
    (signatureList u).length = (signatureEncoding u).size :=
  (signatureEncoding u).length_enumerate
theorem localInputs_nodup (u D : ℕ) : (localInputs u D).Nodup :=
  (localInputEncoding u D).nodup_enumerate
theorem localInputs_length (u D : ℕ) :
    (localInputs u D).length = (localInputEncoding u D).size :=
  (localInputEncoding u D).length_enumerate
end UniqueGamesTheorem.Foundations.Hastad.SourceLocalEquation
namespace UniqueGamesTheorem.Foundations.Hastad.SourceAddressDescriptors
open Target SourceContexts SourceOccurrences SourceLocalEquation SourceLocalSignature
open SourceAddressArithmetic
open UniqueGamesTheorem.Reduction.CloneGap
theorem descriptor_offset_bound (u : ℕ) (key : LocalKey u) :
    (descriptor u key).2 < 2 ^ (2 ^ u) + 2 ^ (8 ^ u) + 1 := by
  cases key with
  | inl f =>
      have h := (((iEncoding u).function Encoding.bool).code f).isLt
      change _ < 2 ^ (2 ^ u) at h
      change (((iEncoding u).function Encoding.bool).code f).val < _
      calc
        _ < (2 ^ (2 ^ u) : ℕ) := h
        _ ≤ 2 ^ (2 ^ u) + 2 ^ (8 ^ u) := Nat.le_add_right _ _
        _ ≤ _ := Nat.le_add_right _ _
  | inr key =>
      cases key with
      | inl g =>
          have h := (((jEncoding u).function Encoding.bool).code g).isLt
          change _ < 2 ^ (8 ^ u) at h
          change (((jEncoding u).function Encoding.bool).code g).val < _
          calc
            _ < (2 ^ (8 ^ u) : ℕ) := h
            _ ≤ 2 ^ (2 ^ u) + 2 ^ (8 ^ u) := Nat.le_add_left _ _
            _ ≤ _ := Nat.le_add_right _ _
      | inr _dummy => simp [descriptor]
theorem sourceEquation_numeric (F : Formula) (u D : ℕ) (p : SourceIndex F u D) :
    mapEquation Fin.val (sourceEquation F u D p) =
      mapEquation (realize (baseValue F u p.1.1 (sampledVariables F p.1.1 p.1.2)))
        (mapEquation (descriptor u) (emit u D (ofContext F p.1.1 p.1.2, p.2))) := by
  rw [sourceEquation_eq_map_emit, mapEquation_comp, mapEquation_comp]
  congr 1
  funext key
  exact (realize_descriptor F u p.1.1 (sampledVariables F p.1.1 p.1.2) key).symm
end UniqueGamesTheorem.Foundations.Hastad.SourceAddressDescriptors
namespace UniqueGamesTheorem.Foundations.Hastad.SourceBasePhase
open Turing Complexity
open Target SourceContexts SourceOccurrences SourceAddressDescriptors
open UniqueGamesTheorem.Reduction.MachineSubstitution
variable {K Λ σ : Type} [DecidableEq K]
theorem resultTapes_dummy (slots : Layout ↪ K) (base : K → List Bool) (value : Nat)
    (dummy : K) (distinct : dummy ≠ slots (.inl 3)) :
    MachineHorner.resultTapes slots base value dummy = base dummy :=
  MachineHorner.resultTapes_other slots base value dummy distinct
end UniqueGamesTheorem.Foundations.Hastad.SourceBasePhase
end OAI
end
-- [MOD 242] OAI.Computability.UniqueGames.PCP.SourceFieldArrayLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Hastad.SourceFieldArray
open Turing
open UniqueGamesTheorem.Foundations.Complexity SourceMachine
variable {K Λ σ : Type} [DecidableEq K]
theorem output_source (q : Nat) (values : List Nat) (hlen : values.length = q)
    (base : Fin (q + 1) → List Bool) (suffix : List Bool)
    (hinput : base 0 = encodeWords values ++ suffix) :
    sequenceTapes (0 : Fin (q + 1)) (destination q) base 0 values suffix 0 = suffix := by
  apply sequenceTapes_source _ _ _ _ _ _ _ hinput
  intro r hr
  simpa using destination_ne_source q r (by omega)
end UniqueGamesTheorem.Foundations.Hastad.SourceFieldArray
namespace UniqueGamesTheorem.Foundations.Hastad.SourceClauseLookup
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineComposition SourceMachine
section Discard
variable {K Λ σ : Type} [DecidableEq K]
end Discard
theorem clauseWords_six {n : Nat} (clause : Target.Clause n) :
    clauseWords clause =
      [clause[0].variableIndex.val, if clause[0].positive then 1 else 0,
       clause[1].variableIndex.val, if clause[1].positive then 1 else 0,
       clause[2].variableIndex.val, if clause[2].positive then 1 else 0] := rfl
def fieldWords (tapes : Tape → List Bool) : List (List Bool) :=
  [tapes (.field 0), tapes (.field 1), tapes (.field 2),
   tapes (.field 3), tapes (.field 4), tapes (.field 5)]
theorem output_fieldWords {n : Nat} (base : Tape → List Bool) (clause : Target.Clause n)
    (indexSuffix suffix : List Bool) (hempty : ∀ j : Fin 6, base (.field j) = []) :
    fieldWords (outputTapes base clause indexSuffix suffix) =
      (clauseWords clause).map encodeWord := by
  simp [fieldWords, output_field, hempty, clauseWords_six]
end UniqueGamesTheorem.Foundations.Hastad.SourceClauseLookup
end OAI
end
-- [MOD 243] OAI.Computability.UniqueGames.PCP.SourceContextLoad
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Hastad.SourceContextLoad
open Turing UniqueGamesTheorem.Foundations.Complexity
open MachineComposition
variable {u : Nat} {Extra : Type}
variable [DecidableEq Extra]
omit [DecidableEq Extra] in
@[simp] theorem coordinateOutput_current {n : Nat} (j k : Fin u) (clause : Target.Clause n)
    (base : Tape u Extra → List Bool) :
    coordinateOutput j clause base (.current k) = base (.current k) := rfl
omit [DecidableEq Extra] in
@[simp] theorem coordinateOutput_remaining {n : Nat} (j k : Fin u) (clause : Target.Clause n)
    (base : Tape u Extra → List Bool) :
    coordinateOutput j clause base (.remaining k) = base (.remaining k) := rfl
variable [Fintype Extra]
end UniqueGamesTheorem.Foundations.Hastad.SourceContextLoad
end
end OAI
end
-- [MOD 244] OAI.Computability.UniqueGames.PCP.SourceLoopInitLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Hastad.SourceLoopInit
open Turing UniqueGamesTheorem.Foundations.Complexity
open MachineComposition SourceMachine
protected theorem HeaderTape.enumList_getElem?_ctorIdx_eq (x : HeaderTape) :
    HeaderTape.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
variable {u : Nat} {Extra : Type}
variable [DecidableEq Extra]
theorem output_headers (F : Target.Formula) (base : Tape u Extra → List Bool)
    (hn : base variableHeader = []) (hm : base clauseHeader = []) :
    outputTapes F base variableHeader = encodeWord F.variables ∧
      outputTapes F base clauseHeader = encodeWord F.clauses.length := by
  simp only [output_variableHeader, output_clauseHeader, hn, hm, List.append_nil, and_self]
end UniqueGamesTheorem.Foundations.Hastad.SourceLoopInit
namespace UniqueGamesTheorem.Foundations.Hastad.SourceRuntimeFinish
open Turing Complexity
variable {K Λ σ : Type} [DecidableEq K]
theorem finishCost_le_list (clearKeys : List K) (accumulator : K) (base : Tapes K) :
    finishCost clearKeys accumulator base ≤ MachineDrainMany.lengthSum clearKeys base +
      clearKeys.length + (base accumulator).length + 2 := by
  have h := MachineDrainMany.steps_le clearKeys base
  unfold finishCost
  omega
variable [Fintype K]
open scoped BigOperators
end UniqueGamesTheorem.Foundations.Hastad.SourceRuntimeFinish
end OAI
end
-- [MOD 245] OAI.Computability.UniqueGames.Machines.MachineFiniteTable
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachineFiniteTable
open Turing
open UniqueGamesTheorem.Reduction.MachineSubstitution
variable {K Λ σ : Type} [DecidableEq K] [DecidableEq σ]
variable {Γ : K → Type}
omit [DecidableEq K] in
theorem dispatch_push_bound (dst : K) (table : σ → List (Γ dst))
    (next : TM2.Stmt Γ Λ σ) (keys : List σ) :
    Runtime.statementPushBound (dispatch dst table next keys) ≤
      (keys.map (fun state => (table state).length)).sum +
        Runtime.statementPushBound next := by
  induction keys with
  | nil => simp [dispatch]
  | cons key rest ih =>
      simp only [dispatch, Runtime.statementPushBound, statementPushBound_pushWord,
        List.length_reverse, List.map_cons, List.sum_cons]
      apply max_le <;> omega
def tableBound (dst : K) (table : σ → List (Γ dst)) (keys : List σ) : ℕ :=
  (keys.map (fun state => (table state).length)).sum
omit [DecidableEq K] in
theorem emit_push_bound (dst : K) (table : σ → List (Γ dst))
    (keys : List σ) (next : TM2.Stmt Γ Λ σ) :
    Runtime.statementPushBound (emit dst table keys next) ≤
      tableBound dst table keys + Runtime.statementPushBound next :=
  dispatch_push_bound dst table next _
end UniqueGamesTheorem.Foundations.Complexity.MachineFiniteTable
end
end OAI
end
-- [MOD 246] OAI.Computability.UniqueGames.PCP.SourceDescriptorEmissionLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Hastad.SourceDescriptorEmission
open Turing
open Target SourceContexts SourceOccurrences SourceLocalSignature SourceLocalEquation
open UniqueGamesTheorem.Reduction.CloneGap
open UniqueGamesTheorem.Foundations.Complexity
@[simp] theorem descriptorWords_length (u D : ℕ) (state : LocalInput u D) :
    (descriptorWords u D state).length = 4 :=
  UniqueGamesTheorem.Reduction.SourceEncoding.equationWords_length _
theorem descriptorBits_length_le (u D : ℕ) (state : LocalInput u D) :
    (descriptorBits u D state).length ≤ 3 * (localKeyEncoding u).size + 2 :=
  UniqueGamesTheorem.Reduction.SourceEncoding.equationBits_length_le _
@[simp] theorem decode_descriptorBits (u D : ℕ) (state : LocalInput u D) :
    decodeWords (descriptorBits u D state) = some (descriptorWords u D state) :=
  decodeWords_encodeWords _
@[simp] theorem parse_descriptorWords (u D : ℕ) (state : LocalInput u D) :
    UniqueGamesTheorem.Reduction.SourceEncoding.parseEquation (localKeyEncoding u).size
      (descriptorWords u D state) = some (codedEquation u D state, []) := by
  simpa only [List.append_nil, descriptorWords] using
    UniqueGamesTheorem.Reduction.SourceEncoding.parseEquation_encoded (codedEquation u D state) []
theorem decode_codedEquation (u D : ℕ) (state : LocalInput u D) :
    mapEquation (localKeyEncoding u).code.symm (codedEquation u D state) =
      SourceLocalEquation.emit u D state := by
  unfold codedEquation
  rw [SourceLocalEquation.mapEquation_comp]
  have h : (localKeyEncoding u).code.symm ∘ (localKeyEncoding u).code = id := by
    funext key
    exact (localKeyEncoding u).code.symm_apply_apply key
  rw [h]
  rfl
theorem codedEquation_global (F : Formula) (u D : ℕ) (p : SourceIndex F u D) :
    mapEquation
      (addressMap F u p.1.1 (sampledVariables F p.1.1 p.1.2) ∘
        (localKeyEncoding u).code.symm)
      (codedEquation u D (ofContext F p.1.1 p.1.2, p.2)) =
      sourceEquation F u D p := by
  rw [← SourceLocalEquation.mapEquation_comp, decode_codedEquation]
  exact (sourceEquation_eq_map_emit F u D p).symm
def descriptorPushBound (u D : ℕ) : ℕ :=
  ((localInputs u D).map (fun state => (descriptorBits u D state).length)).sum
theorem descriptorPushBound_le (u D : ℕ) :
    descriptorPushBound u D ≤
      (localInputs u D).length * (3 * (localKeyEncoding u).size + 2) := by
  have hlist (states : List (LocalInput u D)) :
      (states.map (fun state => (descriptorBits u D state).length)).sum ≤
        states.length * (3 * (localKeyEncoding u).size + 2) := by
    induction states with
    | nil => simp
    | cons state states ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hstate := descriptorBits_length_le u D state
      omega
  exact hlist (localInputs u D)
variable {K Λ : Type} [DecidableEq K]
theorem stepAux_emitDescriptor (u D : ℕ) (dst : K)
    (next : TM2.Stmt (fun _ : K => Bool) Λ (LocalInput u D))
    (state : LocalInput u D) (tapes : K → List Bool) :
    TM2.stepAux (emitDescriptor u D dst next) state tapes =
      TM2.stepAux next state
        (Function.update tapes dst (descriptorBits u D state ++ tapes dst)) :=
  MachineFiniteTable.stepAux_emit (Γ := fun _ : K => Bool) dst
    (descriptorBits u D) (localInputs u D)
    (mem_localInputs u D) next state tapes
omit [DecidableEq K] in
theorem emitDescriptor_push_bound (u D : ℕ) (dst : K)
    (next : TM2.Stmt (fun _ : K => Bool) Λ (LocalInput u D)) :
    Runtime.statementPushBound (emitDescriptor u D dst next) ≤
      descriptorPushBound u D + Runtime.statementPushBound next :=
  MachineFiniteTable.emit_push_bound (Γ := fun _ : K => Bool) dst
    (descriptorBits u D) (localInputs u D) next
theorem descriptor_output_frame (u D : ℕ) (dst : K)
    (state : LocalInput u D) (tapes : K → List Bool) (k : K) (h : k ≠ dst) :
    (Function.update tapes dst (descriptorBits u D state ++ tapes dst)) k = tapes k :=
  MachineFiniteTable.output_frame (Γ := fun _ : K => Bool) dst
    (descriptorBits u D) state tapes k h
end UniqueGamesTheorem.Foundations.Hastad.SourceDescriptorEmission
namespace UniqueGamesTheorem.Foundations.Hastad.SourceEquationEmit
open Turing Complexity
open SourceAddressDescriptors
open UniqueGamesTheorem.Reduction.CloneGap
open UniqueGamesTheorem.Reduction.MachineSubstitution
protected theorem Label.enumList_getElem?_ctorIdx_eq (x : Label) :
    Label.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
variable {K Λ σ : Type} [DecidableEq K]
end UniqueGamesTheorem.Foundations.Hastad.SourceEquationEmit
namespace UniqueGamesTheorem.Foundations.Hastad.SourceProfileBridge
open Target SourceContexts SourceOccurrences SourceLocalSignature
open Complexity
end UniqueGamesTheorem.Foundations.Hastad.SourceProfileBridge
namespace UniqueGamesTheorem.Foundations.Hastad.SourceRankPhase
open Turing Complexity
open scoped BigOperators
open Target SourceContexts SourceOccurrences SourceAddressArithmetic
variable {K Λ σ : Type} {width : Nat}
variable [DecidableEq K]
variable {u : Nat} {Extra : Type}
end UniqueGamesTheorem.Foundations.Hastad.SourceRankPhase
namespace UniqueGamesTheorem.Foundations.Hastad.SourceSignLoad
open Turing
open SourceLocalSignature
open UniqueGamesTheorem.Foundations.Complexity
variable {u : ℕ} {K Λ τ : Type} [DecidableEq K]
omit [DecidableEq K] in
theorem peekChain_pushBound (field : Position u → K) (exit : Option Λ)
    (cells : List (Position u)) :
    Runtime.statementPushBound (peekChain (τ := τ) field exit cells) = 0 := by
  induction cells with
  | nil => cases exit <;> rfl
  | cons p rest ih => exact ih
omit [DecidableEq K] in
theorem statement_pushBound (field : Position u → K) (exit : Option Λ) :
    Runtime.statementPushBound (statement (τ := τ) field exit) = 0 :=
  peekChain_pushBound field exit (positions u)
end UniqueGamesTheorem.Foundations.Hastad.SourceSignLoad
end OAI
end
-- [MOD 247] OAI.Computability.UniqueGames.PCP.SourceSignaturePrepareLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Hastad.SourceSignaturePrepare
open Turing
open Target PCP SourceContexts SourceOccurrences SourceLocalSignature SourceProfileBridge
open UniqueGamesTheorem.Foundations.Complexity
variable {u : ℕ} {Extra τ : Type}
theorem fill_frame (base : Arena u Extra → List Bool)
    (localTapes : MachineFieldProfile.Tape (Width u) → List Bool)
    (a : Arena u Extra) (h : unplace a = none) : fill base localTapes a = base a := by
  simp only [fill, h]
variable [DecidableEq Extra]
end UniqueGamesTheorem.Foundations.Hastad.SourceSignaturePrepare
namespace UniqueGamesTheorem.Foundations.Hastad.SourceContextPrepare
open Turing UniqueGamesTheorem.Foundations.Complexity
open Target PCP SourceContexts SourceOccurrences SourceLocalSignature SourceProfileBridge
variable {u : Nat} {Extra τ : Type}
variable [DecidableEq Extra]
end UniqueGamesTheorem.Foundations.Hastad.SourceContextPrepare
noncomputable section
namespace UniqueGamesTheorem.Foundations.Hastad.SourceSoundness
open scoped BigOperators
open Target SourceContexts SourceOccurrences SourceGame
end UniqueGamesTheorem.Foundations.Hastad.SourceSoundness
end
namespace UniqueGamesTheorem.Foundations.Hastad.SourceTestEmit
open Turing
open Target SourceContexts SourceOccurrences SourceLocalSignature SourceLocalEquation
open SourceAddressDescriptors SourceEquationEmit
open UniqueGamesTheorem.Reduction.CloneGap
open Complexity
variable {K : Type} [DecidableEq K]
end UniqueGamesTheorem.Foundations.Hastad.SourceTestEmit
namespace UniqueGamesTheorem.Foundations.Hastad.SourceTestAppend
open Turing Complexity
open Target SourceContexts SourceOccurrences SourceLocalSignature SourceLocalEquation
open SourceAddressDescriptors SourceEquationEmit SourceTestEmit
variable {K Λ : Type} [DecidableEq K]
end UniqueGamesTheorem.Foundations.Hastad.SourceTestAppend
end OAI
end
-- [MOD 248] OAI.Computability.UniqueGames.PCP.SourceQueryLoopLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Hastad.SourceQueryLoop
open Turing Complexity Target SourceContexts SourceOccurrences
open SourceLocalSignature SourceLocalEquation
variable {K Λ : Type} [DecidableEq K]
end UniqueGamesTheorem.Foundations.Hastad.SourceQueryLoop
section
namespace UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding
open UniqueGamesTheorem.Foundations.Complexity.MachineTupleOdometer
theorem enumerate_function {α β : Type} (a : Encoding α) (b : Encoding β) :
    (a.function b).enumerate =
      (tupleOrder b.size a.size).map (decodeTuple a b) := by
  simp only [tupleOrder, List.map_ofFn]
  rfl
end UniqueGamesTheorem.Foundations.Hastad.SourceOccurrences.Encoding
namespace UniqueGamesTheorem.Foundations.Hastad.SourceLoopOrder
open Complexity Complexity.MachineTupleOdometer
open Target SourceContexts SourceOccurrences
open UniqueGamesTheorem.Reduction
theorem testTapeEncoding_eq_tupleTapeOrder (u D : ℕ) :
    (testTapeEncoding u D).enumerate = tupleTapeOrder u D := by
  rw [SourceEnumeration.testTapeEncoding_enumerate]
  simp only [tupleTapeOrder, Encoding.enumerate_function,
    List.flatMap_map, List.map_map, Function.comp_def]
  rfl
theorem testTapeEncoding_flatMap_tupleTapeOrder {α : Type} (u D : ℕ)
    (emit : SourceTape.TestTape (I u) (J u) D → List α) :
    (testTapeEncoding u D).enumerate.flatMap emit =
      (tupleTapeOrder u D).flatMap emit := by
  rw [testTapeEncoding_eq_tupleTapeOrder]
theorem query_prefixBits_eq_tupleTapeOrder (u D : ℕ)
    (fallback : SourceQueryLoop.Query u D) (values : Fin 3 → ℕ)
    (signature : SourceLocalSignature.Signature u) :
    SourceQueryLoop.prefixBits u D (rankedQuery u D fallback) values signature
        (testTapeEncoding u D).size =
      (tupleTapeOrder u D).flatMap
        (fun query => SourceTestAppend.equationBits u D values (signature, query)) := by
  rw [query_prefixBits_eq_enumerate, testTapeEncoding_eq_tupleTapeOrder]
def tupleSourceOrder (F : Formula) (u D : ℕ) : List (SourceIndex F u D) :=
  (tupleOrder F.clauses.length u).flatMap (fun c =>
    (tupleOrder 3 u).flatMap (fun s =>
      (tupleTapeOrder u D).map (fun t =>
        ((c, Encoding.decodeTuple (Encoding.fin u) slotEncoding s), t))))
theorem sourceIndexEncoding_eq_tupleSourceOrder (F : Formula) (u D : ℕ) :
    (sourceIndexEncoding F u D).enumerate = tupleSourceOrder F u D := by
  rw [SourceEnumeration.sourceIndexEncoding_enumerate]
  simp only [tupleSourceOrder, tupleTapeOrder, clauseEncoding, slotContextEncoding,
    Encoding.enumerate_function, List.flatMap_map, List.map_map, Function.comp_def]
  apply List.flatMap_congr
  intro c hc
  apply List.flatMap_congr
  intro slots hslots
  erw [List.map_flatMap]
  apply List.flatMap_congr
  intro first hfirst
  erw [List.map_flatMap]
  apply List.flatMap_congr
  intro second hsecond
  erw [List.map_map]
  rfl
theorem rawSourceList_eq_tupleOrder (F : Formula) (u D : ℕ) :
    rawSourceList F u D = (tupleSourceOrder F u D).map (sourceEquation F u D) := by
  unfold rawSourceList occurrenceList
  rw [sourceIndexEncoding_eq_tupleSourceOrder]
theorem sourceList_eq_tupleOrder (F : Formula) (u D : ℕ) (hne : F.clauses ≠ []) :
    sourceList F u D = (tupleSourceOrder F u D).map (sourceEquation F u D) := by
  rw [sourceList_nonempty F u D hne, rawSourceList_eq_tupleOrder]
theorem rawSourceList_flatMap_tupleOrder {α : Type} (F : Formula) (u D : ℕ)
    (emit : CloneGap.Equation (Fin (nBits F u)) → List α) :
    (rawSourceList F u D).flatMap emit =
      (tupleSourceOrder F u D).flatMap (fun p => emit (sourceEquation F u D p)) := by
  rw [rawSourceList_eq_tupleOrder]
  simp only [List.flatMap_map]
def reverseAppend {α β : Type} (encode : α → List β)
    (accumulator : List β) (record : α) : List β :=
  (encode record).reverse ++ accumulator
theorem foldl_reverseAppend {α β : Type} (encode : α → List β)
    (records : List α) (accumulator : List β) :
    records.foldl (reverseAppend encode) accumulator =
      (records.flatMap encode).reverse ++ accumulator := by
  induction records generalizing accumulator with
  | nil => simp
  | cons record records ih =>
    simp only [List.foldl_cons, ih, reverseAppend, List.flatMap_cons,
      List.reverse_append, List.append_assoc]
theorem foldl_reverseAppend_header {α β : Type} (encode : α → List β)
    (records : List α) (header : List β) :
    records.foldl (reverseAppend encode) header.reverse =
      (header ++ records.flatMap encode).reverse := by
  rw [foldl_reverseAppend, List.reverse_append]
theorem foldl_reverseAppend_prefix {α β : Type} (encode : α → List β)
    (emitted remaining : List α) (header : List β) :
    (emitted ++ remaining).foldl (reverseAppend encode) header.reverse =
      remaining.foldl (reverseAppend encode)
        (header ++ emitted.flatMap encode).reverse := by
  rw [List.foldl_append, foldl_reverseAppend_header]
theorem foldl_resultTapes {α K : Type} [DecidableEq K]
    (layout : SourceTestAppend.Layout K) (encode : α → List Bool)
    (records : List α) (base : K → List Bool) :
    records.foldl (fun tapes record =>
        SourceTestAppend.resultTapes layout tapes (encode record)) base =
      Function.update base layout.accumulator
        ((records.flatMap encode).reverse ++ base layout.accumulator) := by
  induction records generalizing base with
  | nil =>
    funext k
    by_cases hk : k = layout.accumulator <;> simp [hk]
  | cons record records ih =>
    simp only [List.foldl_cons, ih]
    funext k
    by_cases hk : k = layout.accumulator <;>
      simp [SourceTestAppend.resultTapes, hk, List.flatMap_cons,
        List.reverse_append, List.append_assoc]
theorem input_reverse_accumulator (input : SourceEncoding.Input) :
    input.equations.foldl
        (reverseAppend (fun e => encodeWords (SourceEncoding.equationWords e)))
        (encodeWords [input.variables, input.equations.length]).reverse =
      (SourceEncoding.inputBits input).reverse := by
  rw [foldl_reverseAppend_header, inputBits_eq_header_records]
theorem sourceInput_tuple_reverse_accumulator (F : Formula) (u D : ℕ)
    (hD : 0 < D) (hne : F.clauses ≠ []) :
    (tupleSourceOrder F u D).foldl
        (reverseAppend (fun p => encodeWords
          (SourceEncoding.equationWords (sourceEquation F u D p))))
        (encodeWords [nBits F u, (sourceList F u D).length]).reverse =
      (SourceEncoding.inputBits (sourceInput F u D hD)).reverse := by
  rw [← input_reverse_accumulator (sourceInput F u D hD)]
  change _ = (sourceList F u D).foldl
    (reverseAppend (fun e => encodeWords (SourceEncoding.equationWords e)))
    (encodeWords [nBits F u, (sourceList F u D).length]).reverse
  rw [sourceList_eq_tupleOrder F u D hne, List.foldl_map]
  rfl
theorem finalReverse_steps (input : SourceEncoding.Input) (register : Option Bool) :
    MachineReverse.next^[(SourceEncoding.inputBits input).length + 1]
      (some (MachineReverse.running
        (input.equations.foldl
          (reverseAppend (fun e => encodeWords (SourceEncoding.equationWords e)))
          (encodeWords [input.variables, input.equations.length]).reverse)
        [] register)) =
      some (MachineReverse.halted (SourceEncoding.inputBits input)) := by
  rw [input_reverse_accumulator]
  simpa only [List.length_reverse, List.reverse_reverse, List.append_nil] using
    MachineReverse.reverse_steps (SourceEncoding.inputBits input).reverse [] register
end UniqueGamesTheorem.Foundations.Hastad.SourceLoopOrder
end
namespace UniqueGamesTheorem.Foundations.Hastad.SourceOdometerSchedule
open Turing Complexity MachineTupleOdometer
open Reduction.MachineTransfer
variable {u m : ℕ} {Extra Λ σ : Type} [DecidableEq Extra]
omit [DecidableEq Extra] in
@[simp] theorem setDigits_extra (m : ℕ) {q : ℕ} (digits : Fin q → ℕ)
    (base : Tape u Extra → List Bool) (a : Extra) :
    setDigits m digits base (.extra a) = base (.extra a) := rfl
omit [DecidableEq Extra] in
@[simp] theorem initial_current (base : Tape u Extra → List Bool)
    (bodyLabel : Λ) (canonical : σ) (i : Fin u) :
    (initialConfiguration (m := m) u bodyLabel canonical base).stk (.current i) =
      encodeWord 0 := by simp [initialConfiguration, configuration, setDigits]
omit [DecidableEq Extra] in
@[simp] theorem initial_remaining (base : Tape u Extra → List Bool)
    (bodyLabel : Λ) (canonical : σ) (i : Fin u) :
    (initialConfiguration (m := m) u bodyLabel canonical base).stk (.remaining i) =
      encodeWord (m - 1) := by simp [initialConfiguration, configuration, setDigits]
@[simp] theorem final_current (base : Tape u Extra → List Bool)
    (exitLabel : Λ) (canonical : σ) (accumulator : Extra)
    (bits : (Fin u → Fin m) → List Bool) (i : Fin u) :
    (finalConfiguration exitLabel canonical accumulator base bits).stk (.current i) =
      encodeWord 0 := by simp [finalConfiguration, configuration, setDigits]
@[simp] theorem final_remaining (base : Tape u Extra → List Bool)
    (exitLabel : Λ) (canonical : σ) (accumulator : Extra)
    (bits : (Fin u → Fin m) → List Bool) (i : Fin u) :
    (finalConfiguration exitLabel canonical accumulator base bits).stk (.remaining i) =
      encodeWord (m - 1) := by simp [finalConfiguration, configuration, setDigits]
@[simp] theorem final_accumulator (base : Tape u Extra → List Bool)
    (exitLabel : Λ) (canonical : σ) (accumulator : Extra)
    (bits : (Fin u → Fin m) → List Bool) :
    (finalConfiguration exitLabel canonical accumulator base bits).stk (.extra accumulator) =
      ((tupleOrder m u).flatMap bits).reverse ++ base (.extra accumulator) := by
  simp [finalConfiguration, configuration, allBits]
end UniqueGamesTheorem.Foundations.Hastad.SourceOdometerSchedule
end OAI
end
-- [MOD 249] OAI.Computability.UniqueGames.PCP.SourceContextClear
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Hastad.SourceContextClear
open Turing Complexity MachineComposition
variable {u : Nat} {Extra : Type}
variable [DecidableEq Extra]
end UniqueGamesTheorem.Foundations.Hastad.SourceContextClear
end
end OAI
end
-- [MOD 250] OAI.Computability.UniqueGames.PCP.SourceHeaderAccumulate
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Hastad.SourceHeaderAccumulate
open Turing UniqueGamesTheorem.Foundations.Complexity
open MachineComposition
open UniqueGamesTheorem.Reduction.MachineTransfer
variable {K Λ σ : Type} [DecidableEq K]
@[simp] theorem result_count (layout : Layout K) (base : K → List Bool) (nBits count : Nat) :
    resultTapes layout base nBits count layout.count = [] := by
  simp [resultTapes, layout.count_accumulator]
@[simp] theorem result_accumulator (layout : Layout K) (base : K → List Bool) (nBits count : Nat) :
    resultTapes layout base nBits count layout.accumulator =
      (encodeWords [nBits, count]).reverse ++ base layout.accumulator := by
  simp [resultTapes]
theorem result_frame (layout : Layout K) (base : K → List Bool) (nBits count : Nat)
    (k : K) (hb : k ≠ layout.bits) (hc : k ≠ layout.count) (ha : k ≠ layout.accumulator) :
    resultTapes layout base nBits count k = base k := by
  simp [resultTapes, hb, hc, ha]
@[simp] theorem inTime_steps (layout : Layout K) (labels : Bool → Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt (fun _ : K => Bool) Λ (σ × Option Bool))
    (atLabels : ∀ l, program (labels l) = statement layout labels exit l)
    (base : K → List Bool) (nBits count : Nat)
    (hbits : base layout.bits = encodeWord nBits)
    (hcount : base layout.count = encodeWord count) (ambient : σ) (register : Option Bool) :
    (inTime layout labels exit program atLabels base nBits count hbits hcount ambient register).steps =
      nBits + count + 4 := rfl
theorem source_inputBits_header (input : UniqueGamesTheorem.Reduction.SourceEncoding.Input) :
    UniqueGamesTheorem.Reduction.SourceEncoding.inputBits input =
      encodeWords [input.variables, input.equations.length] ++
        encodeWords (input.equations.flatMap UniqueGamesTheorem.Reduction.SourceEncoding.equationWords) := by
  simp only [UniqueGamesTheorem.Reduction.SourceEncoding.inputBits,
    UniqueGamesTheorem.Reduction.SourceEncoding.inputWords, encodeWords_append]
end UniqueGamesTheorem.Foundations.Hastad.SourceHeaderAccumulate
end
end OAI
end
-- [MOD 251] OAI.Computability.UniqueGames.Machines.MachineProductFieldLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Explicit.MachineProductField
section
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineComposition
open UniqueGamesTheorem.Reduction.MachineTransfer
variable {K Λ σ : Type} [DecidableEq K] {width : Nat}
end
open UniqueGamesTheorem.Foundations.Complexity
open UniqueGamesTheorem.Reduction.MachineTransfer
variable {K : Type} [DecidableEq K] {width : Nat}
theorem final_ready (slots : Layout width ↪ K) (values : List Nat) (coefficient : Nat)
    (indices offsets fields : Fin width → Nat) (base : K → List Bool)
    (ready : Ready slots base) (value : Nat) :
    Ready slots (finalTapes slots values coefficient indices offsets fields base value) := by
  rw [finalTapes_eq slots values coefficient indices offsets fields base ready value]
  exact ready.output_update slots base _
end UniqueGamesTheorem.Explicit.MachineProductField
namespace UniqueGamesTheorem.Explicit.MachineProductPower
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineComposition
open UniqueGamesTheorem.Reduction.MachineTransfer
variable {K Λ σ : Type} [DecidableEq K] {exponent : Nat}
theorem powerTrace (slots : MachineHorner.Layout (exponent + 1) ↪ K) (output : K)
    (outside : ∀ i, output ≠ slots i) (labels : Label exponent → Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt (fun _ : K => Bool) Λ (MachineHorner.State σ))
    (atLabels : ∀ l, program (labels l) = instruction slots output labels exit l)
    (base : K → List Bool) (radix : Nat)
    (radixWord : base (slots (.inl 0)) = encodeWord radix)
    (digitWords : ∀ i : Fin (exponent + 1), base (slots (.inr i)) = encodeWord (digits i.val))
    (clean : MachineHorner.Clean slots base) (fieldEmpty : base (slots (.inl 3)) = [])
    (ambient : σ) (register : Option Bool) :
    (advance (TM2.step program))^[steps radix exponent]
      (some ⟨some (labels (.inl .start)), ((ambient, ()), register), base⟩) =
      some ⟨exit, ((ambient, ()), none),
        Function.update base output ((encodeWord (radix ^ exponent)).reverse ++ base output)⟩ := by
  have horner := MachineHorner.hornerTrace slots (fun x => labels (.inl x))
    (some (labels (.inr ()))) program (fun x => atLabels (.inl x)) base radix digits
    radixWord digitWords clean ambient register
  rw [value_eq] at horner
  let after := MachineHorner.resultTapes slots base (radix ^ exponent)
  have hout : after (slots (.inl 3)) = encodeWord (radix ^ exponent) := by
    dsimp only [after]
    rw [MachineHorner.resultTapes_output, fieldEmpty, List.append_nil]
  have hacc : after output = base output :=
    MachineHorner.resultTapes_other slots base (radix ^ exponent) output (outside _)
  have emit := transferAt_fromTapes (Γ := fun _ : K => Bool)
    (slots (.inl 3)) output (Ne.symm (outside _)) id false (labels (.inr ())) exit
    program (atLabels (.inr ())) after (ambient, ()) none
  rw [hout, hacc, List.map_id, encodeWord_length] at emit
  have tapes_eq : tapesAt (slots (.inl 3)) output after []
      ((encodeWord (radix ^ exponent)).reverse ++ base output) =
      Function.update base output ((encodeWord (radix ^ exponent)).reverse ++ base output) := by
    funext k
    by_cases h1 : k = output
    · subst k; simp [tapesAt]
    · by_cases h2 : k = slots (.inl 3)
      · subst k; simp [tapesAt, h1, fieldEmpty]
      · simp [tapesAt, after, MachineHorner.resultTapes, h1, h2]
  rw [tapes_eq] at emit
  rw [show steps radix exponent = (radix ^ exponent + 2) +
    MachineHorner.steps radix digits (exponent + 1) by unfold steps; omega,
    Function.iterate_add_apply, horner]
  exact emit
end UniqueGamesTheorem.Explicit.MachineProductPower
namespace UniqueGamesTheorem.Explicit.MachineProductRow
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineComposition
variable {K Λ σ : Type} [DecidableEq K] {width : Nat}
end UniqueGamesTheorem.Explicit.MachineProductRow
namespace UniqueGamesTheorem.Explicit.MachineProductBounds
open UniqueGamesTheorem.Foundations.Complexity
variable {K : Type} [DecidableEq K] {width : Nat}
end UniqueGamesTheorem.Explicit.MachineProductBounds
namespace UniqueGamesTheorem.Foundations.Complexity.CookLevin.PolynomialMachine
noncomputable def digitBound (p : Polynomial Nat) : Nat := (highCoefficients p).sum
theorem le_sum_of_mem {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a rest ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · simp
    · have hrest := ih hm
      simp only [List.sum_cons]
      omega
theorem digit_le_bound (p : Polynomial Nat) (i : Nat) : digit p i ≤ digitBound p := by
  unfold digit
  split
  · exact le_sum_of_mem (List.getElem_mem _)
  · exact Nat.zero_le _
section LiteralFields
open Turing
open UniqueGamesTheorem.Reduction.MachineSubstitution
variable {K Λ σ : Type} [DecidableEq K]
end LiteralFields
noncomputable section
end
end UniqueGamesTheorem.Foundations.Complexity.CookLevin.PolynomialMachine
end OAI
end
-- [MOD 252] OAI.Computability.UniqueGames.PCP.SourceHeaderCounts
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Hastad.SourceHeaderCounts
open Turing Complexity
open MachineComposition
noncomputable section
namespace Eval
open CookLevin.PolynomialMachine
variable {K Λ σ : Type} [DecidableEq K]
end Eval
protected theorem Kind.enumList_getElem?_ctorIdx_eq (x : Kind) :
    Kind.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
protected theorem Control.enumList_getElem?_ctorIdx_eq (x : Control) :
    Control.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
variable {u D : Nat} {K Λ σ : Type}
variable [DecidableEq K]
theorem result_frame (slots : Layout u D ↪ K) (base : K → List Bool) (n m : Nat) (k : K)
    (hl : k ≠ control slots .leftBlockSize) (ho : k ≠ control slots .occurrenceCount)
    (hd : k ≠ control slots .dummyIndex) (hb : k ≠ control slots .bitCount) :
    resultTapes slots base n m k = base k := by
  simp [resultTapes, hl, ho, hd, hb]
@[simp] theorem result_left (slots : Layout u D ↪ K) (base : K → List Bool) (n m : Nat) :
    resultTapes slots base n m (control slots .leftBlockSize) = encodeWord (leftValue u n) := by
  simp [resultTapes]
@[simp] theorem result_dummy (slots : Layout u D ↪ K) (base : K → List Bool) (n m : Nat) :
    resultTapes slots base n m (control slots .dummyIndex) = encodeWord (dummyValue u n m) := by
  simp [resultTapes]
@[simp] theorem result_variableCount (slots : Layout u D ↪ K) (base : K → List Bool) (n m : Nat) :
    resultTapes slots base n m (control slots .variableCount) = base (control slots .variableCount) := by
  simp [resultTapes]
@[simp] theorem result_clauseCount (slots : Layout u D ↪ K) (base : K → List Bool) (n m : Nat) :
    resultTapes slots base n m (control slots .clauseCount) = base (control slots .clauseCount) := by
  simp [resultTapes]
theorem result_source_headers (slots : Layout u D ↪ K) (base : K → List Bool)
    (F : Target.Formula) (hm : 0 < F.clauses.length) :
    resultTapes slots base F.variables F.clauses.length (control slots .bitCount) =
      encodeWord (SourceOccurrences.nBits F u) ∧
    resultTapes slots base F.variables F.clauses.length (control slots .occurrenceCount) =
      encodeWord (SourceOccurrences.sourceList F u D).length := by
  simp only [result_bits, result_occurrences, bitValue_eq_nBits,
    occurrenceValue_eq_length F u D hm, and_self]
end
end UniqueGamesTheorem.Foundations.Hastad.SourceHeaderCounts
end OAI
end
-- [MOD 253] OAI.Computability.UniqueGames.PCP.SourceQueryOrderLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Hastad.SourceQueryOrder
open Turing Complexity Target SourceContexts SourceOccurrences
open SourceLocalSignature SourceAddressDescriptors SourceLoopOrder
variable {K Λ : Type} [DecidableEq K]
end UniqueGamesTheorem.Foundations.Hastad.SourceQueryOrder
namespace UniqueGamesTheorem.Foundations.Hastad.SourceRuntimeModel
open Turing Complexity SourceContexts SourceOccurrences SourceLocalSignature SourceProfileBridge
variable {u D : Nat} {Extra : Type}
end UniqueGamesTheorem.Foundations.Hastad.SourceRuntimeModel
namespace UniqueGamesTheorem.Foundations.Hastad.SourceGeneratorModel
open Turing Complexity SourceRuntimeModel
theorem control_initial (u D : Nat) (hD : 0 < D) :
    controlStateEquiv u D (initialAmbient u D hD, none) = initialState u D hD := rfl
end UniqueGamesTheorem.Foundations.Hastad.SourceGeneratorModel
namespace UniqueGamesTheorem.Foundations.Hastad.SourceStartup
open Turing Complexity SourceRuntimeModel SourceGeneratorModel
open MachineComposition
noncomputable section
variable {u D : Nat}
local instance (u D : Nat) : DecidableEq (SourceGeneratorModel.Extra u D) := Classical.decEq _
end
end UniqueGamesTheorem.Foundations.Hastad.SourceStartup
namespace UniqueGamesTheorem.Foundations.Hastad.SourceTupleTape
open Turing Complexity SourceContexts SourceRuntimeModel
variable {u : Nat} {Extra : Type}
@[simp] theorem tapes_work (base : Arena u Extra → List Bool) (s : Snapshot) :
    tapes base s .work = base .work := rfl
variable [DecidableEq Extra]
omit [DecidableEq Extra] in
theorem clear_loaded (F : Target.Formula) (c : ClauseContext F u)
    (base : Arena u Extra → List Bool) (s : Snapshot)
    (hfields : ∀ j k, base (.field j k) = []) (hindex : base .index = []) (hwork : base .work = []) :
    SourceContextClear.outputTapes (tapes (SourceContextLoad.stageTapes F c base u) s) = tapes base s := by
  rw [tapes_stageTapes]
  exact SourceContextClear.output_loaded_eq_base F c (tapes base s) hfields hindex hwork
end UniqueGamesTheorem.Foundations.Hastad.SourceTupleTape
end OAI
end
-- [MOD 254] OAI.Computability.UniqueGames.PCP.SourceRuntimeSpace
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Hastad.SourceRuntimeSpace
open Turing Complexity
open scoped BigOperators

theorem prefix_length_polynomial (tm : FinTM2) (input : List (tm.Γ tm.k₀))
    (time : Polynomial Nat) {finish : tm.Cfg}
    (run : StateTransition.EvalsToInTime tm.step (initList tm input) (some finish)
      (time.eval input.length)) :
    configurationLength tm finish ≤ (spacePolynomial tm time).eval input.length := by
  rw [spacePolynomial_eval]
  exact prefix_configurationLength tm input run
end UniqueGamesTheorem.Foundations.Hastad.SourceRuntimeSpace
end
end OAI
end
-- [MOD 255] OAI.Computability.UniqueGames.PCP.SourceTupleBody
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Hastad.SourceTupleBody
open Turing Complexity SourceContexts SourceOccurrences SourceLocalSignature
open SourceRuntimeModel SourceTupleTape
variable {u D : Nat} {Extra : Type}
section Frame
variable {K Λ Λ' σ τ S : Type} {Γ : K → Type} [DecidableEq K]
end Frame
variable [DecidableEq Extra]
end UniqueGamesTheorem.Foundations.Hastad.SourceTupleBody
end OAI
end
-- [MOD 256] OAI.Computability.UniqueGames.PCP.SourceTupleBound
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Hastad.SourceTupleBound
open Complexity SourceContexts SourceOccurrences SourceTupleBody
open Complexity.MachineComposition
variable {u D : Nat}
theorem fixed_parameters_body_bound (u D : Nat) :
    ∃ p : Polynomial Nat, ∀ (F : Target.Formula) (c : ClauseContext F u),
      bodyBudget (D := D) F c ≤ p.eval (formulaBits F).length :=
  ⟨bodyPolynomial u D, fun F c => bodyBudget_le F c⟩
end UniqueGamesTheorem.Foundations.Hastad.SourceTupleBound
end
end OAI
end
-- [MOD 257] OAI.Computability.UniqueGames.PCP.SourceGapLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Hastad.SourceGap
section Repetition
open Target SourceContexts SourceOccurrences SourceGame
open UniqueGamesTheorem.Integration.SourceParameters
open UniqueGamesTheorem.Reduction
theorem repetitionCount_pos (η ξ : ℚ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hξ : 0 < ξ) (D : ℕ) (hD : 0 < D) :
    0 < repetitionCount η ξ hη hη1 hξ D hD :=
  (repetitionLength_spec (η / 3) ξ (third_pos hη) (third_le_one hη1) hξ D hD).1
theorem source_size (η ξ : ℚ) (hη : 0 < η) (hη1 : η ≤ 1) (hξ : 0 < ξ)
    (D : ℕ) (hD : 0 < D) :
    ∃ p : Polynomial ℕ, ∀ F : Formula,
      (SourceEncoding.inputBits (source η ξ hη hη1 hξ D hD F)).length ≤
        p.eval (Complexity.formulaBits F).length :=
  SourceBounds.fixed_parameters_source_size (repetitionCount η ξ hη hη1 hξ D hD) D hD
end Repetition
open Target SourceNoiseParameter UniqueGamesTheorem.Reduction
theorem forError_size (η ξ : ℚ) (hη : 0 < η) (hη1 : η ≤ 1) (hξ : 0 < ξ) :
    ∃ p : Polynomial ℕ, ∀ F : Formula,
      (SourceEncoding.inputBits (forError η ξ hη hη1 hξ F)).length ≤
        p.eval (Complexity.formulaBits F).length :=
  source_size η ξ hη hη1 hξ (noiseDenominator ξ) (noiseDenominator_pos ξ)
end UniqueGamesTheorem.Foundations.Hastad.SourceGap
namespace UniqueGamesTheorem.Foundations.Hastad.SourceGeneratorContract
open Target Complexity
theorem inputEncoding_mk (F : Formula) (hne : F.clauses ≠ []) :
    inputEncoding ⟨F, hne⟩ = formulaBits F := rfl
end UniqueGamesTheorem.Foundations.Hastad.SourceGeneratorContract
namespace UniqueGamesTheorem.Foundations.Hastad.SourceGeneratorProgram
open Turing Complexity SourceGeneratorModel
noncomputable section
local instance (u D : Nat) : DecidableEq (Extra u D) := Classical.decEq _
theorem finite_work_alphabets (u D : Nat) (hD : 0 < D)
    (k : (machine u D hD).K) : Finite ((machine u D hD).Γ k) := by
  change Finite Bool
  infer_instance
end
end UniqueGamesTheorem.Foundations.Hastad.SourceGeneratorProgram
namespace UniqueGamesTheorem.Foundations.Hastad.SourceGenerator
open Turing Complexity Target
open SourceGeneratorModel SourceGeneratorProgram SourceGeneratorContract
noncomputable section
variable {u D : Nat}
local instance : DecidableEq (Extra u D) := Classical.decEq _
end
end UniqueGamesTheorem.Foundations.Hastad.SourceGenerator
namespace UniqueGamesTheorem.Foundations.Hastad.SourceGeneratorTraversal
open Turing Complexity SourceContexts SourceOccurrences SourceRuntimeModel
open SourceGeneratorModel SourceGeneratorProgram SourceOdometerSchedule
noncomputable section
variable {u D : Nat}
local instance (u D : Nat) : DecidableEq (SourceGeneratorModel.Extra u D) := Classical.decEq _
end
end UniqueGamesTheorem.Foundations.Hastad.SourceGeneratorTraversal
namespace UniqueGamesTheorem.Foundations.Hastad.SourceGenerator
open Turing Complexity Target
open SourceGeneratorModel SourceGeneratorProgram SourceGeneratorContract
noncomputable section
variable {u D : Nat}
local instance : DecidableEq (Extra u D) := Classical.decEq _
theorem finite_work_alphabets (u D : Nat) (hD : 0 < D)
    (k : (computableInPolyTime u D hD).tm.K) :
    Finite ((computableInPolyTime u D hD).tm.Γ k) := by
  change Finite Bool
  infer_instance
end
end UniqueGamesTheorem.Foundations.Hastad.SourceGenerator
namespace UniqueGamesTheorem.Foundations.Hastad.SourceNonempty
open Target PCP
variable {V E : Type 0} {n m : ℕ}
end UniqueGamesTheorem.Foundations.Hastad.SourceNonempty
section
noncomputable section
namespace UniqueGamesTheorem.Foundations.PCP.PCPIteration
open FiniteGraph
def polynomialDegree : Nat := AmplificationIteration.rounds RoundSize.sizeFactor
theorem sizeFactor_le_power : RoundSize.sizeFactor ≤ 2 ^ polynomialDegree :=
  (AmplificationIteration.rounds_large RoundSize.sizeFactor).le
theorem initial_satisfiable_iff (F : Target.Formula) :
    (initial F).Satisfiable ↔ F.Satisfiable :=
  AlphabetRetraction.initial64_satisfiable_iff F
theorem initial_size_positive (F : Target.Formula) : 0 < (initial F).size :=
  (initial F).size_positive
theorem initial_size_bound (F : Target.Formula) :
    (initial F).size ≤ 10 * F.clauses.length + 2 := by
  change Fintype.card (InitialGraph.CompactVertex F) +
    Fintype.card (InitialGraph.CompactDart F) ≤ _
  rw [InitialGraph.build_dart_count]
  have h := InitialGraph.build_vertex_bound F
  omega
theorem step_completeness (addresses : List Addresses) (complete : ∀ w, w ∈ addresses)
    (G : Graph) (satisfied : G.Satisfiable) : (step addresses complete G).Satisfiable :=
  AmplificationRound.completeness addresses complete G.graph satisfied
theorem step_gap (addresses : List Addresses) (complete : ∀ w, w ∈ addresses) (G : Graph) :
    min (2 * G.gap) FinalConstants.cap ≤ (step addresses complete G).gap :=
  RoundGap.amplifies addresses complete G.graph
theorem step_size (addresses : List Addresses) (complete : ∀ w, w ∈ addresses) (G : Graph) :
    (step addresses complete G).size ≤ RoundSize.sizeFactor * G.size :=
  RoundSize.output_total_le G.graph

private theorem _iter1_rounds_large (n : Nat) : n < 2 ^ AmplificationIteration.rounds n := by
  simpa [AmplificationIteration.rounds, Nat.log2_eq_log_two] using
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
private theorem _iter1_rounds_power_le {n : Nat} (hn : 0 < n) : 2 ^ AmplificationIteration.rounds n ≤ 2 * n := by
  have h := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)
  simpa [AmplificationIteration.rounds, Nat.log2_eq_log_two, pow_succ, Nat.mul_comm] using
    (Nat.mul_le_mul_right 2 h)
private theorem _iter1_blowup_rounds_le {C degree n : Nat} (hn : 0 < n) (hC : C ≤ 2 ^ degree) :
    C ^ AmplificationIteration.rounds n ≤ (2 * n) ^ degree := by
  calc
    C ^ AmplificationIteration.rounds n ≤ (2 ^ degree) ^ AmplificationIteration.rounds n := Nat.pow_le_pow_left hC _
    _ = (2 ^ AmplificationIteration.rounds n) ^ degree := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm degree (AmplificationIteration.rounds n)]
    _ ≤ (2 * n) ^ degree := Nat.pow_le_pow_left (_iter1_rounds_power_le hn) _
private theorem _iter1_min_double (u cap : ℝ) (hc : 0 ≤ cap) :
    min (2 * min u cap) cap = min (2 * u) cap := by
  by_cases hu : u ≤ cap
  · rw [min_eq_left hu]
  · have hcu : cap ≤ u := le_of_not_ge hu
    rw [min_eq_right hcu, min_eq_right (by linarith : cap ≤ 2 * cap), min_eq_right (by linarith : cap ≤ 2 * u)]
private theorem _iter1_gap {X : Type 1} (step : X → X) (gap : X → ℝ) (cap : ℝ) (hc : 0 ≤ cap)
    (amplifies : ∀ x, min (2 * gap x) cap ≤ gap (step x)) (n : Nat) (x : X) :
    min (2 ^ n * gap x) cap ≤ gap (Nat.iterate step n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : min (2 * min (2 ^ n * gap x) cap) cap ≤ min (2 * gap (Nat.iterate step n x)) cap :=
      min_le_min (mul_le_mul_of_nonneg_left ih (by norm_num)) le_rfl
    rw [_iter1_min_double _ _ hc] at hm
    have h := hm.trans (amplifies (Nat.iterate step n x))
    rw [Function.iterate_succ_apply']
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h
private theorem _iter1_preserves {X : Type 1} (step : X → X) (P : X → Prop)
    (preserves : ∀ x, P x → P (step x)) (n : Nat) (x : X) (hx : P x) : P (Nat.iterate step n x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact preserves _ ih
private theorem _iter1_size {X : Type 1} (step : X → X) (size : X → Nat) (C : Nat)
    (blowup : ∀ x, size (step x) ≤ C * size x) (n : Nat) (x : X) :
    size (Nat.iterate step n x) ≤ C ^ n * size x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (blowup (Nat.iterate step n x)).trans (Nat.mul_le_mul_left C ih)
    rw [Function.iterate_succ_apply']
    simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
private theorem _iter1_size_poly {X : Type 1} (step : X → X) (size : X → Nat)
    {C degree n : Nat} (hn : 0 < n) (hC : C ≤ 2 ^ degree)
    (blowup : ∀ x, size (step x) ≤ C * size x) (x : X) :
    size (Nat.iterate step (AmplificationIteration.rounds n) x) ≤ (2 * n) ^ degree * size x :=
  (_iter1_size step size C blowup _ x).trans
    (Nat.mul_le_mul_right _ (_iter1_blowup_rounds_le hn hC))
private theorem _iter1_reaches_cap {X : Type 1} (step : X → X) (gap : X → ℝ)
    (cap : ℝ) (hc : 0 ≤ cap) (hc1 : cap ≤ 1)
    (amplifies : ∀ x, min (2 * gap x) cap ≤ gap (step x))
    (n : Nat) (x : X) (hg : 0 ≤ gap x) (hstart : 1 ≤ (n : ℝ) * gap x) :
    cap ≤ gap (Nat.iterate step (AmplificationIteration.rounds n) x) := by
  have hp : (n : ℝ) ≤ (2 : ℝ) ^ AmplificationIteration.rounds n := by
    exact_mod_cast (Nat.le_of_lt (_iter1_rounds_large n))
  have hcap : cap ≤ (2 : ℝ) ^ AmplificationIteration.rounds n * gap x :=
    hc1.trans (hstart.trans (mul_le_mul_of_nonneg_right hp hg))
  have h := _iter1_gap step gap cap hc amplifies (AmplificationIteration.rounds n) x
  rwa [min_eq_right hcap] at h
theorem run_completeness (addresses : List Addresses) (complete : ∀ w, w ∈ addresses)
    (n : Nat) (G : Graph) (satisfied : G.Satisfiable) :
    (run addresses complete n G).Satisfiable :=
  _iter1_preserves (step addresses complete) Bundle.Satisfiable
    (step_completeness addresses complete) n G satisfied
theorem run_gap (addresses : List Addresses) (complete : ∀ w, w ∈ addresses)
    (n : Nat) (G : Graph) :
    min (2 ^ n * G.gap) FinalConstants.cap ≤ (run addresses complete n G).gap :=
  _iter1_gap (step addresses complete) Bundle.gap
    FinalConstants.cap FinalConstants.cap_positive.le (step_gap addresses complete) n G
theorem run_size (addresses : List Addresses) (complete : ∀ w, w ∈ addresses)
    (n : Nat) (G : Graph) :
    (run addresses complete n G).size ≤ RoundSize.sizeFactor ^ n * G.size :=
  _iter1_size (step addresses complete) Bundle.size RoundSize.sizeFactor
    (step_size addresses complete) n G
theorem output_completeness (addresses : List Addresses) (complete : ∀ w, w ∈ addresses)
    (F : Target.Formula) (satisfied : F.Satisfiable) :
    (output addresses complete F).Satisfiable :=
  run_completeness addresses complete (iterationCount F) (initial F)
    ((initial_satisfiable_iff F).mpr satisfied)
theorem output_gap (addresses : List Addresses) (complete : ∀ w, w ∈ addresses)
    (F : Target.Formula) (unsat : ¬ F.Satisfiable) :
    FinalConstants.cap ≤ (output addresses complete F).gap := by
  have hinitial : ¬ (initial F).Satisfiable :=
    fun h => unsat ((initial_satisfiable_iff F).mp h)
  exact _iter1_reaches_cap (step addresses complete) Bundle.gap
    FinalConstants.cap FinalConstants.cap_positive.le FinalConstants.cap_le_one
    (step_gap addresses complete) (initial F).size (initial F)
    (initial F).gap_nonnegative ((initial F).one_le_size_mul_gap hinitial)
theorem output_satisfiable_iff (addresses : List Addresses) (complete : ∀ w, w ∈ addresses)
    (F : Target.Formula) : (output addresses complete F).Satisfiable ↔ F.Satisfiable := by
  constructor
  · intro satisfied
    by_contra unsat
    have hgap := output_gap addresses complete F unsat
    rw [(output addresses complete F).gap_eq_zero_iff.mpr satisfied] at hgap
    exact (not_le_of_gt FinalConstants.cap_positive) hgap
  · exact output_completeness addresses complete F
theorem output_size_polynomial (addresses : List Addresses) (complete : ∀ w, w ∈ addresses)
    (F : Target.Formula) :
    (output addresses complete F).size ≤
      (2 * (initial F).size) ^ polynomialDegree * (initial F).size :=
  _iter1_size_poly (step addresses complete) Bundle.size
    (initial_size_positive F) sizeFactor_le_power (step_size addresses complete) (initial F)
theorem output_size_clause_bound (addresses : List Addresses) (complete : ∀ w, w ∈ addresses)
    (F : Target.Formula) :
    (output addresses complete F).size ≤
      (2 * (10 * F.clauses.length + 2)) ^ polynomialDegree * (10 * F.clauses.length + 2) := by
  have h := initial_size_bound F
  exact (output_size_polynomial addresses complete F).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) _) h)
theorem output_count_gap (addresses : List Addresses) (complete : ∀ w, w ∈ addresses)
    (F : Target.Formula) (unsat : ¬ F.Satisfiable)
    (labeling : (output addresses complete F).Vertex → Label) :
    Fintype.card (output addresses complete F).Dart ≤
      FinalConstants.walkLength * (output addresses complete F).rejectionCount labeling := by
  have h := ((output addresses complete F).le_gap_iff FinalConstants.cap).mp
    (output_gap addresses complete F unsat) labeling
  have ht : (0 : ℝ) < FinalConstants.walkLength := by
    exact_mod_cast FinalConstants.walkLength_positive
  have h' : (Fintype.card (output addresses complete F).Dart : ℝ) /
      FinalConstants.walkLength ≤
      ((output addresses complete F).rejectionCount labeling : ℝ) := by
    simpa only [FinalConstants.cap, one_div_mul_eq_div] using h
  have h'' := (div_le_iff₀ ht).mp h'
  exact_mod_cast (show (Fintype.card (output addresses complete F).Dart : ℝ) ≤
    (FinalConstants.walkLength : ℝ) *
      ((output addresses complete F).rejectionCount labeling : ℝ) by
        simpa only [mul_comm] using h'')
section FinalCNF
variable (addresses : List Addresses) (complete : ∀ w, w ∈ addresses)
  (F : Target.Formula) {n m : Nat}
  (vertices : (output addresses complete F).Vertex ≃ Fin n)
  (darts : (output addresses complete F).Dart ≃ Fin m)
def finalCNF : Target.Formula :=
  FinalBooleanVerifier.cnf (output addresses complete F).graph vertices darts
theorem finalCNF_satisfiable_iff :
    (finalCNF addresses complete F vertices darts).Satisfiable ↔ F.Satisfiable :=
  (FinalBooleanVerifier.cnf_satisfiable_iff _ vertices darts).trans
    (output_satisfiable_iff addresses complete F)
theorem finalCNF_clause_count :
    (finalCNF addresses complete F vertices darts).clauses.length = m * 40960 :=
  FinalBooleanVerifier.cnf_clause_count _ vertices darts
theorem finalCNF_variable_count :
    (finalCNF addresses complete F vertices darts).variables = n * 6 + m * 36864 :=
  FinalBooleanVerifier.cnf_variable_count _ vertices darts
theorem finalCNF_nonempty : (finalCNF addresses complete F vertices darts).clauses ≠ [] := by
  have hm : Fintype.card (output addresses complete F).Dart = m := by
    simpa only [Fintype.card_fin] using Fintype.card_congr darts
  have hpositive : 0 < m := hm ▸ (Fintype.card_pos :
    0 < Fintype.card (output addresses complete F).Dart)
  exact FinalBooleanVerifier.cnf_nonempty _ vertices darts hpositive
theorem finalCNF_gap (unsat : ¬ F.Satisfiable)
    (assignment : Fin (finalCNF addresses complete F vertices darts).variables → Bool) :
    (finalCNF addresses complete F vertices darts).clauses.length ≤
      (FinalConstants.walkLength * 40960) *
        NameCompaction.failedCount (finalCNF addresses complete F vertices darts) assignment := by
  have source (labeling : (output addresses complete F).Vertex → Label) :
      1 * Fintype.card (output addresses complete F).Dart ≤
        FinalConstants.walkLength * (output addresses complete F).graph.rejectionCount labeling := by
    simpa only [one_mul, Bundle.rejectionCount] using output_count_gap addresses complete F unsat labeling
  simpa only [one_mul, finalCNF] using FinalBooleanVerifier.cnf_gap
    (output addresses complete F).graph vertices darts 1 FinalConstants.walkLength source assignment
theorem finalCNF_clauseGap (unsat : ¬ F.Satisfiable) :
    Hastad.SourceGap.ClauseGap (finalCNF addresses complete F vertices darts) finalClauseGap :=
  Hastad.SourceNonempty.cnf_clauseGap_unit (output addresses complete F).graph
    vertices darts FinalConstants.walkLength FinalConstants.walkLength_positive
    (output_count_gap addresses complete F unsat)
theorem finalCNF_total_size :
    (finalCNF addresses complete F vertices darts).variables +
        (finalCNF addresses complete F vertices darts).clauses.length ≤
      77824 * (output addresses complete F).size := by
  have hn : Fintype.card (output addresses complete F).Vertex = n := by
    simpa only [Fintype.card_fin] using Fintype.card_congr vertices
  have hm : Fintype.card (output addresses complete F).Dart = m := by
    simpa only [Fintype.card_fin] using Fintype.card_congr darts
  have hsize : (output addresses complete F).size = n + m := congrArg₂ Nat.add hn hm
  calc
    _ = n * 6 + m * 36864 + m * 40960 :=
      congrArg₂ Nat.add (finalCNF_variable_count addresses complete F vertices darts)
        (finalCNF_clause_count addresses complete F vertices darts)
    _ ≤ 77824 * (n + m) := by omega
    _ = 77824 * (output addresses complete F).size :=
      congrArg (fun k => 77824 * k) hsize.symm
theorem finalCNF_polynomial_size :
    (finalCNF addresses complete F vertices darts).variables +
        (finalCNF addresses complete F vertices darts).clauses.length ≤
      77824 * ((2 * (10 * F.clauses.length + 2)) ^ polynomialDegree *
        (10 * F.clauses.length + 2)) :=
  (finalCNF_total_size addresses complete F vertices darts).trans
    (Nat.mul_le_mul_left _ (output_size_clause_bound addresses complete F))
end FinalCNF
end UniqueGamesTheorem.Foundations.PCP.PCPIteration
end
end
end OAI
end
-- [MOD 258] OAI.Computability.UniqueGames.PCP.FinalTableFormula
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.FinalTableFormula
open Target Complexity
theorem total_size_le (table : GraphTables.Table) :
    (output table).variables + (output table).clauses.length ≤
      77824 * (table.vertices + table.darts) := by
  have hv := variable_count table
  have hc := clause_count table
  omega
end UniqueGamesTheorem.Foundations.PCP.FinalTableFormula
end
end OAI
end
-- [MOD 259] OAI.Computability.UniqueGames.Machines.FinalCNFOutputLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.FinalCNFMachine.Program
open PCP
section Alphabet
open PCP.AlphabetTable
theorem headerPlan_eq_formulaHeader (table : GraphTables.Table) (tail head row : Nat)
    (ambient : Ambient) :
    headerPlan.flatMap (Emitter.commandBits
      (values table.vertices table.darts tail head row) ambient) = formulaHeader table :=
  headerPlan_bits table.vertices table.darts tail head row ambient
theorem emitted_output_eq (table : GraphTables.Table) (tail head row : Nat)
    (ambient : Ambient) :
    headerPlan.flatMap (Emitter.commandBits
      (values table.vertices table.darts tail head row) ambient) ++
      outputStream rowPlan table (List.finRange table.darts) =
        formulaBits (FinalTableFormula.output table) := by
  rw [headerPlan_eq_formulaHeader]
  exact header_append_outputStream table
theorem reversed_accumulator_output (table : GraphTables.Table) :
    (formulaHeader table ++ outputStream rowPlan table (List.finRange table.darts)).reverse.reverse =
      formulaBits (FinalTableFormula.output table) := by
  rw [List.reverse_reverse, header_append_outputStream]
theorem accumulator_length_bound (table : GraphTables.Table) :
    (formulaHeader table ++ outputStream rowPlan table (List.finRange table.darts)).reverse.length ≤
      FinalTableFormula.sizePolynomial.eval (GraphTables.tableBits table).length := by
  rw [List.length_reverse, header_append_outputStream]
  exact FinalTableFormula.formulaBits_length_le_polynomial table
end Alphabet
theorem rowTime_expanded (N : Nat) : rowTime rowPlan N = 2580492 * N + 5160975 := by
  rw [rowTime, rowPlan_length]
  omega
theorem phaseTimePolynomial_eval_expanded (N : Nat) :
    phaseTimePolynomial.eval N = 4532428812 * N ^ 2 + 5484585 * N + 56 := by
  rw [phaseTimePolynomial_eval, headerTimePolynomial_eval, rowTime_expanded,
    FinalTableFormula.sizePolynomial_eval]
  ring
theorem finalTime_le (C N workLength : Nat)
    (workBound : workLength ≤ N + phaseTimePolynomial.eval N * C) :
    phaseTimePolynomial.eval N + 12 * (workLength + 1) + 1 ≤
      (finalTimePolynomial C).eval N := by
  have h := Nat.mul_le_mul_left 12 (Nat.add_le_add_right workBound 1)
  rw [finalTimePolynomial_eval]
  omega
open Turing
end UniqueGamesTheorem.Foundations.Complexity.FinalCNFMachine.Program
end OAI
end
end

theorem OMA.solution : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _c0 _c1 _c2 _c3 _c4 _c5 _c6 _c7
  exact {
    t0 := OAI.UniqueGamesTheorem.Explicit.MachineProductPower.powerTrace
  }
