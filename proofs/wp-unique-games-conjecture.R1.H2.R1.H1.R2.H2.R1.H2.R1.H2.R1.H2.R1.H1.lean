import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/Computability/UniqueGames (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 skeleton block B04 H1: mods 162..178)
-/
section
open scoped Classical BigOperators
variable [_c0 : UgcCut0] [_c1 : UgcCut1] [_c2 : UgcCut2] [_c3 : UgcCut3]
-- [MOD 162] OAI.Computability.UniqueGames.Machines.MachineCopy
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachineCopy
open Turing
variable {K Λ σ β : Type} [DecidableEq K]
end UniqueGamesTheorem.Foundations.Complexity.MachineCopy
end
end OAI
end
-- [MOD 163] OAI.Computability.UniqueGames.Machines.MachineDrain
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachineDrain
open Turing
variable {K Λ σ : Type} [DecidableEq K]
end UniqueGamesTheorem.Foundations.Complexity.MachineDrain
end
end OAI
end
-- [MOD 164] OAI.Computability.UniqueGames.Machines.MachineLogCounter
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineLogCounter
open Turing
end UniqueGamesTheorem.Foundations.Complexity.MachineLogCounter
end OAI
end
-- [MOD 165] OAI.Computability.UniqueGames.Machines.GraphCounterModel
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.GraphCounterModel
open Turing
protected theorem ExtraTape.enumList_getElem?_ctorIdx_eq (x : ExtraTape) :
    ExtraTape.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
protected theorem ExtraLabel.enumList_getElem?_ctorIdx_eq (x : ExtraLabel) :
    ExtraLabel.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
end UniqueGamesTheorem.Foundations.Complexity.GraphCounterModel
end OAI
end
-- [MOD 166] OAI.Computability.UniqueGames.Machines.GraphCounterFinish
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.GraphCounterFinish
open Turing GraphCounterModel
end UniqueGamesTheorem.Foundations.Complexity.GraphCounterFinish
end OAI
end
-- [MOD 167] OAI.Computability.UniqueGames.PCP.AssignmentTester
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Foundations.PCP.AssignmentTester
open UniqueGamesTheorem.Foundations.Hastad
open scoped BigOperators
open Finset
variable {A : Type 0} [Fintype A] [DecidableEq A]
theorem distance_nonneg {K : Type 0} [Fintype K] (f g : K → Bool) :
    0 ≤ distance f g := by
  apply Finset.expect_nonneg
  intro k _
  exact disagree_nonneg _ _
variable {K : Type 0} [Fintype K] [Nonempty K]
omit [Nonempty K] in
theorem tester_perfect_completeness (label : A → K → Bool) (a : A) :
    testerReject label (label a) (fun f => f a) = 0 := by
  have hb : blrReject (fun f : Cube A => f a) = 0 := by
    simp [blrReject, cubeXor, disagree]
  have ha : andReject (fun f : Cube A => f a) = 0 := by
    simp [andReject, selfCorrect_dictator, cubeAnd, disagree]
  have hu : unitReject (fun f : Cube A => f a) = 0 := by
    simp [unitReject, selfCorrect_dictator, disagree]
  have hi : inputReject label (label a) (fun f => f a) = 0 := by
    simp [inputReject, selfCorrect_dictator, disagree]
  simp [testerReject, hb, ha, hu, hi]
section
omit [Fintype A] [DecidableEq A] [Fintype K] [Nonempty K]
end
end UniqueGamesTheorem.Foundations.PCP.AssignmentTester
end
end
end OAI
end
-- [MOD 168] OAI.Computability.UniqueGames.PCP.CodeComposition
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Foundations.PCP.CodeComposition
open scoped BigOperators
open UniqueGamesTheorem.Foundations.Hastad
@[simp] theorem disagreement_self (a : Bool) : disagreement a a = 0 := by
  simp [disagreement]
theorem disagreement_le_one (a b : Bool) : disagreement a b ≤ 1 := by
  cases a <;> cases b <;> norm_num [disagreement]
@[simp] theorem relativeDistance_self {X : Type 0} [Fintype X] (f : X → Bool) :
    relativeDistance f f = 0 := by
  simp [relativeDistance]
end UniqueGamesTheorem.Foundations.PCP.CodeComposition
end
end
end OAI
end
-- [MOD 169] OAI.Computability.UniqueGames.PCP.AlphabetReductionLemmas
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Foundations.PCP.AlphabetReduction
open UniqueGamesTheorem.Foundations.Hastad
open CodeComposition
variable {A : Type 0} [Fintype A] [DecidableEq A] [Nonempty A]
omit [Nonempty A] in
theorem honest_edge_tester (accepts : A → A → Bool) (a b : A)
    (hab : accepts a b = true) :
    edgeTesterReject accepts (codeword a) (codeword b)
      (fun f => f ⟨(a, b), hab⟩) = 0 := by
  unfold edgeTesterReject
  rw [AssignmentTester.explicitTesterReject_eq]
  exact AssignmentTester.tester_perfect_completeness
    (pairEncoding accepts) ⟨(a, b), hab⟩
end UniqueGamesTheorem.Foundations.PCP.AlphabetReduction
end
end
section
namespace UniqueGamesTheorem.Foundations.PCP
namespace ConstraintGraph
variable {V E A : Type 0}
@[simp] theorem head_reverse (G : ConstraintGraph V E A) (e : E) :
    G.head (G.reverse e) = G.tail e := by
  simp only [head, G.reverse_involutive e]
@[simp] theorem edgeSatisfied_reverse (G : ConstraintGraph V E A)
    (labeling : V → A) (e : E) :
    G.edgeSatisfied labeling (G.reverse e) = G.edgeSatisfied labeling e := by
  simpa only [edgeSatisfied, head, G.reverse_involutive e] using
    G.reverse_accepts e (labeling (G.tail e)) (labeling (G.tail (G.reverse e)))
theorem rejectionCount_le [Fintype E] (G : ConstraintGraph V E A)
    (labeling : V → A) : G.rejectionCount labeling ≤ Fintype.card E := by
  exact Finset.card_le_card (Finset.filter_subset _ _)
end ConstraintGraph
end UniqueGamesTheorem.Foundations.PCP
end
section
noncomputable section
namespace UniqueGamesTheorem.Foundations.PCP.ConstraintGraph
variable {V E A : Type 0}
section Minimum
variable [Fintype V] [Fintype E] [Fintype A] [Nonempty A]
theorem le_minimumRejections_iff (G : ConstraintGraph V E A) (bound : Nat) :
    bound ≤ G.minimumRejections ↔ ∀ labeling : V → A, bound ≤ G.rejectionCount labeling := by
  constructor
  · intro h labeling
    exact h.trans (G.minimumRejections_le labeling)
  · intro h
    obtain ⟨labeling, heq⟩ := G.exists_minimizer
    rw [← heq]
    exact h labeling
theorem minimumRejections_le_card (G : ConstraintGraph V E A) :
    G.minimumRejections ≤ Fintype.card E := by
  obtain ⟨labeling, heq⟩ := G.exists_minimizer
  rw [← heq]
  exact G.rejectionCount_le labeling
theorem gap_le_one [Nonempty E] (G : ConstraintGraph V E A) : G.gap ≤ 1 := by
  have he : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ he).mpr
  simpa only [one_mul] using (Nat.cast_le.mpr G.minimumRejections_le_card :
    (G.minimumRejections : ℝ) ≤ (Fintype.card E : ℝ))
theorem gap_eq_zero_iff [Nonempty E] (G : ConstraintGraph V E A) :
    G.gap = 0 ↔ G.Satisfiable := by
  have he : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [gap, div_eq_zero_iff, he, or_false, Nat.cast_eq_zero]
  exact G.minimumRejections_eq_zero_iff
end Minimum
section Reindex
variable {W D B : Type 0}
variable [Fintype V] [Fintype E] [Fintype A] [Nonempty A]
  [Fintype W] [Fintype D] [Fintype B] [Nonempty B]
theorem gap_reindex (G : ConstraintGraph V E A)
    (vertices : V ≃ W) (darts : E ≃ D) (labels : A ≃ B) :
    (G.reindex vertices darts labels).gap = G.gap := by
  unfold gap
  rw [minimumRejections_reindex, Fintype.card_congr darts]
end Reindex
end UniqueGamesTheorem.Foundations.PCP.ConstraintGraph
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Foundations.PCP.FiniteGraph
namespace Bundle
variable {A : Type}
instance instNonemptyVertex (G : Bundle A) : Nonempty G.Vertex := by
  obtain ⟨d⟩ := G.dartNonempty
  exact ⟨G.graph.tail d⟩
theorem size_positive (G : Bundle A) : 0 < G.size :=
  lt_of_lt_of_le (Fintype.card_pos : 0 < Fintype.card G.Dart) (Nat.le_add_left _ _)
theorem dartCard_le_size (G : Bundle A) : Fintype.card G.Dart ≤ G.size :=
  Nat.le_add_left _ _
@[simp] theorem ofGraph_satisfiable {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [Nonempty E] (G : ConstraintGraph V E A) :
    (ofGraph G).Satisfiable ↔ G.Satisfiable := Iff.rfl
section Gap
variable [Fintype A] [Nonempty A]
theorem gap_le_one (G : Bundle A) : G.gap ≤ 1 := G.graph.gap_le_one
theorem gap_eq_zero_iff (G : Bundle A) : G.gap = 0 ↔ G.Satisfiable :=
  G.graph.gap_eq_zero_iff
theorem one_le_dartCard_mul_gap (G : Bundle A) (unsat : ¬ G.Satisfiable) :
    1 ≤ (Fintype.card G.Dart : ℝ) * G.gap := by
  have he : (0 : ℝ) < Fintype.card G.Dart := by exact_mod_cast Fintype.card_pos
  have h := (div_le_iff₀ he).mp (G.inverse_card_le_gap_of_unsatisfiable unsat)
  simpa only [mul_comm] using h
theorem one_le_size_mul_gap (G : Bundle A) (unsat : ¬ G.Satisfiable) :
    1 ≤ (G.size : ℝ) * G.gap := by
  have hsize : (Fintype.card G.Dart : ℝ) ≤ (G.size : ℝ) := by
    exact_mod_cast G.dartCard_le_size
  exact (G.one_le_dartCard_mul_gap unsat).trans
    (mul_le_mul_of_nonneg_right hsize G.gap_nonnegative)
end Gap
end Bundle
end UniqueGamesTheorem.Foundations.PCP.FiniteGraph
end
end
end OAI
end
-- [MOD 170] OAI.Computability.UniqueGames.PCP.GraphTables
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.GraphTables
open UniqueGamesTheorem.Foundations.Complexity
theorem relationIndex_val (a b : Label) :
    (relationIndex (a, b)).val = b.val + 64 * a.val := rfl
@[simp] theorem semantics_ofGraph_edgeSatisfied {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) Label) (labeling : Fin n → Label) (e : Fin m) :
    (semantics (ofGraph G)).edgeSatisfied labeling e = G.edgeSatisfied labeling e := by
  simp only [semantics_ofGraph, ConstraintGraph.edgeSatisfied]; rfl
@[simp] theorem semantics_ofGraph_rejectionCount {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) Label) (labeling : Fin n → Label) :
    (semantics (ofGraph G)).rejectionCount labeling = G.rejectionCount labeling := by
  rw [semantics_ofGraph]
  rfl
theorem tableBits_injective : Function.Injective tableBits := encoding.encode_injective
end UniqueGamesTheorem.Foundations.PCP.GraphTables
end
end OAI
end
-- [MOD 171] OAI.Computability.UniqueGames.PCP.GenericGraphTables
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.GenericGraphTables
open UniqueGamesTheorem.Foundations.Complexity
variable {q : Nat}
theorem relationIndex_val (a b : (Label q)) :
    ((relationIndex q) (a, b)).val = b.val + q * a.val := rfl
@[simp] theorem semantics_ofGraph_edgeSatisfied {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) (Label q)) (labeling : Fin n → (Label q)) (e : Fin m) :
    (semantics (ofGraph G)).edgeSatisfied labeling e = G.edgeSatisfied labeling e := by
  simp only [semantics_ofGraph, ConstraintGraph.edgeSatisfied]; rfl
@[simp] theorem semantics_ofGraph_rejectionCount {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) (Label q)) (labeling : Fin n → (Label q)) :
    (semantics (ofGraph G)).rejectionCount labeling = G.rejectionCount labeling := by
  rw [semantics_ofGraph]
  rfl
def encoding (q : Nat) : Computability.Encoding (Table q) Bool where
  encode := tableBits
  decode := (decodeTableBits q)
  decode_encode := decodeTableBits_encoded
theorem tableBits_injective : Function.Injective (tableBits (q := q)) := (encoding q).encode_injective
end UniqueGamesTheorem.Foundations.PCP.GenericGraphTables
end
end OAI
end
-- [MOD 172] OAI.Computability.UniqueGames.PCP.InputLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.AlphabetTable.Input
open UniqueGamesTheorem.Foundations.Complexity
open GenericGraphTables
variable {q n m : Nat}
def rowOffset (q e : Nat) : Nat := 2 + rowWidth q * e
def prefixWords (table : Table q) (e : Fin table.darts) : List Nat :=
  [table.vertices, table.darts] ++ ((rowList table).take e.val).flatMap rowWords
def suffixWords (table : Table q) (e : Fin table.darts) : List Nat :=
  ((rowList table).drop (e.val + 1)).flatMap rowWords
theorem prefixWords_length (table : Table q) (e : Fin table.darts) :
    (prefixWords table e).length = rowOffset q e.val := by
  simp [prefixWords, rowOffset, rowWidth, Nat.mul_comm, Nat.add_comm]
  omega
theorem tableWords_at_row (table : Table q) (e : Fin table.darts) :
    tableWords table = prefixWords table e ++
      (rowWords table.rows[e] ++ suffixWords table e) := by
  have hs := rowsWords_split (rowList table) e.val (by simpa only [rowList_length] using e.isLt)
  simp only [rowList, Vector.getElem_toList] at hs
  unfold GenericGraphTables.tableWords prefixWords suffixWords rowList
  rw [hs]
  simp only [List.append_assoc, Fin.getElem_fin]
theorem tableBits_at_row (table : Table q) (e : Fin table.darts) :
    tableBits table = encodeWords (prefixWords table e) ++
      (encodeWords (rowWords table.rows[e]) ++ encodeWords (suffixWords table e)) := by
  rw [tableBits, tableWords_at_row table e]
  simp only [encodeWords_append]
theorem tableWords_drop_row (table : Table q) (e : Fin table.darts) :
    (tableWords table).drop (rowOffset q e.val) =
      rowWords table.rows[e] ++ suffixWords table e := by
  rw [tableWords_at_row table e]
  exact List.drop_left' (l₂ := rowWords table.rows[e] ++ suffixWords table e)
    (prefixWords_length table e)
theorem tableWords_take_row (table : Table q) (e : Fin table.darts) :
    ((tableWords table).drop (rowOffset q e.val)).take (rowWidth q) =
      rowWords table.rows[e] := by
  rw [tableWords_drop_row]
  exact List.take_left' (l₂ := suffixWords table e) (rowWords_length table.rows[e])
theorem tableWords_get_tail (table : Table q) (e : Fin table.darts) :
    (tableWords table)[rowOffset q e.val]? = some table.rows[e].tail.val := by
  have h := congrArg (fun words : List Nat => words[0]?) (tableWords_drop_row table e)
  simpa [List.getElem?_drop, rowWords] using h
theorem tableWords_get_reverse (table : Table q) (e : Fin table.darts) :
    (tableWords table)[rowOffset q e.val + 1]? = some table.rows[e].reverseIndex.val := by
  have h := congrArg (fun words : List Nat => words[1]?) (tableWords_drop_row table e)
  simpa [List.getElem?_drop, rowWords] using h
theorem tableWords_drop_relation (table : Table q) (e : Fin table.darts) :
    (tableWords table).drop (rowOffset q e.val + 2) =
      relationWords table.rows[e].relation ++ suffixWords table e := by
  rw [← List.drop_drop, tableWords_drop_row]
  simp [rowWords]
theorem relationWords_get (relation : RelationTable q) (j : Fin (q * q)) :
    (relationWords relation)[j.val]? = some (bitWord relation[j]) := by
  rw [List.getElem?_eq_getElem (by simpa only [relationWords_length] using j.isLt)]
  simp [relationWords]
theorem tableWords_get_relation (table : Table q) (e : Fin table.darts)
    (j : Fin (q * q)) :
    (tableWords table)[rowOffset q e.val + 2 + j.val]? =
      some (bitWord table.rows[e].relation[j]) := by
  have h := congrArg (fun words : List Nat => words[j.val]?)
    (tableWords_drop_relation table e)
  rw [List.getElem?_drop,
    List.getElem?_append_left (by simpa only [relationWords_length] using j.isLt), relationWords_get] at h
  exact h
theorem tableWords_get_predicate (table : Table q) (e : Fin table.darts)
    (a b : Label q) :
    (tableWords table)[rowOffset q e.val + 2 + (b.val + q * a.val)]? =
      some (bitWord ((semantics table).accepts e a b)) := by
  simpa only [relationIndex_val, semantics_accepts, relationAt] using
    tableWords_get_relation table e ((relationIndex q) (a, b))
theorem rowOffset_lt_length (table : Table q) (e : Fin table.darts) :
    rowOffset q e.val < (tableWords table).length := by
  rw [GenericGraphTables.tableWords_length]
  have h := Nat.mul_le_mul_left (rowWidth q) (Nat.succ_le_of_lt e.isLt)
  rw [Nat.mul_succ] at h
  unfold rowOffset rowWidth at *
  omega
theorem relationOffset_lt_length (table : Table q) (e : Fin table.darts)
    (j : Fin (q * q)) :
    rowOffset q e.val + 2 + j.val < (tableWords table).length := by
  rw [GenericGraphTables.tableWords_length]
  have h := Nat.mul_le_mul_left (rowWidth q) (Nat.succ_le_of_lt e.isLt)
  rw [Nat.mul_succ] at h
  have hj := j.isLt
  unfold rowOffset rowWidth at *
  omega
end UniqueGamesTheorem.Foundations.PCP.AlphabetTable.Input
end
section
namespace UniqueGamesTheorem.Foundations.PCP.AlphabetTable.ReadRelation
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open GenericGraphTables
variable {K Λ σ : Type} [DecidableEq K] {q : Nat}
theorem stepAux_readRelation_fromTapes (source : K) (relation : RelationTable q)
    (next : TM2.Stmt (Alphabet (K := K)) Λ (State σ q))
    (base : K → List Bool) (suffix : List Bool)
    (hinput : base source = encodeWords (relationWords relation) ++ suffix)
    (ambient : σ) (initial : RelationTable q) (register : Option Bool) :
    TM2.stepAux (readRelation source next) ((ambient, initial), register) base =
      TM2.stepAux next ((ambient, relation), none) (Function.update base source suffix) := by
  have h := stepAux_readRelation source relation next base suffix ambient initial register
  have hbase : Function.update base source (encodeWords (relationWords relation) ++ suffix) =
      base := by rw [← hinput]; exact Function.update_eq_self source base
  rw [hbase] at h
  exact h
omit [DecidableEq K] in
theorem readSlots_pushBound (source : K) (indices : List (Fin (q * q)))
    (next : TM2.Stmt (Alphabet (K := K)) Λ (State σ q)) :
    Runtime.statementPushBound (readSlots source indices next) =
      Runtime.statementPushBound next := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    simp only [readSlots, readSlot, Runtime.statementPushBound, ih, max_self]
omit [DecidableEq K] in
theorem readRelation_pushBound (source : K)
    (next : TM2.Stmt (Alphabet (K := K)) Λ (State σ q)) :
    Runtime.statementPushBound (readRelation source next) =
      Runtime.statementPushBound next :=
  readSlots_pushBound source (List.finRange (q * q)) next
omit [DecidableEq K] in
theorem parser_pushBound (source : K) (exitLabel : Λ) :
    Runtime.statementPushBound (parser (σ := σ) (q := q) source exitLabel) = 0 := by
  rw [parser, readRelation_pushBound]
  rfl
end UniqueGamesTheorem.Foundations.PCP.AlphabetTable.ReadRelation
end
section
namespace UniqueGamesTheorem.Foundations.PCP.GraphTableComplexity
open UniqueGamesTheorem.Foundations.Complexity
open Polynomial
theorem generic_size_add_two_le_bits {q : Nat} (table : GenericGraphTables.Table q) :
    table.vertices + table.darts + 2 ≤ (GenericGraphTables.tableBits table).length := by
  simp only [GenericGraphTables.tableBits, GenericGraphTables.tableWords,
    encodeWords_append, List.length_append, encodeWords, encodeWord_length, List.length_nil]
  omega
theorem generic_bits_le_polynomial {q : Nat} (table : GenericGraphTables.Table q) :
    (GenericGraphTables.tableBits table).length ≤
      (encodingPolynomial q).eval (table.vertices + table.darts) :=
  (GenericGraphTables.tableBits_length_le table).trans
    (rowBound_le_polynomial q table.vertices table.darts)
theorem generic_bits_le_of_size_le {q N : Nat} (table : GenericGraphTables.Table q)
    (hsize : table.vertices + table.darts ≤ N) :
    (GenericGraphTables.tableBits table).length ≤ (encodingPolynomial q).eval N :=
  (generic_bits_le_polynomial table).trans (encodingPolynomial_mono q hsize)
end UniqueGamesTheorem.Foundations.PCP.GraphTableComplexity
end
section
namespace UniqueGamesTheorem.Foundations.PCP.LazySmoothing
open scoped BigOperators
end UniqueGamesTheorem.Foundations.PCP.LazySmoothing
end
end OAI
end
-- [MOD 173] OAI.Computability.UniqueGames.Reduction.MachineSubstitution
section
namespace OAI
namespace UniqueGamesTheorem.Reduction.MachineSubstitution
open Turing
open UniqueGamesTheorem.Foundations.Complexity
section PushWord
variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
end PushWord
def maxEmission (emit : Bool → List Bool) : Nat :=
  max (emit false).length (emit true).length
theorem statementPushBound_le (emit : Bool → List Bool) (label : Option Bool) :
    Runtime.statementPushBound (program emit label) ≤ maxEmission emit := by
  cases label with
  | none => simp [program, loop, Runtime.statementPushBound]
  | some symbol =>
    simp only [program, statementPushBound_pushWord, Runtime.statementPushBound, Nat.add_zero]
    cases symbol
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
theorem programPushBound_le (emit : Bool → List Bool) :
    Runtime.programPushBound (machine emit) ≤ maxEmission emit := by
  have allLabels (labels : List (Option Bool)) :
      Runtime.maxLabelPushes (program emit) labels ≤ maxEmission emit := by
    induction labels with
    | nil => exact Nat.zero_le _
    | cons label rest ih =>
      exact max_le (statementPushBound_le emit label) ih
  exact allLabels (machine emit).ΛFin.elems.toList
end UniqueGamesTheorem.Reduction.MachineSubstitution
end OAI
end
-- [MOD 174] OAI.Computability.UniqueGames.Machines.GraphCounterStartLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.GraphCounterModel
open Turing
end UniqueGamesTheorem.Foundations.Complexity.GraphCounterModel
namespace UniqueGamesTheorem.Foundations.Complexity.GraphCounterPrefix
open Turing PCP GraphCounterModel GraphCounterFinish
end UniqueGamesTheorem.Foundations.Complexity.GraphCounterPrefix
namespace UniqueGamesTheorem.Foundations.Complexity.MachineOdometerInit
open Turing
variable {k : Nat} {K Λ σ : Type} [DecidableEq K]
variable (tape : Tape k → K) (distinct : Function.Injective tape)
  (labels : Label k → Λ) (exit : Option Λ)
  (program : Λ → TM2.Stmt (fun _ : K => Bool) Λ (σ × Option Bool))
  (atProgram : ∀l, program (labels l) = statement tape labels exit l)
include distinct in
theorem output_radix (m : Nat) (base : K → List Bool) :
    stageTapes tape m base k (tape .radix) = base (tape .radix) :=
  stageTapes_frame tape m base k _
    (fun _ => distinct.ne (by simp)) (fun _ => distinct.ne (by simp))
include distinct in
theorem output_scratch (m : Nat) (base : K → List Bool) :
    stageTapes tape m base k (tape .scratch) = base (tape .scratch) :=
  stageTapes_frame tape m base k _
    (fun _ => distinct.ne (by simp)) (fun _ => distinct.ne (by simp))
end UniqueGamesTheorem.Foundations.Complexity.MachineOdometerInit
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegisterEmit
open Turing
open UniqueGamesTheorem.Reduction.MachineSubstitution
variable {K Λ σ : Type} [DecidableEq K]
omit [DecidableEq K] in
theorem emitStatement_pushes (destination : K) (offset : Nat) (exit : Option Λ) :
    Runtime.statementPushBound (emitStatement (σ := σ) destination offset exit) = offset := by
  cases exit <;> simp [emitStatement, statementPushBound_pushWord, finish,
    Runtime.statementPushBound]
omit [DecidableEq K] in
theorem program_pushes_le (source destination scratch : K) (offset : Nat)
    (exit : Option (Fin 3)) (label : Fin 3) :
    Runtime.statementPushBound
      (program (σ := σ) source destination scratch offset exit label) ≤ max 2 offset := by
  unfold program
  split
  · simp [Reduction.MachineTransfer.loopAt, Reduction.MachineTransfer.exitAt,
      Runtime.statementPushBound]
  · split
    · simp [MachineCopy.forkLoop, Reduction.MachineTransfer.exitAt,
        Runtime.statementPushBound]
    · simpa only [emitStatement_pushes] using (Nat.le_max_right 2 offset)
theorem machine_pushes_le (offset : Nat) :
    Runtime.programPushBound (machine offset) ≤ max 2 offset := by
  have h : ∀ labels : List (Fin 3),
      Runtime.maxLabelPushes (machine offset).m labels ≤ max 2 offset := by
    intro labels
    change Runtime.maxLabelPushes (program (σ := Unit) (0 : Fin 3) 1 2 offset none)
      labels ≤ max 2 offset
    induction labels with
    | nil => exact Nat.zero_le _
    | cons label labels ih =>
      exact max_le (program_pushes_le (σ := Unit) (0 : Fin 3) 1 2 offset none label) ih
  exact h _
end UniqueGamesTheorem.Foundations.Complexity.MachineRegisterEmit
namespace UniqueGamesTheorem.Foundations.Complexity.MachineSequential
open Turing
end UniqueGamesTheorem.Foundations.Complexity.MachineSequential
end OAI
end
-- [MOD 175] OAI.Computability.UniqueGames.Reduction.MachineReverse
section
namespace OAI
namespace UniqueGamesTheorem.Reduction.MachineReverse
open Turing
end UniqueGamesTheorem.Reduction.MachineReverse
end OAI
end
-- [MOD 176] OAI.Computability.UniqueGames.Reduction.MachineTransducer
section
namespace OAI
namespace UniqueGamesTheorem.Reduction.MachineTransducer
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineSubstitution (pushWord stepAux_pushWord statementPushBound_pushWord)
variable {Q : Type} [Fintype Q]
noncomputable def maxEmission (emit : Q → Bool → List Bool) : Nat :=
  Finset.univ.sup (fun pair : Q × Bool => (emit pair.1 pair.2).length)
theorem emission_le (emit : Q → Bool → List Bool) (state : Q) (symbol : Bool) :
    (emit state symbol).length ≤ maxEmission emit := by
  exact Finset.le_sup (f := fun pair : Q × Bool => (emit pair.1 pair.2).length)
    (Finset.mem_univ (state, symbol))
theorem statementPushBound_le (initial : Q) (transition : Q → Bool → Q)
    (emit : Q → Bool → List Bool) (label : Option (Q × Bool)) :
    Runtime.statementPushBound (program initial transition emit label) ≤ maxEmission emit := by
  cases label with
  | none => simp [program, loop, Runtime.statementPushBound]
  | some pair =>
    simpa only [program, Runtime.statementPushBound, statementPushBound_pushWord,
      Nat.add_zero] using emission_le emit pair.1 pair.2
theorem programPushBound_le (initial : Q) (transition : Q → Bool → Q)
    (emit : Q → Bool → List Bool) :
    Runtime.programPushBound (machine initial transition emit) ≤ maxEmission emit := by
  have allLabels (labels : List (Option (Q × Bool))) :
      Runtime.maxLabelPushes (program initial transition emit) labels ≤ maxEmission emit := by
    induction labels with
    | nil => exact Nat.zero_le _
    | cons label rest ih =>
      exact max_le (statementPushBound_le initial transition emit label) ih
  exact allLabels (machine initial transition emit).ΛFin.elems.toList
end UniqueGamesTheorem.Reduction.MachineTransducer
end OAI
end
-- [MOD 177] OAI.Computability.UniqueGames.Machines.MachineTransducerCopy
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachineTransducerCopy
open Turing
open Reduction.MachineSubstitution (pushWord stepAux_pushWord)
variable {K Λ σ Q : Type} [DecidableEq K]
omit [DecidableEq K] in
theorem scanLoop_pushBound (source scratch : K) (initial : Q)
    (emitterLabel : Q → Bool → Λ) (restoreLabel : Λ) :
    Runtime.statementPushBound (scanLoop (σ := σ) source scratch initial emitterLabel restoreLabel) = 1 := by
  simp [scanLoop, Runtime.statementPushBound]
omit [DecidableEq K] in
theorem emitter_pushBound (destination : K) (transition : Q → Bool → Q)
    (emit : Q → Bool → List Bool) (scanLabel : Λ) (control : Q) (symbol : Bool) :
    Runtime.statementPushBound (emitter (σ := σ) destination transition emit scanLabel control symbol) =
      (emit control symbol).length := by
  simp [emitter, Runtime.statementPushBound, Reduction.MachineSubstitution.statementPushBound_pushWord]
end UniqueGamesTheorem.Foundations.Complexity.MachineTransducerCopy
end
end OAI
end
-- [MOD 178] OAI.Computability.UniqueGames.Reduction.MachineFieldTemplate
section
namespace OAI
section
namespace UniqueGamesTheorem.Reduction.MachineFieldTemplate
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineSubstitution (pushWord stepAux_pushWord)
variable {q : Nat} {K Λ σ : Type}
variable [DecidableEq K]
section Execution
variable (tokens : List (Token q)) (field : Fin q → K) (scratch output : K)
variable (fieldScratch : ∀ j, field j ≠ scratch) (fieldOutput : ∀ j, field j ≠ output)
variable (scratchOutput : scratch ≠ output)
variable (place : Label tokens.length → Λ) (exit : Option Λ)
variable (P : Λ → TM2.Stmt (Alphabet (K := K)) Λ (State σ))
variable (atInstruction : ∀ label,
  P (place label) = instruction tokens field scratch output place exit label)
include atInstruction
include fieldScratch fieldOutput scratchOutput
end Execution
theorem programTrace (tokens : List (Token q)) (field : Fin q → K) (scratch output : K)
    (fieldScratch : ∀ j, field j ≠ scratch) (fieldOutput : ∀ j, field j ≠ output)
    (scratchOutput : scratch ≠ output) (exit : Option (Label tokens.length))
    (base : K → List Bool) (scratchEmpty : base scratch = []) (state : State σ) :
    (MachineComposition.advance (TM2.step (program tokens field scratch output exit)))^[
      templateSteps tokens (fun j => base (field j))]
      (some ⟨some (startAt tokens.length 0), state, base⟩) =
      some ⟨exit, reset state,
        outputTapes base output (templateOutput tokens (fun j => base (field j)))⟩ :=
  phaseTrace tokens field scratch output fieldScratch fieldOutput scratchOutput id exit
    (program tokens field scratch output exit) (fun _ => rfl) base scratchEmpty state
end UniqueGamesTheorem.Reduction.MachineFieldTemplate
end
end OAI
end
end

theorem OMA.solution : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _c0 _c1 _c2 _c3
  exact {
    t0 := OAI.UniqueGamesTheorem.Foundations.PCP.ConstraintGraph.gap_eq_zero_iff
    t1 := OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle.gap_eq_zero_iff
    t2 := OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle.one_le_size_mul_gap
    t3 := OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle.size_positive
    t4 := OAI.UniqueGamesTheorem.Foundations.PCP.GraphTables.relationIndex_val
  }
