import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/Computability/UniqueGames (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 skeleton block B12 H1: mods 343..360)
-/
section
open scoped Classical BigOperators
variable [_c0 : UgcCut0] [_c1 : UgcCut1] [_c2 : UgcCut2] [_c3 : UgcCut3] [_c4 : UgcCut4] [_c5 : UgcCut5] [_c6 : UgcCut6] [_c7 : UgcCut7] [_c8 : UgcCut8] [_c9 : UgcCut9] [_c10 : UgcCut10] [_c11 : UgcCut11]
namespace OAI.UniqueGamesTheorem.Foundations.Complexity.PoweringMachineEqualityField
theorem finalTapes_output : ∀ {K : Type} [inst : DecidableEq K] {max l r n d : Nat} (graph : OAI.UniqueGamesTheorem.Foundations.PCP.PortTables.Table n d) (hl : LE.le l max) (hr : LE.le r max) (placement : OAI.UniqueGamesTheorem.Foundations.Complexity.PoweringMachineEqualityField.Tape max → K), Function.Injective placement → ∀ (vertex : Fin n) (left : Fin l → Fin d) (right : Fin r → Fin d) (base : K → List Bool), Eq (OAI.UniqueGamesTheorem.Foundations.Complexity.PoweringMachineEqualityField.finalTapes graph hl hr placement vertex left right base (placement (Sum.inl (10 : Fin (11 : Nat))))) (HAppend.hAppend (OAI.UniqueGamesTheorem.Foundations.Complexity.MachineUnaryEqualityBit.bitEncoding (OAI.UniqueGamesTheorem.Foundations.Complexity.PoweringMachineEqualityField.resultBit graph vertex left right)) (base (placement (Sum.inl (10 : Fin (11 : Nat)))))) := _c11.t0
end OAI.UniqueGamesTheorem.Foundations.Complexity.PoweringMachineEqualityField
-- [MOD 343] OAI.Computability.UniqueGames.Machines.PoweringMachineInitialize
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineInitialize
open Turing
open PoweringMachineLoop PoweringMasterState
@[simp] theorem commonPlacement_rowOutput (max : Nat) :
    commonPlacement max (PoweringMachineTapes.rowOutput max) =
      .inr (.inl (PoweringMachineTapes.rowOutput max)) := by
  simp [commonPlacement, PoweringMachineTapes.rowOutput, PoweringMachineTapes.start]
@[simp] theorem headerPlacement_rowOutput (max : Nat) :
    headerPlacement max (PoweringMachineTapes.rowOutput max) = finalOutput max := by
  simp [headerPlacement]
theorem headerPlacement_eq_common (max : Nat) (tape : PoweringMachineTapes.Tape max)
    (hne : tape ≠ PoweringMachineTapes.rowOutput max) :
    headerPlacement max tape = commonPlacement max tape := by simp [headerPlacement, hne]
theorem headerPlacement_ne_data (max : Nat) (tape : PoweringMachineTapes.Tape max) :
    headerPlacement max tape ≠ commonPlacement max (PoweringMachineTapes.rowOutput max) := by
  by_cases h : tape = PoweringMachineTapes.rowOutput max
  · simp only [headerPlacement, if_pos h]
    exact Ne.symm (commonPlacement_ne_finalOutput max _)
  · rw [headerPlacement_eq_common max tape h]
    exact fun heq => h (commonPlacement_injective max heq)
theorem headerPlacement_ne_header (max : Nat) (tape : PoweringMachineTapes.Tape max)
    (field : HeaderTape) (hne : field ≠ .counter) :
    headerPlacement max tape ≠ .inl field := by
  by_cases h : tape = PoweringMachineTapes.rowOutput max
  · simp [headerPlacement, h, finalOutput]
  · rw [headerPlacement_eq_common max tape h]
    exact commonPlacement_ne_header max tape field hne
@[simp] theorem final_vertices (max B vertices : Nat) (extra : ExtraTape max → List Bool) :
    mergeTapes (finalTapes B vertices []) extra (.inl .vertices) = encodeWord vertices := rfl
@[simp] theorem final_darts (max B vertices : Nat) (extra : ExtraTape max → List Bool) :
    mergeTapes (finalTapes B vertices []) extra (.inl .darts) = encodeWord (B * vertices) := rfl
@[simp] theorem final_extra (max B vertices : Nat) (extra : ExtraTape max → List Bool)
    (tape : ExtraTape max) :
    mergeTapes (finalTapes B vertices []) extra (.inr tape) = extra tape := rfl
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineInitialize
end
end OAI
end
-- [MOD 344] OAI.Computability.UniqueGames.Machines.PoweringGlobalEnumerationLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringGlobalEnumeration
open PoweringMachineLoop PoweringMachineInitialize
@[simp] theorem globalTapeEquiv_enumeration (max : Nat) (i : Fin (4 + (11 + max + 1))) :
    globalTapeEquiv max (enumeration max i) = i :=
  (globalTapeEquiv max).apply_symm_apply i
@[simp] theorem enumeration_globalTapeEquiv (max : Nat) (tape : GlobalTape max) :
    enumeration max (globalTapeEquiv max tape) = tape :=
  (globalTapeEquiv max).symm_apply_apply tape
theorem sharedRole_index (max : Nat) (i : Fin 11) :
    (globalTapeEquiv max (.inr (.inl (.inl i)))).val = 4 + i.val := rfl
theorem trajectory_index (max : Nat) (i : Fin max) :
    (globalTapeEquiv max (.inr (.inl (.inr i)))).val = 4 + (11 + i.val) := rfl
theorem card_globalTape (max : Nat) :
    Fintype.card (GlobalTape max) = 4 + (11 + max + 1) := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (globalTapeEquiv max)
theorem natCard_globalTape (max : Nat) :
    Nat.card (GlobalTape max) = 4 + (11 + max + 1) := by
  simpa only [Nat.card_fin] using Nat.card_congr (globalTapeEquiv max)
def allTapes (max : Nat) : List (GlobalTape max) := List.ofFn (enumeration max)
theorem allTapes_length (max : Nat) : (allTapes max).length = 4 + (11 + max + 1) := by
  simpa only [allTapes] using (List.length_ofFn (f := enumeration max))
theorem mem_allTapes (max : Nat) (tape : GlobalTape max) : tape ∈ allTapes max := by
  change tape ∈ List.ofFn (enumeration max)
  apply List.mem_ofFn.mpr
  exact ⟨globalTapeEquiv max tape, enumeration_globalTapeEquiv max tape⟩
end UniqueGamesTheorem.Foundations.Complexity.PoweringGlobalEnumeration
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRelationField
open Turing
open MachineComposition
open PCP
variable {K Λ A : Type} [DecidableEq K]
variable {n d max : Nat}
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRelationField
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineField
open Turing MachineComposition PCP PoweringFieldPlan
variable {K Λ A : Type} [DecidableEq K] {n d max : Nat}
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineField
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachinePlan
open Turing MachineComposition PCP PoweringFieldPlan
variable {K Λ A : Type} [DecidableEq K] {vertices d max : Nat}
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachinePlan
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRowHeaders
open Turing MachineComposition
open PCP PoweringRowHeaderSemantics
open PoweringMachineTapes
variable {K Λ σ : Type} [DecidableEq K]
variable {vertices d max : Nat}
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRowHeaders
end OAI
end
-- [MOD 345] OAI.Computability.UniqueGames.Machines.PoweringMachineFinish
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineFinish
open Turing MachineComposition
variable {K Λ σ : Type} [DecidableEq K] {N : Nat}
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineFinish
end
end OAI
end
-- [MOD 346] OAI.Computability.UniqueGames.Machines.PoweringPlanBudget
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringPlanBudget
open Turing MachineComposition PCP PoweringFieldPlan
variable {K Λ A : Type} [DecidableEq K] {vertices d max : Nat}
end UniqueGamesTheorem.Foundations.Complexity.PoweringPlanBudget
end OAI
end
-- [MOD 347] OAI.Computability.UniqueGames.Machines.PoweringMachineRowBody
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRowBody
open Turing MachineComposition PCP
open MachineFixedBlockMap
variable {K Λ : Type} [DecidableEq K] {vertices d : Nat}
omit [DecidableEq K] in
theorem headerPlacement_other {max : Nat}
    (placement : PoweringMachineTapes.Tape max → K) (output : K)
    (i : PoweringMachineTapes.Tape max) (hi : i ≠ .inl 10) :
    headerPlacement placement output i = placement i := by simp [headerPlacement, hi]
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRowBody
end OAI
end
-- [MOD 348] OAI.Computability.UniqueGames.PCP.PoweringTableLayout
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.PCP.PoweringTableLayout
open UniqueGamesTheorem.Foundations.Complexity
open PoweringTables PoweringEnumeration
@[simp] theorem vertexRows_length {vertices d : Nat}
    (input : PortTables.Table vertices d) (n : Nat) (v : Fin vertices) :
    (vertexRows input n v).length = blockSize d n := by
  simp only [vertexRows]
  exact List.length_ofFn
theorem vertexRowWords_length {vertices d : Nat} (input : PortTables.Table vertices d)
    (n : Nat) (v : Fin vertices) :
    (vertexRowWords input n v).length =
      (labelCount d n * labelCount d n + 2) * blockSize d n := by
  unfold vertexRowWords
  rw [GenericGraphTables.rowsWords_length, vertexRows_length]
theorem vertexRowBits_length_ge {vertices d : Nat} (input : PortTables.Table vertices d)
    (n : Nat) (v : Fin vertices) :
    (labelCount d n * labelCount d n + 2) * blockSize d n ≤
      (vertexRowBits input n v).length := by
  unfold vertexRowBits
  rw [encodeWords_length, vertexRowWords_length]
  omega
theorem vertexRowBits_length_le {vertices d : Nat} (input : PortTables.Table vertices d)
    (n : Nat) (v : Fin vertices) :
    (vertexRowBits input n v).length ≤
      blockSize d n *
        (vertices + dartCount vertices d n + 2 * (labelCount d n * labelCount d n)) := by
  have h := GenericGraphTables.rowsBits_length_le (vertexRows input n v)
  rw [vertexRows_length] at h
  exact h
theorem outputHeader_length (vertices d n : Nat) :
    (encodeWords [vertices, dartCount vertices d n]).length =
      vertices + dartCount vertices d n + 2 := by
  simp only [encodeWords, List.length_append, encodeWord_length, List.length_nil]
  omega
end UniqueGamesTheorem.Foundations.PCP.PoweringTableLayout
end OAI
end
-- [MOD 349] OAI.Computability.UniqueGames.Machines.PoweringMachineVertex
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineVertex
open Turing MachineComposition PCP
variable {K Λ : Type} [DecidableEq K] {vertices d n : Nat}
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineVertex
end OAI
end
-- [MOD 350] OAI.Computability.UniqueGames.Machines.PoweringMachineOuterLoopLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineOuterLoop
open Turing MachineComposition PCP
variable {K Λ : Type} [DecidableEq K] {vertices d n : Nat}
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineOuterLoop
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineGlobal
open Turing
@[simp] theorem machine_code (d n : Nat) (label : Label d n) :
    (machine d n).m label = program d n label := rfl
@[simp] theorem machine_main (d n : Nat) : (machine d n).main = main d n := rfl
@[simp] theorem machine_initialState (d n : Nat) :
    (machine d n).initialState = PoweringMasterState.clean (PoweringMachineRowBody.bufferSize d n) := rfl
theorem input_ne_output (n : Nat) : inputTape n ≠ outputTape n :=
  PoweringMachineInitialize.commonPlacement_ne_finalOutput (PoweringMachineRowBody.capacity n)
    (PoweringMachineTapes.table (PoweringMachineRowBody.capacity n))
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineGlobal
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringGlobalConfiguration
open Turing PoweringMachineGlobal
theorem placement_injective (n : Nat) : Function.Injective (placement n) :=
  PoweringMachineInitialize.commonPlacement_injective (PoweringMachineRowBody.capacity n)
theorem placement_ne_output (n : Nat)
    (tape : PoweringMachineTapes.Tape (PoweringMachineRowBody.capacity n)) :
    placement n tape ≠ outputTape n :=
  PoweringMachineInitialize.commonPlacement_ne_finalOutput
    (PoweringMachineRowBody.capacity n) tape
theorem output_ne_placement (n : Nat)
    (tape : PoweringMachineTapes.Tape (PoweringMachineRowBody.capacity n)) :
    outputTape n ≠ placement n tape := Ne.symm (placement_ne_output n tape)
theorem placement_ne_headerVertices (n : Nat)
    (tape : PoweringMachineTapes.Tape (PoweringMachineRowBody.capacity n)) :
    placement n tape ≠ headerVertices n := Ne.symm (headerVertices_ne_placement n tape)
theorem placement_ne_headerDarts (n : Nat)
    (tape : PoweringMachineTapes.Tape (PoweringMachineRowBody.capacity n)) :
    placement n tape ≠ headerDarts n := Ne.symm (headerDarts_ne_placement n tape)
theorem headerVertices_ne_headerDarts (n : Nat) : headerVertices n ≠ headerDarts n := by
  simp [headerVertices, headerDarts]
theorem scratch_ne_output (n : Nat) :
    placement n (PoweringMachineTapes.scratch (PoweringMachineRowBody.capacity n)) ≠
      outputTape n :=
  placement_ne_output n _
end UniqueGamesTheorem.Foundations.Complexity.PoweringGlobalConfiguration
end OAI
end
-- [MOD 351] OAI.Computability.UniqueGames.Machines.PoweringInitializeFrame
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringInitializeFrame
open Turing PCP
variable {vertices d : Nat}
theorem initialExtra_other (graph : PortTables.Table vertices d) (n : Nat)
    (tape : PoweringMachineInitialize.ExtraTape (PoweringMachineRowBody.capacity n))
    (hne : tape ≠ .inl (PoweringMachineTapes.table (PoweringMachineRowBody.capacity n))) :
    initialExtra graph n tape = [] := by simp [initialExtra, hne]
end UniqueGamesTheorem.Foundations.Complexity.PoweringInitializeFrame
end OAI
end
-- [MOD 352] OAI.Computability.UniqueGames.PCP.PortTableEncoding
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.PortTables
variable {n d : Nat}
@[simp] theorem flatRows_hasPortTails (table : Table n d) : HasPortTails (flatRows table) := by
  intro i
  simp [flatRows]
theorem table_ext {table table' : Table n d}
    (hr : table.reverseIndex = table'.reverseIndex)
    (hp : table.relations = table'.relations) : table = table' := by
  cases table
  cases table'
  cases hr
  cases hp
  rfl
@[simp] theorem ofRows_flatRows (table : Table n d) :
    ofRows (flatRows table) (flatRows_valid table) = table := by
  apply table_ext
  · apply Vector.ext
    intro i hi
    simp [ofRows, flatRows]
  · apply Vector.ext
    intro i hi
    simp [ofRows, flatRows]
@[simp] theorem extractInput_graphTable (table : Table n d) :
    extractInput d (graphTable table) = some (⟨n, table⟩ : Input d) := by
  simp [extractInput, graphTable]
@[simp] theorem decodeInputBits_inputBits {ports : Nat} (input : Input ports) :
    decodeInputBits ports (inputBits input) = some input := by
  rcases input with ⟨vertices, table⟩
  simp [decodeInputBits, inputBits, tableBits]
def encoding (ports : Nat) : Computability.Encoding (Input ports) Bool where
  encode := inputBits
  decode := decodeInputBits ports
  decode_encode := decodeInputBits_inputBits
theorem inputBits_injective (ports : Nat) : Function.Injective (inputBits (ports := ports)) :=
  (encoding ports).encode_injective
end UniqueGamesTheorem.Foundations.PCP.PortTables
end
end OAI
end
-- [MOD 353] OAI.Computability.UniqueGames.Machines.PoweringPolynomialBudgetLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringPolynomialBudget
open PCP
theorem setup_loop_finish_le_time (d n pushBound tapeCount vertices inputLength : Nat)
    (hvertices : vertices ≤ inputLength) :
    ((3 * vertices + 5) +
        (vertices * (PoweringMachineVertex.budget d n inputLength + 2) + 1)) +
      (2 * (vertices + (2 * d ^ (n + 1)) * vertices) + 6 +
        tapeCount * (inputLength +
          ((3 * vertices + 5) +
            (vertices * (PoweringMachineVertex.budget d n inputLength + 2) + 1)) * pushBound +
          vertices + (2 * d ^ (n + 1)) * vertices + 3)) ≤
      (time d n pushBound tapeCount).eval inputLength := by
  simpa only [totalBudget, preBudget, finishBudget, PoweringTableLayout.blockSize] using
    totalBudget_le_time d n pushBound tapeCount vertices inputLength hvertices
theorem graph_totalBudget_le_time {vertices d : Nat} (graph : PortTables.Table vertices d)
    (n pushBound tapeCount : Nat) :
    totalBudget d n pushBound tapeCount vertices (PortTables.tableBits graph).length ≤
      (time d n pushBound tapeCount).eval (PortTables.tableBits graph).length :=
  totalBudget_le_time d n pushBound tapeCount vertices (PortTables.tableBits graph).length
    (PortTables.vertices_le_tableBits_length graph)
end UniqueGamesTheorem.Foundations.Complexity.PoweringPolynomialBudget
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringRuntimeBudget
open Turing
theorem total_steps_le_of_execution (d radius : Nat) (input : List Bool)
    (before : (PoweringMachineGlobal.machine d radius).Cfg)
    (priorBudget vertices darts : Nat)
    (prior : StateTransition.EvalsToInTime (PoweringMachineGlobal.machine d radius).step
      (initList (PoweringMachineGlobal.machine d radius) input) (some before) priorBudget) :
    prior.steps + PoweringMachineFinish.steps (PoweringMachineGlobal.enumeration radius)
      (PoweringMachineGlobal.outputTape radius) before.stk vertices darts ≤
      priorBudget + (2 * (vertices + darts) + 6 + tapeCount radius *
        (input.length + priorBudget * Runtime.programPushBound
          (PoweringMachineGlobal.machine d radius) + vertices + darts + 3)) :=
  Nat.add_le_add prior.steps_le_m
    (finish_steps_le_of_execution d radius input before priorBudget vertices darts prior)
end UniqueGamesTheorem.Foundations.Complexity.PoweringRuntimeBudget
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRuntime
open Turing MachineComposition PCP PoweringMachineGlobal
variable {vertices d : Nat}
theorem computableInPolyTime_finite_alphabet (d n : Nat) :
    ∀ k, Finite ((computableInPolyTime d n).tm.Γ k) := by
  intro k
  change Finite Bool
  infer_instance
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRuntime
end OAI
end
-- [MOD 354] OAI.Computability.UniqueGames.PCP.RuntimeModel
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.PCP.AlphabetTable.RuntimeModel
open Turing
open UniqueGamesTheorem.Foundations.Complexity
protected theorem Tape.enumList_getElem?_ctorIdx_eq (x : Tape) :
    Tape.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
@[simp] theorem compareEquiv_normal {q : Nat}
    (relation : GenericGraphTables.RelationTable q) (selfLoop : Bool) :
    compareEquiv q (normal relation selfLoop) =
      ((relation, selfLoop), false, none, none) := rfl
variable {Λ : Type} {q : Nat}
end UniqueGamesTheorem.Foundations.PCP.AlphabetTable.RuntimeModel
end OAI
end
-- [MOD 355] OAI.Computability.UniqueGames.PCP.CompareLoop
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.PCP.AlphabetTable.CompareLoop
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open RuntimeModel
protected theorem Label.enumList_getElem?_ctorIdx_eq (x : Label) :
    Label.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
variable {q : Nat} {Λ : Type}
theorem comparisonTime_le (tailName headName N : Nat)
    (hTail : tailName ≤ N) (hHead : headName ≤ N) :
    comparisonTime tailName headName ≤ 5 * N + 11 := by
  have hm : max (tailName + 1) (headName + 1) ≤ N + 1 := max_le (by omega) (by omega)
  unfold comparisonTime
  omega
theorem rowLoop_eq_graph (table : GenericGraphTables.Table q) (e : Fin table.darts) :
    rowLoop table e = decide ((GenericGraphTables.semantics table).tail e =
      (GenericGraphTables.semantics table).head e) := by
  simp only [rowLoop, ConstraintGraph.head, GenericGraphTables.semantics_tail,
    GenericGraphTables.semantics_reverse, Fin.val_inj]
  rfl
theorem rowContext_eq (table : GenericGraphTables.Table q) (e : Fin table.darts) :
    context (rowState table e).1 =
      (table.rows[e].relation, decide ((GenericGraphTables.semantics table).tail e =
        (GenericGraphTables.semantics table).head e)) := by
  change (table.rows[e].relation, rowLoop table e) = _
  rw [rowLoop_eq_graph]
theorem relationFromRowState (table : GenericGraphTables.Table q) (e : Fin table.darts)
    (event : AlphabetGraph.LocalEvent (Fin q)) (slot : Fin 6) (orientation : Bool)
    (a b : GraphTables.Label) :
    GraphTables.relationAt
      (Relations.relationFromTable (context (rowState table e).1).1
        (context (rowState table e).1).2 event slot orientation) a b =
      (AlphabetGraph.graph (GenericGraphTables.semantics table)).accepts
        (((e, event), slot), orientation)
        (Enumeration.labelEquiv.symm a) (Enumeration.labelEquiv.symm b) := by
  rw [rowContext_eq]
  exact Relations.relationAt_relation_graph (GenericGraphTables.semantics table)
    e event slot orientation a b
end UniqueGamesTheorem.Foundations.PCP.AlphabetTable.CompareLoop
end OAI
end
-- [MOD 356] OAI.Computability.UniqueGames.PCP.Addresses
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.AlphabetTable.Addresses
open UniqueGamesTheorem.Foundations.Hastad
open Enumeration
theorem local_add_pair_lt_bound (q : Nat) : localCount q + pairTapeCount q < fieldBound q := by
  unfold fieldBound
  omega
theorem fieldForQueryEvent_eval_verifier (n m q : Nat)
    (G : ConstraintGraph (Fin n) (Fin m) (Fin q)) (edge : Fin m)
    (event : AlphabetGraph.LocalEvent (Fin q)) (slot : Fin 6) :
    eval (fieldForQueryEvent q event slot (G.accepts edge))
      (values n m edge.val (G.tail edge).val (G.head edge).val) =
      (vertexEquiv n m q (.inr ((AlphabetGraph.verifier G).query (edge, event) slot))).val := by
  rw [← Queries.globalize_query G edge event slot]
  exact fieldForQueryEvent_eval n m q edge (G.tail edge) (G.head edge) event slot _
def CoefficientsBounded (q : Nat) (terms : Terms) : Prop :=
  ∀ term ∈ terms, term.2 < fieldBound q
theorem headerVertices_coefficients (q : Nat) : CoefficientsBounded q (headerVertices q).terms := by
  simp only [CoefficientsBounded, headerVertices, List.mem_cons, List.not_mem_nil, or_false]
  intro term h
  rcases h with rfl | rfl
  · exact tapeCount_lt_bound q
  · exact local_add_pair_lt_bound q
theorem headerDarts_coefficients (q : Nat) : CoefficientsBounded q (headerDarts q).terms := by
  intro term h
  have heq : term = (1, 12 * localCount q) := by simpa [headerDarts] using h
  subst term
  exact twelve_local_lt_bound q
theorem eventVertexField_coefficients (q : Nat) (event : AlphabetGraph.LocalEvent (Fin q)) :
    CoefficientsBounded q (eventVertexField q event).terms := by
  intro term h
  have heq : term = (2, localCount q) := by simpa [eventVertexField] using h
  subst term
  exact localCount_lt_bound q
theorem rawQueryTerms_coefficients (q : Nat) (query : Queries.RawQuery q) :
    CoefficientsBounded q (rawQueryTerms q query) := by
  cases query with
  | inl query =>
    rcases query with ⟨side, tape⟩
    intro term h
    simp only [rawQueryTerms, vertexQueryTerms, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact localCount_lt_bound q
    · exact tapeCount_lt_bound q
  | inr tape =>
    intro term h
    simp only [rawQueryTerms, edgeQueryTerms, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact localCount_lt_bound q
    · exact tapeCount_lt_bound q
    · exact pairTapeCount_lt_bound q
theorem queryEventTerms_coefficients (q : Nat) (event : AlphabetGraph.LocalEvent (Fin q))
    (slot : Fin 6) : CoefficientsBounded q (queryEventTerms q event slot) :=
  rawQueryTerms_coefficients q _
theorem reverseDartField_coefficients (q : Nat) (event : AlphabetGraph.LocalEvent (Fin q))
    (slot : Fin 6) (orientation : Bool) :
    CoefficientsBounded q (reverseDartField q event slot orientation).terms := by
  intro term h
  have heq : term = (2, 12 * localCount q) := by simpa [reverseDartField] using h
  subst term
  exact twelve_local_lt_bound q
theorem dartTailTerms_coefficients (q : Nat) (event : AlphabetGraph.LocalEvent (Fin q))
    (slot : Fin 6) (orientation : Bool) :
    CoefficientsBounded q (dartTailTerms q event slot orientation) := by
  cases orientation with
  | false => exact eventVertexField_coefficients q event
  | true => exact queryEventTerms_coefficients q event slot
theorem offset_lt {bound : Nat} (field : Field bound) : field.offset.val < bound :=
  field.offset.isLt
end UniqueGamesTheorem.Foundations.PCP.AlphabetTable.Addresses
end
end OAI
end
-- [MOD 357] OAI.Computability.UniqueGames.PCP.EmitRows
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.PCP.AlphabetTable.EmitRows
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open Emitter
end UniqueGamesTheorem.Foundations.PCP.AlphabetTable.EmitRows
end OAI
end
-- [MOD 358] OAI.Computability.UniqueGames.PCP.Setup
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.PCP.AlphabetTable.Setup
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open UniqueGamesTheorem.Foundations.Hastad
variable {K Λ σ : Type} [DecidableEq K]
protected theorem Label.enumList_getElem?_ctorIdx_eq (x : Label) :
    Label.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
theorem resultTapes_other (ports : Ports K) (base : K → List Bool)
    (n m : Nat) (rows : List Bool) (tape : K)
    (h : ∀ i : Fin 7, i ≠ 0 → i ≠ 5 → tape ≠ ports i) :
    resultTapes ports base n m rows tape = base tape := by
  simp [resultTapes, h]
end UniqueGamesTheorem.Foundations.PCP.AlphabetTable.Setup
end OAI
end
-- [MOD 359] OAI.Computability.UniqueGames.PCP.DriverLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.PCP.AlphabetTable.Driver
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open UniqueGamesTheorem.Foundations.Hastad
open RuntimeModel
@[simp] theorem program_headLookup (q : Nat) (label : Lookup.Label) :
    program q (.headLookup label) = Lookup.statement q .indexScan .scan .head
      Label.headLookup (some (.compare .leftFirst)) label := rfl
@[simp] theorem program_compare (q : Nat) (label : CompareLoop.Label) :
    program q (.compare label) = CompareLoop.statement Label.compare (rowEntry q) label := rfl
@[simp] theorem program_increment (q : Nat) : program q .increment = nextRow .guard := rfl
end UniqueGamesTheorem.Foundations.PCP.AlphabetTable.Driver
namespace UniqueGamesTheorem.Foundations.PCP.AlphabetTable.Finish
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open RuntimeModel
open scoped BigOperators
@[simp] theorem afterReversal_reversed (base : Tape → List Bool) (word : List Bool) :
    afterReversal base word .reversed = [] := by
  simp [afterReversal, Reduction.MachineTransfer.tapesAt]
end UniqueGamesTheorem.Foundations.PCP.AlphabetTable.Finish
end OAI
end
-- [MOD 360] OAI.Computability.UniqueGames.PCP.LoopState
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.AlphabetTable.LoopState
open UniqueGamesTheorem.Foundations.Complexity
open RuntimeModel
variable {q : Nat}
@[simp] theorem cursorBits_full (input : GenericGraphTables.Table q) :
    cursorBits input input.darts = [] := by
  have finished := List.drop_length (l := GenericGraphTables.rowList input)
  rw [GenericGraphTables.rowList_length] at finished
  unfold cursorBits cursorWords
  rw [finished]
  rfl
theorem Ready.of_agree {input : GenericGraphTables.Table q} {e : Nat}
    {base next : Tape → List Bool} (ready : Ready input e base)
    (agree : ∀ tape, tape ≠ .scan → tape ≠ .indexScan → next tape = base tape) :
    Ready input e next where
  le_darts := ready.le_darts
  original := (agree .original (by decide) (by decide)).trans ready.original
  cursor := (agree .cursor (by decide) (by decide)).trans ready.cursor
  vertices := (agree .vertices (by decide) (by decide)).trans ready.vertices
  darts := (agree .darts (by decide) (by decide)).trans ready.darts
  counter := (agree .counter (by decide) (by decide)).trans ready.counter
  edge := (agree .edge (by decide) (by decide)).trans ready.edge
  tail := (agree .tail (by decide) (by decide)).trans ready.tail
  reverseIndex := (agree .reverseIndex (by decide) (by decide)).trans ready.reverseIndex
  head := (agree .head (by decide) (by decide)).trans ready.head
  scratch := (agree .scratch (by decide) (by decide)).trans ready.scratch
  compareLeft := (agree .compareLeft (by decide) (by decide)).trans ready.compareLeft
  compareRight := (agree .compareRight (by decide) (by decide)).trans ready.compareRight
  output := (agree .output (by decide) (by decide)).trans ready.output
  reversed := (agree .reversed (by decide) (by decide)).trans ready.reversed
theorem Ready.update_scan {input : GenericGraphTables.Table q} {e : Nat}
    {base : Tape → List Bool} (ready : Ready input e base) (word : List Bool) :
    Ready input e (Function.update base .scan word) := by
  apply ready.of_agree
  intro tape notScan _
  simp [notScan]
theorem Ready.update_indexScan {input : GenericGraphTables.Table q} {e : Nat}
    {base : Tape → List Bool} (ready : Ready input e base) (word : List Bool) :
    Ready input e (Function.update base .indexScan word) := by
  apply ready.of_agree
  intro tape _ notIndexScan
  simp [notIndexScan]
theorem Ready.cursor_at_end {input : GenericGraphTables.Table q}
    {base : Tape → List Bool} (ready : Ready input input.darts base) :
    base .cursor = [] := ready.cursor.trans (cursorBits_full input)
end UniqueGamesTheorem.Foundations.PCP.AlphabetTable.LoopState
end
end OAI
end
end

theorem OMA.solution : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _c0 _c1 _c2 _c3 _c4 _c5 _c6 _c7 _c8 _c9 _c10 _c11
  exact {
    t0 := OAI.UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRuntime.computableInPolyTime_finite_alphabet
  }
