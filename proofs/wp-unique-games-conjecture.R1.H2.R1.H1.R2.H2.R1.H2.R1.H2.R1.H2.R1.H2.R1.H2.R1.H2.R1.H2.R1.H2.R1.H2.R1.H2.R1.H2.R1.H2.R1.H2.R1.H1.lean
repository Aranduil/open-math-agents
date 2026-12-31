import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/Computability/UniqueGames (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 skeleton block B14 H1: mods 409..442)
-/
section
open scoped Classical BigOperators
variable [_c0 : UgcCut0] [_c1 : UgcCut1] [_c2 : UgcCut2] [_c3 : UgcCut3] [_c4 : UgcCut4] [_c5 : UgcCut5] [_c6 : UgcCut6] [_c7 : UgcCut7] [_c8 : UgcCut8] [_c9 : UgcCut9] [_c10 : UgcCut10] [_c11 : UgcCut11] [_c12 : UgcCut12] [_c13 : UgcCut13]
namespace OAI.UniqueGamesTheorem.Foundations.Complexity
theorem gameWords_length : ∀ {q : Nat} (game : OAI.UniqueGamesTheorem.Foundations.Target.Instance q), Eq (List.length (OAI.UniqueGamesTheorem.Foundations.Complexity.gameWords game)) (HAdd.hAdd (3 : Nat) (HMul.hMul (List.length (OAI.UniqueGamesTheorem.Foundations.Target.Instance.constraints game)) (HAdd.hAdd q (2 : Nat)))) := _c0.t2
end OAI.UniqueGamesTheorem.Foundations.Complexity
namespace OAI.UniqueGamesTheorem.Integration.GapSemantics
theorem errorValue_lt_half : ∀ (e : OAI.UniqueGamesTheorem.Foundations.Target.RationalError), LT.lt (OAI.UniqueGamesTheorem.Integration.GapSemantics.errorValue e) (1 / 2 : Rat) := _c0.t31
end OAI.UniqueGamesTheorem.Integration.GapSemantics
namespace OAI.UniqueGamesTheorem.Integration.GapSemantics
theorem errorValue_pos : ∀ (e : OAI.UniqueGamesTheorem.Foundations.Target.RationalError), LT.lt (0 : Rat) (OAI.UniqueGamesTheorem.Integration.GapSemantics.errorValue e) := _c0.t32
end OAI.UniqueGamesTheorem.Integration.GapSemantics
namespace OAI.UniqueGamesTheorem.Integration.VertexEmbedding
theorem completeAt_embed_iff : ∀ {q m : Nat} (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (g : OAI.UniqueGamesTheorem.Foundations.Target.Instance q) (f : Fin (OAI.UniqueGamesTheorem.Foundations.Target.Instance.vertices g) → Fin m) (hf : Function.Injective f), LT.lt (0 : Nat) q → Iff (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Integration.VertexEmbedding.embedInstance g f hf)) (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error g) := _c0.t35
end OAI.UniqueGamesTheorem.Integration.VertexEmbedding
namespace OAI.UniqueGamesTheorem.Integration.VertexEmbedding
theorem isTranslationInstance_embed_iff : ∀ {q s m : Nat} (coordinates : Equiv (Fin q) (OAI.UniqueGamesTheorem.Integration.BinaryLinear.Vector s)) (g : OAI.UniqueGamesTheorem.Foundations.Target.Instance q) (f : Fin (OAI.UniqueGamesTheorem.Foundations.Target.Instance.vertices g) → Fin m) (hf : Function.Injective f), Iff (OAI.UniqueGamesTheorem.Integration.TranslationTarget.IsTranslationInstance coordinates (OAI.UniqueGamesTheorem.Integration.VertexEmbedding.embedInstance g f hf)) (OAI.UniqueGamesTheorem.Integration.TranslationTarget.IsTranslationInstance coordinates g) := _c0.t36
end OAI.UniqueGamesTheorem.Integration.VertexEmbedding
namespace OAI.UniqueGamesTheorem.Integration.VertexEmbedding
theorem soundAt_embed_iff : ∀ {q m : Nat} (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (g : OAI.UniqueGamesTheorem.Foundations.Target.Instance q) (f : Fin (OAI.UniqueGamesTheorem.Foundations.Target.Instance.vertices g) → Fin m) (hf : Function.Injective f), LT.lt (0 : Nat) q → Iff (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error (OAI.UniqueGamesTheorem.Integration.VertexEmbedding.embedInstance g f hf)) (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error g) := _c0.t37
end OAI.UniqueGamesTheorem.Integration.VertexEmbedding
namespace OAI.UniqueGamesTheorem.Reduction.CloneGap
theorem length_triples : Eq (List.length OAI.UniqueGamesTheorem.Reduction.CloneGap.triples) (110592 : Nat) := _c0.t42
end OAI.UniqueGamesTheorem.Reduction.CloneGap
namespace OAI.UniqueGamesTheorem.Integration.FinalParameters
theorem completeness_budget : ∀ {ε : Rat} {k : Nat}, LT.lt (0 : Nat) k → Eq (HAdd.hAdd (HMul.hMul (Nat.cast k) (OAI.UniqueGamesTheorem.Integration.FinalParameters.gamma ε k)) (HDiv.hDiv (HDiv.hDiv ε (2 : Rat)) (2 : Rat))) (HDiv.hDiv ε (2 : Rat)) := _c1.t23
end OAI.UniqueGamesTheorem.Integration.FinalParameters
namespace OAI.UniqueGamesTheorem.Integration.FinalParameters
theorem gamma_bounds : ∀ {ε : Rat} {k : Nat}, LT.lt (0 : Rat) ε → LT.lt ε (1 / 2 : Rat) → LT.lt (0 : Nat) k → And (LT.lt (0 : Rat) (OAI.UniqueGamesTheorem.Integration.FinalParameters.gamma ε k)) (LT.lt (OAI.UniqueGamesTheorem.Integration.FinalParameters.gamma ε k) (1 / 8 : Rat)) := _c1.t24
end OAI.UniqueGamesTheorem.Integration.FinalParameters
namespace OAI.UniqueGamesTheorem.Decoder.TableKeysGame
theorem completeAt_outputInstanceWithEnumeration_iff : ∀ (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (en : OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration g), Iff (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.outputInstanceWithEnumeration S k g en)) (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.outputInstance S k g)) := _c2.t62
end OAI.UniqueGamesTheorem.Decoder.TableKeysGame
namespace OAI.UniqueGamesTheorem.Decoder.TableKeysGame
theorem soundAt_outputInstanceWithEnumeration_iff : ∀ (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (en : OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration g), Iff (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.outputInstanceWithEnumeration S k g en)) (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.outputInstance S k g)) := _c2.t63
end OAI.UniqueGamesTheorem.Decoder.TableKeysGame
namespace OAI.UniqueGamesTheorem.Reduction.ActualEnumeration
theorem length_queries : ∀ (m k s d : Nat), Eq (List.length (OAI.UniqueGamesTheorem.Reduction.ActualEnumeration.queries m k s d)) (HMul.hMul (HPow.hPow m k) (HPow.hPow (2 : Nat) (HMul.hMul (HAdd.hAdd s d) (HAdd.hAdd (HMul.hMul (2 : Nat) k) (1 : Nat))))) := _c2.t112
end OAI.UniqueGamesTheorem.Reduction.ActualEnumeration
namespace OAI.UniqueGamesTheorem.Reduction.ActualGame
theorem completeAt_outputInstanceWithEnumeration_iff : ∀ (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (en : OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration g), Iff (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstanceWithEnumeration S k g en)) (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstance S k g)) := _c2.t113
end OAI.UniqueGamesTheorem.Reduction.ActualGame
namespace OAI.UniqueGamesTheorem.Reduction.ActualGame
theorem outputInstanceWithEnumeration_length : ∀ (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (en : OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration g), Eq (List.length (OAI.UniqueGamesTheorem.Foundations.Target.Instance.constraints (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstanceWithEnumeration S k g en))) (OAI.UniqueGamesTheorem.Reduction.Explicit.edgeCount (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.occurrences S) k (HAdd.hAdd s d) (List.length (OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration.indices en))) := _c2.t114
end OAI.UniqueGamesTheorem.Reduction.ActualGame
namespace OAI.UniqueGamesTheorem.Reduction.ActualGame
theorem soundAt_outputInstanceWithEnumeration_iff : ∀ (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (en : OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration g), Iff (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstanceWithEnumeration S k g en)) (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstance S k g)) := _c2.t115
end OAI.UniqueGamesTheorem.Reduction.ActualGame
namespace OAI.UniqueGamesTheorem.Reduction.CanonicalAddress
theorem capacityPolynomial_eval : ∀ (n m k s d : Nat), Eq (Polynomial.eval (HAdd.hAdd n m) (OAI.UniqueGamesTheorem.Reduction.CanonicalAddress.capacityPolynomial k s d)) (OAI.UniqueGamesTheorem.Reduction.CanonicalAddress.capacity n m k s d) := _c2.t116
end OAI.UniqueGamesTheorem.Reduction.CanonicalAddress
namespace OAI.UniqueGamesTheorem.Reduction.Encoding
theorem imageVertices_length_le : ∀ {Q : Type 0} {V : Type 0} [inst : DecidableEq V] (queries : List Q) (body : Q → V), LE.le (List.length (OAI.UniqueGamesTheorem.Reduction.Encoding.imageVertices queries body)) (List.length queries) := _c2.t117
end OAI.UniqueGamesTheorem.Reduction.Encoding
namespace OAI.UniqueGamesTheorem.Integration.TableReduction
theorem completeAt_output_iff : ∀ {s d : Nat} (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) (T : OAI.UniqueGamesTheorem.Integration.NoiseTables.Table s d) (f : OAI.UniqueGamesTheorem.Reduction.ActualSource.Ambient s d → OAI.UniqueGamesTheorem.Reduction.ActualSource.Alphabet s) (hf : ∀ (x : OAI.UniqueGamesTheorem.Reduction.ActualSource.Ambient s d) (c : OAI.UniqueGamesTheorem.Reduction.ActualSource.Alphabet s), Eq (f (HAdd.hAdd x { fst := c, snd := (0 : OAI.UniqueGamesTheorem.Integration.BinaryLinear.Vector d) })) (HAdd.hAdd (f x) c)), Iff (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Integration.TableReduction.output S k T)) (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstance S k (OAI.UniqueGamesTheorem.Integration.NoiseTables.Table.gadget T f hf))) := _c3.t6
end OAI.UniqueGamesTheorem.Integration.TableReduction
namespace OAI.UniqueGamesTheorem.Reduction.ActualCompleteness
theorem actual_completeAt : ∀ (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (A : Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.variables S) → Bool) (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError), LE.le (HAdd.hAdd (HMul.hMul (Nat.cast k) (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.failure S A)) (HDiv.hDiv (OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget.stabilityError g) (2 : Rat))) (OAI.UniqueGamesTheorem.Integration.GapSemantics.errorValue error) → OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstance S k g) := _c3.t8
end OAI.UniqueGamesTheorem.Reduction.ActualCompleteness
namespace OAI.UniqueGamesTheorem.Foundations.PCP.NameCompaction
theorem length_eraseDups_le : ∀ {α : Type} [inst : BEq α] (xs : List α), LE.le (List.length (List.eraseDups xs)) (List.length xs) := _c5.t12
end OAI.UniqueGamesTheorem.Foundations.PCP.NameCompaction
namespace OAI.UniqueGamesTheorem.Foundations.PCP.NameCompaction
theorem map_attach_val : ∀ {α β : Type} (xs : List α) (f : α → β), Eq (List.map (fun (x : Subtype fun (x : α) => Membership.mem xs x) => f (Subtype.val x)) (List.attach xs)) (List.map f xs) := _c5.t13
end OAI.UniqueGamesTheorem.Foundations.PCP.NameCompaction
namespace OAI.UniqueGamesTheorem.Foundations.Complexity.PoweringMachineEqualityField
theorem finalTapes_output : ∀ {K : Type} [inst : DecidableEq K] {max l r n d : Nat} (graph : OAI.UniqueGamesTheorem.Foundations.PCP.PortTables.Table n d) (hl : LE.le l max) (hr : LE.le r max) (placement : OAI.UniqueGamesTheorem.Foundations.Complexity.PoweringMachineEqualityField.Tape max → K), Function.Injective placement → ∀ (vertex : Fin n) (left : Fin l → Fin d) (right : Fin r → Fin d) (base : K → List Bool), Eq (OAI.UniqueGamesTheorem.Foundations.Complexity.PoweringMachineEqualityField.finalTapes graph hl hr placement vertex left right base (placement (Sum.inl (10 : Fin (11 : Nat))))) (HAppend.hAppend (OAI.UniqueGamesTheorem.Foundations.Complexity.MachineUnaryEqualityBit.bitEncoding (OAI.UniqueGamesTheorem.Foundations.Complexity.PoweringMachineEqualityField.resultBit graph vertex left right)) (base (placement (Sum.inl (10 : Fin (11 : Nat)))))) := _c11.t0
end OAI.UniqueGamesTheorem.Foundations.Complexity.PoweringMachineEqualityField
namespace OAI.UniqueGamesTheorem.Reduction.FiniteSource
theorem cloned_distinct : ∀ (s : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source), OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.DistinctNames (OAI.UniqueGamesTheorem.Reduction.FiniteSource.cloned s) := _c13.t1
end OAI.UniqueGamesTheorem.Reduction.FiniteSource
namespace OAI.UniqueGamesTheorem.Reduction.FiniteSource
theorem cloned_gap : ∀ (s : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source), (∀ (A : Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.variables s) → Bool), LE.le (List.length (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.sourceList s)) (HMul.hMul (4 : Nat) (List.countP (fun (e : OAI.UniqueGamesTheorem.Reduction.CloneGap.Equation (Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.variables s))) => Bool.not (OAI.UniqueGamesTheorem.Reduction.CloneGap.satisfied e A)) (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.sourceList s)))) → ∀ (A : Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.variables (OAI.UniqueGamesTheorem.Reduction.FiniteSource.cloned s)) → Bool), LE.le (List.length (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.sourceList (OAI.UniqueGamesTheorem.Reduction.FiniteSource.cloned s))) (HMul.hMul (64 : Nat) (List.countP (fun (e : OAI.UniqueGamesTheorem.Reduction.CloneGap.Equation (Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.variables (OAI.UniqueGamesTheorem.Reduction.FiniteSource.cloned s)))) => Bool.not (OAI.UniqueGamesTheorem.Reduction.CloneGap.satisfied e A)) (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.sourceList (OAI.UniqueGamesTheorem.Reduction.FiniteSource.cloned s)))) := _c13.t2
end OAI.UniqueGamesTheorem.Reduction.FiniteSource
namespace OAI.UniqueGamesTheorem.Reduction.FiniteSource
theorem cloned_length : ∀ (s : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source), Eq (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.occurrences (OAI.UniqueGamesTheorem.Reduction.FiniteSource.cloned s)) (HMul.hMul (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.occurrences s) (List.length OAI.UniqueGamesTheorem.Reduction.CloneGap.distinctTriples)) := _c13.t3
end OAI.UniqueGamesTheorem.Reduction.FiniteSource
namespace OAI.UniqueGamesTheorem.Reduction.GameEncodingSize
theorem gameBits_length_le : ∀ {q : Nat} (g : OAI.UniqueGamesTheorem.Foundations.Target.Instance q), LE.le (List.length (OAI.UniqueGamesTheorem.Foundations.Complexity.gameBits g)) (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (OAI.UniqueGamesTheorem.Foundations.Target.Instance.vertices g) q) (List.length (OAI.UniqueGamesTheorem.Foundations.Target.Instance.constraints g))) (3 : Nat)) (HMul.hMul (List.length (OAI.UniqueGamesTheorem.Foundations.Target.Instance.constraints g)) (HAdd.hAdd (HMul.hMul (2 : Nat) (OAI.UniqueGamesTheorem.Foundations.Target.Instance.vertices g)) (HMul.hMul q (HAdd.hAdd q (1 : Nat)))))) := _c13.t4
end OAI.UniqueGamesTheorem.Reduction.GameEncodingSize
namespace OAI.UniqueGamesTheorem.Reduction.IncidenceProbability.FoundationBridge
theorem source_value_le_one_sub_gap_third : ∀ (s : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source), OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.DistinctNames s → ∀ (epsilon : Real), (∀ (g : Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.variables s) → Bool), LE.le epsilon (Rat.cast (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.failure s g))) → LE.le (OAI.UniqueGamesTheorem.Foundations.Games.Game.value (OAI.UniqueGamesTheorem.Reduction.IncidenceProbability.FoundationBridge.sourceGame s)) (HSub.hSub (1 : Real) (HDiv.hDiv epsilon (3 : Real))) := _c13.t5
end OAI.UniqueGamesTheorem.Reduction.IncidenceProbability.FoundationBridge
namespace OAI.UniqueGamesTheorem.Reduction.MachineAddressEdge
theorem appended_output : ∀ {q width : Nat} {K : Type} [inst : DecidableEq K] (slots : Function.Embedding (OAI.UniqueGamesTheorem.Reduction.MachineAddressEdge.Tape q width) K) (base : K → List Bool) (bits : List Bool), Eq (OAI.UniqueGamesTheorem.Reduction.MachineAddressEdge.appended slots base bits (OAI.UniqueGamesTheorem.Reduction.MachineAddressEdge.outputTape slots)) (HAppend.hAppend (List.reverse bits) (base (OAI.UniqueGamesTheorem.Reduction.MachineAddressEdge.outputTape slots))) := _c13.t6
end OAI.UniqueGamesTheorem.Reduction.MachineAddressEdge
namespace OAI.UniqueGamesTheorem.Reduction.Preprocessing
theorem cloned_failure_eq : ∀ (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (A : Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.variables S) → Bool), Eq (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.failure (OAI.UniqueGamesTheorem.Reduction.FiniteSource.cloned S) fun (z : Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.variables (OAI.UniqueGamesTheorem.Reduction.FiniteSource.cloned S))) => A (Prod.fst (DFunLike.coe (Equiv.symm (OAI.UniqueGamesTheorem.Reduction.FiniteSource.nameEquiv S)) z))) (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.failure S A) := _c13.t7
end OAI.UniqueGamesTheorem.Reduction.Preprocessing
namespace OAI.UniqueGamesTheorem.Reduction.Preprocessing
theorem uniformSource_complete : ∀ {n : Nat} (W : OAI.UniqueGamesTheorem.Reduction.WeightedSource.RationalSource (OAI.UniqueGamesTheorem.Reduction.CloneGap.Equation (Fin n))) (γ ξ : Rat) (hγ : LT.lt (0 : Rat) γ), LE.le ξ (HDiv.hDiv γ (4 : Rat)) → (Exists fun (A : Fin n → Bool) => LE.le (HSub.hSub (1 : Rat) ξ) (OAI.UniqueGamesTheorem.Reduction.WeightedSource.RationalSource.weightedValue W fun (e : OAI.UniqueGamesTheorem.Reduction.CloneGap.Equation (Fin n)) => OAI.UniqueGamesTheorem.Reduction.CloneGap.satisfied e A)) → Exists fun (A : Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.variables (OAI.UniqueGamesTheorem.Reduction.Preprocessing.uniformSource W γ hγ)) → Bool) => LE.le (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.failure (OAI.UniqueGamesTheorem.Reduction.Preprocessing.uniformSource W γ hγ) A) γ := _c13.t8
end OAI.UniqueGamesTheorem.Reduction.Preprocessing
namespace OAI.UniqueGamesTheorem.Reduction.SourceProbability
theorem quarter_gap_iff : ∀ (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (A : Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.variables S) → Bool), Iff (LE.le (1 / 4 : Rat) (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.failure S A)) (LE.le (List.length (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.sourceList S)) (HMul.hMul (4 : Nat) (List.countP (fun (e : OAI.UniqueGamesTheorem.Reduction.CloneGap.Equation (Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.variables S))) => Bool.not (OAI.UniqueGamesTheorem.Reduction.CloneGap.satisfied e A)) (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.sourceList S)))) := _c13.t9
end OAI.UniqueGamesTheorem.Reduction.SourceProbability
-- [MOD 409] OAI.Computability.UniqueGames.Reduction.MachineAddressHeaders
section
namespace OAI
namespace UniqueGamesTheorem.Reduction.MachineAddressHeaders
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open UniqueGamesTheorem.Foundations.Hastad
open MachineComposition
namespace Prefix
variable {K Λ σ : Type} [DecidableEq K]
end Prefix
noncomputable section
protected theorem Kind.enumList_getElem?_ctorIdx_eq (x : Kind) :
    Kind.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
namespace Arithmetic
protected theorem Control.enumList_getElem?_ctorIdx_eq (x : Control) :
    Control.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
variable {k s d noiseCount : Nat} {K Λ σ : Type}
variable [DecidableEq K]
end Arithmetic
variable {k s d noiseCount : Nat} {K Λ σ : Type} [DecidableEq K]
end
end UniqueGamesTheorem.Reduction.MachineAddressHeaders
end OAI
end
-- [MOD 410] OAI.Computability.UniqueGames.Reduction.SourceEquationLookupLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Reduction.SourceEquationLookup
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open UniqueGamesTheorem.Foundations.Hastad
open MachineComposition SourceMachine SourceEncoding
open SourceClauseLookup (discardFieldsTrace)
variable {σ : Type}
theorem output_first {n : Nat} (base : Tape → List Bool)
    (equation : CloneGap.Equation (Fin n)) (indexSuffix suffix : List Bool) :
    outputTapes base equation indexSuffix suffix (.field 0) =
      encodeWord equation.first.val ++ base (.field 0) := by
  simpa [equationWords] using output_field base equation indexSuffix suffix (0 : Fin 4)
theorem output_second {n : Nat} (base : Tape → List Bool)
    (equation : CloneGap.Equation (Fin n)) (indexSuffix suffix : List Bool) :
    outputTapes base equation indexSuffix suffix (.field 1) =
      encodeWord equation.second.val ++ base (.field 1) := by
  simpa [equationWords] using output_field base equation indexSuffix suffix (1 : Fin 4)
theorem output_third {n : Nat} (base : Tape → List Bool)
    (equation : CloneGap.Equation (Fin n)) (indexSuffix suffix : List Bool) :
    outputTapes base equation indexSuffix suffix (.field 2) =
      encodeWord equation.third.val ++ base (.field 2) := by
  simpa [equationWords] using output_field base equation indexSuffix suffix (2 : Fin 4)
theorem equationWords_four {n : Nat} (equation : CloneGap.Equation (Fin n)) :
    equationWords equation =
      [equation.first.val, equation.second.val, equation.third.val,
       if equation.rhs then 1 else 0] := rfl
def fieldWords (tapes : Tape → List Bool) : List (List Bool) :=
  [tapes (.field 0), tapes (.field 1), tapes (.field 2), tapes (.field 3)]
theorem output_fieldWords {n : Nat} (base : Tape → List Bool) (equation : CloneGap.Equation (Fin n))
    (indexSuffix suffix : List Bool) (hempty : ∀ j : Fin 4, base (.field j) = []) :
    fieldWords (outputTapes base equation indexSuffix suffix) =
      (equationWords equation).map encodeWord := by
  simp [fieldWords, output_field, hempty, equationWords_four]
end UniqueGamesTheorem.Reduction.SourceEquationLookup
end
section
namespace UniqueGamesTheorem.Reduction.MachineSourceTuple
open Turing UniqueGamesTheorem.Foundations.Complexity
open SourceEncoding
open MachineComposition
variable {width : Nat} {Extra σ : Type}
theorem place_injective (j : Fin width) : Function.Injective (place (Extra := Extra) j) := by
  intro a b h
  cases a <;> cases b <;> simp_all [place]
variable [DecidableEq Extra]
omit [DecidableEq Extra] in
@[simp] theorem coordinateOutput_savedIndex {n : Nat} (j k : Fin width) (equation : CloneGap.Equation (Fin n))
    (base : Tape width Extra → List Bool) :
    coordinateOutput j equation base (.savedIndex k) = base (.savedIndex k) := rfl
omit [DecidableEq Extra] in
theorem nameField_ne_rhsField (j k : Fin width) (s : Fin 3) :
    nameField (Extra := Extra) j s ≠ rhsField k := by
  intro h
  have hv := congrArg (fun t : Tape width Extra =>
    match t with | .field _ slot => slot.val | _ => 4) h
  simp only [nameField, rhsField, nameSlot] at hv
  have hs := s.isLt
  omega
def canonicalFields (tapes : Tape width Extra → List Bool) (j : Fin width) : List (List Bool) :=
  [tapes (nameField j 0), tapes (nameField j 1), tapes (nameField j 2), tapes (.savedIndex j)]
def canonicalWords {n : Nat} (e : CloneGap.Equation (Fin n)) (occurrence : Nat) : List Nat :=
  [e.first.val, e.second.val, e.third.val, occurrence]
omit [DecidableEq Extra] in
theorem output_canonicalFields (F : SourceEncoding.Input)
    (tuple : Fin width → Fin F.equations.length) (base : Tape width Extra → List Bool)
    (hsaved : ∀ j, base (.savedIndex j) = encodeWord (tuple j).val)
    (hempty : ∀ j s, base (nameField j s) = []) (j : Fin width) :
    canonicalFields (stageTapes F tuple base width) j =
      (canonicalWords F.equations[(tuple j).val] (tuple j).val).map encodeWord := by
  simp [canonicalFields, output_name, output_savedIndex, hsaved, hempty,
    canonicalWords, equationName]
theorem zeroWidthStep (base : Tape 0 Extra → List Bool) (ambient : σ) :
    TM2.step program ⟨some (labelAt 0), ((ambient, ()), none), base⟩ =
      some ⟨none, ((ambient, ()), none), base⟩ := rfl
end UniqueGamesTheorem.Reduction.MachineSourceTuple
end
end OAI
end
-- [MOD 411] OAI.Computability.UniqueGames.Reduction.AddressMachineSpace
section
namespace OAI
section
namespace UniqueGamesTheorem.Reduction.AddressMachineSpace
open UniqueGamesTheorem.Foundations.Complexity
variable (k s d noiseCount : Nat)
@[simp] theorem fullHeaderSlots_work : fullHeaderSlots k s d noiseCount (.inl 1) = .work := rfl
@[simp] theorem arithmeticSlots_fullHeaderSlots :
    MachineAddressHeaders.arithmeticSlots (fullHeaderSlots k s d noiseCount) =
      headerArithmeticSlots k s d noiseCount := by ext a; rfl
@[simp] theorem prefixSlots_work : prefixSlots k s d noiseCount 1 = .work := rfl
@[simp] theorem canonicalField_name (position : Fin k) (slot : Fin 3) :
    canonicalField k s d noiseCount position (MachineSourceTuple.nameSlot slot) =
      MachineSourceTuple.nameField position slot := by
  have hs : MachineSourceTuple.nameSlot slot ≠ (3 : Fin 4) := by
    intro h
    have hv := congrArg Fin.val h
    have bound := slot.isLt
    simp only [MachineSourceTuple.nameSlot] at hv
    omega
  simp [canonicalField, hs, MachineSourceTuple.nameField]
theorem canonicalField_ne_rhsField (position other : Fin k) (slot : Fin 4) :
    canonicalField k s d noiseCount position slot ≠ rhsField k s d noiseCount other := by
  by_cases h : slot = 3 <;> simp [canonicalField, rhsField, h]
@[simp] theorem addressEdgeSlots_fieldIndex (position : Fin k) (slot : Fin 4) :
    addressEdgeSlots k s d noiseCount
      (.inl (.field (CanonicalBodyMachine.fieldIndex position slot))) =
        canonicalField k s d noiseCount position slot := by
  change canonicalField k s d noiseCount
    ((CanonicalBodyMachine.fieldEquiv k).symm
      (CanonicalBodyMachine.fieldEquiv k (position, slot))).1
    ((CanonicalBodyMachine.fieldEquiv k).symm
      (CanonicalBodyMachine.fieldEquiv k (position, slot))).2 = _
  simp only [Equiv.symm_apply_apply]
@[simp] theorem addressSlots_name (position : Fin k) (slot : Fin 3) :
    MachineAddressEdge.addressSlots (addressEdgeSlots k s d noiseCount)
      (.field (CanonicalBodyMachine.fieldIndex position (MachineSourceTuple.nameSlot slot))) =
        MachineSourceTuple.nameField position slot := by
  exact (addressEdgeSlots_fieldIndex k s d noiseCount position _).trans
    (canonicalField_name k s d noiseCount position slot)
@[simp] theorem addressSlots_occurrence (position : Fin k) :
    MachineAddressEdge.addressSlots (addressEdgeSlots k s d noiseCount)
      (.field (CanonicalBodyMachine.fieldIndex position 3)) = .savedIndex position := by
  exact (addressEdgeSlots_fieldIndex k s d noiseCount position 3).trans
    (canonicalField_occurrence k s d noiseCount position)
theorem edgeSlot_ne_of_decode_none
    (tape : MachineAddressEdge.Tape (4 * k) (1 + 9 * k)) (p : Tape k s d noiseCount)
    (h : edgeDecode k s d noiseCount p = none) : edgeSlot k s d noiseCount tape ≠ p := by
  intro same
  have decoded := congrArg (edgeDecode k s d noiseCount) same
  rw [edgeDecode_edgeSlot, h] at decoded
  cases decoded
theorem addressEdgeSlots_ne_rhsField
    (tape : MachineAddressEdge.Tape (4 * k) (1 + 9 * k)) (j : Fin k) :
    addressEdgeSlots k s d noiseCount tape ≠ rhsField k s d noiseCount j :=
  edgeSlot_ne_of_decode_none k s d noiseCount tape _ rfl
theorem addressEdgeSlots_ne_source
    (tape : MachineAddressEdge.Tape (4 * k) (1 + 9 * k)) :
    addressEdgeSlots k s d noiseCount tape ≠ .source :=
  edgeSlot_ne_of_decode_none k s d noiseCount tape _ rfl
theorem addressEdgeSlots_ne_copyScratch
    (tape : MachineAddressEdge.Tape (4 * k) (1 + 9 * k)) :
    addressEdgeSlots k s d noiseCount tape ≠ .copyScratch :=
  edgeSlot_ne_of_decode_none k s d noiseCount tape _ rfl
theorem addressEdgeSlots_ne_headerTape
    (tape : MachineAddressEdge.Tape (4 * k) (1 + 9 * k))
    (c : MachineAddressHeaders.Arithmetic.Control)
    (hb : c ≠ .baseValue) (hc : c ≠ .capacity) (hr : c ≠ .reversed) :
    addressEdgeSlots k s d noiseCount tape ≠ headerTape k s d noiseCount c := by
  apply edgeSlot_ne_of_decode_none
  cases c <;> simp_all [edgeDecode, headerTape]
theorem addressEdgeSlots_ne_remaining
    (tape : MachineAddressEdge.Tape (4 * k) (1 + 9 * k)) (j : Fin k) :
    addressEdgeSlots k s d noiseCount tape ≠ remaining k s d noiseCount j :=
  edgeSlot_ne_of_decode_none k s d noiseCount tape _ rfl
theorem addressEdgeSlots_ne_finalOutput
    (tape : MachineAddressEdge.Tape (4 * k) (1 + 9 * k)) :
    addressEdgeSlots k s d noiseCount tape ≠ finalOutput k s d noiseCount :=
  edgeSlot_ne_of_decode_none k s d noiseCount tape _ rfl
theorem tupleOutput_source (F : SourceEncoding.Input)
    (tuple : Fin k → Fin F.equations.length) (base : Tape k s d noiseCount → List Bool) :
    MachineSourceTuple.stageTapes F tuple base k .source = base .source :=
  MachineSourceTuple.output_source F tuple base
theorem tupleOutput_rhs (F : SourceEncoding.Input)
    (tuple : Fin k → Fin F.equations.length) (base : Tape k s d noiseCount → List Bool)
    (j : Fin k) :
    MachineSourceTuple.stageTapes F tuple base k (rhsField k s d noiseCount j) =
      encodeWord (if F.equations[(tuple j).val].rhs then 1 else 0) ++
        base (rhsField k s d noiseCount j) :=
  MachineSourceTuple.output_rhs F tuple base j
theorem tupleOutput_occurrence (F : SourceEncoding.Input)
    (tuple : Fin k → Fin F.equations.length) (base : Tape k s d noiseCount → List Bool)
    (hsaved : ∀ j, base (.savedIndex j) = encodeWord (tuple j).val) (j : Fin k) :
    MachineSourceTuple.stageTapes F tuple base k
      (MachineAddressEdge.addressSlots (addressEdgeSlots k s d noiseCount)
        (.field (CanonicalBodyMachine.fieldIndex j 3))) = encodeWord (tuple j).val := by
  rw [addressSlots_occurrence]
  exact MachineSourceTuple.output_savedIndex_unary F tuple base hsaved j
end UniqueGamesTheorem.Reduction.AddressMachineSpace
end
end OAI
end
-- [MOD 412] OAI.Computability.UniqueGames.Reduction.AddressOdometerSchedule
section
namespace OAI
namespace UniqueGamesTheorem.Reduction.AddressOdometerSchedule
open Turing
open UniqueGamesTheorem.Foundations.Complexity MachineTupleOdometer
open UniqueGamesTheorem.Foundations.Hastad
open MachineTransfer
noncomputable section
variable {k s d noiseCount m : ℕ} {Λ σ : Type}
@[simp] theorem initial_current (base : Tape k s d noiseCount → List Bool)
    (bodyLabel : Λ) (canonical : σ) (i : Fin k) :
    (initialConfiguration (m := m) k bodyLabel canonical base).stk (current k s d noiseCount i) =
      encodeWord 0 := by simp [initialConfiguration, configuration]
@[simp] theorem initial_remaining (base : Tape k s d noiseCount → List Bool)
    (bodyLabel : Λ) (canonical : σ) (i : Fin k) :
    (initialConfiguration (m := m) k bodyLabel canonical base).stk (remaining k s d noiseCount i) =
      encodeWord (m - 1) := by simp [initialConfiguration, configuration]
@[simp] theorem final_current (base : Tape k s d noiseCount → List Bool)
    (exitLabel : Λ) (canonical : σ)
    (bits : (Fin k → Fin m) → List Bool) (i : Fin k) :
    (finalConfiguration exitLabel canonical base bits).stk (current k s d noiseCount i) =
      encodeWord 0 := by simp [finalConfiguration, configuration]
@[simp] theorem final_remaining (base : Tape k s d noiseCount → List Bool)
    (exitLabel : Λ) (canonical : σ)
    (bits : (Fin k → Fin m) → List Bool) (i : Fin k) :
    (finalConfiguration exitLabel canonical base bits).stk (remaining k s d noiseCount i) =
      encodeWord (m - 1) := by simp [finalConfiguration, configuration]
end
end UniqueGamesTheorem.Reduction.AddressOdometerSchedule
end OAI
end
-- [MOD 413] OAI.Computability.UniqueGames.Reduction.OuterCompletenessLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Reduction.OuterCompleteness
open ActualSource WeightedSource
open UniqueGamesTheorem.Foundations.Target
open UniqueGamesTheorem.Integration
theorem weighted_completeAt {n s d : Nat}
    (W : RationalSource (CloneGap.Equation (Fin n))) (γ ξ : ℚ)
    (hγ : 0 < γ) (hξ : ξ ≤ γ / 4) (k : Nat) (g : SplitGadget s d)
    (error : RationalError)
    (hsource : ∃ A : Fin n → Bool,
      1 - ξ ≤ W.weightedValue (fun e => CloneGap.satisfied e A))
    (hbudget : (k : ℚ) * γ + g.stabilityError / 2 ≤ GapSemantics.errorValue error) :
    CompleteAt error
      (ActualGame.outputInstance (Preprocessing.uniformSource W γ hγ) k g) := by
  obtain ⟨A, hA⟩ := Preprocessing.uniformSource_complete W γ ξ hγ hξ hsource
  apply ActualCompleteness.actual_completeAt _ k g A error
  have hm := mul_le_mul_of_nonneg_left hA (show (0 : ℚ) ≤ k by positivity)
  linarith
def sourceError (error : RationalError) (k : Nat) : ℚ :=
  FinalParameters.gamma (GapSemantics.errorValue error) k
theorem sourceError_pos (error : RationalError) {k : Nat} (hk : 0 < k) :
    0 < sourceError error k :=
  (FinalParameters.gamma_bounds (GapSemantics.errorValue_pos error)
    (GapSemantics.errorValue_lt_half error) hk).1
theorem weighted_completeAt_of_parameters {n s d : Nat}
    (error : RationalError) (W : RationalSource (CloneGap.Equation (Fin n)))
    (k : Nat) (hk : 0 < k) (ξ : ℚ)
    (hξ : ξ ≤ sourceError error k / 4) (g : SplitGadget s d)
    (hstable : g.stabilityError ≤ GapSemantics.errorValue error / 2)
    (hsource : ∃ A : Fin n → Bool,
      1 - ξ ≤ W.weightedValue (fun e => CloneGap.satisfied e A)) :
    CompleteAt error
      (ActualGame.outputInstance
        (Preprocessing.uniformSource W (sourceError error k) (sourceError_pos error hk)) k g) := by
  apply weighted_completeAt W (sourceError error k) ξ (sourceError_pos error hk)
    hξ k g error hsource
  calc
    (k : ℚ) * sourceError error k + g.stabilityError / 2 ≤
        (k : ℚ) * sourceError error k + (GapSemantics.errorValue error / 2) / 2 := by
      linarith
    _ = GapSemantics.errorValue error / 2 := FinalParameters.completeness_budget hk
    _ ≤ GapSemantics.errorValue error := by
      have h := GapSemantics.errorValue_pos error
      linarith
theorem weighted_explicit_completeAt_of_parameters {n s d : Nat}
    (error : RationalError) (W : RationalSource (CloneGap.Equation (Fin n)))
    (k : Nat) (hk : 0 < k) (ξ : ℚ)
    (hξ : ξ ≤ sourceError error k / 4) (g : SplitGadget s d)
    (en : NoiseEnumeration g)
    (hstable : g.stabilityError ≤ GapSemantics.errorValue error / 2)
    (hsource : ∃ A : Fin n → Bool,
      1 - ξ ≤ W.weightedValue (fun e => CloneGap.satisfied e A)) :
    CompleteAt error
      (ActualGame.outputInstanceWithEnumeration
        (Preprocessing.uniformSource W (sourceError error k) (sourceError_pos error hk))
        k g en) := by
  apply (ActualGame.completeAt_outputInstanceWithEnumeration_iff error _ k g en).mpr
  exact weighted_completeAt_of_parameters error W k hk ξ hξ g hstable hsource
end UniqueGamesTheorem.Reduction.OuterCompleteness
end
section
namespace UniqueGamesTheorem.Reduction.UniformReduction
open ActualSource
open UniqueGamesTheorem.Integration
open UniqueGamesTheorem.Foundations.Target
variable {n s d : Nat}
def satisfaction (es : List (CloneGap.Equation (Fin n))) (A : Fin n → Bool) : ℚ :=
  (es.countP (fun e => CloneGap.satisfied e A) : ℚ) / es.length
theorem source_variables (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ []) :
    (source es hne).variables = n * 48 := rfl
theorem source_occurrences (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ []) :
    (source es hne).occurrences = es.length * CloneGap.distinctTriples.length := by
  exact FiniteSource.cloned_length (rawSource es hne)
theorem source_occurrences_le (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ []) :
    (source es hne).occurrences ≤ 110592 * es.length := by
  have hd : CloneGap.distinctTriples.length ≤ 110592 := by
    exact Nat.le_trans (List.length_filter_le _ CloneGap.triples)
      (by simp [CloneGap.length_triples])
  rw [source_occurrences]
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_left es.length hd
theorem source_distinct (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ []) :
    (source es hne).DistinctNames := FiniteSource.cloned_distinct (rawSource es hne)
theorem output_constraint_count (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ [])
    (k : Nat) (T : NoiseTables.Table s d) :
    (output es hne k T).constraints.length =
      (es.length * CloneGap.distinctTriples.length) ^ k *
        2 ^ ((2 * k + 1) * (s + d + 1)) * T.vectors.length := by
  unfold output TableReduction.output
  erw [ActualGame.outputInstanceWithEnumeration_length]
  simp only [TableReduction.tableEnumeration, source_occurrences, Explicit.edgeCount]
  erw [List.length_finRange]
theorem output_vertex_count (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ [])
    (k : Nat) (T : NoiseTables.Table s d) :
    (output es hne k T).vertices =
      2 * (ActualGame.explicitBodies (source es hne) k s d).length := rfl
def liftAssignment (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ [])
    (A : Fin n → Bool) : Fin (source es hne).variables → Bool :=
  fun z => A ((FiniteSource.nameEquiv (rawSource es hne)).symm z).1
theorem source_failure_preserved (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ [])
    (A : Fin n → Bool) :
    (source es hne).failure (liftAssignment es hne A) = (rawSource es hne).failure A :=
  Preprocessing.cloned_failure_eq (rawSource es hne) A
theorem raw_failure_add_satisfaction (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ [])
    (A : Fin n → Bool) :
    (rawSource es hne).failure A + satisfaction es A = 1 := by
  have h := SourceProbability.failure_add_satisfaction (rawSource es hne) A
  have hl : (rawSource es hne).sourceList = es := Source.sourceList_ofList es hne
  have ho : (rawSource es hne).occurrences = es.length := rfl
  rw [hl, ho] at h
  exact h
theorem source_complete (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ [])
    (ξ : ℚ) (hsource : ∃ A : Fin n → Bool, 1 - ξ ≤ satisfaction es A) :
    ∃ A : Fin (source es hne).variables → Bool, (source es hne).failure A ≤ ξ := by
  obtain ⟨A, hA⟩ := hsource
  refine ⟨liftAssignment es hne A, ?_⟩
  rw [source_failure_preserved]
  have hsum := raw_failure_add_satisfaction es hne A
  linarith
theorem raw_quarter_count_gap (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ [])
    (ξ : ℚ) (hξ : ξ ≤ 1 / 2)
    (hsource : ∀ A : Fin n → Bool, satisfaction es A ≤ (1 + ξ) / 2) :
    ∀ A : Fin (rawSource es hne).variables → Bool,
      (rawSource es hne).sourceList.length ≤
        4 * (rawSource es hne).sourceList.countP (fun e => !CloneGap.satisfied e A) := by
  intro A
  apply (SourceProbability.quarter_gap_iff (rawSource es hne) A).mp
  have hsum := raw_failure_add_satisfaction es hne A
  have hs := hsource A
  linarith
theorem source_sound (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ [])
    (ξ : ℚ) (hξ : ξ ≤ 1 / 2)
    (hsource : ∀ A : Fin n → Bool, satisfaction es A ≤ (1 + ξ) / 2) :
    ∀ A : Fin (source es hne).variables → Bool,
      (1 / 64 : ℚ) ≤ (source es hne).failure A := by
  intro A
  have hgap := raw_quarter_count_gap es hne ξ hξ hsource
  have hc := FiniteSource.cloned_gap (rawSource es hne) hgap A
  change (source es hne).sourceList.length ≤
    64 * (source es hne).sourceList.countP (fun e => !CloneGap.satisfied e A) at hc
  rw [SourceProbability.Source_failure_eq_count]
  have hn : (0 : ℚ) < (source es hne).occurrences := by
    exact_mod_cast (source es hne).nonempty
  apply (le_div_iff₀ hn).mpr
  rw [Source.sourceList_length] at hc
  have hc' : ((source es hne).occurrences : ℚ) ≤
      64 * ((source es hne).sourceList.countP (fun e => !CloneGap.satisfied e A) : ℚ) := by
    exact_mod_cast hc
  linarith
theorem sourceGame_sound (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ [])
    (ξ : ℚ) (hξ : ξ ≤ 1 / 2)
    (hsource : ∀ A : Fin n → Bool, satisfaction es A ≤ (1 + ξ) / 2) :
    (IncidenceProbability.FoundationBridge.sourceGame (source es hne)).value ≤
      (191 : ℝ) / 192 := by
  have h := IncidenceProbability.FoundationBridge.source_value_le_one_sub_gap_third
    (source es hne) (source_distinct es hne) (1 / 64 : ℝ) (fun A => by
      have hrat := source_sound es hne ξ hξ hsource A
      have hr : ((1 / 64 : ℚ) : ℝ) ≤ ((source es hne).failure A : ℝ) := by
        exact_mod_cast hrat
      norm_num at hr ⊢
      exact hr)
  norm_num at h ⊢
  exact h
theorem completeAt_of_parameters (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ [])
    (error : RationalError) (k : Nat) (hk : 0 < k) (ξ : ℚ)
    (hξ : ξ ≤ FinalParameters.gamma (GapSemantics.errorValue error) k)
    (T : NoiseTables.Table s d) (f : Ambient s d → Alphabet s)
    (hf : ∀ x c, f (x + (c, 0)) = f x + c)
    (hstable : (T.gadget f hf).stabilityError ≤ GapSemantics.errorValue error / 2)
    (hsource : ∃ A : Fin n → Bool, 1 - ξ ≤ satisfaction es A) :
    CompleteAt error (output es hne k T) := by
  obtain ⟨A, hA⟩ := source_complete es hne ξ hsource
  apply (TableReduction.completeAt_output_iff error (source es hne) k T f hf).mpr
  apply ActualCompleteness.actual_completeAt (source es hne) k (T.gadget f hf) A error
  have hm := mul_le_mul_of_nonneg_left (hA.trans hξ) (show (0 : ℚ) ≤ k by positivity)
  calc
    (k : ℚ) * (source es hne).failure A + (T.gadget f hf).stabilityError / 2 ≤
        (k : ℚ) * FinalParameters.gamma (GapSemantics.errorValue error) k +
          (GapSemantics.errorValue error / 2) / 2 := by linarith
    _ = GapSemantics.errorValue error / 2 := FinalParameters.completeness_budget hk
    _ ≤ GapSemantics.errorValue error := by
      have hpos := GapSemantics.errorValue_pos error
      linarith
end UniqueGamesTheorem.Reduction.UniformReduction
end
end OAI
end
-- [MOD 414] OAI.Computability.UniqueGames.Reduction.OutputTranslationsLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Reduction.OutputTranslations
open Integration.BinaryLinear
open ActualSource
open Foundations.Target
theorem translationTable_vector {s : Nat} (a b x : Vector s) :
    (Encoding.translationTable a b).images[Encoding.alphabetEquiv s x] =
      Encoding.alphabetEquiv s (x + (a + b)) := by
  simpa only [add_assoc] using Encoding.translationTable_images a b x
theorem translationTable_coordinates {s : Nat} (a b : Vector s) (label : Fin (2^s)) :
    (Encoding.alphabetEquiv s).symm ((Encoding.translationTable a b).images[label]) =
      (Encoding.alphabetEquiv s).symm label + (a + b) := by
  have h := translationTable_vector a b ((Encoding.alphabetEquiv s).symm label)
  simpa only [Encoding.alphabetEquiv_apply_symm_apply,
    Encoding.alphabetEquiv_symm_apply_apply] using
    congrArg (Encoding.alphabetEquiv s).symm h
theorem explicitEdge_vector (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (ω : ActualGame.Outcome S k g) :
    ∃ shift : Vector s, ∀ x : Vector s,
      (ActualGame.explicitEdge S k g ω).permutation.images[Encoding.alphabetEquiv s x] =
        Encoding.alphabetEquiv s (x + shift) := by
  refine ⟨ActualGame.offset S k s d (ActualGame.leftQuery S k g ω) +
    ActualGame.offset S k s d (ActualGame.rightQuery S k g ω), ?_⟩
  intro x
  exact translationTable_vector _ _ x
theorem explicitEdge_coordinates (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (ω : ActualGame.Outcome S k g) :
    ∃ shift : Vector s, ∀ label : Fin (2^s),
      (Encoding.alphabetEquiv s).symm
          ((ActualGame.explicitEdge S k g ω).permutation.images[label]) =
        (Encoding.alphabetEquiv s).symm label + shift := by
  refine ⟨ActualGame.offset S k s d (ActualGame.leftQuery S k g ω) +
    ActualGame.offset S k s d (ActualGame.rightQuery S k g ω), ?_⟩
  intro label
  exact translationTable_coordinates _ _ label
theorem outputInstanceWithEnumeration_vector (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g) :
    ∀ constraint ∈ (ActualGame.outputInstanceWithEnumeration S k g en).constraints,
      ∃ shift : Vector s, ∀ x : Vector s,
        constraint.permutation.images[Encoding.alphabetEquiv s x] =
          Encoding.alphabetEquiv s (x + shift) := by
  intro constraint hconstraint
  obtain ⟨ω, _, rfl⟩ := List.mem_map.mp hconstraint
  exact explicitEdge_vector S k g ω
theorem outputInstanceWithEnumeration_coordinates (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g) :
    ∀ constraint ∈ (ActualGame.outputInstanceWithEnumeration S k g en).constraints,
      ∃ shift : Vector s, ∀ label : Fin (2^s),
        (Encoding.alphabetEquiv s).symm (constraint.permutation.images[label]) =
          (Encoding.alphabetEquiv s).symm label + shift := by
  intro constraint hconstraint
  obtain ⟨ω, _, rfl⟩ := List.mem_map.mp hconstraint
  exact explicitEdge_coordinates S k g ω
theorem tableOutput_vector (S : Source) (k : Nat) {s d : Nat}
    (T : Integration.NoiseTables.Table s d) :
    ∀ constraint ∈ (Integration.TableReduction.output S k T).constraints,
      ∃ shift : Vector s, ∀ x : Vector s,
        constraint.permutation.images[Encoding.alphabetEquiv s x] =
          Encoding.alphabetEquiv s (x + shift) :=
  outputInstanceWithEnumeration_vector S k (Integration.TableReduction.tableSkeleton T)
    (Integration.TableReduction.tableEnumeration T Prod.fst (fun _ _ => rfl))
theorem tableOutput_coordinates (S : Source) (k : Nat) {s d : Nat}
    (T : Integration.NoiseTables.Table s d) :
    ∀ constraint ∈ (Integration.TableReduction.output S k T).constraints,
      ∃ shift : Vector s, ∀ label : Fin (2^s),
        (Encoding.alphabetEquiv s).symm (constraint.permutation.images[label]) =
          (Encoding.alphabetEquiv s).symm label + shift :=
  outputInstanceWithEnumeration_coordinates S k (Integration.TableReduction.tableSkeleton T)
    (Integration.TableReduction.tableEnumeration T Prod.fst (fun _ _ => rfl))
theorem uniformOutput_vector {n s d : Nat}
    (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ []) (k : Nat)
    (T : Integration.NoiseTables.Table s d) :
    ∀ constraint ∈ (UniformReduction.output es hne k T).constraints,
      ∃ shift : Vector s, ∀ x : Vector s,
        constraint.permutation.images[Encoding.alphabetEquiv s x] =
          Encoding.alphabetEquiv s (x + shift) :=
  tableOutput_vector (UniformReduction.source es hne) k T
theorem uniformOutput_coordinates {n s d : Nat}
    (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ []) (k : Nat)
    (T : Integration.NoiseTables.Table s d) :
    ∀ constraint ∈ (UniformReduction.output es hne k T).constraints,
      ∃ shift : Vector s, ∀ label : Fin (2^s),
        (Encoding.alphabetEquiv s).symm (constraint.permutation.images[label]) =
          (Encoding.alphabetEquiv s).symm label + shift :=
  tableOutput_coordinates (UniformReduction.source es hne) k T
end UniqueGamesTheorem.Reduction.OutputTranslations
end
section
namespace UniqueGamesTheorem.Reduction.AddressGame
open ActualSource
open Foundations.Target
open Integration.VertexEmbedding
theorem vertexAddress_injective (S : Source) (k s d : Nat) :
    Function.Injective (vertexAddress S k s d) := by
  intro v w h
  have hp := (Encoding.sideEquiv (bodyCapacity S k s d)).injective h
  apply Prod.ext
  · exact congrArg (fun p : Bool × Fin (bodyCapacity S k s d) => p.1) hp
  · apply Subtype.ext
    exact CanonicalAddress.bodyAddress_injective
      (congrArg (fun p : Bool × Fin (bodyCapacity S k s d) => p.2) hp)
def explicitToAddress (S : Source) (k s d : Nat) :
    Fin (ActualGame.explicitVertexCount S k s d) → Fin (vertexCount S k s d) :=
  fun i => vertexAddress S k s d ((ActualGame.explicitVertexEncoding S k s d).symm i)
theorem explicitToAddress_injective (S : Source) (k s d : Nat) :
    Function.Injective (explicitToAddress S k s d) :=
  (vertexAddress_injective S k s d).comp (ActualGame.explicitVertexEncoding S k s d).symm.injective
@[simp] theorem explicitToAddress_apply (S : Source) (k s d : Nat)
    (v : ActualGame.TwoSidedVertex S k s d) :
    explicitToAddress S k s d (ActualGame.explicitVertexEncoding S k s d v) =
      vertexAddress S k s d v := by
  simp only [explicitToAddress, Equiv.symm_apply_apply]
noncomputable def semanticToAddress (S : Source) (k s d : Nat) :
    Fin (ActualGame.vertexCount S k s d) → Fin (vertexCount S k s d) :=
  fun i => vertexAddress S k s d ((ActualGame.vertexEncoding S k s d).symm i)
theorem semanticToAddress_injective (S : Source) (k s d : Nat) :
    Function.Injective (semanticToAddress S k s d) :=
  (vertexAddress_injective S k s d).comp (ActualGame.vertexEncoding S k s d).symm.injective
@[simp] theorem semanticToAddress_apply (S : Source) (k s d : Nat)
    (v : ActualGame.TwoSidedVertex S k s d) :
    semanticToAddress S k s d (ActualGame.vertexEncoding S k s d v) =
      vertexAddress S k s d v := by
  simp only [semanticToAddress, Equiv.symm_apply_apply]
theorem addressEdge_eq_embed (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (ω : ActualGame.Outcome S k g) :
    addressEdge S k g ω = embedConstraint (explicitToAddress S k s d)
      (ActualGame.explicitEdge S k g ω) := by
  simp only [addressEdge, embedConstraint, ActualGame.explicitEdge,
    explicitToAddress_apply, vertexAddress_query]
theorem addressEdge_eq_semantic_embed (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (ω : ActualGame.Outcome S k g) :
    addressEdge S k g ω = embedConstraint (semanticToAddress S k s d)
      (ActualGame.edge S k g ω) := by
  simp only [addressEdge, embedConstraint, ActualGame.edge,
    semanticToAddress_apply, vertexAddress_query]
theorem outputInstance_eq_embed (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g) :
    outputInstance S k g en =
      embedInstance (ActualGame.outputInstanceWithEnumeration S k g en)
        (explicitToAddress S k s d) (explicitToAddress_injective S k s d) := by
  unfold outputInstance embedInstance ActualGame.outputInstanceWithEnumeration
  congr 1
  simp only [List.map_map, Function.comp_def, ← addressEdge_eq_embed]
theorem outputInstance_count (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g)
    (labeling : Fin (vertexCount S k s d) → Fin (2^s)) :
    countSatisfied labeling (outputInstance S k g en).constraints =
      countSatisfied (labeling ∘ explicitToAddress S k s d)
        (ActualGame.outputInstanceWithEnumeration S k g en).constraints := by
  simpa only [outputInstance, ActualGame.outputInstanceWithEnumeration, List.map_map,
    Function.comp_def, ← addressEdge_eq_embed] using
    count_map (explicitToAddress S k s d)
      ((ActualGame.explicitOutcomes S k g en).map (ActualGame.explicitEdge S k g)) labeling
theorem completeAt_outputInstance_iff_explicit (error : RationalError)
    (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d) (en : NoiseEnumeration g) :
    CompleteAt error (outputInstance S k g en) ↔
      CompleteAt error (ActualGame.outputInstanceWithEnumeration S k g en) := by
  rw [outputInstance_eq_embed]
  exact completeAt_embed_iff error _ _ _ (by positivity)
theorem soundAt_outputInstance_iff_explicit (error : RationalError)
    (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d) (en : NoiseEnumeration g) :
    SoundAt error (outputInstance S k g en) ↔
      SoundAt error (ActualGame.outputInstanceWithEnumeration S k g en) := by
  rw [outputInstance_eq_embed]
  exact soundAt_embed_iff error _ _ _ (by positivity)
theorem completeAt_outputInstance_iff (error : RationalError)
    (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d) (en : NoiseEnumeration g) :
    CompleteAt error (outputInstance S k g en) ↔ CompleteAt error (ActualGame.outputInstance S k g) :=
  (completeAt_outputInstance_iff_explicit error S k g en).trans
    (ActualGame.completeAt_outputInstanceWithEnumeration_iff error S k g en)
theorem soundAt_outputInstance_iff (error : RationalError)
    (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d) (en : NoiseEnumeration g) :
    SoundAt error (outputInstance S k g en) ↔ SoundAt error (ActualGame.outputInstance S k g) :=
  (soundAt_outputInstance_iff_explicit error S k g en).trans
    (ActualGame.soundAt_outputInstanceWithEnumeration_iff error S k g en)
theorem outputInstance_translations (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g) :
    Integration.TranslationTarget.IsTranslationInstance (Encoding.alphabetEquiv s).symm
      (outputInstance S k g en) := by
  rw [outputInstance_eq_embed]
  exact (isTranslationInstance_embed_iff (Encoding.alphabetEquiv s).symm
    (ActualGame.outputInstanceWithEnumeration S k g en) (explicitToAddress S k s d)
    (explicitToAddress_injective S k s d)).2
    (OutputTranslations.outputInstanceWithEnumeration_coordinates S k g en)
theorem completeAt_tableOutput_iff (error : RationalError) (S : Source) (k : Nat)
    {s d : Nat} (T : Integration.NoiseTables.Table s d) :
    CompleteAt error (tableOutput S k T) ↔ CompleteAt error (Integration.TableReduction.output S k T) :=
  completeAt_outputInstance_iff_explicit error S k _ _
theorem soundAt_tableOutput_iff (error : RationalError) (S : Source) (k : Nat)
    {s d : Nat} (T : Integration.NoiseTables.Table s d) :
    SoundAt error (tableOutput S k T) ↔ SoundAt error (Integration.TableReduction.output S k T) :=
  soundAt_outputInstance_iff_explicit error S k _ _
theorem tableOutput_translations (S : Source) (k : Nat) {s d : Nat}
    (T : Integration.NoiseTables.Table s d) :
    Integration.TranslationTarget.IsTranslationInstance (Encoding.alphabetEquiv s).symm (tableOutput S k T) :=
  outputInstance_translations S k _ _
theorem vertexCount_eq_polynomial (S : Source) (k s d : Nat) :
    vertexCount S k s d = 2 * (CanonicalAddress.capacityPolynomial k s d).eval
      (S.variables + S.occurrences) := by
  rw [CanonicalAddress.capacityPolynomial_eval]
  rfl
end UniqueGamesTheorem.Reduction.AddressGame
end
section
namespace UniqueGamesTheorem.Reduction.AddressByteSemantics
open Integration.BinaryLinear Foundations.Complexity ActualSource
@[simp] theorem permutationWords_length {k s d : Nat} (X Y : ActualGame.Map k s d)
    (b : Fin k → F2) : (permutationWords X Y b).length = 2^s :=
  tableWords_length _
end UniqueGamesTheorem.Reduction.AddressByteSemantics
end
end OAI
end
-- [MOD 415] OAI.Computability.UniqueGames.Reduction.FixedOutcomes
section
namespace OAI
section
namespace UniqueGamesTheorem.Reduction.FixedOutcomes
open Integration.BinaryLinear ActualHomogeneous ActualSource
open ActualEnumeration UniqueGamesTheorem.Reduction.Explicit
variable {N : Type 0}
def outcomeEquiv (m k s d : Nat) (N : Type 0) :
    (Query m k s d × (N × (E k →ₗ[F2] F2))) ≃
      ((Fin k → Fin m) × Parameter k s d N) :=
  Equiv.prodAssoc _ _ _
theorem indexedOutcomes_reassociate (m k s d : Nat) (indices : List N) :
    (ActualEnumeration.indexedOutcomes m k s d indices).map (outcomeEquiv m k s d N) =
      pairs (occurrenceTuples m k) (fixedParams k s d indices) := by
  rw [indexedOutcomes_factor]
  simp only [pairs, List.map_flatMap, List.map_map, Function.comp_def,
    assemble, outcomeEquiv, Equiv.prodAssoc_apply]
theorem occurrenceTuples_length (m k : Nat) : (occurrenceTuples m k).length = m^k := by
  simp only [occurrenceTuples, length_functions, List.length_finRange]
theorem fixedParams_nonempty (k s d : Nat) {indices : List N} (hne : indices ≠ []) :
    fixedParams k s d indices ≠ [] := by
  apply List.length_pos_iff.mp
  rw [fixedParams_length]
  exact Nat.mul_pos (Nat.two_pow_pos _) (List.length_pos_iff.mpr hne)
def fixedCoefficientParams (k s d : Nat) (indices : List N) :
    List (CoefficientParameter k s d N) :=
  pairs (coefficientValues k (ambientVectors s d))
    (pairs indices (coefficientValues k ([0, 1] : List F2)))
def fromCoefficientParameter {k s d : Nat} (p : CoefficientParameter k s d N) :
    Parameter k s d N :=
  (coefficientEquiv k _ p.1, (p.2.1, coefficientEquiv k F2 p.2.2))
theorem fixedCoefficientParams_map (k s d : Nat) (indices : List N) :
    (fixedCoefficientParams k s d indices).map fromCoefficientParameter =
      fixedParams k s d indices := by
  simp only [fixedCoefficientParams, fixedParams, coefficientValues, allLinearMaps,
    pairs, List.map_flatMap, List.flatMap_assoc, List.flatMap_map, List.map_map, Function.comp_def,
    fromCoefficientParameter]
theorem fixedCoefficientParams_length (k s d : Nat) (indices : List N) :
    (fixedCoefficientParams k s d indices).length =
      2^((2*k+1)*(s+d+1)) * indices.length := by
  rw [← fixedParams_length k s d indices, ← fixedCoefficientParams_map, List.length_map]
end UniqueGamesTheorem.Reduction.FixedOutcomes
end
end OAI
end
-- [MOD 416] OAI.Computability.UniqueGames.Reduction.AddressOutcomeSpecs
section
namespace OAI
namespace UniqueGamesTheorem.Reduction.AddressOutcomeSpecs
open Integration.BinaryLinear Foundations.Complexity ActualSource
open Integration
@[simp] theorem rows_length (k : Nat) {s d : Nat} (T : NoiseTables.Table s d) :
    (rows k T).length = 2^((2*k+1)*(s+d+1)) * T.vectors.length := by
  simp only [rows, List.length_map, FixedOutcomes.tableParams_length]
end UniqueGamesTheorem.Reduction.AddressOutcomeSpecs
end OAI
end
-- [MOD 417] OAI.Computability.UniqueGames.Reduction.AddressTupleCleanupLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Integration.AddressTupleCleanup
open Turing UniqueGamesTheorem.Reduction UniqueGamesTheorem.Foundations.Complexity
variable (k s d noiseCount : Nat)
@[simp] theorem cleared_headerTape
    (base : AddressMachineSpace.Tape k s d noiseCount → List Bool)
    (header : MachineAddressHeaders.Arithmetic.Control) :
    cleared k s d noiseCount base (AddressMachineSpace.headerTape k s d noiseCount header) =
      base (AddressMachineSpace.headerTape k s d noiseCount header) := by
  simpa only [AddressMachineSpace.headerTape, AddressMachineSpace.headerArithmeticSlots] using
    cleared_extra k s d noiseCount base (.inl (.inl header))
@[simp] theorem cleared_current (base : AddressMachineSpace.Tape k s d noiseCount → List Bool)
    (position : Fin k) :
    cleared k s d noiseCount base (AddressMachineSpace.current k s d noiseCount position) =
      base (AddressMachineSpace.current k s d noiseCount position) := by
  simpa only [AddressMachineSpace.current] using
    cleared_savedIndex k s d noiseCount base position.rev
@[simp] theorem cleared_remaining (base : AddressMachineSpace.Tape k s d noiseCount → List Bool)
    (position : Fin k) :
    cleared k s d noiseCount base (AddressMachineSpace.remaining k s d noiseCount position) =
      base (AddressMachineSpace.remaining k s d noiseCount position) := by
  simpa only [AddressMachineSpace.remaining] using
    cleared_extra k s d noiseCount base (.inr (.inr (.inl position)))
@[simp] theorem cleared_finalOutput
    (base : AddressMachineSpace.Tape k s d noiseCount → List Bool) :
    cleared k s d noiseCount base (AddressMachineSpace.finalOutput k s d noiseCount) =
      base (AddressMachineSpace.finalOutput k s d noiseCount) := by
  simpa only [AddressMachineSpace.finalOutput] using
    cleared_extra k s d noiseCount base (.inr (.inr (.inr ())))
theorem steps_le_uniform (base : AddressMachineSpace.Tape k s d noiseCount → List Bool)
    (bound : Nat) (h : ∀ tape, (base tape).length ≤ bound) :
    steps k s d noiseCount base ≤ 4 * k * (bound + 1) := by
  simpa only [loadedFields_length] using
    MachineDrainMany.steps_le_uniform (loadedFields k s d noiseCount) base bound h
variable {Λ : Type}
theorem trace_clean (labels : Label k s d noiseCount → Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt (fun _ : AddressMachineSpace.Tape k s d noiseCount => Bool)
      Λ (AddressMachineSpace.State k))
    (atLabels : ∀ l, program (labels l) = instruction k s d noiseCount labels exit l)
    (base : AddressMachineSpace.Tape k s d noiseCount → List Bool)
    (control : AddressMachineSpace.Control k) :
    (MachineComposition.advance (TM2.step program))^[steps k s d noiseCount base]
      (some ⟨entry k s d noiseCount labels exit, (control, none), base⟩) =
    some ⟨exit, (control, none), cleared k s d noiseCount base⟩ := by
  simpa only [MachineDrainMany.finalRegister_none] using
    trace k s d noiseCount labels exit program atLabels base control none
end UniqueGamesTheorem.Integration.AddressTupleCleanup
end
section
namespace UniqueGamesTheorem.Integration.AddressTupleLoaded
open UniqueGamesTheorem.Reduction UniqueGamesTheorem.Foundations.Complexity
variable {k s d noiseCount : Nat}
theorem fieldAssignment_frame (F : SourceEncoding.Input) (tuple : Fin k → Fin F.equations.length)
    (baseArena : Arena k s d noiseCount → List Bool) (tape : Arena k s d noiseCount)
    (hfield : ∀ j slot, tape ≠ .field j slot) :
    fieldAssignment F tuple baseArena tape = baseArena tape := by
  cases tape <;> simp_all [fieldAssignment]
theorem loaded_frame (F : SourceEncoding.Input) (tuple : Fin k → Fin F.equations.length)
    (baseArena : Arena k s d noiseCount → List Bool)
    (hindex : baseArena .index = []) (hwork : baseArena .work = [])
    (tape : Arena k s d noiseCount) (hfield : ∀ j slot, tape ≠ .field j slot) :
    MachineSourceTuple.stageTapes F tuple baseArena k tape = baseArena tape := by
  rw [stageTapes_eq F tuple baseArena hindex hwork]
  exact fieldAssignment_frame F tuple baseArena tape hfield
theorem loaded_source (F : SourceEncoding.Input) (tuple : Fin k → Fin F.equations.length)
    (baseArena : Arena k s d noiseCount → List Bool)
    (hsource : baseArena .source = SourceEncoding.inputBits F) :
    MachineSourceTuple.stageTapes F tuple baseArena k .source = SourceEncoding.inputBits F :=
  (MachineSourceTuple.output_source F tuple baseArena).trans hsource
theorem loaded_current (F : SourceEncoding.Input) (tuple : Fin k → Fin F.equations.length)
    (baseArena : Arena k s d noiseCount → List Bool) (j : Fin k) :
    MachineSourceTuple.stageTapes F tuple baseArena k
      (AddressMachineSpace.current k s d noiseCount j) =
        baseArena (AddressMachineSpace.current k s d noiseCount j) :=
  MachineSourceTuple.output_savedIndex F tuple baseArena j.rev
theorem loaded_remaining (F : SourceEncoding.Input) (tuple : Fin k → Fin F.equations.length)
    (baseArena : Arena k s d noiseCount → List Bool) (j : Fin k) :
    MachineSourceTuple.stageTapes F tuple baseArena k
      (AddressMachineSpace.remaining k s d noiseCount j) =
        baseArena (AddressMachineSpace.remaining k s d noiseCount j) :=
  loaded_extra F tuple baseArena _
theorem loaded_finalOutput (F : SourceEncoding.Input) (tuple : Fin k → Fin F.equations.length)
    (baseArena : Arena k s d noiseCount → List Bool) :
    MachineSourceTuple.stageTapes F tuple baseArena k
      (AddressMachineSpace.finalOutput k s d noiseCount) =
        baseArena (AddressMachineSpace.finalOutput k s d noiseCount) :=
  loaded_extra F tuple baseArena _
theorem loaded_loaderWork (F : SourceEncoding.Input) (tuple : Fin k → Fin F.equations.length)
    (baseArena : Arena k s d noiseCount → List Bool)
    (hindex : baseArena .index = []) (hwork : baseArena .work = [])
    (hscratch : baseArena .scratch = []) (hcopy : baseArena .copyScratch = []) :
    MachineSourceTuple.stageTapes F tuple baseArena k .index = [] ∧
      MachineSourceTuple.stageTapes F tuple baseArena k .work = [] ∧
      MachineSourceTuple.stageTapes F tuple baseArena k .scratch = [] ∧
      MachineSourceTuple.stageTapes F tuple baseArena k .copyScratch = [] := by
  have clean := MachineSourceTuple.stageTapes_clean F tuple baseArena k hindex hwork
  refine ⟨clean.1, clean.2, ?_, ?_⟩
  · exact (MachineSourceTuple.stageTapes_frame F tuple baseArena k .scratch
      (by simp) (by simp) (by intros; simp)).trans hscratch
  · exact (MachineSourceTuple.stageTapes_frame F tuple baseArena k .copyScratch
      (by simp) (by simp) (by intros; simp)).trans hcopy
theorem loaded_rhs (F : SourceEncoding.Input) (tuple : Fin k → Fin F.equations.length)
    (baseArena : Arena k s d noiseCount → List Bool)
    (hempty : ∀ j slot, baseArena (.field j slot) = []) (j : Fin k) :
    MachineSourceTuple.stageTapes F tuple baseArena k
      (AddressMachineSpace.rhsField k s d noiseCount j) =
        encodeWord (if F.equations[(tuple j).val].rhs then 1 else 0) := by
  rw [AddressMachineSpace.tupleOutput_rhs]
  change _ ++ baseArena (.field j 3) = _
  rw [hempty, List.append_nil]
end UniqueGamesTheorem.Integration.AddressTupleLoaded
end
section
namespace UniqueGamesTheorem.Integration.AddressTupleFrame
open UniqueGamesTheorem.Reduction UniqueGamesTheorem.Foundations.Complexity
variable {k s d noiseCount : Nat}
noncomputable abbrev finalTapes (F : SourceEncoding.Input) (tuple : Fin k → Fin F.equations.length)
    (base : Arena k s d noiseCount → List Bool) (bits : List Bool) :
    Arena k s d noiseCount → List Bool :=
  AddressTupleCleanup.cleared k s d noiseCount
    (MachineAddressEdge.appended (AddressMachineSpace.addressEdgeSlots k s d noiseCount)
      (MachineSourceTuple.stageTapes F tuple base k) bits)
section Frame
variable (F : SourceEncoding.Input) (tuple : Fin k → Fin F.equations.length)
  (base : Arena k s d noiseCount → List Bool)
  (hindex : base .index = []) (hwork : base .work = [])
  (hfields : ∀ j slot, base (.field j slot) = []) (bits : List Bool)
include hindex hwork hfields
theorem finalTapes_other (tape : Arena k s d noiseCount)
    (hne : tape ≠ MachineAddressEdge.outputTape
      (AddressMachineSpace.addressEdgeSlots k s d noiseCount)) :
    finalTapes F tuple base bits tape = base tape := by
  rw [finalTapes, cleared_appended_loaded F tuple base hindex hwork hfields bits]
  exact MachineAddressEdge.appended_other _ base bits tape hne
theorem finalTapes_source : finalTapes F tuple base bits .source = base .source := by
  apply finalTapes_other F tuple base hindex hwork hfields bits
  simp [AddressMachineSpace.addressSlots_output, AddressMachineSpace.headerTape]
theorem finalTapes_current (j : Fin k) :
    finalTapes F tuple base bits (AddressMachineSpace.current k s d noiseCount j) =
      base (AddressMachineSpace.current k s d noiseCount j) := by
  apply finalTapes_other F tuple base hindex hwork hfields bits
  simpa only [AddressMachineSpace.addressSlots_output] using
    (AddressMachineSpace.headerTape_ne_current k s d noiseCount .reversed j).symm
theorem finalTapes_remaining (j : Fin k) :
    finalTapes F tuple base bits (AddressMachineSpace.remaining k s d noiseCount j) =
      base (AddressMachineSpace.remaining k s d noiseCount j) := by
  apply finalTapes_other F tuple base hindex hwork hfields bits
  simpa only [AddressMachineSpace.addressSlots_output] using
    (AddressMachineSpace.headerTape_ne_remaining k s d noiseCount .reversed j).symm
theorem finalTapes_header (header : MachineAddressHeaders.Arithmetic.Control)
    (hne : header ≠ .reversed) :
    finalTapes F tuple base bits (AddressMachineSpace.headerTape k s d noiseCount header) =
      base (AddressMachineSpace.headerTape k s d noiseCount header) := by
  apply finalTapes_other F tuple base hindex hwork hfields bits
  intro same
  apply hne
  exact (AddressMachineSpace.headerTape_eq_iff k s d noiseCount header .reversed).mp same
theorem finalTapes_radix :
    finalTapes F tuple base bits (MachineAddressEdge.addressSlots
        (AddressMachineSpace.addressEdgeSlots k s d noiseCount) .radix) =
      base (MachineAddressEdge.addressSlots
        (AddressMachineSpace.addressEdgeSlots k s d noiseCount) .radix) := by
  rw [finalTapes, cleared_appended_loaded F tuple base hindex hwork hfields bits]
  exact MachineAddressEdge.appended_address _ base bits .radix
theorem finalTapes_capacity :
    finalTapes F tuple base bits (MachineAddressEdge.capacityTape
        (AddressMachineSpace.addressEdgeSlots k s d noiseCount)) =
      base (MachineAddressEdge.capacityTape
        (AddressMachineSpace.addressEdgeSlots k s d noiseCount)) := by
  rw [finalTapes, cleared_appended_loaded F tuple base hindex hwork hfields bits]
  exact MachineAddressEdge.appended_capacity _ base bits
theorem finalTapes_output :
    finalTapes F tuple base bits (MachineAddressEdge.outputTape
        (AddressMachineSpace.addressEdgeSlots k s d noiseCount)) =
      bits.reverse ++ base (MachineAddressEdge.outputTape
        (AddressMachineSpace.addressEdgeSlots k s d noiseCount)) := by
  rw [finalTapes, cleared_appended_loaded F tuple base hindex hwork hfields bits]
  exact MachineAddressEdge.appended_output _ base bits
theorem finalTapes_clean
    (clean : MachineAddressEdge.Clean
      (AddressMachineSpace.addressEdgeSlots k s d noiseCount) base) :
    MachineAddressEdge.Clean (AddressMachineSpace.addressEdgeSlots k s d noiseCount)
      (finalTapes F tuple base bits) := by
  rw [finalTapes, cleared_appended_loaded F tuple base hindex hwork hfields bits]
  exact MachineAddressEdge.Clean.appended _ base clean bits
end Frame
end UniqueGamesTheorem.Integration.AddressTupleFrame
end
end OAI
end
-- [MOD 418] OAI.Computability.UniqueGames.Reduction.AddressTupleBody
section
namespace OAI
namespace UniqueGamesTheorem.Integration.AddressTupleBody
open Turing Reduction Foundations.Complexity
open AddressMachineSpace
variable {k s d noiseCount : Nat} {Λ : Type}
variable {rows : Rows k}
theorem saved_of_current (F : SourceEncoding.Input)
    (digits : Fin k → Fin F.equations.length) (base : Arena k s d noiseCount → List Bool)
    (currentWords : ∀j, base (current k s d noiseCount j) = encodeWord (digits j).val) :
    ∀j, base (.savedIndex j) = encodeWord (digits j.rev).val := by
  intro j
  simpa only [AddressMachineSpace.current_rev] using currentWords j.rev
end UniqueGamesTheorem.Integration.AddressTupleBody
end OAI
end
-- [MOD 419] OAI.Computability.UniqueGames.Reduction.AddressTupleBudget
section
namespace OAI
namespace UniqueGamesTheorem.Integration.AddressTupleBudget
open Reduction Foundations.Complexity
open AddressTupleBody
variable {k s d noiseCount : Nat}
end UniqueGamesTheorem.Integration.AddressTupleBudget
end OAI
end
-- [MOD 420] OAI.Computability.UniqueGames.Reduction.AddressTuplePolynomialLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Integration.AddressTuplePolynomial
open Turing Reduction Foundations.Complexity
open AddressTupleBody AddressMachineSpace
variable {k s d noiseCount : Nat} {Λ : Type}
theorem trace_actual (T : NoiseTables.Table s d)
    (labels : AddressTupleBody.Label k s d noiseCount (AddressOutcomeSpecs.rows k T) → Λ)
    (exit : Option Λ)
    (P : Λ → TM2.Stmt (fun _ : AddressTupleBody.Arena k s d noiseCount => Bool) Λ (BodyState k))
    (atLabels : ∀ l, P (labels l) = instruction (AddressOutcomeSpecs.rows k T) labels exit l)
    (F : SourceEncoding.Input) (tuple : Fin k → Fin F.equations.length)
    (base : AddressTupleBody.Arena k s d noiseCount → List Bool) (ready : Ready F tuple base)
    (clean : MachineAddressEdge.Clean (Slots k s d noiseCount) base)
    (oldRhs : Fin k → Bool)
    (hB : base (headerTape k s d noiseCount .baseValue) =
      encodeWord (CanonicalAddress.base F.variables F.equations.length s d))
    (hC : base (headerTape k s d noiseCount .capacity) =
      encodeWord (AddressGame.bodyCapacity (source F) k s d)) :
    ∃ steps ≤ (AddressTupleBudget.timePolynomial k T).eval (SourceEncoding.inputBits F).length,
      (MachineComposition.advance (TM2.step P))^[steps]
        (some ⟨some (labels (main (AddressOutcomeSpecs.rows k T))),
          (((oldRhs, ()), ()), none), base⟩) =
        some ⟨exit, initialState k, MachineAddressEdge.appended (Slots k s d noiseCount)
          base (AddressOutcomeSpecs.tupleBits (source F) k T tuple)⟩ := by
  have actual := run_actual T labels exit P atLabels F tuple base ready clean oldRhs hB hC
  exact ⟨actual.steps, actual.steps_le_m, actual.evals_in_steps⟩
end UniqueGamesTheorem.Integration.AddressTuplePolynomial
namespace UniqueGamesTheorem.Reduction.AddressMachineProgram
open Turing Foundations.Complexity Foundations.Hastad Integration
open MachineComposition
noncomputable section
variable (k : Nat) {s d : Nat} (T : NoiseTables.Table s d)
theorem clearKeys_nodup : (clearKeys k T).Nodup := by
  unfold clearKeys
  exact Finset.nodup_toList _
@[simp] theorem machine_main : (machine k T).main = start k T := rfl
@[simp] theorem machine_program : (machine k T).m = program k T := rfl
@[simp] theorem machine_initialState : (machine k T).initialState = AddressMachineSpace.initialState k := rfl
@[simp] theorem machine_input : (machine k T).k₀ = (MachineSourceTuple.Tape.source : Tape k T) := rfl
@[simp] theorem machine_output : (machine k T).k₁ = output k T := rfl
end
end UniqueGamesTheorem.Reduction.AddressMachineProgram
namespace UniqueGamesTheorem.Reduction.AddressMachineFinish
open Turing Foundations.Complexity Foundations.Hastad
noncomputable section
variable (k : Nat) {s d : Nat} (T : Integration.NoiseTables.Table s d)
end
end UniqueGamesTheorem.Reduction.AddressMachineFinish
end OAI
end
-- [MOD 421] OAI.Computability.UniqueGames.Reduction.AddressMachineInitial
section
namespace OAI
namespace UniqueGamesTheorem.Reduction.AddressMachineInitial
open Turing UniqueGamesTheorem.Foundations.Complexity
noncomputable section
variable (k : Nat) {s d : Nat} (T : Integration.NoiseTables.Table s d)
@[simp] theorem afterHeaders_variables (F : SourceEncoding.Input) :
    afterHeaders k T F (AddressMachineSpace.headerTape k s d T.vectors.length .variableCount) =
      encodeWord F.variables := by
  change MachineAddressHeaders.resultTapes _ _ _ _
    (MachineAddressHeaders.Arithmetic.control
      (MachineAddressHeaders.arithmeticSlots (AddressMachineSpace.fullHeaderSlots k s d T.vectors.length))
      .variableCount) = _
  rw [MachineAddressHeaders.resultTapes_n]
  change encodeWord F.variables ++ AddressMachineProgram.inputTapes k T (SourceEncoding.inputBits F)
    (AddressMachineSpace.headerTape k s d T.vectors.length .variableCount) = _
  rw [input_header, List.append_nil]
@[simp] theorem initialized_variables (F : SourceEncoding.Input) :
    initialized k T F (AddressMachineSpace.headerTape k s d T.vectors.length .variableCount) =
      encodeWord F.variables := by rw [initialized_header, afterHeaders_variables]
@[simp] theorem initialized_occurrences (F : SourceEncoding.Input) :
    initialized k T F (AddressMachineSpace.headerTape k s d T.vectors.length .occurrenceCount) =
      encodeWord F.equations.length := by rw [initialized_header, afterHeaders_occurrences]
theorem initialized_edgeClean (F : SourceEncoding.Input) :
    MachineAddressEdge.Clean (AddressMachineSpace.addressEdgeSlots k s d T.vectors.length)
      (initialized k T F) := by
  constructor
  · constructor
    · exact initialized_privateAddress k T F .reversed
    · exact initialized_privateAddress k T F .forward
    · exact initialized_privateAddress k T F .copyScratch
    · exact initialized_privateAddress k T F .accA
    · exact initialized_privateAddress k T F .accB
    · exact initialized_privateAddress k T F .counter
    · exact initialized_privateAddress k T F .hornerScratch
    · intro j; exact initialized_privateAddress k T F (.digit j)
  · exact initialized_privateAddress k T F .output
theorem initialized_eq_setDigits_zero (F : SourceEncoding.Input) :
    initialized k T F = AddressOdometerSchedule.setDigits F.equations.length
      (fun _ : Fin k => 0) (afterHeaders k T F) := by
  funext p
  by_cases hc : ∃ j, p = AddressMachineSpace.current k s d T.vectors.length j
  · obtain ⟨j, rfl⟩ := hc
    rw [initialized_current]
    symm
    exact (AddressOdometerSchedule.setDigits_current F.equations.length
      (fun _ : Fin k => 0) (afterHeaders k T F) j).trans (dif_pos j.isLt)
  · by_cases hr : ∃ j, p = AddressMachineSpace.remaining k s d T.vectors.length j
    · obtain ⟨j, rfl⟩ := hr
      rw [initialized_remaining]
      symm
      simpa only [Nat.sub_zero, AddressOdometerSchedule.remaining] using
        (AddressOdometerSchedule.setDigits_remaining F.equations.length
          (fun _ : Fin k => 0) (afterHeaders k T F) j).trans (dif_pos j.isLt)
    · have hc' : ∀ j, p ≠ AddressMachineSpace.current k s d T.vectors.length j :=
        fun j h => hc ⟨j, h⟩
      have hr' : ∀ j, p ≠ AddressMachineSpace.remaining k s d T.vectors.length j :=
        fun j h => hr ⟨j, h⟩
      exact (initialized_frame k T F p hc' hr').trans
        (AddressOdometerSchedule.setDigits_other F.equations.length
          (fun _ : Fin k => 0) (afterHeaders k T F) p hc' hr').symm
end
end UniqueGamesTheorem.Reduction.AddressMachineInitial
end OAI
end
-- [MOD 422] OAI.Computability.UniqueGames.Reduction.OutputSize
section
namespace OAI
section
namespace UniqueGamesTheorem.Reduction.OutputSize
open ActualSource
open UniqueGamesTheorem.Integration
open UniqueGamesTheorem.Foundations
variable {n s d : Nat}
theorem explicitBodies_length_le (S : Source) (k s d : Nat) :
    (ActualGame.explicitBodies S k s d).length ≤
      S.occurrences ^ k * 2 ^ ((s + d) * (2 * k + 1)) := by
  let := ActualGame.orbitBodyDecidableEq S k s d
  exact (Encoding.imageVertices_length_le
    (ActualEnumeration.queries S.occurrences k s d)
    (ActualOrbit.body (ActualGame.canonical S k s d))).trans_eq
      (ActualEnumeration.length_queries S.occurrences k s d)
theorem collect_vertex_coefficient (m D k b : Nat) :
    2 * ((m * D) ^ k * b) = (2 * D ^ k * b) * m ^ k := by
  rw [Nat.mul_pow]
  ac_rfl
theorem collect_edge_coefficient (m D k b p : Nat) :
    (m * D) ^ k * b * p = (D ^ k * b * p) * m ^ k := by
  rw [Nat.mul_pow]
  ac_rfl
theorem output_vertices_le (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ [])
    (k : Nat) (T : NoiseTables.Table s d) :
    (UniformReduction.output es hne k T).vertices ≤
      vertexCoefficient k s d * es.length ^ k := by
  rw [UniformReduction.output_vertex_count]
  have h := Nat.mul_le_mul_left 2
    (explicitBodies_length_le (UniformReduction.source es hne) k s d)
  calc
    _ ≤ 2 * ((UniformReduction.source es hne).occurrences ^ k *
        2 ^ ((s + d) * (2 * k + 1))) := h
    _ = 2 * ((es.length * CloneGap.distinctTriples.length) ^ k *
        2 ^ ((s + d) * (2 * k + 1))) := by rw [UniformReduction.source_occurrences]
    _ = _ := collect_vertex_coefficient _ _ _ _
theorem output_constraints_eq (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ [])
    (k : Nat) (T : NoiseTables.Table s d) :
    (UniformReduction.output es hne k T).constraints.length =
      edgeCoefficient k T * es.length ^ k := by
  rw [UniformReduction.output_constraint_count]
  exact collect_edge_coefficient _ _ _ _ _
def sizeBound (vertexCoeff edgeCoeff alphabet tupleLength inputLength : Nat) : Nat :=
  vertexCoeff * inputLength ^ tupleLength + alphabet +
    edgeCoeff * inputLength ^ tupleLength + 3 +
      edgeCoeff * inputLength ^ tupleLength *
        (2 * (vertexCoeff * inputLength ^ tupleLength) + alphabet * (alphabet + 1))
theorem sizeBound_mono (vertexCoeff edgeCoeff alphabet tupleLength : Nat)
    {a b : Nat} (hab : a ≤ b) :
    sizeBound vertexCoeff edgeCoeff alphabet tupleLength a ≤
      sizeBound vertexCoeff edgeCoeff alphabet tupleLength b := by
  have hp := Nat.pow_le_pow_left hab tupleLength
  have hv := Nat.mul_le_mul_left vertexCoeff hp
  have he := Nat.mul_le_mul_left edgeCoeff hp
  unfold sizeBound
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hv alphabet) he) 3)
    (Nat.mul_le_mul he (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hv) _))
theorem output_bits_length_le (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ [])
    (k : Nat) (T : NoiseTables.Table s d) :
    (Complexity.gameBits (UniformReduction.output es hne k T)).length ≤
      sizeBound (vertexCoefficient k s d) (edgeCoefficient k T) (2 ^ s) k es.length := by
  have h := GameEncodingSize.gameBits_length_le (UniformReduction.output es hne k T)
  have hv := output_vertices_le es hne k T
  rw [output_constraints_eq] at h
  apply h.trans
  unfold sizeBound
  exact Nat.add_le_add
    (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right hv _) _) 3)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hv) _))
noncomputable def outputPolynomial (k : Nat) (T : NoiseTables.Table s d) : Polynomial Nat :=
  let V := Polynomial.C (vertexCoefficient k s d) * Polynomial.X ^ k
  let E := Polynomial.C (edgeCoefficient k T) * Polynomial.X ^ k
  V + Polynomial.C (2 ^ s) + E + Polynomial.C 3 +
    E * (Polynomial.C 2 * V + Polynomial.C ((2 ^ s) * (2 ^ s + 1)))
theorem outputPolynomial_eval (k : Nat) (T : NoiseTables.Table s d) (m : Nat) :
    (outputPolynomial k T).eval m =
      sizeBound (vertexCoefficient k s d) (edgeCoefficient k T) (2 ^ s) k m := by
  simp [outputPolynomial, sizeBound]
theorem output_bits_polynomial_in_occurrences
    (es : List (CloneGap.Equation (Fin n))) (hne : es ≠ [])
    (k : Nat) (T : NoiseTables.Table s d) :
    (Complexity.gameBits (UniformReduction.output es hne k T)).length ≤
      (outputPolynomial k T).eval es.length := by
  rw [outputPolynomial_eval]
  exact output_bits_length_le es hne k T
theorem output_bits_polynomial_in_input (input : SourceEncoding.Input)
    (k : Nat) (T : NoiseTables.Table s d) :
    (Complexity.gameBits
      (UniformReduction.output input.equations input.nonempty k T)).length ≤
        (outputPolynomial k T).eval (SourceEncoding.inputBits input).length := by
  rw [outputPolynomial_eval]
  exact (output_bits_length_le input.equations input.nonempty k T).trans
    (sizeBound_mono _ _ _ _ (SourceEncoding.inputBits_length_ge_equations input))
theorem fixed_parameters_output_size (k : Nat) (T : NoiseTables.Table s d) :
    ∃ p : Polynomial Nat, ∀ input : SourceEncoding.Input,
      (Complexity.gameBits
        (UniformReduction.output input.equations input.nonempty k T)).length ≤
          p.eval (SourceEncoding.inputBits input).length :=
  ⟨outputPolynomial k T, fun input => output_bits_polynomial_in_input input k T⟩
end UniqueGamesTheorem.Reduction.OutputSize
end
end OAI
end
-- [MOD 423] OAI.Computability.UniqueGames.Reduction.AddressOutputSize
section
namespace OAI
section
namespace UniqueGamesTheorem.Reduction.AddressOutputSize
open ActualSource
open UniqueGamesTheorem.Integration
open UniqueGamesTheorem.Foundations
variable {s d : Nat}
theorem bitsBound_mono {vertices vertices' edges edges' alphabet : Nat}
    (hv : vertices ≤ vertices') (he : edges ≤ edges') :
    bitsBound vertices edges alphabet ≤ bitsBound vertices' edges' alphabet := by
  unfold bitsBound
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hv alphabet) he) 3)
    (Nat.mul_le_mul he (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hv) _))
def sizeBound (k : Nat) (T : NoiseTables.Table s d) (inputLength : Nat) : Nat :=
  bitsBound (vertexBound k s d inputLength) (edgeBound k T inputLength) (2 ^ s)
theorem scaled_sum_le {n m N : Nat} (a b : Nat) (hn : n ≤ N) (hm : m ≤ N) :
    n * a + m * b ≤ (a + b) * N := by
  calc
    _ ≤ N * a + N * b :=
      Nat.add_le_add (Nat.mul_le_mul_right a hn) (Nat.mul_le_mul_right b hm)
    _ = _ := by rw [Nat.add_mul]; ac_rfl
theorem collect_edge_coefficient (inputLength tripleCount iterations factor noiseCount : Nat) :
    (inputLength * tripleCount) ^ iterations * factor * noiseCount =
      (tripleCount ^ iterations * factor * noiseCount) * inputLength ^ iterations := by
  rw [Nat.mul_pow]
  ac_rfl
theorem output_constraints_eq {n : Nat} (es : List (CloneGap.Equation (Fin n)))
    (hne : es ≠ []) (k : Nat) (T : NoiseTables.Table s d) :
    (AddressGame.tableOutput (UniformReduction.source es hne) k T).constraints.length =
      edgeBound k T es.length := by
  rw [table_constraints_eq, UniformReduction.source_occurrences]
  unfold Explicit.edgeCount edgeBound OutputSize.edgeCoefficient
  exact collect_edge_coefficient _ _ _ _ _
theorem output_vertices_le_input (input : SourceEncoding.Input)
    (k : Nat) (T : NoiseTables.Table s d) :
    (AddressGame.tableOutput
      (UniformReduction.source input.equations input.nonempty) k T).vertices ≤
        vertexBound k s d (SourceEncoding.inputBits input).length := by
  have hn := SourceEncoding.inputBits_length_ge_variables input
  have hm := SourceEncoding.inputBits_length_ge_equations input
  have hsum := scaled_sum_le 48 CloneGap.distinctTriples.length hn hm
  change 2 * (CanonicalAddress.base
    (UniformReduction.source input.equations input.nonempty).variables
    (UniformReduction.source input.equations input.nonempty).occurrences s d) ^
      (1 + 9 * k) ≤ _
  rw [CanonicalAddress.base_eq, UniformReduction.source_variables,
    UniformReduction.source_occurrences]
  unfold vertexBound
  apply Nat.mul_le_mul_left 2
  apply Nat.pow_le_pow_left
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hsum _) _) _
theorem output_constraints_le_input (input : SourceEncoding.Input)
    (k : Nat) (T : NoiseTables.Table s d) :
    (AddressGame.tableOutput
      (UniformReduction.source input.equations input.nonempty) k T).constraints.length ≤
        edgeBound k T (SourceEncoding.inputBits input).length := by
  rw [output_constraints_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (SourceEncoding.inputBits_length_ge_equations input) k)
theorem output_bits_length_le (input : SourceEncoding.Input)
    (k : Nat) (T : NoiseTables.Table s d) :
    (Complexity.gameBits (AddressGame.tableOutput
      (UniformReduction.source input.equations input.nonempty) k T)).length ≤
        sizeBound k T (SourceEncoding.inputBits input).length := by
  exact (GameEncodingSize.gameBits_length_le _).trans
    (bitsBound_mono (output_vertices_le_input input k T)
      (output_constraints_le_input input k T))
noncomputable def outputPolynomial (k : Nat) (T : NoiseTables.Table s d) : Polynomial Nat :=
  let V := Polynomial.C 2 *
    (Polynomial.C (48 + CloneGap.distinctTriples.length) * Polynomial.X +
      Polynomial.C (2 ^ s) + Polynomial.C (2 ^ d) + Polynomial.C 4) ^ (1 + 9 * k)
  let E := Polynomial.C (OutputSize.edgeCoefficient k T) * Polynomial.X ^ k
  V + Polynomial.C (2 ^ s) + E + Polynomial.C 3 +
    E * (Polynomial.C 2 * V + Polynomial.C ((2 ^ s) * (2 ^ s + 1)))
theorem outputPolynomial_eval (k : Nat) (T : NoiseTables.Table s d) (inputLength : Nat) :
    (outputPolynomial k T).eval inputLength = sizeBound k T inputLength := by
  simp only [outputPolynomial, sizeBound, bitsBound, vertexBound, edgeBound,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
theorem output_bits_polynomial_in_input (input : SourceEncoding.Input)
    (k : Nat) (T : NoiseTables.Table s d) :
    (Complexity.gameBits (AddressGame.tableOutput
      (UniformReduction.source input.equations input.nonempty) k T)).length ≤
        (outputPolynomial k T).eval (SourceEncoding.inputBits input).length := by
  rw [outputPolynomial_eval]
  exact output_bits_length_le input k T
theorem fixed_parameters_output_size (k : Nat) (T : NoiseTables.Table s d) :
    ∃ p : Polynomial Nat, ∀ input : SourceEncoding.Input,
      (Complexity.gameBits (AddressGame.tableOutput
        (UniformReduction.source input.equations input.nonempty) k T)).length ≤
          p.eval (SourceEncoding.inputBits input).length :=
  ⟨outputPolynomial k T, fun input => output_bits_polynomial_in_input input k T⟩
def directSizeBound (k : Nat) (T : NoiseTables.Table s d) (inputLength : Nat) : Nat :=
  bitsBound (directVertexBound k s d inputLength)
    (directEdgeCoefficient k s d T.vectors.length * inputLength ^ k) (2 ^ s)
theorem direct_vertices_le_input (input : SourceEncoding.Input)
    (k : Nat) (T : NoiseTables.Table s d) :
    (AddressGame.tableOutput (Source.ofList input.equations input.nonempty) k T).vertices ≤
      directVertexBound k s d (SourceEncoding.inputBits input).length := by
  have hsum : input.variables + input.equations.length ≤
      (SourceEncoding.inputBits input).length := by
    rw [SourceEncoding.inputBits_length]
    omega
  change 2 * (CanonicalAddress.base input.variables input.equations.length s d) ^
    (1 + 9 * k) ≤ _
  rw [CanonicalAddress.base_eq]
  unfold directVertexBound
  apply Nat.mul_le_mul_left 2
  apply Nat.pow_le_pow_left
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hsum _) _) _
theorem direct_constraints_eq (input : SourceEncoding.Input)
    (k : Nat) (T : NoiseTables.Table s d) :
    (AddressGame.tableOutput (Source.ofList input.equations input.nonempty) k T).constraints.length =
      directEdgeCoefficient k s d T.vectors.length * input.equations.length ^ k := by
  rw [table_constraints_eq]
  unfold Explicit.edgeCount directEdgeCoefficient Source.ofList
  ac_rfl
theorem direct_constraints_le_input (input : SourceEncoding.Input)
    (k : Nat) (T : NoiseTables.Table s d) :
    (AddressGame.tableOutput (Source.ofList input.equations input.nonempty) k T).constraints.length ≤
      directEdgeCoefficient k s d T.vectors.length * (SourceEncoding.inputBits input).length ^ k := by
  rw [direct_constraints_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (SourceEncoding.inputBits_length_ge_equations input) k)
theorem direct_bits_length_le (input : SourceEncoding.Input)
    (k : Nat) (T : NoiseTables.Table s d) :
    (Complexity.gameBits
      (AddressGame.tableOutput (Source.ofList input.equations input.nonempty) k T)).length ≤
        directSizeBound k T (SourceEncoding.inputBits input).length :=
  (GameEncodingSize.gameBits_length_le _).trans
    (bitsBound_mono (direct_vertices_le_input input k T)
      (direct_constraints_le_input input k T))
noncomputable def directOutputPolynomial (k : Nat) (T : NoiseTables.Table s d) : Polynomial Nat :=
  let V := Polynomial.C 2 * (Polynomial.X + Polynomial.C (2 ^ s) +
    Polynomial.C (2 ^ d) + Polynomial.C 4) ^ (1 + 9 * k)
  let E := Polynomial.C (directEdgeCoefficient k s d T.vectors.length) * Polynomial.X ^ k
  V + Polynomial.C (2 ^ s) + E + Polynomial.C 3 +
    E * (Polynomial.C 2 * V + Polynomial.C ((2 ^ s) * (2 ^ s + 1)))
theorem directOutputPolynomial_eval (k : Nat) (T : NoiseTables.Table s d) (inputLength : Nat) :
    (directOutputPolynomial k T).eval inputLength = directSizeBound k T inputLength := by
  simp only [directOutputPolynomial, directSizeBound, bitsBound, directVertexBound,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
theorem direct_bits_polynomial_in_input (input : SourceEncoding.Input)
    (k : Nat) (T : NoiseTables.Table s d) :
    (Complexity.gameBits
      (AddressGame.tableOutput (Source.ofList input.equations input.nonempty) k T)).length ≤
        (directOutputPolynomial k T).eval (SourceEncoding.inputBits input).length := by
  rw [directOutputPolynomial_eval]
  exact direct_bits_length_le input k T
theorem fixed_parameters_direct_output_size (k : Nat) (T : NoiseTables.Table s d) :
    ∃ p : Polynomial Nat, ∀ input : SourceEncoding.Input,
      (Complexity.gameBits
        (AddressGame.tableOutput (Source.ofList input.equations input.nonempty) k T)).length ≤
          p.eval (SourceEncoding.inputBits input).length :=
  ⟨directOutputPolynomial k T, fun input => direct_bits_polynomial_in_input input k T⟩
end UniqueGamesTheorem.Reduction.AddressOutputSize
end
end OAI
end
-- [MOD 424] OAI.Computability.UniqueGames.Reduction.AddressMachineLoopLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Reduction.AddressMachineLoop
open Turing Foundations.Complexity Integration
noncomputable section
variable (k : Nat) {s d : Nat} (T : NoiseTables.Table s d)
@[simp] theorem final_current (F : SourceEncoding.Input) (j : Fin k) :
    finalTapes k T F (AddressMachineSpace.current k s d T.vectors.length j) = encodeWord 0 :=
  AddressOdometerSchedule.final_current _ _ _ _ j
@[simp] theorem final_remaining (F : SourceEncoding.Input) (j : Fin k) :
    finalTapes k T F (AddressMachineSpace.remaining k s d T.vectors.length j) =
      encodeWord (F.equations.length-1) :=
  AddressOdometerSchedule.final_remaining _ _ _ _ j
end
end UniqueGamesTheorem.Reduction.AddressMachineLoop
namespace UniqueGamesTheorem.Reduction.MachineAddressGame
open Turing Foundations.Complexity
noncomputable section
variable (k : Nat) {s d : Nat} (T : Integration.NoiseTables.Table s d)
end
end UniqueGamesTheorem.Reduction.MachineAddressGame
end OAI
end
-- [MOD 425] OAI.Computability.UniqueGames.Machines.MachineSingleOrbitBridgeLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Explicit.MachineSingleOrbitBridge
open Turing UniqueGamesTheorem.Reduction UniqueGamesTheorem.Foundations.Complexity
open ActualSource MachineSingleOrbitCodec
namespace SingleAddress
end SingleAddress
noncomputable section
end
end UniqueGamesTheorem.Explicit.MachineSingleOrbitBridge
end
section
namespace UniqueGamesTheorem.Explicit.MachineSingleOrbitBridge
end UniqueGamesTheorem.Explicit.MachineSingleOrbitBridge
end
end OAI
end
-- [MOD 426] OAI.Computability.UniqueGames.Machines.MachineBinaryFormulaLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.BinaryFormula
open UniqueGamesTheorem.Foundations
def dense (F : Formula) : Target.Formula where
  «variables» := (activeNames F).length
  clauses := compactClauses F
def restrictAssignment (F : Formula) (A : Nat → Bool) :
    Fin (activeNames F).length → Bool := fun v => A (decodeName F v)
def extendAssignment (F : Formula) (B : Fin (activeNames F).length → Bool)
    (v : Nat) : Bool :=
  if hv : v ∈ activeNames F then B (compactIndex F v hv) else false
@[simp] theorem decode_compactIndex (F : Formula) (v : Nat)
    (hv : v ∈ activeNames F) : decodeName F (compactIndex F v hv) = v := by
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
theorem compactIndex_injective (F : Formula) (u v : Nat)
    (hu : u ∈ activeNames F) (hv : v ∈ activeNames F)
    (h : compactIndex F u hu = compactIndex F v hv) : u = v := by
  have decoded := congrArg (decodeName F) h
  simpa only [decode_compactIndex] using decoded
@[simp] theorem eval_compact_restrict (F : Formula) (c : Clause)
    (hc : c ∈ F.clauses) (A : Nat → Bool) :
    (compactClause F c hc).eval (restrictAssignment F A) = c.eval A := by
  simp [compactClause, compactLiteral, Target.Clause.eval, Target.Literal.eval,
    Clause.eval, Literal.eval, restrictAssignment, decode_compactIndex]
@[simp] theorem eval_compact_extend (F : Formula) (c : Clause)
    (hc : c ∈ F.clauses) (B : Fin (activeNames F).length → Bool) :
    (compactClause F c hc).eval B = c.eval (extendAssignment F B) := by
  have h₀ : (c)[0].name ∈ activeNames F := literal_mem_active F c hc 0
  have h₁ : (c)[1].name ∈ activeNames F := literal_mem_active F c hc 1
  have h₂ : (c)[2].name ∈ activeNames F := literal_mem_active F c hc 2
  simp [compactClause, compactLiteral, Target.Clause.eval, Target.Literal.eval,
    Clause.eval, Literal.eval, extendAssignment, h₀, h₁, h₂]
  rfl
theorem evaluationList_restrict (F : Formula) (A : Nat → Bool) :
    PCP.NameCompaction.evaluationList (dense F) (restrictAssignment F A) =
      evaluationList F A := by
  simp only [PCP.NameCompaction.evaluationList, evaluationList, dense, compactClauses,
    List.map_map]
  simpa only [Function.comp_def, eval_compact_restrict] using
    PCP.NameCompaction.map_attach_val F.clauses (fun c => c.eval A)
theorem evaluationList_extend (F : Formula) (B : Fin (dense F).variables → Bool) :
    PCP.NameCompaction.evaluationList (dense F) B =
      evaluationList F (extendAssignment F B) := by
  simp only [PCP.NameCompaction.evaluationList, evaluationList, dense, compactClauses,
    List.map_map]
  change F.clauses.attach.map (fun c => (compactClause F c.val c.property).eval B) = _
  calc
    _ = F.clauses.attach.map (fun c => c.val.eval (extendAssignment F B)) := by
      apply List.map_congr_left
      intro c _
      exact eval_compact_extend F c.val c.property B
    _ = _ := PCP.NameCompaction.map_attach_val F.clauses
      (fun c => c.eval (extendAssignment F B))
def failedCount (F : Formula) (A : Nat → Bool) : Nat :=
  (evaluationList F A).count false
theorem failedCount_restrict (F : Formula) (A : Nat → Bool) :
    PCP.NameCompaction.failedCount (dense F) (restrictAssignment F A) = failedCount F A := by
  simp only [PCP.NameCompaction.failedCount, failedCount, evaluationList_restrict]
theorem failedCount_extend (F : Formula) (B : Fin (dense F).variables → Bool) :
    PCP.NameCompaction.failedCount (dense F) B = failedCount F (extendAssignment F B) := by
  simp only [PCP.NameCompaction.failedCount, failedCount, evaluationList_extend]
@[simp] theorem dense_clause_count (F : Formula) :
    (dense F).clauses.length = F.clauses.length := by
  simp [dense, compactClauses]
theorem dense_variable_bound (F : Formula) :
    (dense F).variables ≤ 3 * F.clauses.length := by
  have h := PCP.NameCompaction.length_eraseDups_le (sourceNames F)
  simpa only [sourceNames, clauseNames_flat_length, dense, activeNames] using h
theorem dense_completeness (F : Formula) (hs : F.Satisfiable) :
    (dense F).Satisfiable := by
  rcases hs with ⟨A, hA⟩
  refine ⟨restrictAssignment F A, ?_⟩
  intro d hd
  change d ∈ F.clauses.attach.map (fun c => compactClause F c.val c.property) at hd
  rcases List.mem_map.mp hd with ⟨c, _, rfl⟩
  exact (eval_compact_restrict F c.val c.property A).trans (hA c.val c.property)
theorem dense_reflects (F : Formula) (hs : (dense F).Satisfiable) : F.Satisfiable := by
  rcases hs with ⟨B, hB⟩
  refine ⟨extendAssignment F B, ?_⟩
  intro c hc
  have hm : compactClause F c hc ∈ (dense F).clauses := by
    change _ ∈ F.clauses.attach.map (fun d => compactClause F d.val d.property)
    exact List.mem_map.mpr ⟨⟨c, hc⟩, by simp, rfl⟩
  rw [← eval_compact_extend F c hc B]
  exact hB _ hm
theorem dense_satisfiable_iff (F : Formula) :
    (dense F).Satisfiable ↔ F.Satisfiable :=
  ⟨dense_reflects F, dense_completeness F⟩
theorem dense_preserves_gap (F : Formula) (a b : Nat)
    (gap : ∀ A, a * F.clauses.length ≤ b * failedCount F A)
    (B : Fin (dense F).variables → Bool) :
    a * (dense F).clauses.length ≤ b * PCP.NameCompaction.failedCount (dense F) B := by
  rw [dense_clause_count, failedCount_extend]
  exact gap (extendAssignment F B)
theorem dense_encoding_bound (F : Formula) :
    (Complexity.formulaBits (dense F)).length ≤
      9 * F.clauses.length * F.clauses.length + 10 * F.clauses.length + 2 := by
  have enc := Complexity.formulaBits_length_le (dense F)
  rw [dense_clause_count] at enc
  have active := dense_variable_bound F
  have h₁ := Nat.add_le_add_right active (F.clauses.length + 2)
  have h₂ := Nat.mul_le_mul_left F.clauses.length
    (Nat.mul_le_mul_left 3 (Nat.add_le_add_right active 2))
  have total := Nat.add_le_add h₁ h₂
  have polynomial : 3 * F.clauses.length + (F.clauses.length + 2) +
      F.clauses.length * (3 * (3 * F.clauses.length + 2)) =
      9 * F.clauses.length * F.clauses.length + 10 * F.clauses.length + 2 := by
    ring
  rw [polynomial] at total
  omega
end UniqueGamesTheorem.BinaryFormula
end
section
namespace UniqueGamesTheorem.BinaryEncoding
open BinaryFormula
theorem nameBits_length_le_of_lt_pow (name width : Nat) (bound : name < 2 ^ width) :
    (nameBits name).length ≤ 2 * width + 1 := by
  rw [nameBits_length]
  have h := Nat.size_le.mpr bound
  omega
def ordinarySize (formula : Formula) : Nat :=
  3 * formula.clauses.length + namesBitSize formula.clauses + 1
theorem ordinarySize_le_bits (formula : Formula) :
    ordinarySize formula ≤ (formulaBits formula).length := by
  rw [formulaBits_length]
  unfold ordinarySize
  omega
theorem bits_le_three_ordinarySize (formula : Formula) :
    (formulaBits formula).length ≤ 3 * ordinarySize formula := by
  rw [formulaBits_length]
  unfold ordinarySize
  omega
theorem formulaBits_injective {first second : Formula}
    (same : formulaBits first = formulaBits second) : first = second := by
  have parsed := congrArg decodeFormula same
  simpa only [decodeFormula_encoded, Option.some.injEq] using parsed
theorem dense_encoding_bound (formula : Formula) :
    (UniqueGamesTheorem.Foundations.Complexity.formulaBits (dense formula)).length ≤
      9 * (formulaBits formula).length * (formulaBits formula).length +
      10 * (formulaBits formula).length + 2 := by
  have h := BinaryFormula.dense_encoding_bound formula
  have hm : formula.clauses.length ≤ (formulaBits formula).length :=
    (clauses_length_lt_bits formula.clauses).le
  have hsq := Nat.mul_self_le_mul_self hm
  nlinarith
end UniqueGamesTheorem.BinaryEncoding
end
section
namespace UniqueGamesTheorem.BinaryOccurrenceRename
open BinaryFormula UniqueGamesTheorem.Foundations
theorem renamed_encoding_bound_bits (F : Formula) :
    (Complexity.formulaBits (renamed F)).length ≤
      9 * (BinaryEncoding.formulaBits F).length * (BinaryEncoding.formulaBits F).length +
      10 * (BinaryEncoding.formulaBits F).length + 2 := by
  have h := renamed_encoding_bound F
  have hm : F.clauses.length ≤ (BinaryEncoding.formulaBits F).length :=
    (BinaryEncoding.clauses_length_lt_bits F.clauses).le
  have hsq := Nat.mul_self_le_mul_self hm
  nlinarith
end UniqueGamesTheorem.BinaryOccurrenceRename
end
end OAI
end
-- [MOD 427] OAI.Computability.UniqueGames.Machines.MachineBinaryNameMachine
section
namespace OAI
section
namespace UniqueGamesTheorem.BinaryNameMachine
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineComposition
open UniqueGamesTheorem.Reduction.MachineTransfer
section Program
variable {K Λ A : Type} [DecidableEq K]
variable (source destination : K) (distinct : source ≠ destination)
variable (again : Λ) (accepted rejected : Option Λ)
variable (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (State A))
variable (atScan : program again = scan source destination again accepted rejected)
variable (base : K → List Bool) (ambient : A)
include distinct atScan
end Program
end UniqueGamesTheorem.BinaryNameMachine
end
end OAI
end
-- [MOD 428] OAI.Computability.UniqueGames.Machines.MachineBinaryParsingLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.BinaryParsing
open BinaryEncoding BinaryFormula
theorem decodeFormula_eq_some_iff (input : List Bool) (formula : Formula) :
    decodeFormula input = some formula ↔ input = formulaBits formula :=
  ⟨decodeFormula_sound input formula, fun h => h ▸ decodeFormula_encoded formula⟩
theorem scanSpec_nameBits (name : Nat) (suffix output : List Bool) :
    BinaryNameMachine.scanSpec (nameBits name ++ suffix) output none =
      ⟨true, suffix, name.bits.reverse ++ output⟩ := by
  unfold nameBits
  rw [← frame_eq, BinaryNameMachine.scanSpec_frame]
  have h := canonical_nat_bits name
  simpa only [BinaryNameMachine.canonical] using
    congrArg (fun accepted =>
      (⟨accepted, suffix, name.bits.reverse ++ output⟩ : BinaryNameMachine.Result)) h
end UniqueGamesTheorem.BinaryParsing
end
section
namespace UniqueGamesTheorem.BinaryLanguage
open UniqueGamesTheorem.Foundations
def rejectFormula : Target.Formula := BinaryOccurrenceRename.renamed rejectBinary
theorem reject_unsatisfiable : ¬rejectFormula.Satisfiable := by
  simpa only [rejectFormula, BinaryOccurrenceRename.renamed_satisfiable_iff] using
    rejectBinary_unsatisfiable
theorem totalRename_encoded (formula : BinaryFormula.Formula) :
    totalRename (BinaryEncoding.formulaBits formula) = BinaryOccurrenceRename.renamed formula := by
  simp [totalRename, totalParsed]
theorem language_encoded (formula : BinaryFormula.Formula) :
    language (BinaryEncoding.formulaBits formula) ↔ formula.Satisfiable := by
  simp [language]
theorem reject_bits_length : (Complexity.formulaBits rejectFormula).length = 25 := by simp [Complexity.formulaBits, rejectFormula, rejectBinary, BinaryOccurrenceRename.renamed, BinaryFormula.sourceNames, BinaryFormula.clauseNames, BinaryOccurrenceRename.clause, BinaryOccurrenceRename.literal, BinaryOccurrenceRename.nameIndex, Complexity.formulaWords, Complexity.clauseWords, Complexity.literalWords, Complexity.encodeWords, Complexity.encodeWord]
theorem totalRename_output_length (input : List Bool) :
    (Complexity.formulaBits (totalRename input)).length ≤
      9 * input.length * input.length + 10 * input.length + 25 := by
  cases parsed : BinaryEncoding.decodeFormula input with
  | none =>
      have output : totalRename input = rejectFormula := by simp [totalRename, totalParsed, parsed, rejectFormula]
      rw [output, reject_bits_length]
      omega
  | some formula =>
      have correct := BinaryParsing.decodeFormula_sound input formula parsed
      have bound := BinaryOccurrenceRename.renamed_encoding_bound_bits formula
      simp only [totalRename, totalParsed, parsed, Option.getD_some]
      rw [correct]
      omega
end UniqueGamesTheorem.BinaryLanguage
end
end OAI
end
-- [MOD 429] OAI.Computability.UniqueGames.Machines.MachineBinaryHeaderMachine
section
namespace OAI
namespace UniqueGamesTheorem.BinaryHeaderMachine
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineComposition
open UniqueGamesTheorem.Reduction.MachineTransfer
section Placement
variable {K Λ A : Type} [DecidableEq K]
theorem tapes_other (variableTape clauses destination k : K)
    (kv : k ≠ variableTape) (kc : k ≠ clauses) (kd : k ≠ destination)
    (base : K → List Bool) (variableCounter clauseCounter output : List Bool) :
    tapes variableTape clauses destination base variableCounter clauseCounter output k = base k := by
  simp [tapes, kv, kc, kd]
variable (variableTape clauses destination : K)
variable (vc : variableTape ≠ clauses) (vd : variableTape ≠ destination) (cd : clauses ≠ destination)
variable (clauseStart clauseLoop variableStart variableLoop : Λ) (exit : Option Λ)
variable (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (State A))
variable (atClauseStart : program clauseStart = delimiter destination clauseLoop)
variable (atClauseLoop : program clauseLoop =
  loopAt clauses destination id false clauseLoop (some variableStart))
variable (atVariableStart : program variableStart = delimiter destination variableLoop)
variable (atVariableLoop : program variableLoop =
  loopAt variableTape destination id false variableLoop exit)
variable (base : K → List Bool) (ambient : A)
include vc vd cd atClauseStart atClauseLoop atVariableStart atVariableLoop
end Placement
end UniqueGamesTheorem.BinaryHeaderMachine
end OAI
end
-- [MOD 430] OAI.Computability.UniqueGames.Machines.MachineBinaryNameCompare
section
namespace OAI
namespace UniqueGamesTheorem.BinaryNameCompare
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineComposition
variable {K Λ A : Type} [DecidableEq K]
protected theorem Label.enumList_getElem?_ctorIdx_eq (x : Label) :
    Label.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
end UniqueGamesTheorem.BinaryNameCompare
end OAI
end
-- [MOD 431] OAI.Computability.UniqueGames.Machines.MachineBinaryNameSearch
section
namespace OAI
section
namespace UniqueGamesTheorem.BinaryNameSearch
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineComposition
open UniqueGamesTheorem.Reduction.MachineTransfer
section Program
variable {K Λ A : Type} [DecidableEq K]
variable (tape : Fin 6 → K) (distinct : Function.Injective tape)
variable (labels : Label → Λ) (foundExit missingExit malformedExit : Option Λ)
variable (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (State A))
variable (atLabels : ∀ l, program (labels l) =
  instruction tape labels foundExit missingExit malformedExit l)
variable (base : K → List Bool) (ambient : A)
include distinct atLabels
end Program
end UniqueGamesTheorem.BinaryNameSearch
end
end OAI
end
-- [MOD 432] OAI.Computability.UniqueGames.Machines.MachineBinaryLiteralMachine
section
namespace OAI
namespace UniqueGamesTheorem.BinaryLiteralMachine
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineComposition
open UniqueGamesTheorem.Reduction.MachineTransfer
variable {K Λ A : Type} [DecidableEq K]
end UniqueGamesTheorem.BinaryLiteralMachine
end OAI
end
-- [MOD 433] OAI.Computability.UniqueGames.Machines.MachineBinaryRenameLoop
section
namespace OAI
namespace UniqueGamesTheorem.BinaryRenameLoop
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineComposition
theorem steps_le_cubic (tokens input : List Token)
    (included : ∀ token ∈ input, token ∈ tokens)
    (countBound : input.length ≤ (BinaryNameSearch.stream tokens).length) :
    steps tokens input ≤
      12 * (BinaryNameSearch.stream tokens).length ^ 3 +
      26 * (BinaryNameSearch.stream tokens).length ^ 2 +
      11 * (BinaryNameSearch.stream tokens).length + 1 := by
  calc
    steps tokens input ≤
        perLiteralBound (BinaryNameSearch.stream tokens).length * input.length + 1 :=
      steps_le tokens input included
    _ ≤ perLiteralBound (BinaryNameSearch.stream tokens).length *
        (BinaryNameSearch.stream tokens).length + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ countBound) _
    _ = _ := by unfold perLiteralBound; ring
variable {K Λ A : Type} [DecidableEq K]
theorem loopTapes_output (tape : Fin 11 → K) (distinct : Function.Injective tape)
    (base : K → List Bool) (cursor output variableCounter clauses : List Bool) :
    loopTapes tape base cursor output variableCounter clauses (tape 8) = output := by
  have hd (i j : Fin 11) (hne : i ≠ j) : tape i ≠ tape j := fun h => hne (distinct h)
  simp [loopTapes, hd]
theorem loopTapes_other (tape : Fin 11 → K) (base : K → List Bool)
    (cursor output variableCounter clauses : List Bool) (k : K)
    (h0 : k ≠ tape 0) (h8 : k ≠ tape 8) (h9 : k ≠ tape 9) (h10 : k ≠ tape 10) :
    loopTapes tape base cursor output variableCounter clauses k = base k := by
  simp [loopTapes, h0, h8, h9, h10]
variable (tape : Fin 11 → K) (distinct : Function.Injective tape)
variable (labels : Label → Λ) (done malformed : Option Λ)
variable (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (State A))
variable (atLabels : ∀ l, program (labels l) = instruction tape labels done malformed l)
variable (base : K → List Bool) (ambient : A)
include distinct atLabels
end UniqueGamesTheorem.BinaryRenameLoop
end OAI
end
-- [MOD 434] OAI.Computability.UniqueGames.Machines.MachineBinaryTokenMachine
section
namespace OAI
namespace UniqueGamesTheorem.BinaryTokenMachine
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineComposition
open UniqueGamesTheorem.Reduction.MachineTransfer
open BinaryFormula BinaryEncoding
end UniqueGamesTheorem.BinaryTokenMachine
end OAI
end
-- [MOD 435] OAI.Computability.UniqueGames.Machines.MachineBinaryRenameWords
section
namespace OAI
section
namespace UniqueGamesTheorem.BinaryRenameWords
open BinaryFormula UniqueGamesTheorem.Foundations
theorem token_payload_mem (cs : List Clause) (literal : Literal)
    (mem : literal ∈ literals cs) :
    literal.name.bits ∈ BinaryNameSearch.payloads (tokens cs) := by
  apply List.mem_map.mpr
  refine ⟨token literal, ?_, rfl⟩
  exact List.mem_map.mpr ⟨literal, mem, rfl⟩
theorem payloadSize_tokens (cs : List Clause) :
    BinaryNameSearch.payloadSize (tokens cs) = BinaryEncoding.namesBitSize cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [tokens, literals_cons, List.map_cons,
        BinaryNameSearch.payloadSize_cons, token, Nat.size_eq_bits_len,
        BinaryEncoding.namesBitSize_cons] at *
      simpa only [BinaryEncoding.clauseNameSize, BinaryFormula.clauseNames,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, Nat.add_assoc] using congrArg
        (fun tail => (c)[0].name.size + ((c)[1].name.size + ((c)[2].name.size + tail))) ih
end UniqueGamesTheorem.BinaryRenameWords
end
end OAI
end
-- [MOD 436] OAI.Computability.UniqueGames.Machines.MachineBinaryRenameMachine
section
namespace OAI
namespace UniqueGamesTheorem.BinaryRenameMachine
open Turing UniqueGamesTheorem.Foundations
open Complexity Complexity.MachineComposition
open UniqueGamesTheorem.Reduction.MachineTransfer
end UniqueGamesTheorem.BinaryRenameMachine
end OAI
end
-- [MOD 437] OAI.Computability.UniqueGames.Machines.MachineBinaryValidatorMachine
section
namespace OAI
namespace UniqueGamesTheorem.BinaryValidatorMachine
open BinaryEncoding BinaryFormula
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineComposition
end UniqueGamesTheorem.BinaryValidatorMachine
end OAI
end
-- [MOD 438] OAI.Computability.UniqueGames.Machines.MachineBinaryTotalInputMachine
section
namespace OAI
namespace UniqueGamesTheorem.BinaryTotalInputMachine
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineComposition
open UniqueGamesTheorem.Reduction.MachineTransfer
open UniqueGamesTheorem.Reduction.MachineSubstitution
open BinaryValidatorMachine (Mode nextMode run)
protected theorem Label.enumList_getElem?_ctorIdx_eq (x : Label) :
    Label.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
end UniqueGamesTheorem.BinaryTotalInputMachine
end OAI
end
-- [MOD 439] OAI.Computability.UniqueGames.Machines.MachineBinaryInputReductionLemmas
section
namespace OAI
namespace UniqueGamesTheorem.BinaryInputReduction
open Turing UniqueGamesTheorem.Foundations.Complexity
noncomputable def reduction : CookLevin.PolynomialThreeSATReduction BinaryLanguage.language where
  reduce := BinaryLanguage.totalRename
  computation := computation
  correct input := (BinaryLanguage.totalRename_satisfiable_iff input).symm
theorem reduction_finiteAlphabet : MachineFiniteAlphabet.FiniteAlphabet reduction.computation.tm :=
  computation_finiteAlphabet
end UniqueGamesTheorem.BinaryInputReduction
namespace UniqueGamesTheorem.Explicit.MachineOutputContract
open UniqueGamesTheorem.Foundations
open Target
open scoped BigOperators
namespace SimpleBipartite
variable {q : Nat} {game : Instance q} (presentation : SimpleBipartite game)
include presentation in
theorem no_loops (i : Fin game.constraints.length) :
    game.constraints[i].source ≠ game.constraints[i].target := by
  intro same
  have sides := congrArg presentation.side same
  rw [presentation.sourceSide, presentation.targetSide] at sides
  cases sides
include presentation in
theorem no_reverse (i j : Fin game.constraints.length) :
    game.constraints[i].source ≠ game.constraints[j].target := by
  intro same
  have sides := congrArg presentation.side same
  rw [presentation.sourceSide, presentation.targetSide] at sides
  cases sides
include presentation in
theorem undirected_unique (i j : Fin game.constraints.length)
    (same :
      (game.constraints[i].source = game.constraints[j].source ∧
        game.constraints[i].target = game.constraints[j].target) ∨
      (game.constraints[i].source = game.constraints[j].target ∧
        game.constraints[i].target = game.constraints[j].source)) : i = j := by
  rcases same with same | reversed
  · exact presentation.endpoints_injective (Prod.ext same.1 same.2)
  · exact False.elim (presentation.no_reverse i j reversed.1)
theorem toBipartiteGame_satisfied_iff (labeling : Fin game.vertices → Fin q)
    (i : Fin game.constraints.length) :
    presentation.toBipartiteGame.Satisfied
      (fun v => labeling v.val) (fun v => labeling v.val) i ↔
      game.constraints[i].satisfied labeling = true := by
  simp [BipartiteGame.Satisfied, toBipartiteGame, permutationEquiv,
    Constraint.satisfied, eq_comm]
theorem toBipartiteGame_value :
    presentation.toBipartiteGame.value = Integration.InstanceValue.value game := by
  unfold BipartiteGame.value Integration.InstanceValue.value
  rw [presentation.toBipartiteGame_maxSatisfied]
  simp
end SimpleBipartite
namespace BinaryGapReduction
variable {ε δ : ℝ} (reduction : BinaryGapReduction ε δ)
theorem occurrence_count_positive (input : List Bool) :
    0 < (reduction.construct input).constraints.length :=
  (reduction.construct input).constraintCount_positive
theorem completeness_value (input : List Bool) (yes : BinaryLanguage.language input) :
    1 - ε ≤ Integration.InstanceValue.value (reduction.construct input) := by
  have positive : 0 < reduction.alphabet :=
    lt_of_lt_of_le (by decide : 0 < 2) reduction.alphabetAtLeastTwo
  exact (Integration.InstanceValue.exists_rate_ge_iff _ positive _).mp
    (reduction.completeness input yes)
theorem soundness_value (input : List Bool) (no : ¬BinaryLanguage.language input) :
    Integration.InstanceValue.value (reduction.construct input) ≤ δ := by
  have positive : 0 < reduction.alphabet :=
    lt_of_lt_of_le (by decide : 0 < 2) reduction.alphabetAtLeastTwo
  exact (Integration.InstanceValue.forall_rate_le_iff _ positive _).mp
    (reduction.soundness input no)
theorem alphabet_eq_two_pow : reduction.alphabet = 2 ^ reduction.dimension := by
  have cardinal := Fintype.card_congr reduction.coordinates
  simpa [Integration.BinaryLinear.Vector] using cardinal
theorem no_loops (input : List Bool)
    (i : Fin (reduction.construct input).constraints.length) :
    (reduction.construct input).constraints[i].source ≠
      (reduction.construct input).constraints[i].target :=
  (reduction.simpleBipartite input).no_loops i
theorem undirected_unique (input : List Bool)
    (i j : Fin (reduction.construct input).constraints.length)
    (same :
      ((reduction.construct input).constraints[i].source =
          (reduction.construct input).constraints[j].source ∧
        (reduction.construct input).constraints[i].target =
          (reduction.construct input).constraints[j].target) ∨
      ((reduction.construct input).constraints[i].source =
          (reduction.construct input).constraints[j].target ∧
        (reduction.construct input).constraints[i].target =
          (reduction.construct input).constraints[j].source)) : i = j :=
  (reduction.simpleBipartite input).undirected_unique i j same
theorem full_table_length (input : List Bool)
    (i : Fin (reduction.construct input).constraints.length) :
    (Complexity.tableWords
      (reduction.construct input).constraints[i].permutation).length = reduction.alphabet :=
  Complexity.tableWords_length _
theorem translation_equation (input : List Bool)
    (i : Fin (reduction.construct input).constraints.length) :
    ∃ shift : Integration.BinaryLinear.Vector reduction.dimension,
      ∀ label : Fin reduction.alphabet,
        reduction.coordinates
            ((reduction.construct input).constraints[i].permutation.images[label]) =
          reduction.coordinates label + shift :=
  reduction.translations input _ (List.getElem_mem i.isLt)
theorem decode_output (input : List Bool) :
    Complexity.decodeGameBits reduction.alphabet
      (Complexity.gameBits (reduction.construct input)) =
        some (reduction.construct input) :=
  Complexity.decodeGameBits_encoded _
theorem output_word_count (input : List Bool) :
    (Complexity.gameWords (reduction.construct input)).length =
      3 + (reduction.construct input).constraints.length * (reduction.alphabet + 2) :=
  Complexity.gameWords_length _
theorem malformed_soundness (input : List Bool)
    (malformed : BinaryEncoding.decodeFormula input = none) :
    ∀ labeling, (countSatisfied labeling (reduction.construct input).constraints : ℝ) /
      (reduction.construct input).constraints.length ≤ δ := by
  apply reduction.soundness input
  rintro ⟨formula, decoded, _⟩
  rw [malformed] at decoded
  cases decoded
end BinaryGapReduction
end UniqueGamesTheorem.Explicit.MachineOutputContract
end OAI
end
-- [MOD 440] OAI.Computability.UniqueGames.Machines.MachineClone100TableLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Explicit.MachineClone100Table
open UniqueGamesTheorem.Reduction
end UniqueGamesTheorem.Explicit.MachineClone100Table
end
section
namespace UniqueGamesTheorem.Explicit.MachineClone100Model
open UniqueGamesTheorem.Reduction
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open UniqueGamesTheorem.Foundations.Hastad
end UniqueGamesTheorem.Explicit.MachineClone100Model
end
section
namespace UniqueGamesTheorem.Explicit.MachineClone100Affine
open UniqueGamesTheorem.Reduction
open UniqueGamesTheorem.Foundations.Complexity
open MachineClone100Model
theorem output_append {Q : Type} [Fintype Q]
    (emit : Q → Bool → List Bool) (q : Q) (first rest : List Bool) :
    MachineTransducer.output (fun state _ => state) emit q (first ++ rest) =
      MachineTransducer.output (fun state _ => state) emit q first ++
        MachineTransducer.output (fun state _ => state) emit q rest := by
  simp only [output_eq_flatMap, List.flatMap_append]
theorem affineEmit_word_append (scale offset v : Nat) (rest : List Bool) :
    (encodeWord v ++ rest).flatMap (affineEmit scale offset) =
      encodeWord (offset + scale * v) ++ rest.flatMap (affineEmit scale offset) := by
  rw [List.flatMap_append, affineEmit_word]
theorem affineEmit_words (scale offset : Nat) (vs : List Nat) :
    (encodeWords vs).flatMap (affineEmit scale offset) =
      encodeWords (vs.map (fun v => offset + scale * v)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [encodeWords, List.flatMap_append, List.map_cons, affineEmit_word, ih]
theorem output_word_append (triples : List (Nat × Nat × Nat))
    (c : Context triples.length) (v : Nat) (rest : List Bool) :
    MachineTransducer.output (fun q _ => q) (emission triples) c (encodeWord v ++ rest) =
      encodeWord (contextOffset triples c + contextScale c * v) ++
        MachineTransducer.output (fun q _ => q) (emission triples) c rest := by
  rw [output_append, output_word]
theorem output_words (triples : List (Nat × Nat × Nat))
    (c : Context triples.length) (vs : List Nat) :
    MachineTransducer.output (fun q _ => q) (emission triples) c (encodeWords vs) =
      encodeWords (vs.map (fun v => contextOffset triples c + contextScale c * v)) := by
  rw [output_eq_flatMap]
  exact affineEmit_words (contextScale c) (contextOffset triples c) vs
theorem output_header_variables (triples : List (Nat × Nat × Nat)) (v : Nat) :
    MachineTransducer.output (fun q _ => q) (emission triples) (.inl 0) (encodeWord v) =
      encodeWord (100 * v) := by
  simpa [contextOffset, contextScale] using output_word triples (.inl 0) v
theorem output_header_count (triples : List (Nat × Nat × Nat)) (v : Nat) :
    MachineTransducer.output (fun q _ => q) (emission triples) (.inl 1) (encodeWord v) =
      encodeWord (triples.length * v) := by
  simpa [contextOffset, contextScale] using output_word triples (.inl 1) v
theorem output_first_field (triples : List (Nat × Nat × Nat))
    (i : Fin triples.length) (v : Nat) :
    MachineTransducer.output (fun q _ => q) (emission triples) (.inr (i, 0)) (encodeWord v) =
      encodeWord ((triples.get i).1 + 100 * v) := by
  simpa [tripleField] using output_field triples i 0 v
theorem output_second_field (triples : List (Nat × Nat × Nat))
    (i : Fin triples.length) (v : Nat) :
    MachineTransducer.output (fun q _ => q) (emission triples) (.inr (i, 1)) (encodeWord v) =
      encodeWord ((triples.get i).2.1 + 100 * v) := by
  simpa [tripleField] using output_field triples i 1 v
theorem output_third_field (triples : List (Nat × Nat × Nat))
    (i : Fin triples.length) (v : Nat) :
    MachineTransducer.output (fun q _ => q) (emission triples) (.inr (i, 2)) (encodeWord v) =
      encodeWord ((triples.get i).2.2 + 100 * v) := by
  simpa [tripleField] using output_field triples i 2 v
theorem output_rhs_field (triples : List (Nat × Nat × Nat))
    (i : Fin triples.length) (v : Nat) :
    MachineTransducer.output (fun q _ => q) (emission triples) (.inr (i, 3)) (encodeWord v) =
      encodeWord v := by
  simpa [tripleField] using output_field triples i 3 v
end UniqueGamesTheorem.Explicit.MachineClone100Affine
end
section
namespace UniqueGamesTheorem.Explicit.MachineClone100Cleanup
open UniqueGamesTheorem.Reduction
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineClone100Model
variable {D : Nat}
theorem clearFields_other (base : Tape → List Bool) (tape : Tape)
    (other : ∀ j, tape ≠ .field j) : clearFields base tape = base tape := by
  simp [clearFields, other]
theorem clearFields_eq_self (base : Tape → List Bool)
    (empty : ∀ j, base (.field j) = []) : clearFields base = base := by
  funext tape
  cases tape <;> simp [empty]
@[simp] theorem clearFields_idempotent (base : Tape → List Bool) :
    clearFields (clearFields base) = clearFields base :=
  clearFields_eq_self (clearFields base) (clearFields_field base)
end UniqueGamesTheorem.Explicit.MachineClone100Cleanup
end
section
namespace UniqueGamesTheorem.Explicit.MachineClone100Context
open UniqueGamesTheorem.Reduction
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineClone100Model
@[simp] theorem contextTapes_reversed (triples : List (Nat × Nat × Nat))
    (context : Context triples.length) (base : Tape → List Bool) :
    contextTapes triples context base .reversed =
      (MachineTransducer.output (fun control _ => control) (emission triples)
        context (base (contextSource context))).reverse ++ base .reversed := by
  simp [contextTapes]
@[simp] theorem contextTapes_source (triples : List (Nat × Nat × Nat))
    (context : Context triples.length) (base : Tape → List Bool) :
    contextTapes triples context base (contextSource context) = base (contextSource context) :=
  contextTapes_other triples context base _ (contextSource_ne_reversed context)
def contextInTime (triples : List (Nat × Nat × Nat)) (nonempty : triples ≠ [])
    (context : Context triples.length) (base : Tape → List Bool)
    (scratchEmpty : base .scratch = []) (state : State triples.length) :
    StateTransition.EvalsToInTime (TM2.step (program triples nonempty))
      ⟨some (.setup context), state, base⟩
      (some ⟨contextNext context, initialState _, contextTapes triples context base⟩)
      (3 * (base (contextSource context)).length + 3) where
  steps := 3 * (base (contextSource context)).length + 3
  evals_in_steps := contextTrace triples nonempty context base scratchEmpty state
  steps_le_m := Nat.le_refl _
@[simp] theorem contextInTime_steps (triples : List (Nat × Nat × Nat))
    (nonempty : triples ≠ []) (context : Context triples.length) (base : Tape → List Bool)
    (scratchEmpty : base .scratch = []) (state : State triples.length) :
    (contextInTime triples nonempty context base scratchEmpty state).steps =
      3 * (base (contextSource context)).length + 3 := rfl
end UniqueGamesTheorem.Explicit.MachineClone100Context
end
section
namespace UniqueGamesTheorem.Explicit.MachineClone100Finish
open UniqueGamesTheorem.Reduction
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineClone100Model
@[simp] theorem finishTapes_output (base : Tape → List Bool) :
    finishTapes base .output = (base .reversed).reverse ++ base .output := by
  simp [finishTapes, MachineTransfer.tapesAt]
theorem finishTapes_other (base : Tape → List Bool) (tape : Tape)
    (hc : tape ≠ .counter) (hr : tape ≠ .reversed) (ho : tape ≠ .output) :
    finishTapes base tape = base tape := by
  simp [finishTapes, MachineTransfer.tapesAt, hc, hr, ho]
end UniqueGamesTheorem.Explicit.MachineClone100Finish
end
end OAI
end
-- [MOD 441] OAI.Computability.UniqueGames.Machines.MachineClone100Headers
section
namespace OAI
section
namespace UniqueGamesTheorem.Explicit.MachineClone100Headers
open UniqueGamesTheorem.Reduction
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open UniqueGamesTheorem.Foundations.Hastad
open MachineClone100Model
@[simp] theorem resultTapes_counter (triples) (base) (n m) (suffix) :
    resultTapes triples base n m suffix .counter = encodeWord m := rfl
theorem headersTime_linear (n m : Nat) : 5 * n + 4 * m + 18 ≤ 5 * (n + m) + 18 := by omega
end UniqueGamesTheorem.Explicit.MachineClone100Headers
end
end OAI
end
-- [MOD 442] OAI.Computability.UniqueGames.Machines.MachineClone100Triples
section
namespace OAI
section
namespace UniqueGamesTheorem.Explicit.MachineClone100Triples
open UniqueGamesTheorem.Reduction
open Turing
open UniqueGamesTheorem.Foundations.Complexity
open MachineClone100Model MachineClone100Context MachineClone100Affine
theorem tableTapes_other (triples : List (Nat × Nat × Nat)) (base : Tape → List Bool)
    (tape : Tape) (different : tape ≠ .reversed) :
    Function.update base .reversed
      ((triples.flatMap (fun t => rowOutput t base)).reverse ++ base .reversed) tape =
      base tape := by simp [different]
end UniqueGamesTheorem.Explicit.MachineClone100Triples
end
end OAI
end
end

theorem OMA.solution : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _c0 _c1 _c2 _c3 _c4 _c5 _c6 _c7 _c8 _c9 _c10 _c11 _c12 _c13
  exact {
    t0 := OAI.UniqueGamesTheorem.Explicit.MachineOutputContract.SimpleBipartite.toBipartiteGame_value
  }
