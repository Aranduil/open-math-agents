import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/Computability/UniqueGames (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 skeleton block B03 R: mods 115..161)
-/
section
open scoped Classical BigOperators
variable [_c0 : UgcCut0] [_c1 : UgcCut1] [_c2 : UgcCut2]
namespace OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution
private theorem probability_false : ∀ {Ω : Type 0} [inst : Fintype Ω] (μ : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution Ω), Eq (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.probability μ fun (x : Ω) => Bool.false) (0 : Real) := _c0.t4
end OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution
namespace OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution
private theorem totalVariation_comm : ∀ {Ω : Type 0} [inst : Fintype Ω] (μ ν : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution Ω), Eq (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.totalVariation μ ν) (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.totalVariation ν μ) := _c0.t5
end OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution
namespace OAI.UniqueGamesTheorem.Integration.VertexEmbedding
private theorem completeAt_embed_iff : ∀ {q m : Nat} (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (g : OAI.UniqueGamesTheorem.Foundations.Target.Instance q) (f : Fin (OAI.UniqueGamesTheorem.Foundations.Target.Instance.vertices g) → Fin m) (hf : Function.Injective f), LT.lt (0 : Nat) q → Iff (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Integration.VertexEmbedding.embedInstance g f hf)) (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error g) := _c0.t35
end OAI.UniqueGamesTheorem.Integration.VertexEmbedding
namespace OAI.UniqueGamesTheorem.Integration.VertexEmbedding
private theorem soundAt_embed_iff : ∀ {q m : Nat} (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (g : OAI.UniqueGamesTheorem.Foundations.Target.Instance q) (f : Fin (OAI.UniqueGamesTheorem.Foundations.Target.Instance.vertices g) → Fin m) (hf : Function.Injective f), LT.lt (0 : Nat) q → Iff (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error (OAI.UniqueGamesTheorem.Integration.VertexEmbedding.embedInstance g f hf)) (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error g) := _c0.t37
end OAI.UniqueGamesTheorem.Integration.VertexEmbedding
namespace OAI.UniqueGamesTheorem.Clean.NativeExperiment
private theorem expectation_iid_product : ∀ {X : Type 0} {Y : Type 0} [inst : Fintype X] [inst_1 : Fintype Y] (μ : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution X) (ν : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution Y) (k : Nat) (f : (Fin k → Prod X Y) → Real), Eq (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.iid (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.product μ ν) k) f) (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.iid μ k) fun (x : Fin k → X) => OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.iid ν k) fun (y : Fin k → Y) => f fun (i : Fin k) => { fst := x i, snd := y i }) := _c1.t7
end OAI.UniqueGamesTheorem.Clean.NativeExperiment
namespace OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget
private theorem stabilityError_nonneg : ∀ {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d), LE.le (0 : Rat) (OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget.stabilityError g) := _c1.t27
end OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget
namespace OAI.UniqueGamesTheorem.Appendix.A4IndexCount
private theorem card_index_le : ∀ {V : Type 0} {W : Type 0} [inst : AddCommGroup V] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] (A : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V) (B : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W), LE.le (Nat.card (OAI.UniqueGamesTheorem.Appendix.A4IndexCount.Index A B)) (HPow.hPow (2 : Nat) (HMul.hMul (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : V) => Membership.mem A x)) (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (HasQuotient.Quotient W B)))) := _c2.t0
end OAI.UniqueGamesTheorem.Appendix.A4IndexCount
namespace OAI.UniqueGamesTheorem.Appendix.A4IndexCount
private theorem factorViaRange_range : ∀ {K : Type 0} [inst : Field K] {U : Type 0} {L : Type 0} {T : Type 0} [inst_1 : AddCommGroup U] [inst_2 : Module K U] [inst_3 : AddCommGroup L] [inst_4 : Module K L] [inst_5 : AddCommGroup T] [inst_6 : Module K T] (X : LinearMap (RingHom.id K) U L) (P : LinearMap (RingHom.id K) U T) (hker : LE.le (LinearMap.ker X) (LinearMap.ker P)), Eq (LinearMap.range (OAI.UniqueGamesTheorem.Appendix.A4IndexCount.factorViaRange X P hker)) (LinearMap.range P) := _c2.t1
end OAI.UniqueGamesTheorem.Appendix.A4IndexCount
namespace OAI.UniqueGamesTheorem.Appendix.A5Scalar
private theorem absorption : ∀ {d : Nat}, LE.le (1 : Nat) d → LE.le (HMul.hMul (162 : Real) (HAdd.hAdd (Inv.inv (HPow.hPow (2 : Real) (HMul.hMul (HMul.hMul (94 : Nat) d) d))) (Inv.inv (HPow.hPow (2 : Real) (HSub.hSub (HMul.hMul (31 : Nat) d) (1 : Nat)))))) (1 : Real) := _c2.t2
end OAI.UniqueGamesTheorem.Appendix.A5Scalar
namespace OAI.UniqueGamesTheorem.Appendix.A5WeightedReindex
private theorem weighted_reindex : ∀ {α : Type 0} {β : Type 0} [inst : Fintype α] [inst_1 : Fintype β] (d : Nat), LE.le (1 : Nat) d → ∀ (result : α → β) (i j : α → Nat) (k : β → Nat) (w : β → Real), (∀ (b : β), LE.le (0 : Real) (w b)) → (∀ (a : α), And (LE.le (1 : Nat) (HAdd.hAdd (HAdd.hAdd (i a) (j a)) (k (result a)))) (LE.le (HAdd.hAdd (HAdd.hAdd (i a) (j a)) (k (result a))) d)) → (∀ (b : β) (r s : Nat), LE.le (Nat.card (Subtype fun (a : α) => And (Eq (result a) b) (And (Eq (i a) r) (Eq (j a) s)))) (HPow.hPow (2 : Nat) (HMul.hMul (HMul.hMul (3 : Nat) d) (HAdd.hAdd (HAdd.hAdd r s) (k b))))) → LE.le (Finset.sum Finset.univ fun (a : α) => HMul.hMul (HPow.hPow (2 : Real) (HAdd.hAdd (HAdd.hAdd (HMul.hMul (100 : Nat) (HPow.hPow (HSub.hSub d (HAdd.hAdd (HAdd.hAdd (i a) (j a)) (k (result a)))) (2 : Nat))) (HMul.hMul (HMul.hMul (24 : Nat) d) (HAdd.hAdd (HAdd.hAdd (i a) (j a)) (k (result a))))) (HMul.hMul (HMul.hMul (6 : Nat) d) (k (result a))))) (w (result a))) (HMul.hMul (HPow.hPow (2 : Real) (HMul.hMul (HMul.hMul (100 : Nat) d) d)) (Finset.sum Finset.univ fun (b : β) => HMul.hMul (HPow.hPow (Inv.inv (2 : Real)) (HAdd.hAdd (HMul.hMul (HMul.hMul (31 : Nat) d) (HAdd.hAdd (k b) (1 : Nat))) (HMul.hMul (HMul.hMul (4 : Nat) d) (k b)))) (w b))) := _c2.t3
end OAI.UniqueGamesTheorem.Appendix.A5WeightedReindex
namespace OAI.UniqueGamesTheorem.Appendix.AntecedentCount
private theorem card_antecedent_le : ∀ {W : Type 0} {V : Type 0} [inst : AddCommGroup W] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_2 : AddCommGroup V] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V] (P : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W) (Q : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V) (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (Subtype fun (x : W) => Membership.mem P x) (HasQuotient.Quotient V Q)) (d k : Nat), LE.le (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : HasQuotient.Quotient V Q) => Membership.mem (LinearMap.range Y) x)) k → LE.le (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : V) => Membership.mem Q x)) d → LE.le (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (HasQuotient.Quotient W P)) d → LE.le (Nat.card (OAI.UniqueGamesTheorem.Appendix.AntecedentCount.Antecedent P Q Y)) (HPow.hPow (2 : Nat) (HMul.hMul (HMul.hMul (2 : Nat) d) k)) := _c2.t4
end OAI.UniqueGamesTheorem.Appendix.AntecedentCount
namespace OAI.UniqueGamesTheorem.Appendix.BinaryA4
private theorem a4_unique_selector : ∀ {W : Type 0} {V : Type 0} [inst : AddCommGroup W] [inst_1 : Module OAI.UniqueGamesTheorem.Appendix.BinaryA4.F2 W] [inst_2 : AddCommGroup V] [inst_3 : Module OAI.UniqueGamesTheorem.Appendix.BinaryA4.F2 V] [FiniteDimensional OAI.UniqueGamesTheorem.Appendix.BinaryA4.F2 W] (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Appendix.BinaryA4.F2) W V) (A : Submodule OAI.UniqueGamesTheorem.Appendix.BinaryA4.F2 V) (B : Submodule OAI.UniqueGamesTheorem.Appendix.BinaryA4.F2 W), Iff (And (LE.le A (LinearMap.range Y)) (LE.le (LinearMap.ker Y) B)) (ExistsUnique fun (p : OAI.UniqueGamesTheorem.Appendix.LinearIdentities.A4Index) => OAI.UniqueGamesTheorem.Appendix.LinearIdentities.A4Survives Y A B p) := _c2.t5
end OAI.UniqueGamesTheorem.Appendix.BinaryA4
namespace OAI.UniqueGamesTheorem.Appendix.CompressionCount
private theorem natCard_linearMap : ∀ {U : Type 0} {C : Type 0} [inst : AddCommGroup U] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 U] [inst_2 : AddCommGroup C] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 U] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C], Eq (Nat.card (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) U C)) (HPow.hPow (2 : Nat) (HMul.hMul (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 U) (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C))) := _c2.t6
end OAI.UniqueGamesTheorem.Appendix.CompressionCount
namespace OAI.UniqueGamesTheorem.Appendix.DegreeZero
private theorem fourth_moment_eq_energy_sq : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_6 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F)] [Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E)] (f : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F → Real), (∀ (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E), LT.lt (0 : Nat) (Module.finrank OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 (Subtype fun (x : E) => Membership.mem (LinearMap.range Y) x)) → Eq (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff f Y) (0 : Real)) → Eq (Finset.expect Finset.univ fun (M : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F) => HPow.hPow (f M) (4 : Nat)) (HPow.hPow (Finset.expect Finset.univ fun (M : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F) => HPow.hPow (f M) (2 : Nat)) (2 : Nat)) := _c2.t7
end OAI.UniqueGamesTheorem.Appendix.DegreeZero
namespace OAI.UniqueGamesTheorem.Appendix.DegreeZero
private theorem rank_pos_of_ne_zero : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E), Ne Y (0 : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E) → LT.lt (0 : Nat) (Module.finrank OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 (Subtype fun (x : E) => Membership.mem (LinearMap.range Y) x)) := _c2.t8
end OAI.UniqueGamesTheorem.Appendix.DegreeZero
namespace OAI.UniqueGamesTheorem.Appendix.DerivativeEnergy
private theorem coefficient_energy : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_5 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F)] (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F) [inst_6 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (Subtype fun (x : E) => Membership.mem (LinearMap.ker X) x) (HasQuotient.Quotient F (LinearMap.range X)))] (a : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F → Real) (d : Nat), (∀ (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F), LT.lt d (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : F) => Membership.mem (LinearMap.range Y) x)) → Eq (a Y) (0 : Real)) → LE.le (Finset.sum Finset.univ fun (Z : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (Subtype fun (x : E) => Membership.mem (LinearMap.ker X) x) (HasQuotient.Quotient F (LinearMap.range X))) => HPow.hPow (Finset.sum Finset.univ fun (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F) => ite (And (OAI.UniqueGamesTheorem.Appendix.RankAdditivity.RankBelow X Y) (Eq (OAI.UniqueGamesTheorem.Appendix.FullCompression.compression X Y) Z)) (a Y) (0 : Real)) (2 : Nat)) (HMul.hMul (HPow.hPow (2 : Real) (HMul.hMul (HMul.hMul (2 : Nat) (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : F) => Membership.mem (LinearMap.range X) x))) (HSub.hSub d (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : F) => Membership.mem (LinearMap.range X) x))))) (Finset.sum Finset.univ fun (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F) => ite (OAI.UniqueGamesTheorem.Appendix.RankAdditivity.RankBelow X Y) (HPow.hPow (a Y) (2 : Nat)) (0 : Real))) := _c2.t9
end OAI.UniqueGamesTheorem.Appendix.DerivativeEnergy
namespace OAI.UniqueGamesTheorem.Appendix.DyadicError
private theorem finite_dyadic_error_le_one : ∀ (d : Nat), LE.le (1 : Nat) d → LE.le (Finset.sum (Finset.range (HAdd.hAdd d (1 : Nat))) fun (i : Nat) => Finset.sum (Finset.range (HAdd.hAdd d (1 : Nat))) fun (j : Nat) => ite (And (Eq i (0 : Nat)) (Eq j (0 : Nat))) (0 : Real) (HPow.hPow (1 / 2 : Real) (HMul.hMul (HMul.hMul (3 : Nat) d) (HAdd.hAdd i j)))) (1 : Real) := _c2.t10
end OAI.UniqueGamesTheorem.Appendix.DyadicError
namespace OAI.UniqueGamesTheorem.Appendix.F1Energy
private theorem fourth_moment_le_good_bad : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 F] [Finite E] [Finite F] [inst_8 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F)] [inst_9 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) F E)] (f : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F → Real) (d : Nat), (∀ (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) F E), LT.lt d (OAI.UniqueGamesTheorem.Appendix.F1Energy.rank Y) → Eq (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff f Y) (0 : Real)) → ∀ (bad : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) F E → LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) F E → Prop), (∀ (X Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) F E), Not (bad X Y) → OAI.UniqueGamesTheorem.Appendix.F1Energy.Good X Y) → LE.le (Finset.expect Finset.univ fun (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F) => HPow.hPow (f X) (4 : Nat)) (HAdd.hAdd (HMul.hMul (2 : Real) (HMul.hMul (HPow.hPow (2 : Real) (HMul.hMul (6 : Nat) (HPow.hPow d (2 : Nat)))) (HPow.hPow (Finset.expect Finset.univ fun (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F) => HPow.hPow (f X) (2 : Nat)) (2 : Nat)))) (HMul.hMul (2 : Real) (Finset.sum Finset.univ fun (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) F E) => HPow.hPow (Finset.sum Finset.univ fun (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) F E) => ite (bad X Y) (HMul.hMul (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff f Y) (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff f (HAdd.hAdd X Y))) (0 : Real)) (2 : Nat)))) := _c2.t11
end OAI.UniqueGamesTheorem.Appendix.F1Energy
namespace OAI.UniqueGamesTheorem.Appendix.F1Energy
private theorem good_of_trivial_intersections : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 F] (X Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F), Eq (Min.min (Min.min (LinearMap.range X) (LinearMap.range Y)) (LinearMap.range (HAdd.hAdd X Y))) Bot.bot → Eq (Max.max (Max.max (LinearMap.ker X) (LinearMap.ker Y)) (LinearMap.ker (HAdd.hAdd X Y))) Top.top → OAI.UniqueGamesTheorem.Appendix.F1Energy.Good X Y := _c2.t12
end OAI.UniqueGamesTheorem.Appendix.F1Energy
namespace OAI.UniqueGamesTheorem.Appendix.F1Gram
private theorem sum_comp_le : ∀ {A : Type 0} {B : Type 0} [inst : Fintype A] [inst_1 : Fintype B] (e : A → B), Function.Injective e → ∀ (f : B → Real), (∀ (b : B), LE.le (0 : Real) (f b)) → LE.le (Finset.sum Finset.univ fun (a : A) => f (e a)) (Finset.sum Finset.univ fun (b : B) => f b) := _c2.t13
end OAI.UniqueGamesTheorem.Appendix.F1Gram
namespace OAI.UniqueGamesTheorem.Appendix.F1Gram
private theorem sum_subtype_eq : ∀ {A : Type 0} [inst : Fintype A] (P : A → Prop) [inst_1 : DecidablePred P] (f : A → Real), Eq (Finset.sum Finset.univ fun (x : Subtype fun (x : A) => P x) => f (Subtype.val x)) (Finset.sum Finset.univ fun (x : A) => ite (P x) (f x) (0 : Real)) := _c2.t14
end OAI.UniqueGamesTheorem.Appendix.F1Gram
namespace OAI.UniqueGamesTheorem.Appendix.FullCompression
private theorem fiber_rank : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F) (Z : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (Subtype fun (x : E) => Membership.mem (LinearMap.ker X) x) (HasQuotient.Quotient F (LinearMap.range X))) (Y : OAI.UniqueGamesTheorem.Appendix.FullCompression.Fiber X Z), Eq (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : F) => Membership.mem (LinearMap.range (Subtype.val Y)) x)) (HAdd.hAdd (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : F) => Membership.mem (LinearMap.range X) x)) (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : HasQuotient.Quotient F (LinearMap.range X)) => Membership.mem (LinearMap.range Z) x))) := _c2.t15
end OAI.UniqueGamesTheorem.Appendix.FullCompression
namespace OAI.UniqueGamesTheorem.Appendix.Induction
private theorem antecedent_exponent_budget : ∀ (d i j k t : Nat), Eq t (HAdd.hAdd (HAdd.hAdd i j) k) → LE.le t d → LE.le (HAdd.hAdd (HAdd.hAdd (HMul.hMul d (HAdd.hAdd i j)) (HMul.hMul (2 : Nat) (HMul.hMul d k))) (HMul.hMul k k)) (HMul.hMul (3 : Nat) (HMul.hMul d t)) := _c2.t16
end OAI.UniqueGamesTheorem.Appendix.Induction
namespace OAI.UniqueGamesTheorem.Appendix.Level.LinearRank
private theorem hybrid_rank_loss : ∀ {K : Type 0} {W : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup W] [inst_2 : AddCommGroup V] [inst_3 : Module K W] [inst_4 : Module K V] [FiniteDimensional K W] (A : Submodule K V) (B : Submodule K W) (Y : LinearMap (RingHom.id K) W V), LE.le A (LinearMap.range Y) → LE.le (Submodule.comap Y A) B → Eq (HAdd.hAdd (HAdd.hAdd (Module.finrank K (Subtype fun (x : HasQuotient.Quotient V A) => Membership.mem (LinearMap.range (OAI.UniqueGamesTheorem.Appendix.Level.LinearRank.compress A B Y)) x)) (Module.finrank K (Subtype fun (x : V) => Membership.mem A x))) (Module.finrank K (HasQuotient.Quotient W B))) (Module.finrank K (Subtype fun (x : V) => Membership.mem (LinearMap.range Y) x)) := _c2.t17
end OAI.UniqueGamesTheorem.Appendix.Level.LinearRank
namespace OAI.UniqueGamesTheorem.Appendix.LevelInequality
private theorem rankLevel_degree_le : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_6 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F)] [inst_7 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E)] (d : Nat) (f : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F → Real) (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E), LT.lt d (OAI.UniqueGamesTheorem.Appendix.LevelInequality.frequencyRank S) → Eq (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff (OAI.UniqueGamesTheorem.Appendix.LevelInequality.rankLevel d f) S) (0 : Real) := _c2.t18
end OAI.UniqueGamesTheorem.Appendix.LevelInequality
namespace OAI.UniqueGamesTheorem.Appendix.LinearIdentities
private theorem a4_weak_selector_of_summand : ∀ {K : Type 0} {W : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup W] [inst_2 : AddCommGroup V] [inst_3 : Module K W] [inst_4 : Module K V] [FiniteDimensional K W] (Y : LinearMap (RingHom.id K) W V) (A₀ A : Submodule K V) (B B₀ : Submodule K W) (X : LinearMap (RingHom.id K) (Subtype fun (x : W) => Membership.mem B₀ x) (HasQuotient.Quotient V A₀)), OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid Y A₀ B₀ → Eq (LinearMap.ker X) (Submodule.comap (Submodule.subtype B₀) B) → Eq (LinearMap.range X) (Submodule.map (Submodule.mkQ A₀) A) → OAI.UniqueGamesTheorem.Appendix.RankAdditivity.RankBelow X (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress Y A₀ B₀) → And (LE.le A (LinearMap.range Y)) (LE.le (LinearMap.ker Y) B) := _c2.t19
end OAI.UniqueGamesTheorem.Appendix.LinearIdentities
namespace OAI.UniqueGamesTheorem.Appendix.LinearIdentities
private theorem a5_unique_selector : ∀ {K : Type 0} {W : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup W] [inst_2 : AddCommGroup V] [inst_3 : Module K W] [inst_4 : Module K V] [FiniteDimensional K W] (X Y : LinearMap (RingHom.id K) W V) (A : Submodule K V) (B : Submodule K W), LE.le (LinearMap.range X) A → LE.le B (LinearMap.ker X) → Iff (And (OAI.UniqueGamesTheorem.Appendix.RankAdditivity.RankBelow X Y) (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress Y (LinearMap.range X) (LinearMap.ker X)) (Submodule.map (Submodule.mkQ (LinearMap.range X)) A) (Submodule.comap (Submodule.subtype (LinearMap.ker X)) B))) (ExistsUnique fun (p : Prod (Submodule K V) (Submodule K W)) => OAI.UniqueGamesTheorem.Appendix.LinearIdentities.A5PairSurvives X Y A B p) := _c2.t20
end OAI.UniqueGamesTheorem.Appendix.LinearIdentities
namespace OAI.UniqueGamesTheorem.Appendix.LinearIdentities
private theorem compress_rank_preserved : ∀ {K : Type 0} {W : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup W] [inst_2 : AddCommGroup V] [inst_3 : Module K W] [inst_4 : Module K V] [FiniteDimensional K W] (X : LinearMap (RingHom.id K) W V) (A : Submodule K V) (B : Submodule K W), Disjoint A (LinearMap.range X) → Eq (Max.max B (LinearMap.ker X)) Top.top → Eq (Module.finrank K (Subtype fun (x : HasQuotient.Quotient V A) => Membership.mem (LinearMap.range (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress X A B)) x)) (Module.finrank K (Subtype fun (x : V) => Membership.mem (LinearMap.range X) x)) := _c2.t21
end OAI.UniqueGamesTheorem.Appendix.LinearIdentities
namespace OAI.UniqueGamesTheorem.Appendix.LinearIdentities
private theorem nested_hybrid_iff : ∀ {K : Type 0} {W : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup W] [inst_2 : AddCommGroup V] [inst_3 : Module K W] [inst_4 : Module K V] (Y : LinearMap (RingHom.id K) W V) (A₀ A : Submodule K V) (B B₀ : Submodule K W), LE.le A₀ A → LE.le B B₀ → Iff (And (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid Y A₀ B₀) (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress Y A₀ B₀) (Submodule.map (Submodule.mkQ A₀) A) (Submodule.comap (Submodule.subtype B₀) B))) (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid Y A B) := _c2.t22
end OAI.UniqueGamesTheorem.Appendix.LinearIdentities
namespace OAI.UniqueGamesTheorem.Appendix.LinearIdentities
private theorem rankBelow_of_compressed_rankBelow : ∀ {K : Type 0} {W : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup W] [inst_2 : AddCommGroup V] [inst_3 : Module K W] [inst_4 : Module K V] [FiniteDimensional K W] (X Y : LinearMap (RingHom.id K) W V) (A₀ : Submodule K V) (B₀ : Submodule K W), OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid Y A₀ B₀ → Disjoint A₀ (LinearMap.range X) → Eq (Max.max B₀ (LinearMap.ker X)) Top.top → OAI.UniqueGamesTheorem.Appendix.RankAdditivity.RankBelow (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress X A₀ B₀) (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress Y A₀ B₀) → OAI.UniqueGamesTheorem.Appendix.RankAdditivity.RankBelow X Y := _c2.t23
end OAI.UniqueGamesTheorem.Appendix.LinearIdentities
namespace OAI.UniqueGamesTheorem.Appendix.LinearIdentities
private theorem reverse_outer_hybrid : ∀ {K : Type 0} {W : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup W] [inst_2 : AddCommGroup V] [inst_3 : Module K W] [inst_4 : Module K V] [FiniteDimensional K W] (X Y : LinearMap (RingHom.id K) W V) (A₀ A : Submodule K V) (B B₀ : Submodule K W), OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid Y A₀ B₀ → Disjoint A₀ (LinearMap.range X) → Eq (Max.max A₀ (LinearMap.range X)) A → Eq (Max.max B₀ (LinearMap.ker X)) Top.top → Eq (Min.min B₀ (LinearMap.ker X)) B → OAI.UniqueGamesTheorem.Appendix.RankAdditivity.RankBelow (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress X A₀ B₀) (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress Y A₀ B₀) → OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress Y (LinearMap.range X) (LinearMap.ker X)) (Submodule.map (Submodule.mkQ (LinearMap.range X)) A) (Submodule.comap (Submodule.subtype (LinearMap.ker X)) B) := _c2.t24
end OAI.UniqueGamesTheorem.Appendix.LinearIdentities
namespace OAI.UniqueGamesTheorem.Appendix.SubmoduleInterval
private theorem binary_lower_interval_mobius : ∀ {E : Type 0} [inst : AddCommGroup E] [inst_1 : Module (ZMod (2 : Nat)) E] [inst_2 : Finite E] [FiniteDimensional (ZMod (2 : Nat)) E] (I : Submodule (ZMod (2 : Nat)) E), Eq (OAI.UniqueGamesTheorem.Appendix.SubmoduleInterval.lowerWeightedTotal I fun (r : Nat) => HMul.hMul (HPow.hPow (-1 : Int) r) (HPow.hPow (2 : Int) (Nat.choose r (2 : Nat)))) (ite (Eq I Bot.bot) (1 : Int) (0 : Int)) := _c2.t25
end OAI.UniqueGamesTheorem.Appendix.SubmoduleInterval
namespace OAI.UniqueGamesTheorem.Appendix.SubmoduleInterval
private theorem lowerInterval_finrank : ∀ {𝕜 : Type 0} {V : Type 0} [inst : Field 𝕜] [inst_1 : AddCommGroup V] [inst_2 : Module 𝕜 V] (I : Submodule 𝕜 V) (A : Subtype fun (A : Submodule 𝕜 V) => LE.le A I), Eq (Module.finrank 𝕜 (Subtype fun (x : Subtype fun (x : V) => Membership.mem I x) => Membership.mem (DFunLike.coe (OAI.UniqueGamesTheorem.Appendix.SubmoduleInterval.lowerIntervalEquiv I) A) x)) (Module.finrank 𝕜 (Subtype fun (x : V) => Membership.mem (Subtype.val A) x)) := _c2.t26
end OAI.UniqueGamesTheorem.Appendix.SubmoduleInterval
namespace OAI.UniqueGamesTheorem.Appendix.SubspaceCounting
private theorem card_binary_predecessors_le : ∀ {U : Type 0} {V : Type 0} [inst : AddCommGroup U] [inst_1 : AddCommGroup V] [inst_2 : Module (ZMod (2 : Nat)) U] [inst_3 : Module (ZMod (2 : Nat)) V] [Module.Finite (ZMod (2 : Nat)) U] [Module.Finite (ZMod (2 : Nat)) V] (Y : LinearMap (RingHom.id (ZMod (2 : Nat))) U V) (d k : Nat), LE.le (Module.finrank (ZMod (2 : Nat)) (Subtype fun (x : V) => Membership.mem (LinearMap.range Y) x)) d → LE.le (Nat.card (Subtype fun (X : LinearMap (RingHom.id (ZMod (2 : Nat))) U V) => And (Eq (Module.finrank (ZMod (2 : Nat)) (Subtype fun (x : V) => Membership.mem (LinearMap.range X) x)) k) (Eq (Module.finrank (ZMod (2 : Nat)) (Subtype fun (x : V) => Membership.mem (LinearMap.range Y) x)) (HAdd.hAdd (Module.finrank (ZMod (2 : Nat)) (Subtype fun (x : V) => Membership.mem (LinearMap.range X) x)) (Module.finrank (ZMod (2 : Nat)) (Subtype fun (x : V) => Membership.mem (LinearMap.range (HAdd.hAdd Y X)) x)))))) (HPow.hPow (2 : Nat) (HMul.hMul (HMul.hMul (3 : Nat) d) k)) := _c2.t27
end OAI.UniqueGamesTheorem.Appendix.SubspaceCounting
namespace OAI.UniqueGamesTheorem.Appendix.SubspaceCounting
private theorem card_binary_subspaces_rank_le : ∀ {V : Type 0} [inst : AddCommGroup V] [inst_1 : Module (ZMod (2 : Nat)) V] [Module.Finite (ZMod (2 : Nat)) V] (d k : Nat), LE.le (Module.finrank (ZMod (2 : Nat)) V) d → LE.le (Nat.card (Subtype fun (S : Submodule (ZMod (2 : Nat)) V) => Eq (Module.finrank (ZMod (2 : Nat)) (Subtype fun (x : V) => Membership.mem S x)) k)) (HPow.hPow (2 : Nat) (HMul.hMul d k)) := _c2.t28
end OAI.UniqueGamesTheorem.Appendix.SubspaceCounting
namespace OAI.UniqueGamesTheorem.Appendix.UpperMobius
private theorem binary_upper_interval_mobius : ∀ {W : Type 0} [inst : AddCommGroup W] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_3 : Finite W] (K : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W), Eq (OAI.UniqueGamesTheorem.Appendix.UpperMobius.upperWeightedTotal K fun (r : Nat) => HMul.hMul (HPow.hPow (-1 : Int) r) (HPow.hPow (2 : Int) (Nat.choose r (2 : Nat)))) (ite (Eq K Top.top) (1 : Int) (0 : Int)) := _c2.t29
end OAI.UniqueGamesTheorem.Appendix.UpperMobius
namespace OAI.UniqueGamesTheorem.Appendix.UpperMobius
private theorem quotient_finrank_zero_iff : ∀ {W : Type 0} [inst : AddCommGroup W] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] (K : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W), Iff (Eq (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (HasQuotient.Quotient W K)) (0 : Nat)) (Eq K Top.top) := _c2.t30
end OAI.UniqueGamesTheorem.Appendix.UpperMobius
namespace OAI.UniqueGamesTheorem.Appendix.UpperMobius
private theorem upperDualSubspaceEquiv_codim : ∀ {W : Type 0} [inst : AddCommGroup W] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_2 : FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] (K : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W) (B : Subtype fun (B : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W) => LE.le K B), Eq (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (HasQuotient.Quotient W (Subtype.val B))) (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : Module.Dual OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (HasQuotient.Quotient W K)) => Membership.mem (DFunLike.coe (OAI.UniqueGamesTheorem.Appendix.UpperMobius.upperDualSubspaceEquiv K) B) x)) := _c2.t31
end OAI.UniqueGamesTheorem.Appendix.UpperMobius
namespace OAI.UniqueGamesTheorem.Clean.ActualAdviceBound
private theorem stochastic_success_le_dimension_finite : ∀ {k : Nat} {D O N : Type} [inst : AddCommGroup D] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 D] [inst_2 : Fintype D] [inst_3 : Fintype O] [DecidableEq O] [inst_5 : Fintype N] [DecidableEq N] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 D] (g : OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence O N) (ω : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution O) (policy : OAI.UniqueGamesTheorem.Clean.ActualAdviceStochasticBridge.Policies k g D) (β : Real) (hβ₀ : LE.le (0 : Real) β) (hβ₁ : LE.le β (1 : Real)), (∀ (o : O) (i j : Fin (3 : Nat)), Eq (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name g o i) (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name g o j) → Eq i j) → LE.le (OAI.UniqueGamesTheorem.Clean.IncidenceGap.parityValue g ω) (4 / 5 : Real) → ∀ (dimW rs : Nat), LE.le (Fintype.card D) (HPow.hPow (2 : Nat) (HAdd.hAdd dimW rs)) → LE.le (OAI.UniqueGamesTheorem.Clean.ActualAdviceStochasticBridge.success (OAI.UniqueGamesTheorem.Clean.IncidenceGap.slotLaw ω) g policy β hβ₀ hβ₁) (HPow.hPow (HSub.hSub (1 : Real) (HDiv.hDiv (HDiv.hDiv β (HPow.hPow (2 : Real) (HAdd.hAdd dimW rs))) (3600 : Real))) k) := _c2.t32
end OAI.UniqueGamesTheorem.Clean.ActualAdviceBound
namespace OAI.UniqueGamesTheorem.Clean.ActualAdviceBridge
private theorem expectation_mono : ∀ {X : Type} [inst : Fintype X] (μ : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution X) {f g : X → Real}, (∀ (x : X), LE.le (f x) (g x)) → LE.le (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation μ f) (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation μ g) := _c2.t33
end OAI.UniqueGamesTheorem.Clean.ActualAdviceBridge
namespace OAI.UniqueGamesTheorem.Clean.AdviceImageLaw
private theorem visible_card_binary_le : ∀ {K : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [Fintype K] (w r : Nat) (A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) K (Fin r → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2)), LE.le (Fintype.card (Prod (Fin w → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (Subtype fun (x : Fin r → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) => Membership.mem (LinearMap.range A) x))) (HPow.hPow (2 : Nat) (HAdd.hAdd w r)) := _c2.t34
end OAI.UniqueGamesTheorem.Clean.AdviceImageLaw
namespace OAI.UniqueGamesTheorem.Decoder.AdviceExperiment
private theorem leftObservation_changeHidden : ∀ {k : Nat} {Id K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_4 : AddCommGroup R] [inst_5 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] (rhs : Id → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (d : OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw k Id K W R) (N : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw.singletons d)) (Subtype fun (x : K) => Membership.mem (LinearMap.ker (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw.rowMap d)) x)), Eq (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.leftObservation rhs (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.changeHidden d N)) (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.leftObservation rhs d) := _c2.t35
end OAI.UniqueGamesTheorem.Decoder.AdviceExperiment
namespace OAI.UniqueGamesTheorem.Decoder.AdviceExperiment
private theorem right_rows_attainable : ∀ {k : Nat} {Id K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_4 : AddCommGroup R] [inst_5 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] {Name : Type} (names : Id → Fin (3 : Nat) → Name) (d : OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw k Id K W R), Exists fun (M : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw.singletons d)) K) => Eq (LinearMap.comp (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw.rowMap d) M) (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.ProjectedAdvice.rows (Sigma.snd (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.rightObservation names d))) := _c2.t36
end OAI.UniqueGamesTheorem.Decoder.AdviceExperiment
namespace OAI.UniqueGamesTheorem.Decoder.AdviceLaw
private theorem actualSuccess_eq_cleanSuccess : ∀ {k : Nat} {K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : Fintype K] [inst_3 : AddCommGroup W] [inst_4 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_5 : Fintype W] [inst_6 : AddCommGroup R] [inst_7 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] [inst_8 : Fintype R] {O N : Type} [inst_9 : Fintype O] (μ : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution (Prod O (Fin (3 : Nat)))) (g : OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence O N) (A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) K R) (policy : OAI.UniqueGamesTheorem.Clean.ActualAdviceStochasticBridge.Policies k g (Prod W (Subtype fun (x : R) => Membership.mem (LinearMap.range A) x))) (β : Real) (hβ₀ : LE.le (0 : Real) β) (hβ₁ : LE.le β (1 : Real)), Eq (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.actualSuccess μ g A policy β hβ₀ hβ₁) (OAI.UniqueGamesTheorem.Clean.ActualAdviceStochasticBridge.success μ g policy β hβ₀ hβ₁) := _c2.t37
end OAI.UniqueGamesTheorem.Decoder.AdviceLaw
namespace OAI.UniqueGamesTheorem.Decoder.AdviceLaw
private theorem choices_active_slot : ∀ {k : Nat} (mask : Fin k → Bool) (slots : Fin k → Fin (3 : Nat)) (j : Fin k), Eq (mask j) Bool.true → Eq (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceSlots (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.choicesOfMaskSlots mask slots) j) (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.decodeSlot (slots j)) := _c2.t38
end OAI.UniqueGamesTheorem.Decoder.AdviceLaw
namespace OAI.UniqueGamesTheorem.Decoder.AdviceLaw
private theorem choices_mask : ∀ {k : Nat} (mask : Fin k → Bool) (slots : Fin k → Fin (3 : Nat)), Eq (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceMask (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.choicesOfMaskSlots mask slots)) (OAI.UniqueGamesTheorem.Clean.NativeExperiment.maskSet mask) := _c2.t39
end OAI.UniqueGamesTheorem.Decoder.AdviceLaw
namespace OAI.UniqueGamesTheorem.Decoder.AdviceLaw
private theorem completeDraw_left : ∀ {k : Nat} {Id K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_4 : AddCommGroup R] [inst_5 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] (rhs : Id → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (d : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.CompleteData k Id K W R) (N : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.PrivateMap d), Eq (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.leftObservation rhs (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeDraw d N)) { occurrences := Prod.fst (Sigma.fst d), rowMap := Prod.snd (Sigma.fst d), complement := LinearMap.comp (Prod.fst (Sigma.snd (Sigma.snd d))) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.rawProjection (fun (j : Fin k) => OAI.UniqueGamesTheorem.Integration.BinaryLinear.toBit (rhs (Prod.fst (Sigma.fst d) j))) (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceMask (Sigma.fst (Sigma.snd d))) (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceSlots (Sigma.fst (Sigma.snd d)))), rows := LinearMap.comp (Subtype.val (Prod.snd (Sigma.snd (Sigma.snd d)))) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.rawProjection (fun (j : Fin k) => OAI.UniqueGamesTheorem.Integration.BinaryLinear.toBit (rhs (Prod.fst (Sigma.fst d) j))) (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceMask (Sigma.fst (Sigma.snd d))) (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceSlots (Sigma.fst (Sigma.snd d)))) } := _c2.t40
end OAI.UniqueGamesTheorem.Decoder.AdviceLaw
namespace OAI.UniqueGamesTheorem.Decoder.AdviceLaw
private theorem completeDraw_rows : ∀ {k : Nat} {Id K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_4 : AddCommGroup R] [inst_5 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] (d : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.CompleteData k Id K W R) (N : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.PrivateMap d), Eq (LinearMap.comp (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw.rowMap (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeDraw d N)) (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw.hiddenMatrix (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeDraw d N))) (Subtype.val (Prod.snd (Sigma.snd (Sigma.snd d)))) := _c2.t41
end OAI.UniqueGamesTheorem.Decoder.AdviceLaw
namespace OAI.UniqueGamesTheorem.Decoder.AdviceLaw
private theorem completeDraw_seed : ∀ {k : Nat} {Id K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_4 : AddCommGroup R] [inst_5 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] (d : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.CompleteData k Id K W R) (N : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.PrivateMap d), Eq (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.seedToActualDraw (Prod.fst (Prod.fst (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeAssemble d N))) (Prod.snd (Prod.fst (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeAssemble d N))) (Prod.snd (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeAssemble d N))) (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeDraw d N) := _c2.t42
end OAI.UniqueGamesTheorem.Decoder.AdviceLaw
namespace OAI.UniqueGamesTheorem.Decoder.AdviceLaw
private theorem completeObserve_assemble : ∀ {k : Nat} {Id K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_4 : AddCommGroup R] [inst_5 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] (d : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.CompleteData k Id K W R) (N : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.PrivateMap d), Eq (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeObserve (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeAssemble d N)) d := _c2.t43
end OAI.UniqueGamesTheorem.Decoder.AdviceLaw
namespace OAI.UniqueGamesTheorem.Decoder.AdviceLaw
private theorem fullSeed_totalVariation_le_slope : ∀ {k : Nat} {Id A V : Type} [inst : Fintype Id] [inst_1 : Fintype A] [inst_2 : AddCommGroup V] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V] [inst_4 : Fintype V] [inst_5 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Reduction.ActualHomogeneous.E k) V)] (occurrences : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution (Fin k → Id)) (publicLaw : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution A) (rhs : Id → Bool) (β : Real) (hβ : LE.le (0 : Real) β) (hβ' : LE.le β (1 : Real)), LE.le (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.totalVariation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.pushforward (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.fullSeedLaw occurrences publicLaw β hβ hβ') (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.fullSeedPad rhs)) (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.withKernel (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.product occurrences publicLaw) fun (x : Prod (Fin k → Id) A) => OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.uniform (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Reduction.ActualHomogeneous.E k) V))) (OAI.UniqueGamesTheorem.Foundations.Information.totalVariation (OAI.UniqueGamesTheorem.Decoder.SparseLaw.independentWeights (OAI.UniqueGamesTheorem.Decoder.SparseLaw.mixture β (OAI.UniqueGamesTheorem.Decoder.SparseLaw.singletonPairWeights V)) k) (OAI.UniqueGamesTheorem.Decoder.SparseLaw.uniformWeights (Fin k → Prod V V))) := _c2.t44
end OAI.UniqueGamesTheorem.Decoder.AdviceLaw
namespace OAI.UniqueGamesTheorem.Decoder.AdviceLaw
private theorem fullSeed_weight_fiber : ∀ {k : Nat} {Id K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_4 : AddCommGroup R] [inst_5 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] [inst_6 : Fintype Id] [inst_7 : Fintype K] [inst_8 : Fintype W] [inst_9 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) K R)] (occurrences : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution (Fin k → Id)) (publicLaw : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) K R)) (β : Real) (hβ : LE.le (0 : Real) β) (hβ' : LE.le β (1 : Real)) (d : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.CompleteData k Id K W R) (s : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.FullSeed k Id K W R), Eq (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeObserve s) d → Eq (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.weight (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.fullSeedLaw occurrences publicLaw β hβ hβ') s) (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeWeight occurrences publicLaw β d) := _c2.t45
end OAI.UniqueGamesTheorem.Decoder.AdviceLaw
namespace OAI.UniqueGamesTheorem.Decoder.AdviceLaw
private theorem projectionSeed_mask_slots_expectation : ∀ {k : Nat} {V : Type} [inst : AddCommGroup V] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V] [inst_2 : Fintype V] (β : Real) (hβ : LE.le (0 : Real) β) (hβ' : LE.le β (1 : Real)) (H : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.ProjectionSeed k V → Real), Eq (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.projectionSeedDistribution β hβ hβ') H) (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.iid (OAI.UniqueGamesTheorem.Clean.bernoulli β hβ hβ') k) fun (mask : Fin k → Bool) => OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.uniform (Fin k → Fin (3 : Nat))) fun (slots : Fin k → Fin (3 : Nat)) => OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.uniform (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceMask (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.choicesOfMaskSlots mask slots))) V)) fun (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceMask (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.choicesOfMaskSlots mask slots))) V) => H ⟨OAI.UniqueGamesTheorem.Decoder.AdviceLaw.choicesOfMaskSlots mask slots, Y⟩) := _c2.t46
end OAI.UniqueGamesTheorem.Decoder.AdviceLaw
namespace OAI.UniqueGamesTheorem.Decoder.ConstantSelection
private theorem conditionalMass_pos : ∀ {α : Real}, LT.lt (0 : Real) α → ∀ (ell r : Nat), LT.lt (0 : Real) (OAI.UniqueGamesTheorem.Decoder.ConstantSelection.conditionalMass α ell r) := _c2.t47
end OAI.UniqueGamesTheorem.Decoder.ConstantSelection
namespace OAI.UniqueGamesTheorem.Decoder.ConstantSelection
private theorem exists_matrix_cube : ∀ (V : Type 0) [inst : Fintype V] [inst_1 : Zero V] [inst_2 : DecidableEq V] {α g₀ : Real}, LT.lt (0 : Real) α → LT.lt (0 : Real) g₀ → ∀ (ell r dimW lower : Nat), Exists fun (m : Nat) => And (LE.le lower m) (And (LT.lt (0 : Nat) m) (And (LE.le (OAI.UniqueGamesTheorem.Foundations.Information.totalVariation (OAI.UniqueGamesTheorem.Decoder.SparseLaw.independentWeights (OAI.UniqueGamesTheorem.Decoder.SparseLaw.mixture (HDiv.hDiv (1 : Real) (HPow.hPow (Nat.cast m) (2 : Nat))) (OAI.UniqueGamesTheorem.Decoder.SparseLaw.singletonPairWeights V)) (HPow.hPow m (3 : Nat))) (OAI.UniqueGamesTheorem.Decoder.SparseLaw.uniformWeights (Fin (HPow.hPow m (3 : Nat)) → Prod V V))) (OAI.UniqueGamesTheorem.Decoder.ConstantSelection.variationBudget α g₀ ell r)) (LT.lt (HPow.hPow (HSub.hSub (1 : Real) (HDiv.hDiv (HDiv.hDiv (HDiv.hDiv (1 : Real) (HPow.hPow (Nat.cast m) (2 : Nat))) (HPow.hPow (2 : Real) (HAdd.hAdd dimW r))) (3600 : Real))) (HPow.hPow m (3 : Nat))) (OAI.UniqueGamesTheorem.Decoder.ConstantSelection.decodingMass α g₀ ell r)))) := _c2.t48
end OAI.UniqueGamesTheorem.Decoder.ConstantSelection
namespace OAI.UniqueGamesTheorem.Decoder.ConstantSelection
private theorem variationBudget_suffices : ∀ {α g₀ ε : Real}, LT.lt (0 : Real) α → ∀ (ell r : Nat), LE.le ε (OAI.UniqueGamesTheorem.Decoder.ConstantSelection.variationBudget α g₀ ell r) → LE.le (HMul.hMul (HAdd.hAdd (1 : Real) (HDiv.hDiv α (4 : Real))) ε) (HDiv.hDiv (HMul.hMul (HMul.hMul α g₀) (HDiv.hDiv (1 : Real) (HPow.hPow (2 : Real) (HMul.hMul ell r)))) (8 : Real)) := _c2.t49
end OAI.UniqueGamesTheorem.Decoder.ConstantSelection
namespace OAI.UniqueGamesTheorem.Decoder.DimensionSelection
private theorem exists_logical_dimension : ∀ {α η : Real}, LT.lt (0 : Real) α → LT.lt (0 : Real) η → ∀ (r lower : Nat), Exists fun (ell : Nat) => And (LE.le lower ell) (And (LT.lt r ell) (And (LT.lt (HDiv.hDiv (1 : Real) (HPow.hPow (2 : Real) (HSub.hSub ell r))) (HDiv.hDiv α (8 : Real))) (LT.lt (HDiv.hDiv (1 : Real) (HPow.hPow (2 : Real) ell)) (HDiv.hDiv η (4 : Real))))) := _c2.t50
end OAI.UniqueGamesTheorem.Decoder.DimensionSelection
namespace OAI.UniqueGamesTheorem.Decoder.MatrixCoordinates
private theorem affine_evaluation : ∀ (k ell : Nat) (M : OAI.UniqueGamesTheorem.Inverse.Shortcode.Mat ell (HAdd.hAdd (1 : Nat) (HMul.hMul (2 : Nat) k))) (z : Fin (HAdd.hAdd (1 : Nat) (HMul.hMul (2 : Nat) k)) → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (u : Fin ell → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2), Eq (HAdd.hAdd (OAI.UniqueGamesTheorem.Inverse.Shortcode.evaluate M z) u) (HAdd.hAdd (DFunLike.coe (DFunLike.coe (LinearEquiv.symm (OAI.UniqueGamesTheorem.Decoder.MatrixCoordinates.mapEquiv k ell)) M) (DFunLike.coe (LinearEquiv.symm (OAI.UniqueGamesTheorem.Decoder.MatrixCoordinates.domainCoordinates k)) z)) u) := _c2.t51
end OAI.UniqueGamesTheorem.Decoder.MatrixCoordinates
namespace OAI.UniqueGamesTheorem.Decoder.MatrixCoordinates
private theorem mapEquiv_rowAdvice : ∀ (k ell r : Nat) (A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (Fin ell → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (Fin r → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2)) (M : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Reduction.ActualHomogeneous.E k) (Fin ell → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2)), Eq (DFunLike.coe (OAI.UniqueGamesTheorem.Decoder.MatrixCoordinates.mapEquiv k r) (LinearMap.comp A M)) (OAI.UniqueGamesTheorem.Inverse.RowErasureMatrix.rowAdvice (DFunLike.coe LinearMap.toMatrix' A) (DFunLike.coe (OAI.UniqueGamesTheorem.Decoder.MatrixCoordinates.mapEquiv k ell) M)) := _c2.t52
end OAI.UniqueGamesTheorem.Decoder.MatrixCoordinates
namespace OAI.UniqueGamesTheorem.Decoder.NoiseSampler
private theorem sample_expect_eq : ∀ {Noise : Type 0} {V : Type 0} [inst : Fintype Noise] [inst_1 : Fintype V] (noise : Noise → V) (f : V → Real), Eq (Finset.expect Finset.univ fun (n : Noise) => f (noise n)) (Finset.sum Finset.univ fun (v : V) => HMul.hMul (OAI.UniqueGamesTheorem.Decoder.NoiseSampler.samplerLaw noise v) (f v)) := _c2.t53
end OAI.UniqueGamesTheorem.Decoder.NoiseSampler
namespace OAI.UniqueGamesTheorem.Decoder.NoiseSampler
private theorem sample_kernel_eq_eigenvalue : ∀ {Noise : Type 0} {V : Type 0} {E : Type 0} [inst : Fintype Noise] [inst_1 : Fintype V] [inst_2 : AddCommGroup V] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 V] [inst_4 : AddCommGroup E] [inst_5 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] (noise : Noise → V) (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) V E), Eq (Finset.expect Finset.univ fun (n : Noise) => ite (Eq (DFunLike.coe S (noise n)) (0 : E)) (1 : Real) (0 : Real)) (OAI.UniqueGamesTheorem.Fourier.MatrixNoise.linearNoiseEigenvalue (OAI.UniqueGamesTheorem.Decoder.NoiseSampler.samplerLaw noise) S) := _c2.t54
end OAI.UniqueGamesTheorem.Decoder.NoiseSampler
namespace OAI.UniqueGamesTheorem.Decoder.NoiseSampler
private theorem samplerLaw_nonneg : ∀ {Noise : Type 0} {V : Type 0} [inst : Fintype Noise] (noise : Noise → V) (v : V), LE.le (0 : Real) (OAI.UniqueGamesTheorem.Decoder.NoiseSampler.samplerLaw noise v) := _c2.t55
end OAI.UniqueGamesTheorem.Decoder.NoiseSampler
namespace OAI.UniqueGamesTheorem.Decoder.NoiseSampler
private theorem samplerLaw_normalized : ∀ {Noise : Type 0} {V : Type 0} [inst : Fintype Noise] [inst_1 : Fintype V] [Nonempty Noise] (noise : Noise → V), Eq (Finset.sum Finset.univ fun (v : V) => OAI.UniqueGamesTheorem.Decoder.NoiseSampler.samplerLaw noise v) (1 : Real) := _c2.t56
end OAI.UniqueGamesTheorem.Decoder.NoiseSampler
namespace OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier
private theorem good_fiber_mass : ∀ {Q : Type 0} [inst : Fintype Q] (μ p : Q → Real) (η : Real), (∀ (q : Q), LE.le (0 : Real) (μ q)) → Eq (Finset.sum Finset.univ fun (q : Q) => μ q) (1 : Real) → LE.le (0 : Real) η → (∀ (q : Q), LE.le (p q) (1 : Real)) → LE.le (HMul.hMul (72 / 5 : Real) η) (Finset.sum Finset.univ fun (q : Q) => HMul.hMul (μ q) (p q)) → LE.le (HMul.hMul (10 : Real) η) (Finset.sum Finset.univ fun (q : Q) => HMul.hMul (μ q) (ite (LE.le (HMul.hMul (4 : Real) η) (p q)) (1 : Real) (0 : Real))) := _c2.t57
end OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier
namespace OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier
private theorem matrix_spectral_comparison : ∀ {Q : Type 0} {C : Type 0} {K : Type 0} {E : Type 0} {V : Type 0} [inst : Fintype Q] [Fintype C] [inst_2 : AddCommGroup K] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 K] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 K] [inst_5 : Fintype K] [inst_6 : AddCommGroup E] [inst_7 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_9 : AddCommGroup V] [inst_10 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 V] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 V] [inst_12 : Fintype V] [inst_13 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2)] [inst_14 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E V)] [Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) V E)] (μ : Q → Real) (ν : V → Real) (ι : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) K V) (label : Q → LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E V → C) (r : Nat), (∀ (q : Q), LE.le (0 : Real) (μ q)) → Eq (Finset.sum Finset.univ fun (q : Q) => μ q) (1 : Real) → (∀ (v : V), LE.le (0 : Real) (ν v)) → Eq (Finset.sum Finset.univ fun (v : V) => ν v) (1 : Real) → (∀ (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) V E), LE.le r (Module.finrank OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 (Subtype fun (x : E) => Membership.mem (LinearMap.range (LinearMap.comp S ι)) x)) → LE.le (OAI.UniqueGamesTheorem.Fourier.MatrixNoise.linearNoiseEigenvalue ν S) (7 / 8 : Real)) → LE.le (99 / 100 : Real) (Finset.sum Finset.univ fun (q : Q) => HMul.hMul (μ q) (OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier.equalityAcceptance ν (label q))) → LE.le (HMul.hMul (9 / 10 : Real) (Inv.inv (HPow.hPow (2 : Real) r))) (Finset.sum Finset.univ fun (q : Q) => HMul.hMul (μ q) (OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier.equalityAcceptance (OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier.subspaceLaw ι) (label q))) := _c2.t58
end OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier
namespace OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier
private theorem subspaceLaw_eigenvalue : ∀ {K : Type 0} {V : Type 0} {E : Type 0} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 K] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 K] [inst_3 : Fintype K] [inst_4 : AddCommGroup V] [inst_5 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 V] [inst_6 : Fintype V] [inst_7 : AddCommGroup E] [inst_8 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] (ι : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) K V) (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) V E), Eq (OAI.UniqueGamesTheorem.Fourier.MatrixNoise.linearNoiseEigenvalue (OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier.subspaceLaw ι) S) (Inv.inv (HPow.hPow (2 : Real) (Module.finrank OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 (Subtype fun (x : E) => Membership.mem (LinearMap.range (LinearMap.comp S ι)) x)))) := _c2.t59
end OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier
namespace OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier
private theorem subspaceLaw_sum : ∀ {K : Type 0} {V : Type 0} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 K] [inst_2 : Fintype K] [inst_3 : AddCommGroup V] [inst_4 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 V] [inst_5 : Fintype V] (ι : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) K V) (f : V → Real), Eq (Finset.sum Finset.univ fun (v : V) => HMul.hMul (OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier.subspaceLaw ι v) (f v)) (HMul.hMul (Inv.inv (Nat.cast (Fintype.card K))) (Finset.sum Finset.univ fun (k : K) => f (DFunLike.coe ι k))) := _c2.t60
end OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier
namespace OAI.UniqueGamesTheorem.Decoder.SurrogateFibers
private theorem surrogate_acceptance_eq_fiber_average : ∀ {E : Type 0} {K : Type 0} {W : Type 0} {C : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup K] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_4 : Fintype K] [inst_5 : AddCommGroup W] [inst_6 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_7 : Fintype W] [inst_8 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2)] [inst_9 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E K)] [inst_10 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E W)] [inst_11 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E (Prod K W))] (label : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E (Prod K W) → C), Eq (OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier.equalityAcceptance (OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier.subspaceLaw (LinearMap.inl OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K W)) label) (Finset.expect Finset.univ fun (T : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E W) => OAI.UniqueGamesTheorem.Decoder.SurrogateFibers.shortcodeAcceptance fun (M : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E K) => label (LinearMap.prod M T)) := _c2.t61
end OAI.UniqueGamesTheorem.Decoder.SurrogateFibers
namespace OAI.UniqueGamesTheorem.Decoder.TableKeysGame
private theorem completeAt_outputInstanceWithEnumeration_iff : ∀ (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (en : OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration g), Iff (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.outputInstanceWithEnumeration S k g en)) (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.outputInstance S k g)) := _c2.t62
end OAI.UniqueGamesTheorem.Decoder.TableKeysGame
namespace OAI.UniqueGamesTheorem.Decoder.TableKeysGame
private theorem soundAt_outputInstanceWithEnumeration_iff : ∀ (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (en : OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration g), Iff (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.outputInstanceWithEnumeration S k g en)) (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.outputInstance S k g)) := _c2.t63
end OAI.UniqueGamesTheorem.Decoder.TableKeysGame
namespace OAI.UniqueGamesTheorem.Decoder.TableKeysRestoration
private theorem projectedAnswer_pullback : ∀ (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k s d : Nat) (labeling : Fin (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.vertexCount S k s d) → Fin (HPow.hPow (2 : Nat) s)) (J : Finset (Fin k)) (occ : Fin k → Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.occurrences S)) (slot : Fin k → OAI.UniqueGamesTheorem.Soundness.PartnerProjection.Slot) (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint J) (OAI.UniqueGamesTheorem.Reduction.ActualSource.Ambient s d)), Eq (OAI.UniqueGamesTheorem.Decoder.TableKeysRestoration.projectedAnswer S k s d labeling J (OAI.UniqueGamesTheorem.Soundness.RawPrivateTable.supported J (OAI.UniqueGamesTheorem.Reduction.ActualGame.names S) occ slot) Y) (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.unfolded S k s d labeling { fst := occ, snd := LinearMap.comp Y (OAI.UniqueGamesTheorem.Soundness.RawPrivateTable.projection J (OAI.UniqueGamesTheorem.Reduction.ActualGame.rhs S) occ slot) }) := _c2.t64
end OAI.UniqueGamesTheorem.Decoder.TableKeysRestoration
namespace OAI.UniqueGamesTheorem.Fourier.MatrixFourier
private theorem linearCoeff_character : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_6 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F)] (S T : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E), Eq (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff (fun (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F) => Complex.re (DFunLike.coe (OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.linearTraceCharacter S) X)) T) (ite (Eq T S) (1 : Real) (0 : Real)) := _c2.t65
end OAI.UniqueGamesTheorem.Fourier.MatrixFourier
namespace OAI.UniqueGamesTheorem.Fourier.MatrixFourier
private theorem linearCoeff_smul : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_4 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F)] (c : Real) (f : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F → Real) (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E), Eq (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff (HSMul.hSMul c f) S) (HMul.hMul c (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff f S)) := _c2.t66
end OAI.UniqueGamesTheorem.Fourier.MatrixFourier
namespace OAI.UniqueGamesTheorem.Fourier.MatrixFourier
private theorem linearCoeff_sum : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_4 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F)] {J : Type 0} (s : Finset J) (f : J → LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F → Real) (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E), Eq (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff (Finset.sum s fun (j : J) => f j) S) (Finset.sum s fun (j : J) => OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff (f j) S) := _c2.t67
end OAI.UniqueGamesTheorem.Fourier.MatrixFourier
namespace OAI.UniqueGamesTheorem.Fourier.MatrixNoise
private theorem linearRealNoiseOperator_energy : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_6 : Fintype F] [inst_7 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2)] [inst_8 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F)] [inst_9 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E)] (weight : F → Real) (f : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F → Real), Eq (Finset.expect Finset.univ fun (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F) => HMul.hMul (f X) (OAI.UniqueGamesTheorem.Fourier.MatrixNoise.linearRealNoiseOperator weight f X)) (Finset.sum Finset.univ fun (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E) => HMul.hMul (OAI.UniqueGamesTheorem.Fourier.MatrixNoise.linearNoiseEigenvalue weight S) (HPow.hPow (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff f S) (2 : Nat))) := _c2.t68
end OAI.UniqueGamesTheorem.Fourier.MatrixNoise
namespace OAI.UniqueGamesTheorem.Fourier.MatrixProducts
private theorem expect_fourth_eq_sum_convolution_sq : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_4 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F)] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_7 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E)] (f : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F → Real), Eq (Finset.expect Finset.univ fun (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F) => HPow.hPow (f X) (4 : Nat)) (Finset.sum Finset.univ fun (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E) => HPow.hPow (OAI.UniqueGamesTheorem.Fourier.MatrixProducts.coefficientConvolution f f S) (2 : Nat)) := _c2.t69
end OAI.UniqueGamesTheorem.Fourier.MatrixProducts
namespace OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions
private theorem embed_range : ∀ {E : Type 0} {C : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup C] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C] (W : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E) (C' : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C) (A : OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions.Parameter W C'), LE.le (LinearMap.range (OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions.embed W C' A)) C' := _c2.t71
end OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions
namespace OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions
private theorem embed_vanishes : ∀ {E : Type 0} {C : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup C] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C] (W : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E) (C' : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C) (A : OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions.Parameter W C'), LE.le W (LinearMap.ker (OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions.embed W C' A)) := _c2.t72
end OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions
namespace OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions
private theorem exists_embed_iff : ∀ {E : Type 0} {C : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup C] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C] (W : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E) (C' : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C) (B : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E C), Iff (Exists fun (A : OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions.Parameter W C') => Eq (OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions.embed W C' A) B) (And (LE.le W (LinearMap.ker B)) (LE.le (LinearMap.range B) C')) := _c2.t73
end OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions
namespace OAI.UniqueGamesTheorem.Fourier.MatrixSubspaceCount
private theorem card_binary_subspaces_le_of_finrank_le : ∀ {C : Type 0} [inst : AddCommGroup C] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C] [Module.Finite OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C] (s : Nat), LE.le (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C) s → LE.le (Nat.card (Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C)) (HPow.hPow (2 : Nat) (HMul.hMul s s)) := _c2.t74
end OAI.UniqueGamesTheorem.Fourier.MatrixSubspaceCount
namespace OAI.UniqueGamesTheorem.Inverse.KMSAffineRestrictionComplement
private theorem exists_bounded_complement : ∀ {K : Type 0} {E : Type 0} {F : Type 0} [inst : DivisionRing K] [inst_1 : AddCommGroup E] [inst_2 : Module K E] [FiniteDimensional K E] [inst_4 : AddCommGroup F] [inst_5 : Module K F] [FiniteDimensional K F] (V1 : Submodule K E) (W : Submodule K F) (T : LinearMap (RingHom.id K) E F), Exists fun (U : Submodule K E) => Exists fun (E0 : Submodule K E) => And (LE.le V1 U) (And (LE.le E0 (LinearMap.ker (LinearMap.comp (Submodule.mkQ W) T))) (And (IsCompl U E0) (LE.le (Module.finrank K (Subtype fun (x : E) => Membership.mem U x)) (HAdd.hAdd (Module.finrank K (Subtype fun (x : E) => Membership.mem V1 x)) (Module.finrank K (HasQuotient.Quotient F W)))))) := _c2.t77
end OAI.UniqueGamesTheorem.Inverse.KMSAffineRestrictionComplement
namespace OAI.UniqueGamesTheorem.Inverse.KMSAnalytic
private theorem fixedCharacter_constant_step : ∀ (n m ell : Nat), LT.lt n ell → LE.le (HDiv.hDiv (HMul.hMul (HMul.hMul (HPow.hPow (2 : Real) n) (HPow.hPow (HAdd.hAdd (HPow.hPow (2 : Real) n) (1 : Real)) (2 : Nat))) (HPow.hPow (2 : Real) (HMul.hMul (HMul.hMul (4 : Nat) n) n))) (HMul.hMul (HPow.hPow (HSub.hSub (HPow.hPow (2 : Real) ell) (HPow.hPow (2 : Real) n)) (2 : Nat)) (HPow.hPow (2 : Real) (HMul.hMul (HAdd.hAdd n m) ell)))) (HDiv.hDiv (HPow.hPow (2 : Real) (HMul.hMul (HMul.hMul (4 : Nat) (HAdd.hAdd n (1 : Nat))) (HAdd.hAdd n (1 : Nat)))) (HPow.hPow (2 : Real) (HMul.hMul (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (HAdd.hAdd m (1 : Nat))) ell))) := _c2.t78
end OAI.UniqueGamesTheorem.Inverse.KMSAnalytic
namespace OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting
private theorem leftMap_surjective : ∀ {I : Type 0} {F : Type 0} {K : Type 0} [inst : AddCommGroup I] [inst_1 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 I] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 F] [inst_4 : AddCommGroup K] [inst_5 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 K] {π : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) I K} {A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) F K} (s : OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting π A), Function.Surjective (DFunLike.coe (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.leftMap s)) := _c2.t79
end OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting
namespace OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting
private theorem left_conjugation : ∀ {I : Type 0} {F : Type 0} {K : Type 0} [inst : AddCommGroup I] [inst_1 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 I] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 F] [inst_4 : AddCommGroup K] [inst_5 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 K] {π : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) I K} {A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) F K} (s : OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting π A), Eq (LinearMap.comp (LinearEquiv.toLinearMap (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.targetEquiv s)) (LinearMap.comp π (LinearEquiv.toLinearMap (LinearEquiv.symm (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.leftEquiv s))))) (LinearMap.prodMap (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.leftMap s) LinearMap.id) := _c2.t80
end OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting
namespace OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting
private theorem left_finrank : ∀ {I : Type 0} {F : Type 0} {K : Type 0} [inst : AddCommGroup I] [inst_1 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 I] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 F] [inst_4 : AddCommGroup K] [inst_5 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 K] {π : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) I K} {A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) F K} [FiniteDimensional OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 I] (s : OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting π A), Eq (Module.finrank OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 I) (HAdd.hAdd (Module.finrank OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 (Subtype fun (x : I) => Membership.mem (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.J s) x)) (1 : Nat)) := _c2.t81
end OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting
namespace OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting
private theorem right_conjugation : ∀ {I : Type 0} {F : Type 0} {K : Type 0} [inst : AddCommGroup I] [inst_1 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 I] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 F] [inst_4 : AddCommGroup K] [inst_5 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 K] {π : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) I K} {A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) F K} (s : OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting π A), Eq (LinearMap.comp (LinearEquiv.toLinearMap (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.targetEquiv s)) (LinearMap.comp A (LinearEquiv.toLinearMap (LinearEquiv.symm (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.rightEquiv s))))) (LinearMap.prodMap (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.rightMap s) LinearMap.id) := _c2.t82
end OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting
namespace OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting
private theorem target_finrank : ∀ {I : Type 0} {F : Type 0} {K : Type 0} [inst : AddCommGroup I] [inst_1 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 I] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 F] [inst_4 : AddCommGroup K] [inst_5 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 K] {π : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) I K} {A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) F K} [FiniteDimensional OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 K] (s : OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting π A), Eq (Module.finrank OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 K) (HAdd.hAdd (Module.finrank OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 (Subtype fun (x : K) => Membership.mem (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.K0 s) x)) (1 : Nat)) := _c2.t83
end OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting
namespace OAI.UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
private theorem imageCoordinates_finrank : ∀ {K : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : Module K V] [FiniteDimensional K V] (W D : Submodule K V), IsCompl W D → Eq (HAdd.hAdd (Module.finrank K (Subtype fun (x : V) => Membership.mem W x)) (Module.finrank K (Subtype fun (x : V) => Membership.mem D x))) (Module.finrank K V) := _c2.t84
end OAI.UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
namespace OAI.UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
private theorem imageCoordinates_frequency : ∀ {K : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : Module K V] {X : Type 0} [inst_3 : AddCommGroup X] [inst_4 : Module K X] (W D : Submodule K V) (h : IsCompl W D) (z : LinearMap (RingHom.id K) X (Subtype fun (x : V) => Membership.mem W x)), Eq (LinearMap.comp (LinearEquiv.toLinearMap (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy.imageCoordinates W D h)) (LinearMap.comp (Submodule.subtype W) z)) (LinearMap.prod z (0 : LinearMap (RingHom.id K) X (Subtype fun (x : V) => Membership.mem D x))) := _c2.t85
end OAI.UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
namespace OAI.UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
private theorem sum_fiber_product_sq_le : ∀ {V : Type 0} {Ψ : Type 0} {Z : Type 0} [inst : Fintype V] [inst_1 : Fintype Ψ] [inst_2 : Fintype Z] (r : Ψ → Z) (a : V → Real) (b H : Ψ → Real) (maxFiber : Nat), (∀ (v : V), LE.le (HPow.hPow (a v) (2 : Nat)) (1 : Real)) → (∀ (ψ : Ψ), LE.le (HPow.hPow (b ψ) (2 : Nat)) (1 : Real)) → (∀ (z : Z), LE.le (Finset.card (Finset.filter (fun (ψ : Ψ) => Eq (r ψ) z) Finset.univ)) maxFiber) → LE.le (Finset.sum Finset.univ fun (z : Z) => HPow.hPow (HMul.hMul (Finset.sum Finset.univ fun (v : V) => a v) (Finset.sum (Finset.filter (fun (ψ : Ψ) => Eq (r ψ) z) Finset.univ) fun (ψ : Ψ) => HMul.hMul (b ψ) (H ψ))) (2 : Nat)) (HMul.hMul (HMul.hMul (HPow.hPow (Nat.cast (Fintype.card V)) (2 : Nat)) (Nat.cast maxFiber)) (Finset.sum Finset.univ fun (ψ : Ψ) => HPow.hPow (H ψ) (2 : Nat))) := _c2.t86
end OAI.UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
namespace OAI.UniqueGamesTheorem.Inverse.KMSBasisComparison
private theorem abs_expect_sub_restrict_le : ∀ {Ω : Type 0} [inst : Fintype Ω] [Nonempty Ω] (s : Finset Ω) (f : Ω → Real), (∀ (x : Ω), LE.le (0 : Real) (f x)) → (∀ (x : Ω), LE.le (f x) (1 : Real)) → LE.le (abs (HSub.hSub (Finset.expect Finset.univ fun (x : Ω) => f x) (Finset.expect s f))) (HDiv.hDiv (Nat.cast (Finset.card (SDiff.sdiff Finset.univ s))) (Nat.cast (Fintype.card Ω))) := _c2.t87
end OAI.UniqueGamesTheorem.Inverse.KMSBasisComparison
namespace OAI.UniqueGamesTheorem.Inverse.KMSBasisComparison
private theorem card_outsideNeighborPairFiber : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module (ZMod (2 : Nat)) E] [inst_2 : AddCommGroup F] [inst_3 : Module (ZMod (2 : Nat)) F] [Fintype E] (X : LinearMap (RingHom.id (ZMod (2 : Nat))) E F), Function.Injective (DFunLike.coe X) → ∀ (a : LinearMap (RingHom.id (ZMod (2 : Nat))) E (ZMod (2 : Nat))), Ne a (0 : LinearMap (RingHom.id (ZMod (2 : Nat))) E (ZMod (2 : Nat))) → ∀ {y₀ : F}, Not (Membership.mem (LinearMap.range X) y₀) → Eq (Nat.card (OAI.UniqueGamesTheorem.Inverse.KMSBasisComparison.OutsideNeighborPairFiber X a y₀)) (HPow.hPow (2 : Nat) (HSub.hSub (Module.finrank (ZMod (2 : Nat)) E) (1 : Nat))) := _c2.t88
end OAI.UniqueGamesTheorem.Inverse.KMSBasisComparison
namespace OAI.UniqueGamesTheorem.Inverse.KMSBasisComparison
private theorem exists_rankOneUpdate_range_eq : ∀ {K : Type 0} {E : Type 0} {F : Type 0} [inst : Field K] [inst_1 : AddCommGroup E] [inst_2 : Module K E] [inst_3 : AddCommGroup F] [inst_4 : Module K F] [FiniteDimensional K E] [FiniteDimensional K F] (X : LinearMap (RingHom.id K) E F), Function.Injective (DFunLike.coe X) → ∀ (W : OAI.UniqueGamesTheorem.Inverse.MatrixChart.GrassmannNeighbors (LinearMap.range X)), Exists fun (a : LinearMap (RingHom.id K) E K) => Exists fun (y : F) => And (Ne a (0 : LinearMap (RingHom.id K) E K)) (And (Not (Membership.mem (LinearMap.range X) y)) (Eq (LinearMap.range (OAI.UniqueGamesTheorem.Inverse.KMSBasisComparison.rankOneUpdate X a y)) (Subtype.val W))) := _c2.t89
end OAI.UniqueGamesTheorem.Inverse.KMSBasisComparison
namespace OAI.UniqueGamesTheorem.Inverse.KMSBasisComparison
private theorem expect_coe_eq : ∀ {Ω : Type 0} (s : Finset Ω) (f : Ω → Real), Eq (Finset.expect Finset.univ fun (x : Subtype fun (x : Ω) => Membership.mem s x) => f (Subtype.val x)) (Finset.expect s f) := _c2.t90
end OAI.UniqueGamesTheorem.Inverse.KMSBasisComparison
namespace OAI.UniqueGamesTheorem.Inverse.KMSBasisComparison
private theorem mass_mul_expect : ∀ {Ω : Type 0} [inst : Fintype Ω] (s : Finset Ω) (f : Ω → Real), Eq (HMul.hMul (HDiv.hDiv (Nat.cast (Finset.card s)) (Nat.cast (Fintype.card Ω))) (Finset.expect s f)) (HDiv.hDiv (Finset.sum s fun (x : Ω) => f x) (Nat.cast (Fintype.card Ω))) := _c2.t91
end OAI.UniqueGamesTheorem.Inverse.KMSBasisComparison
namespace OAI.UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom
private theorem grassmann_pseudorandom_lift : ∀ {n ell r : Nat} {ε : Real} (S : Finset (OAI.UniqueGamesTheorem.Inverse.KMS.Vertex n ell)), OAI.UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom.GrassmannPseudorandom S r ε → LE.le (0 : Real) ε → OAI.UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom.TuplePseudorandom S r ε := _c2.t92
end OAI.UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom
namespace OAI.UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom
private theorem grassmann_pseudorandom_restricted : ∀ {n q t r : Nat} {ε : Real} (S : Finset (OAI.UniqueGamesTheorem.Inverse.KMS.Vertex n (HAdd.hAdd q t))), OAI.UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom.GrassmannPseudorandom S r ε → LE.le (0 : Real) ε → ∀ (Q : Fin q → OAI.UniqueGamesTheorem.Inverse.KMS.Ambient n) (W : Submodule OAI.UniqueGamesTheorem.Inverse.KMS.F2 (OAI.UniqueGamesTheorem.Inverse.KMS.Ambient n)), LE.le (HAdd.hAdd q (HSub.hSub n (Module.finrank OAI.UniqueGamesTheorem.Inverse.KMS.F2 (Subtype fun (x : OAI.UniqueGamesTheorem.Inverse.KMS.Ambient n) => Membership.mem W x)))) r → LE.le (OAI.UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom.restrictedLiftDensity S Q W) ε := _c2.t93
end OAI.UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom
namespace OAI.UniqueGamesTheorem.Inverse.RowErasure.SelectionPartition
private theorem mass_event_ge : ∀ {X : Type 0} {S : Type 0} [inst : Fintype X] [Fintype S] (observe : X → S) (good : S → Prop) (chosen : S → Finset X), (∀ (s : S) (x : X), Membership.mem (chosen s) x → Eq (observe x) s) → ∀ (c : Real), (∀ (s : S), good s → LE.le (HMul.hMul c (Nat.cast (Finset.card (OAI.UniqueGamesTheorem.Inverse.RowErasure.SelectionPartition.fiber observe s)))) (Nat.cast (Finset.card (chosen s)))) → LE.le (HMul.hMul c (OAI.UniqueGamesTheorem.Inverse.RowErasure.uniformMass fun (x : X) => good (observe x))) (OAI.UniqueGamesTheorem.Inverse.RowErasure.uniformMass (OAI.UniqueGamesTheorem.Inverse.RowErasure.SelectionPartition.event observe good chosen)) := _c2.t97
end OAI.UniqueGamesTheorem.Inverse.RowErasure.SelectionPartition
namespace OAI.UniqueGamesTheorem.Inverse.RowErasure.SelectionPartition
private theorem mass_match_ge : ∀ {X : Type 0} {S : Type 0} [inst : Fintype X] [Fintype S] (observe : X → S) (good : S → Prop) (chosen : S → Finset X), (∀ (s : S) (x : X), Membership.mem (chosen s) x → Eq (observe x) s) → ∀ (hit : S → X → Prop) (β : Real), (∀ (s : S), good s → LE.le (HMul.hMul β (Nat.cast (Finset.card (chosen s)))) (Finset.sum (chosen s) fun (x : X) => OAI.UniqueGamesTheorem.Inverse.RowErasure.indicator (hit s x))) → LE.le (HMul.hMul β (OAI.UniqueGamesTheorem.Inverse.RowErasure.uniformMass (OAI.UniqueGamesTheorem.Inverse.RowErasure.SelectionPartition.event observe good chosen))) (OAI.UniqueGamesTheorem.Inverse.RowErasure.uniformMass (OAI.UniqueGamesTheorem.Inverse.RowErasure.SelectionPartition.matchEvent observe good chosen hit)) := _c2.t98
end OAI.UniqueGamesTheorem.Inverse.RowErasure.SelectionPartition
namespace OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily
private theorem selectedDescription_of_good : ∀ {X : Type 0} {Y : Type 0} {A : Type 0} {S : Type 0} {D : Type 0} (F : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily X Y A S D) (f : X → Y) (α : Real) (a : A) (s : S) (hgood : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.GoodAdvice F f α a s), Eq (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.selectedDescription F f α a s) (Option.some (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.chosenDescription F f α a s hgood)) := _c2.t99
end OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily
namespace OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily
private theorem selectedDescription_spec : ∀ {X : Type 0} {Y : Type 0} {A : Type 0} {S : Type 0} {D : Type 0} (F : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily X Y A S D) (f : X → Y) (α : Real) (a : A) (s : S) {d : D}, Eq (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.selectedDescription F f α a s) (Option.some d) → And (Eq (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.rowMap F d) a) (And (Eq (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.rowValue F d) s) (And (Finset.Nonempty (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.points F d)) (LE.le (HDiv.hDiv α (2 : Real)) (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.agreement F f d)))) := _c2.t100
end OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily
namespace OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily
private theorem selectedEvent_good : ∀ {X : Type 0} {Y : Type 0} {A : Type 0} {S : Type 0} {D : Type 0} (F : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily X Y A S D) (f : X → Y) (α : Real) (a : A) (x : X), OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.selectedEvent F f α a x → OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.goodAt F f α a x := _c2.t101
end OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily
namespace OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily
private theorem selectedEvent_iff_of_advice : ∀ {X : Type 0} {Y : Type 0} {A : Type 0} {S : Type 0} {D : Type 0} (F : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily X Y A S D) (f : X → Y) (α : Real) (a : A) (s : S) (hgood : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.GoodAdvice F f α a s) (x : X), Eq (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.advice F a x) s → Iff (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.selectedEvent F f α a x) (Membership.mem (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.points F (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.chosenDescription F f α a s hgood)) x) := _c2.t102
end OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily
namespace OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily
private theorem selectedMatch_event : ∀ {X : Type 0} {Y : Type 0} {A : Type 0} {S : Type 0} {D : Type 0} (F : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily X Y A S D) (f : X → Y) (α : Real) (a : A) (x : X), OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.selectedMatch F f α a x → OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.selectedEvent F f α a x := _c2.t103
end OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily
namespace OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily
private theorem selectedMatch_iff_of_advice : ∀ {X : Type 0} {Y : Type 0} {A : Type 0} {S : Type 0} {D : Type 0} (F : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily X Y A S D) (f : X → Y) (α : Real) (a : A) (s : S) (hgood : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.GoodAdvice F f α a s) (x : X), Eq (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.advice F a x) s → Iff (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.selectedMatch F f α a x) (And (Membership.mem (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.points F (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.chosenDescription F f α a s hgood)) x) (Eq (f x) (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.target F (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.chosenDescription F f α a s hgood) x))) := _c2.t104
end OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily
namespace OAI.UniqueGamesTheorem.Inverse.RowErasureMatrix
private theorem exists_contextual_advice_threshold : ∀ (η α : Real), LT.lt (0 : Real) η → LT.lt (0 : Real) α → LE.le α (1 : Real) → ∀ (ell r : Nat), LT.lt r ell → LE.le (HDiv.hDiv (1 : Real) (HPow.hPow (2 : Real) ell)) (HDiv.hDiv α (8 : Real)) → Exists fun (m₀ : Nat) => ∀ (m : Nat), LE.le m₀ m → (∀ (g : OAI.UniqueGamesTheorem.Inverse.Shortcode.Mat ell m → OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector ell), LE.le η (OAI.UniqueGamesTheorem.Inverse.Shortcode.equalityAcceptance g) → OAI.UniqueGamesTheorem.Inverse.Shortcode.HasAffineSlice g α r) → ∀ (Q : Type) [inst : Fintype Q] (f : Q → OAI.UniqueGamesTheorem.Inverse.Shortcode.Mat ell m → OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector ell), LE.le (HMul.hMul (10 : Real) η) (OAI.UniqueGamesTheorem.Inverse.RowErasure.uniformMass fun (q : Q) => LE.le (HMul.hMul (4 : Real) η) (OAI.UniqueGamesTheorem.Inverse.Shortcode.equalityAcceptance (f q))) → LE.le (HDiv.hDiv (HMul.hMul (10 : Real) (HPow.hPow η (2 : Nat))) (HPow.hPow (2 : Real) (HMul.hMul ell r))) (Finset.expect Finset.univ fun (q : Q) => OAI.UniqueGamesTheorem.Inverse.RowErasure.adviceMass (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.goodAt (OAI.UniqueGamesTheorem.Inverse.RowErasureMatrix.family ell m r) (f q) α)) := _c2.t105
end OAI.UniqueGamesTheorem.Inverse.RowErasureMatrix
namespace OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice
private theorem card_directions : ∀ {ell m : Nat} (S : OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice ell m), Eq (Nat.card (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.Directions S)) (HPow.hPow (2 : Nat) (HMul.hMul (Module.finrank OAI.UniqueGamesTheorem.Inverse.Shortcode.F2 (HasQuotient.Quotient (OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector m) (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.columnSpan S))) (Module.finrank OAI.UniqueGamesTheorem.Inverse.Shortcode.F2 (Subtype fun (x : OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector ell) => Membership.mem (LinearMap.ker (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.rowMap S)) x)))) := _c2.t106
end OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice
namespace OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice
private theorem card_points_eq_directions : ∀ {ell m : Nat} (S : OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice ell m) (M₀ : OAI.UniqueGamesTheorem.Inverse.Shortcode.Mat ell m), OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.Contains S M₀ → Eq (Finset.card (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.points S)) (Nat.card (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.Directions S)) := _c2.t107
end OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice
namespace OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice
private theorem columnSpan_finrank_le : ∀ {ell m : Nat} (S : OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice ell m), LE.le (Module.finrank OAI.UniqueGamesTheorem.Inverse.Shortcode.F2 (Subtype fun (x : OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector m) => Membership.mem (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.columnSpan S) x)) (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.columns S) := _c2.t108
end OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice
namespace OAI.UniqueGamesTheorem.Reduction.ActualGame
private theorem completeAt_outputInstanceWithEnumeration_iff : ∀ (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (en : OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration g), Iff (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstanceWithEnumeration S k g en)) (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstance S k g)) := _c2.t113
end OAI.UniqueGamesTheorem.Reduction.ActualGame
namespace OAI.UniqueGamesTheorem.Reduction.ActualGame
private theorem soundAt_outputInstanceWithEnumeration_iff : ∀ (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (en : OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration g), Iff (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstanceWithEnumeration S k g en)) (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstance S k g)) := _c2.t115
end OAI.UniqueGamesTheorem.Reduction.ActualGame
namespace OAI.UniqueGamesTheorem.Reduction.CanonicalAddress
private theorem capacityPolynomial_eval : ∀ (n m k s d : Nat), Eq (Polynomial.eval (HAdd.hAdd n m) (OAI.UniqueGamesTheorem.Reduction.CanonicalAddress.capacityPolynomial k s d)) (OAI.UniqueGamesTheorem.Reduction.CanonicalAddress.capacity n m k s d) := _c2.t116
end OAI.UniqueGamesTheorem.Reduction.CanonicalAddress
-- [MOD 115] OAI.Computability.UniqueGames.Analysis.BadConvolution
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Appendix.BadConvolution
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open Module (finrank)
open scoped Classical
variable {W V : Type 0} [AddCommGroup W] [Module F2 W]
  [AddCommGroup V] [Module F2 V]
public def Incidence (A : Submodule F2 V) (B : Submodule F2 W) (Y : W →ₗ[F2] V) : Prop :=
  A ≤ Y.range ∧ Y.ker ≤ B
public def Bad (X Y : W →ₗ[F2] V) : Prop :=
  (X.range ⊓ Y.range) ⊓ (X+Y).range ≠ ⊥ ∨
    (X.ker ⊔ Y.ker) ⊔ (X+Y).ker ≠ ⊤
public def filteredCoefficient (A : Submodule F2 V) (B : Submodule F2 W)
    (a : (W →ₗ[F2] V) → ℝ) (Y : W →ₗ[F2] V) : ℝ :=
  if Incidence A B Y then a Y else 0
public def mobius (i : ℕ) : ℝ := (-1:ℝ)^i * 2^(i.choose 2)
public def pairWeight (p : Submodule F2 V × Submodule F2 W) : ℝ :=
  mobius (finrank F2 p.1) * mobius (finrank F2 (W ⧸ p.2))
section FiniteSums
variable [Fintype (W →ₗ[F2] V)]
public def pieceConvolution (A : Submodule F2 V) (B : Submodule F2 W)
    (a : (W →ₗ[F2] V) → ℝ) (X : W →ₗ[F2] V) : ℝ :=
  ∑ Y, filteredCoefficient A B a Y * filteredCoefficient A B a (X+Y)
public def badConvolution (a : (W →ₗ[F2] V) → ℝ) (X : W →ₗ[F2] V) : ℝ :=
  ∑ Y, if Bad X Y then a Y * a (X+Y) else 0
end FiniteSums
variable [Finite W] [Finite V] [FiniteDimensional F2 W] [FiniteDimensional F2 V]
variable [Fintype (Submodule F2 V)] [Fintype (Submodule F2 W)]
variable [Fintype (W →ₗ[F2] V)]
end UniqueGamesTheorem.Appendix.BadConvolution
end
end
end OAI
end
-- [MOD 116] OAI.Computability.UniqueGames.Analysis.WeightedFourthMoment
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Appendix.WeightedFourthMoment
open Module
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Appendix.RankAdditivity (RankBelow)
open scoped Classical
variable {E F : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype (E →ₗ[F2] F)]
public abbrev rank (X : E →ₗ[F2] F) : ℕ := finrank F2 X.range
public def vectorFintype (V : Type 0) [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] : Fintype V :=
  Fintype.ofEquiv (Fin (finrank F2 V) → F2) (Module.finBasis F2 V).equivFun.symm.toEquiv
public def compressedFintype (X : E →ₗ[F2] F) : Fintype (X.ker →ₗ[F2] (F ⧸ X.range)) := by
  classical
  letI := vectorFintype X.ker
  letI := vectorFintype (F ⧸ X.range)
  exact Fintype.ofInjective DFunLike.coe DFunLike.coe_injective
public def energy (a : (E →ₗ[F2] F) → ℝ) (X : E →ₗ[F2] F) : ℝ := by
  classical
  letI := compressedFintype X
  exact ∑ Z, (∑ Y, if RankBelow X Y ∧ FullCompression.compression X Y = Z
    then a Y else 0)^2
end UniqueGamesTheorem.Appendix.WeightedFourthMoment
end
end
end OAI
end
-- [MOD 117] OAI.Computability.UniqueGames.Analysis.RestrictionLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Appendix.Restriction
public def isum {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: as, f => f a + isum as f
end UniqueGamesTheorem.Appendix.Restriction
noncomputable section
namespace UniqueGamesTheorem.Appendix.Restriction
open scoped BigOperators
open UniqueGamesTheorem.Fourier.MatrixCharacters UniqueGamesTheorem.Fourier.MatrixFourier
open scoped Classical
section ActualRestrictions
variable {E F : Type 0}
variable [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
public def compressFrequency (A : Submodule F2 E) (B : Submodule F2 F)
    (Y : F →ₗ[F2] E) : B →ₗ[F2] (E ⧸ A) :=
  A.mkQ.comp (Y.comp B.subtype)
variable [Finite E] [Finite F] [Fintype (E →ₗ[F2] F)]
variable [Fintype (F →ₗ[F2] E)]
end ActualRestrictions
end UniqueGamesTheorem.Appendix.Restriction
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Appendix.Derivatives
open scoped BigOperators
open UniqueGamesTheorem.Fourier.MatrixCharacters UniqueGamesTheorem.Fourier.MatrixFourier
open scoped Classical
variable {E F : Type 0}
variable [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
variable [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
public def spectralProjector (P : (F →ₗ[F2] E) → Prop) (f : (E →ₗ[F2] F) → ℝ) :
    (E →ₗ[F2] F) → ℝ :=
  ∑ Y with P Y, linearCoeff f Y • (fun X => (linearTraceCharacter Y X).re)
public def hybridProjector (A : Submodule F2 E) (B : Submodule F2 F)
    (f : (E →ₗ[F2] F) → ℝ) : (E →ₗ[F2] F) → ℝ :=
  spectralProjector (fun Y => LinearIdentities.Hybrid Y A B) f
public def hybridDerivative (A : Submodule F2 E) (B : Submodule F2 F)
    (T : E →ₗ[F2] F) (f : (E →ₗ[F2] F) → ℝ) :
    UniqueGamesTheorem.Fourier.MatrixRestrictions.Parameter A B → ℝ :=
  UniqueGamesTheorem.Fourier.MatrixRestrictions.restrict (hybridProjector A B f) A B T
public def rankProjector (X : F →ₗ[F2] E) (f : (E →ₗ[F2] F) → ℝ) :
    (E →ₗ[F2] F) → ℝ :=
  spectralProjector (fun Y => RankAdditivity.RankBelow X Y) f
public def mapDerivative (X : F →ₗ[F2] E) (f : (E →ₗ[F2] F) → ℝ) :
    UniqueGamesTheorem.Fourier.MatrixRestrictions.Parameter X.range X.ker → ℝ :=
  UniqueGamesTheorem.Fourier.MatrixRestrictions.restrict (rankProjector X f) X.range X.ker 0
public def selectorMultiplicity {I : Type 0} [Fintype I]
    (P : I → (F →ₗ[F2] E) → Prop) (Y : F →ₗ[F2] E) : ℕ :=
  (Finset.univ.filter (fun i : I => P i Y)).card
variable [Finite E] [Finite F]
public def HybridIndex (d : ℕ) :=
  {p : Submodule F2 E × Submodule F2 F //
    UniqueGamesTheorem.Fourier.MatrixRestrictions.order p.1 p.2 ≤ d}
public noncomputable instance hybridIndexFintype (d : ℕ) :
    Fintype (HybridIndex (E := E) (F := F) d) := by
  letI : Finite (Submodule F2 E) :=
    Finite.of_injective (fun A : Submodule F2 E => (A : Set E)) SetLike.coe_injective
  letI : Finite (Submodule F2 F) :=
    Finite.of_injective (fun B : Submodule F2 F => (B : Set F)) SetLike.coe_injective
  unfold HybridIndex
  exact Fintype.ofFinite _
public def hybridMomentSum (d : ℕ) (f : (E →ₗ[F2] F) → ℝ) : ℝ :=
  ∑ s : HybridIndex (E := E) (F := F) d,
    𝔼 T, (𝔼 N, hybridDerivative s.val.1 s.val.2 T f N ^ 2) ^ 2
public def hybridSelectorEnergy (d : ℕ) (f : (E →ₗ[F2] F) → ℝ) : ℝ :=
  ∑ s : HybridIndex (E := E) (F := F) d,
    𝔼 X, hybridProjector s.val.1 s.val.2 f X ^ 2
end UniqueGamesTheorem.Appendix.Derivatives
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Appendix.A1Reduction
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier UniqueGamesTheorem.Fourier.MatrixProducts
open UniqueGamesTheorem.Appendix.Derivatives
open scoped Classical
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F] [Finite E] [Finite F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype (Submodule F2 E)] [Fintype (Submodule F2 F)]
public def weakFourthSum (d : ℕ) (f : (E →ₗ[F2] F) → ℝ) : ℝ :=
  ∑ p : Submodule F2 E × Submodule F2 F,
    if p ≠ (⊥, ⊤) then
      (2:ℝ)^(7*d*(Module.finrank F2 p.1 + Module.finrank F2 (F ⧸ p.2))) *
        (𝔼 M, spectralProjector (fun Y => p.1 ≤ Y.range ∧ Y.ker ≤ p.2) f M^4)
    else 0
end UniqueGamesTheorem.Appendix.A1Reduction
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Appendix.DerivativeDegree
open scoped BigOperators
open UniqueGamesTheorem.Fourier.MatrixCharacters UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Fourier.MatrixRestrictions
open UniqueGamesTheorem.Appendix.Derivatives
open UniqueGamesTheorem.Appendix.LevelInequality (frequencyRank)
open scoped Classical
variable {E F : Type 0}
variable [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
variable [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
public def DegreeAtMost (d : ℕ) (f : (E →ₗ[F2] F) → ℝ) : Prop :=
  ∀ Y, d < frequencyRank Y → linearCoeff f Y = 0
variable [Finite E] [Finite F]
end UniqueGamesTheorem.Appendix.DerivativeDegree
end
end
end OAI
end
-- [MOD 118] OAI.Computability.UniqueGames.Inverse.KMSAffineRestrictionPresentationLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.KMSAffineRestrictionPresentation
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Fourier.MatrixRestrictions
open scoped BigOperators
noncomputable section
variable {E F D C : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup D] [Module F2 D] [AddCommGroup C] [Module F2 C]
end
end UniqueGamesTheorem.Inverse.KMSAffineRestrictionPresentation
end
section
namespace UniqueGamesTheorem.Inverse.KMSAffineRestrictionSplit
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Fourier.MatrixRestrictions
open scoped BigOperators
noncomputable section
variable {E F : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F]
public abbrev localVanishing (D U : Submodule F2 E) : Submodule F2 U :=
  D.comap U.subtype
public def splitLeft (D U : Submodule F2 E) (W : Submodule F2 F)
    (A : Parameter D W) : Parameter (localVanishing D U) W :=
  (localVanishing D U).liftQ (A.comp (D.mkQ.comp U.subtype)) (by
    intro x hx
    change A (D.mkQ (x : E)) = 0
    have hz : D.mkQ (x : E) = 0 :=
      (Submodule.Quotient.mk_eq_zero D).mpr hx
    rw [hz, map_zero])
@[simp] theorem splitLeft_apply (D U : Submodule F2 E) (W : Submodule F2 F)
    (A : Parameter D W) (x : U) :
    splitLeft D U W A ((localVanishing D U).mkQ x) =
      A (D.mkQ (x : E)) := rfl
public def splitRight (D E₀ : Submodule F2 E) (W : Submodule F2 F)
    (A : Parameter D W) : E₀ →ₗ[F2] W :=
  A.comp (D.mkQ.comp E₀.subtype)
@[simp] theorem splitRight_apply (D E₀ : Submodule F2 E) (W : Submodule F2 F)
    (A : Parameter D W) (x : E₀) :
    splitRight D E₀ W A x = A (D.mkQ (x : E)) := rfl
public def joinMap (D U E₀ : Submodule F2 E) (W : Submodule F2 F)
    (hc : IsCompl U E₀) (B : Parameter (localVanishing D U) W)
    (C : E₀ →ₗ[F2] W) : E →ₗ[F2] W :=
  B.comp ((localVanishing D U).mkQ.comp (U.projectionOnto E₀ hc)) +
    C.comp (E₀.projectionOnto U hc.symm)
@[simp] theorem joinMap_apply_left (D U E₀ : Submodule F2 E)
    (W : Submodule F2 F) (hc : IsCompl U E₀)
    (B : Parameter (localVanishing D U) W) (C : E₀ →ₗ[F2] W) (x : U) :
    joinMap D U E₀ W hc B C (x : E) = B ((localVanishing D U).mkQ x) := by
  simp [joinMap]
theorem joinMap_vanishes (D U E₀ : Submodule F2 E)
    (W : Submodule F2 F) (hDU : D ≤ U) (hc : IsCompl U E₀)
    (B : Parameter (localVanishing D U) W) (C : E₀ →ₗ[F2] W) :
    D ≤ (joinMap D U E₀ W hc B C).ker := by
  intro x hx
  let u : U := ⟨x, hDU hx⟩
  change joinMap D U E₀ W hc B C (u : E) = 0
  rw [joinMap_apply_left]
  have hz : (localVanishing D U).mkQ u = 0 :=
    (Submodule.Quotient.mk_eq_zero (localVanishing D U)).mpr hx
  rw [hz, map_zero]
public def join (D U E₀ : Submodule F2 E) (W : Submodule F2 F)
    (hDU : D ≤ U) (hc : IsCompl U E₀)
    (B : Parameter (localVanishing D U) W) (C : E₀ →ₗ[F2] W) : Parameter D W :=
  D.liftQ (joinMap D U E₀ W hc B C) (joinMap_vanishes D U E₀ W hDU hc B C)
@[simp] theorem join_apply (D U E₀ : Submodule F2 E) (W : Submodule F2 F)
    (hDU : D ≤ U) (hc : IsCompl U E₀)
    (B : Parameter (localVanishing D U) W) (C : E₀ →ₗ[F2] W) (x : E) :
    join D U E₀ W hDU hc B C (D.mkQ x) = joinMap D U E₀ W hc B C x := rfl
public instance freeFintype [Finite E] [Finite F] (E₀ : Submodule F2 E)
    (W : Submodule F2 F) : Fintype (E₀ →ₗ[F2] W) := by
  classical
  letI : Fintype E₀ := Fintype.ofFinite E₀
  letI : Fintype W := Fintype.ofFinite W
  exact Fintype.ofInjective (fun C : E₀ →ₗ[F2] W => (C : E₀ → W))
    DFunLike.coe_injective
end
end UniqueGamesTheorem.Inverse.KMSAffineRestrictionSplit
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixCharacters (linearTraceCharacter)
open UniqueGamesTheorem.Fourier.MatrixFourier
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
public def synthesis (a : (F →ₗ[F2] E) → ℝ) : (E →ₗ[F2] F) → ℝ :=
  ∑ S, a S • (fun X => (linearTraceCharacter S X).re)
public def component (P : (F →ₗ[F2] E) → Prop) (f : (E →ₗ[F2] F) → ℝ) :
    (E →ₗ[F2] F) → ℝ :=
  synthesis fun T => if P T then linearCoeff f T else 0
public def rankComponent (i : ℕ) (f : (E →ₗ[F2] F) → ℝ) : (E →ₗ[F2] F) → ℝ :=
  component (fun T => Module.finrank F2 T.range = i) f
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
section FiniteFibers
variable {A B J : Type 0} [Fintype A] [Fintype B] [Fintype J]
end FiniteFibers
section FourierFibers
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
variable {E F J : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)] [Fintype J]
end FourierFibers
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergyPhase
noncomputable section
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Inverse.KMSAnalyticHybridCoordinates
section Product
variable {H U V : Type 0}
  [AddCommGroup H] [Module F2 H]
  [AddCommGroup U] [Module F2 U]
  [AddCommGroup V] [Module F2 V]
end Product
section AdaptedCoordinates
variable {A W D B C : Type 0}
  [AddCommGroup A] [Module F2 A] [AddCommGroup W] [Module F2 W]
  [AddCommGroup D] [Module F2 D] [AddCommGroup B] [Module F2 B]
  [AddCommGroup C] [Module F2 C]
end AdaptedCoordinates
end
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergyPhase
end
section
noncomputable section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Appendix UniqueGamesTheorem.Appendix.Derivatives
section General
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Finite E] [Finite F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
end General
section ProductEquivalences
variable {R A U B C : Type 0} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup U] [Module R U]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
public def leftRangeEquiv : B ≃ₗ[R] LinearMap.range (LinearMap.inl R B C) where
  toFun b := ⟨(b, 0), ⟨b, rfl⟩⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x, hx⟩
    obtain ⟨b, rfl⟩ := hx
    rfl
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp
@[simp] theorem leftRangeEquiv_coe (b : B) :
    (leftRangeEquiv (R := R) (C := C) b : B × C) = (b, 0) := rfl
public def quotientRightMap :
    ((A × U) ⧸ LinearMap.range (LinearMap.inl R A U)) →ₗ[R] U :=
  (LinearMap.range (LinearMap.inl R A U)).liftQ (LinearMap.snd R A U) (by
    rintro x ⟨a, rfl⟩
    rfl)
@[simp] theorem quotientRightMap_mkQ (x : A × U) :
    quotientRightMap (R := R)
      ((LinearMap.range (LinearMap.inl R A U)).mkQ x) = x.2 := rfl
public def quotientRightEquiv :
    ((A × U) ⧸ LinearMap.range (LinearMap.inl R A U)) ≃ₗ[R] U where
  toLinearMap := quotientRightMap
  invFun u := (LinearMap.range (LinearMap.inl R A U)).mkQ (0, u)
  left_inv := by
    intro q
    obtain ⟨⟨a, u⟩, rfl⟩ := (LinearMap.range (LinearMap.inl R A U)).mkQ_surjective q
    change (LinearMap.range (LinearMap.inl R A U)).mkQ (0, u) =
      (LinearMap.range (LinearMap.inl R A U)).mkQ (a, u)
    have hz : (LinearMap.range (LinearMap.inl R A U)).mkQ (a, 0) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
    calc
      _ = (LinearMap.range (LinearMap.inl R A U)).mkQ (a, 0) +
          (LinearMap.range (LinearMap.inl R A U)).mkQ (0, u) := by rw [hz, zero_add]
      _ = (LinearMap.range (LinearMap.inl R A U)).mkQ ((a, 0) + (0, u)) :=
        (map_add _ _ _).symm
      _ = _ := by simp
  right_inv _ := rfl
@[simp] theorem quotientRightEquiv_mkQ (x : A × U) :
    quotientRightEquiv (R := R)
      ((LinearMap.range (LinearMap.inl R A U)).mkQ x) = x.2 := rfl
public def productFrequencyEquiv :
    ((LinearMap.range (LinearMap.inl R B C)) →ₗ[R]
      ((A × U) ⧸ LinearMap.range (LinearMap.inl R A U))) ≃ (B →ₗ[R] U) where
  toFun Z := (quotientRightEquiv (R := R) (A := A) (U := U)).toLinearMap.comp
    (Z.comp (leftRangeEquiv (R := R) (B := B) (C := C)).toLinearMap)
  invFun Z := (quotientRightEquiv (R := R) (A := A) (U := U)).symm.toLinearMap.comp
    (Z.comp (leftRangeEquiv (R := R) (B := B) (C := C)).symm.toLinearMap)
  left_inv Z := by
    apply LinearMap.ext
    intro b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  right_inv Z := by
    apply LinearMap.ext
    intro b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
end ProductEquivalences
section ProductEnergy
variable {A U B C : Type 0}
  [AddCommGroup A] [Module F2 A] [AddCommGroup U] [Module F2 U]
  [AddCommGroup B] [Module F2 B] [AddCommGroup C] [Module F2 C]
  [FiniteDimensional F2 A] [FiniteDimensional F2 U]
  [FiniteDimensional F2 B] [FiniteDimensional F2 C]
variable [Finite A] [Finite U] [Finite B] [Finite C]
  [Fintype ((A × U) →ₗ[F2] (B × C))]
  [Fintype ((B × C) →ₗ[F2] (A × U))] [Fintype (B →ₗ[F2] U)]
end ProductEnergy
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
end
end OAI
end
-- [MOD 119] OAI.Computability.UniqueGames.Analysis.OperatorPartitions
section
namespace OAI
section
noncomputable section
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Appendix.Derivatives
namespace UniqueGamesTheorem.Appendix.OperatorPartitions
open scoped Classical
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
variable [Finite E] [Finite F]
open UniqueGamesTheorem.Appendix.LinearIdentities
open UniqueGamesTheorem.Appendix.RankAdditivity
public abbrev A4Geometry (A : Submodule F2 E) (B : Submodule F2 F) :=
  A4IndexCount.Valid A B
public abbrev A4GeometricIndex (A : Submodule F2 E) (B : Submodule F2 F) :=
  A4IndexCount.Index A B
public def a4Mask (A : Submodule F2 E) (B : Submodule F2 F)
    (i : A4GeometricIndex A B) (Y : F →ₗ[F2] E) : Prop :=
  Hybrid Y i.val.1 i.val.2.1 ∧
    RankBelow i.val.2.2 (compress Y i.val.1 i.val.2.1)
public def A5Geometry (X : F →ₗ[F2] E) (A : Submodule F2 E) (B : Submodule F2 F)
    (p : Submodule F2 E × Submodule F2 F) : Prop :=
  Disjoint p.1 X.range ∧ p.1 ⊔ X.range = A ∧
    p.2 ⊔ X.ker = ⊤ ∧ p.2 ⊓ X.ker = B
public abbrev A5GeometricIndex (X : F →ₗ[F2] E)
    (A : Submodule F2 E) (B : Submodule F2 F) :=
  {p : Submodule F2 E × Submodule F2 F // A5Geometry X A B p}
public def a5Mask (X : F →ₗ[F2] E) (A : Submodule F2 E) (B : Submodule F2 F)
    (i : A5GeometricIndex X A B) (Y : F →ₗ[F2] E) : Prop :=
  Hybrid Y i.val.1 i.val.2 ∧
    RankBelow (compress X i.val.1 i.val.2) (compress Y i.val.1 i.val.2)
public def a5OuterMask (X : F →ₗ[F2] E) (A : Submodule F2 E)
    (B : Submodule F2 F) (Y : F →ₗ[F2] E) : Prop :=
  RankBelow X Y ∧ Hybrid (compress Y X.range X.ker)
    (A.map X.range.mkQ) (B.comap X.ker.subtype)
end UniqueGamesTheorem.Appendix.OperatorPartitions
end
end
end OAI
end
-- [MOD 120] OAI.Computability.UniqueGames.Analysis.RestrictionTransport
section
namespace OAI
namespace UniqueGamesTheorem
noncomputable section
namespace Appendix.RestrictionTransport
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixRestrictions
section Nested
variable {E F : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F]
public def nestedEmbedding (A : Submodule F2 E) (B : Submodule F2 F)
    (C : Submodule F2 (E ⧸ A)) (D : Submodule F2 B) :
    Parameter C D →ₗ[F2] (E →ₗ[F2] F) :=
  (embedding A B).comp (embedding C D)
end Nested
section SameRange
variable {K : Type 0} {G : Type 0} {P : Type 0} {Q : Type 0} [Field K]
  [AddCommGroup G] [Module K G] [AddCommGroup P] [Module K P]
  [AddCommGroup Q] [Module K Q]
variable [Fintype P] [Fintype Q]
end SameRange
variable {E F : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F] [Finite E] [Finite F]
local instance (A : Submodule F2 E) : Finite (E ⧸ A) :=
  Finite.of_surjective A.mkQ A.mkQ_surjective
end Appendix.RestrictionTransport
namespace Appendix.LinearIdentities
variable {K : Type 0} {W : Type 0} {V : Type 0} [Field K]
  [AddCommGroup W] [AddCommGroup V] [Module K W] [Module K V]
end Appendix.LinearIdentities
end
end UniqueGamesTheorem
end OAI
end
-- [MOD 121] OAI.Computability.UniqueGames.Analysis.HybridCompositionLemmas
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Appendix.HybridComposition
open scoped BigOperators
open UniqueGamesTheorem.Fourier.MatrixCharacters UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Fourier.MatrixRestrictions
open UniqueGamesTheorem.Appendix.Derivatives UniqueGamesTheorem.Appendix.LinearIdentities
open scoped Classical
variable {E F : Type 0}
variable [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
variable [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
variable [Finite E] [Finite F]
end UniqueGamesTheorem.Appendix.HybridComposition
end
end
section
noncomputable section
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier
open UniqueGamesTheorem.Appendix.Derivatives
open UniqueGamesTheorem.Appendix.OperatorPartitions
open UniqueGamesTheorem.Appendix.LinearIdentities
open UniqueGamesTheorem.Appendix.RankAdditivity
namespace UniqueGamesTheorem.Appendix.OperatorNorm
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Finite E] [Finite F]
public instance quotientFinite (A : Submodule F2 E) : Finite (E ⧸ A) :=
  Finite.of_surjective A.mkQ A.mkQ_surjective
public instance compressedDualFintype (A : Submodule F2 E) (B : Submodule F2 F) :
    Fintype (B →ₗ[F2] (E ⧸ A)) := by
  classical
  letI : Fintype B := Fintype.ofFinite _
  letI : Fintype (E ⧸ A) := Fintype.ofFinite _
  exact Fintype.ofInjective (fun L : B →ₗ[F2] (E ⧸ A) => (L : B → E ⧸ A))
    DFunLike.coe_injective
end UniqueGamesTheorem.Appendix.OperatorNorm
end
end
section
noncomputable section
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier
open UniqueGamesTheorem.Appendix.Derivatives
open UniqueGamesTheorem.Appendix.OperatorPartitions
open UniqueGamesTheorem.Appendix.LinearIdentities
namespace UniqueGamesTheorem.Appendix.A13Reduction
open scoped Classical
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Finite E] [Finite F]

public def tripleMoment (p : A4Index (K := F2) (W := F) (V := E))
    (f : (E →ₗ[F2] F) → ℝ) : ℝ :=
  𝔼 T, 𝔼 N, mapDerivative p.2.2 (hybridDerivative p.1 p.2.1 T f) N ^ 4
public def tripleTerm (d : ℕ) (p : A13Index.Triple (E := E) (F := F))
    (f : (E →ₗ[F2] F) → ℝ) : ℝ :=
  (2 : ℝ) ^ (24 * d * A13Index.size p) * tripleMoment p f
variable [Fintype (Submodule F2 E)] [Fintype (Submodule F2 F)]
public def boundedPositiveTripleSum (d : ℕ) (f : (E →ₗ[F2] F) → ℝ) : ℝ :=
  ∑ p : A13Index.BoundedPositiveTriple (E := E) (F := F) d, tripleTerm d p.val f
end UniqueGamesTheorem.Appendix.A13Reduction
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Appendix.NaturalTransport
open scoped BigOperators
open UniqueGamesTheorem.Fourier.MatrixCharacters UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Fourier.MatrixRestrictions
open UniqueGamesTheorem.Appendix.Derivatives UniqueGamesTheorem.Appendix.RankAdditivity
open scoped Classical
local instance hybridCompositionCompressedDualFintype {U V : Type 0}
    [AddCommGroup U] [Module F2 U]
    [AddCommGroup V] [Module F2 V] [Finite U] [Finite V]
    (A : Submodule F2 U) (B : Submodule F2 V) : Fintype (B →ₗ[F2] (U ⧸ A)) :=
  OperatorNorm.compressedDualFintype A B
section General
variable {E F E' F' : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup E'] [Module F2 E'] [AddCommGroup F'] [Module F2 F']
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [FiniteDimensional F2 E'] [FiniteDimensional F2 F']
variable [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype (E' →ₗ[F2] F')] [Fintype (F' →ₗ[F2] E')]
variable [Finite E] [Finite F] [Finite E'] [Finite F']
end General
section Nested
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Finite E] [Finite F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
public def quotientFactor (A : Submodule F2 E) (C : Submodule F2 (E ⧸ A)) :
    (E ⧸ C.comap A.mkQ) ≃ₗ[F2] ((E ⧸ A) ⧸ C) :=
  (Submodule.quotEquivOfEq (C.comap A.mkQ) (C.mkQ.comp A.mkQ).ker
    (by rw [LinearMap.ker_comp, Submodule.ker_mkQ])).trans
      ((C.mkQ.comp A.mkQ).quotKerEquivOfSurjective
        (C.mkQ_surjective.comp A.mkQ_surjective))
public def outputFactor (B : Submodule F2 F) (D : Submodule F2 B) :
    D ≃ₗ[F2] (D.map B.subtype) :=
  Submodule.equivMapOfInjective B.subtype Subtype.val_injective D
public def dualFactor (A : Submodule F2 E) (B : Submodule F2 F)
    (C : Submodule F2 (E ⧸ A)) (D : Submodule F2 B) :
    (D →ₗ[F2] ((E ⧸ A) ⧸ C)) ≃ₗ[F2]
      ((D.map B.subtype) →ₗ[F2] (E ⧸ C.comap A.mkQ)) :=
  LinearEquiv.arrowCongr (outputFactor B D) (quotientFactor A C).symm
end Nested
end UniqueGamesTheorem.Appendix.NaturalTransport
end
end
end OAI
end
-- [MOD 122] OAI.Computability.UniqueGames.Inverse.KMSAnalyticHybridEnergyTransport
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Fourier.MatrixRestrictions
open UniqueGamesTheorem.Appendix.Derivatives
open UniqueGamesTheorem.Appendix
open UniqueGamesTheorem.Inverse.KMSAnalytic
variable {E F E' F' : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup E'] [Module F2 E'] [AddCommGroup F'] [Module F2 F']
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [FiniteDimensional F2 E'] [FiniteDimensional F2 F']
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype (E' →ₗ[F2] F')] [Fintype (F' →ₗ[F2] E')]
variable [Finite E] [Finite F] [Finite E'] [Finite F']
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
end
end OAI
end
-- [MOD 123] OAI.Computability.UniqueGames.Inverse.KMSFourthMomentMixedScalarLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
public def mixedStepFactor (R : ℕ) : ℝ := 2 ^ (2 * R + 2)
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
section
namespace UniqueGamesTheorem.Inverse.KMSInjectionCount
open scoped BigOperators
noncomputable section
public abbrev F2 := ZMod 2
variable (I E : Type 0) [AddCommGroup I] [Module F2 I]
  [AddCommGroup E] [Module F2 E]
public def beta : ℕ := Nat.card {J : I →ₗ[F2] E // Function.Injective J}
end
end UniqueGamesTheorem.Inverse.KMSInjectionCount
end
section
namespace UniqueGamesTheorem.Inverse.KMSInjectionCount
open scoped BigOperators
noncomputable section
variable (I E : Type 0) [AddCommGroup I] [Module F2 I]
  [AddCommGroup E] [Module F2 E] [FiniteDimensional F2 I] [Finite E]
end
end UniqueGamesTheorem.Inverse.KMSInjectionCount
end
section
namespace UniqueGamesTheorem.Inverse.KMSInjectionCount
noncomputable section
variable (I E : Type 0) [AddCommGroup I] [Module F2 I]
  [AddCommGroup E] [Module F2 E] [FiniteDimensional F2 I] [Finite E]
end
end UniqueGamesTheorem.Inverse.KMSInjectionCount
end
section
namespace UniqueGamesTheorem.Inverse.KMSKernelFiberCard
noncomputable section
public abbrev F2 := ZMod 2
variable (F E I : Type 0)
  [AddCommGroup F] [Module F2 F]
  [AddCommGroup E] [Module F2 E]
  [AddCommGroup I] [Module F2 I]
public abbrev KernelClass :=
  {K : Submodule F2 F // Module.finrank F2 (F ⧸ K) = Module.finrank F2 I}
public abbrev RankFrequency :=
  {S : F →ₗ[F2] E // Module.finrank F2 S.range = Module.finrank F2 I}
public abbrev FullFrequency := {T : F →ₗ[F2] I // Function.Surjective T}
variable {F E I}
public def rankKernel (S : RankFrequency F E I) : KernelClass F I :=
  ⟨S.val.ker, S.val.quotKerEquivRange.finrank_eq.trans S.property⟩
public def fullKernel (T : FullFrequency F I) : KernelClass F I :=
  ⟨T.val.ker, (T.val.quotKerEquivOfSurjective T.property).finrank_eq⟩
@[simp] theorem rankKernel_val (S : RankFrequency F E I) :
    (rankKernel S).val = S.val.ker := rfl
@[simp] theorem fullKernel_val (T : FullFrequency F I) :
    (fullKernel T).val = T.val.ker := rfl
end
end UniqueGamesTheorem.Inverse.KMSKernelFiberCard
end
section
namespace UniqueGamesTheorem.Inverse.KMSKernelFiberCard
open KMSAnalyticKernelCount
noncomputable section
variable {F E I : Type 0}
  [AddCommGroup F] [Module F2 F] [FiniteDimensional F2 F]
  [AddCommGroup E] [Module F2 E] [FiniteDimensional F2 E]
  [AddCommGroup I] [Module F2 I] [FiniteDimensional F2 I]
public def quotientEquiv (K : KernelClass F I) : (F ⧸ K.val) ≃ₗ[F2] I :=
  Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq K.property)
theorem rankKernel_surjective
    (hdim : Module.finrank F2 I ≤ Module.finrank F2 E) :
    Function.Surjective (rankKernel (F := F) (E := E) (I := I)) := by
  classical
  obtain ⟨j, hj⟩ :=
    (finrank_le_iff_exists_linearMap (R := F2) (M := I) (M' := E)).mp hdim
  intro K
  let J : (F ⧸ K.val) →ₗ[F2] E := j.comp (quotientEquiv K).toLinearMap
  have hJ : Function.Injective J := hj.comp (quotientEquiv K).injective
  refine ⟨⟨J.comp K.val.mkQ, ?_⟩, ?_⟩
  · exact (quotientInjection_comp_finrank K.val J hJ).trans K.property
  · apply Subtype.ext
    exact ker_comp_mkQ K.val J hJ
theorem fullKernel_surjective :
    Function.Surjective (fullKernel (F := F) (I := I)) := by
  classical
  intro K
  let T : F →ₗ[F2] I := (quotientEquiv K).toLinearMap.comp K.val.mkQ
  have hT : Function.Surjective T :=
    (quotientEquiv K).surjective.comp K.val.mkQ_surjective
  refine ⟨⟨T, hT⟩, ?_⟩
  apply Subtype.ext
  exact ker_comp_mkQ K.val (quotientEquiv K).toLinearMap (quotientEquiv K).injective
end
end UniqueGamesTheorem.Inverse.KMSKernelFiberCard
end
section
namespace UniqueGamesTheorem.Inverse.KMSKernelFiberCard
open KMSAnalyticKernelCount KMSInjectionCount
open scoped Classical
noncomputable section
variable {F E I J : Type 0}
  [AddCommGroup F] [Module F2 F]
  [AddCommGroup E] [Module F2 E]
  [AddCommGroup I] [Module F2 I]
  [AddCommGroup J] [Module F2 J]
public def injectionEquivOfDomainEquiv (e : J ≃ₗ[F2] I) :
    {u : J →ₗ[F2] E // Function.Injective u} ≃
      {u : I →ₗ[F2] E // Function.Injective u} where
  toFun u := ⟨u.val.comp e.symm.toLinearMap, u.property.comp e.symm.injective⟩
  invFun u := ⟨u.val.comp e.toLinearMap, u.property.comp e.injective⟩
  left_inv u := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change u.val (e.symm (e x)) = u.val x
    rw [e.symm_apply_apply]
  right_inv u := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change u.val (e (e.symm x)) = u.val x
    rw [e.apply_symm_apply]
variable [FiniteDimensional F2 F] [FiniteDimensional F2 I]
public def fixedKernelEquivInjection (K : KernelClass F I) :
    {S : F →ₗ[F2] E // S.ker = K.val} ≃
      {J : I →ₗ[F2] E // Function.Injective J} :=
  (fixedKernelEquivQuotientInjection K.val).trans
    (injectionEquivOfDomainEquiv (quotientEquiv K))
theorem natCard_fixedKernel_eq_beta (K : KernelClass F I) :
    Nat.card {S : F →ₗ[F2] E // S.ker = K.val} = beta I E :=
  Nat.card_congr (fixedKernelEquivInjection K)
public def rankFiberEquivFixedKernel (K : KernelClass F I) :
    {S : RankFrequency F E I // rankKernel S = K} ≃
      {S : F →ₗ[F2] E // S.ker = K.val} where
  toFun S := ⟨S.val.val, congrArg Subtype.val S.property⟩
  invFun S := ⟨⟨S.val,
    (fixedKernel_finrank_eq_quotient K.val S).trans K.property⟩,
    Subtype.ext S.property⟩
  left_inv S := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv S := by
    apply Subtype.ext
    rfl
omit [FiniteDimensional F2 F] in
theorem surjective_of_kernel_class (K : KernelClass F I)
    (T : F →ₗ[F2] I) (hT : T.ker = K.val) : Function.Surjective T := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact (fixedKernel_finrank_eq_quotient K.val ⟨T, hT⟩).trans K.property
public def fullFiberEquivFixedKernel (K : KernelClass F I) :
    {T : FullFrequency F I // fullKernel T = K} ≃
      {T : F →ₗ[F2] I // T.ker = K.val} where
  toFun T := ⟨T.val.val, congrArg Subtype.val T.property⟩
  invFun T := ⟨⟨T.val, surjective_of_kernel_class K T.val T.property⟩,
    Subtype.ext T.property⟩
  left_inv T := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv T := by
    apply Subtype.ext
    rfl
theorem rankKernel_fiber_card [Fintype (F →ₗ[F2] E)]
    (K : KernelClass F I) :
    (Finset.univ.filter (fun S : RankFrequency F E I => rankKernel S = K)).card =
      beta I E := by
  calc
    _ = Fintype.card {S : RankFrequency F E I // rankKernel S = K} :=
      (Fintype.card_subtype _).symm
    _ = Nat.card {S : RankFrequency F E I // rankKernel S = K} :=
      Nat.card_eq_fintype_card.symm
    _ = Nat.card {S : F →ₗ[F2] E // S.ker = K.val} :=
      Nat.card_congr (rankFiberEquivFixedKernel K)
    _ = beta I E := natCard_fixedKernel_eq_beta K
theorem fullKernel_fiber_card [Fintype (F →ₗ[F2] I)]
    (K : KernelClass F I) :
    (Finset.univ.filter (fun T : FullFrequency F I => fullKernel T = K)).card =
      beta I I := by
  calc
    _ = Fintype.card {T : FullFrequency F I // fullKernel T = K} :=
      (Fintype.card_subtype _).symm
    _ = Nat.card {T : FullFrequency F I // fullKernel T = K} :=
      Nat.card_eq_fintype_card.symm
    _ = Nat.card {T : F →ₗ[F2] I // T.ker = K.val} :=
      Nat.card_congr (fullFiberEquivFixedKernel K)
    _ = beta I I := natCard_fixedKernel_eq_beta K
end
end UniqueGamesTheorem.Inverse.KMSKernelFiberCard
end
section
namespace UniqueGamesTheorem.Inverse.KMSKernelOrbits
noncomputable section
variable {K E F : Type 0} [DivisionRing K]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
end
end UniqueGamesTheorem.Inverse.KMSKernelOrbits
end
section
namespace UniqueGamesTheorem.Inverse.KMSMomentScalar
noncomputable section
open scoped BigOperators Classical
variable {X : Type 0} [Fintype X]
public def IsBoolean (f : X → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1
end
end UniqueGamesTheorem.Inverse.KMSMomentScalar
end
section
namespace UniqueGamesTheorem.Inverse.KMSLowLevel
noncomputable section
open KMSMomentScalar
end
end UniqueGamesTheorem.Inverse.KMSLowLevel
end
end OAI
end
-- [MOD 124] OAI.Computability.UniqueGames.Inverse.KMSAnalyticHybridEnergyImageTransportCoreLemmas
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixCharacters (linearTraceCharacter linearTraceCharacter_apply linearTracePair)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Appendix
open KMSAnalytic KMSAnalyticHybridCoordinates
variable {A U B C : Type 0}
  [AddCommGroup A] [Module F2 A] [AddCommGroup U] [Module F2 U]
  [AddCommGroup B] [Module F2 B] [AddCommGroup C] [Module F2 C]
public def imageAmbientEquiv (W D : Submodule F2 U) (h : IsCompl W D) :
    (A × (W × D)) ≃ₗ[F2] (A × U) :=
  (LinearEquiv.refl F2 A).prodCongr (imageCoordinates W D h).symm
public def imagePullback (W D : Submodule F2 U) (h : IsCompl W D)
    (f : ((A × U) →ₗ[F2] (B × C)) → ℝ)
    (X : (A × (W × D)) →ₗ[F2] (B × C)) : ℝ :=
  f (X.comp (imageAmbientEquiv (A := A) W D h).symm.toLinearMap)
public def imageTranslate (W D : Submodule F2 U) (h : IsCompl W D)
    (T : (A × U) →ₗ[F2] (B × C)) :
    (A × (W × D)) →ₗ[F2] (B × C) :=
  T.comp (imageAmbientEquiv W D h).toLinearMap
variable [FiniteDimensional F2 A] [FiniteDimensional F2 U]
  [FiniteDimensional F2 B] [FiniteDimensional F2 C]
  [Fintype ((A × U) →ₗ[F2] (B × C))] [Fintype ((B × C) →ₗ[F2] (A × U))]
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Fourier.MatrixRestrictions
open UniqueGamesTheorem.Appendix.Derivatives
open UniqueGamesTheorem.Inverse.KMSAnalytic
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
end
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
variable {E F I : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup I] [Module F2 I]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 I]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
public def smallCoeff (ι : I →ₗ[F2] E) (f : (E →ₗ[F2] F) → ℝ)
    (T : F →ₗ[F2] I) : ℝ :=
  if Function.Surjective T then linearCoeff f (ι.comp T) else 0
public def smallComponent (ι : I →ₗ[F2] E) (f : (E →ₗ[F2] F) → ℝ) :
    (I →ₗ[F2] F) → ℝ := synthesis (smallCoeff ι f)
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixCharacters
  (linearTraceCharacter linearTraceCharacter_apply linearTracePair)
open UniqueGamesTheorem.Fourier.MatrixFourier
open KMSKernelFiberCard (RankFrequency FullFrequency rankKernel fullKernel)
variable {E F I : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup I] [Module F2 I]
public abbrev SmallEmbedding (I E : Type 0) [AddCommGroup I] [Module F2 I]
    [AddCommGroup E] [Module F2 E] :=
  {ι : I →ₗ[F2] E // Function.Injective ι}
public def factorThroughSurjection (S : F →ₗ[F2] E) (T : F →ₗ[F2] I)
    (hT : Function.Surjective T) (hker : T.ker = S.ker) : I →ₗ[F2] E :=
  (T.ker.liftQ S hker.le).comp (T.quotKerEquivOfSurjective hT).symm.toLinearMap
public def factorFrequency (p : SmallEmbedding I E × FullFrequency F I) : RankFrequency F E I :=
  ⟨p.1.val.comp p.2.val, by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr p.2.property)]
    exact LinearMap.finrank_range_of_inj p.1.property⟩
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 I]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)] [Fintype (I →ₗ[F2] E)]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisInvariant
noncomputable section
open scoped BigOperators
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
variable {E F : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F]
public def frequencyChange (g : E ≃ₗ[F2] E) : (F →ₗ[F2] E) ≃ (F →ₗ[F2] E) where
  toFun S := g.toLinearMap.comp S
  invFun S := g.symm.toLinearMap.comp S
  left_inv S := by ext x; simp
  right_inv S := by ext x; simp
public def IsBasisInvariant (f : (E →ₗ[F2] F) → ℝ) : Prop :=
  ∀ (g : E ≃ₗ[F2] E) X, f (X.comp g.toLinearMap) = f X
variable [Fintype (E →ₗ[F2] F)]
public def frequencyRank (S : F →ₗ[F2] E) : ℕ := Module.finrank F2 (LinearMap.range S)
variable [Fintype (F →ₗ[F2] E)]
end
end UniqueGamesTheorem.Inverse.KMSBasisInvariant
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Inverse.KMSBasisInvariant
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Inverse.KMSBasisInvariant
variable {E : Type 0} {F B : Type 0}
  [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F]
  [AddCommGroup B] [Module F2 B]
public def HomogeneousRestrictionBound (r : ℕ) (ε : ℝ) (f : (E →ₗ[F2] F) → ℝ) : Prop :=
  ∀ (C : Type 0) [AddCommGroup C] [Module F2 C] [FiniteDimensional F2 C]
    [Fintype (E →ₗ[F2] C)],
    ∀ J : C →ₗ[F2] F, Function.Injective J →
      Module.finrank F2 F ≤ Module.finrank F2 C + r →
        (𝔼 X : E →ₗ[F2] C, f (J.comp X) ^ 2) ≤ ε
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
end OAI
end
-- [MOD 125] OAI.Computability.UniqueGames.Inverse.KMSAnalyticHybridEnergySupport
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixCharacters (linearTraceCharacter)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Fourier.MatrixRestrictions
open UniqueGamesTheorem.Appendix UniqueGamesTheorem.Appendix.Derivatives
open UniqueGamesTheorem.Inverse.KMSAnalytic
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
variable [Finite E] [Finite F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
section Product
variable {A U B C : Type 0}
  [AddCommGroup A] [Module F2 A] [AddCommGroup U] [Module F2 U]
  [AddCommGroup B] [Module F2 B] [AddCommGroup C] [Module F2 C]
  [FiniteDimensional F2 A] [FiniteDimensional F2 U]
  [FiniteDimensional F2 B] [FiniteDimensional F2 C]
variable [Finite A] [Finite U] [Finite B] [Finite C]
  [Fintype ((A × U) →ₗ[F2] (B × C))]
  [Fintype ((B × C) →ₗ[F2] (A × U))] [Fintype (B →ₗ[F2] U)]
end Product
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
end
end OAI
end
-- [MOD 126] OAI.Computability.UniqueGames.Inverse.KMSAnalyticHybridEnergyTransportSmall
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Appendix
open UniqueGamesTheorem.Inverse.KMSAnalytic
variable {E F E' F' I : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup E'] [Module F2 E'] [AddCommGroup F'] [Module F2 F']
  [AddCommGroup I] [Module F2 I]
variable [FiniteDimensional F2 F] [FiniteDimensional F2 F']
  [Fintype (E →ₗ[F2] F)] [Fintype (E' →ₗ[F2] F')]
variable [FiniteDimensional F2 I]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
  [Fintype (I →ₗ[F2] F')] [Fintype (F' →ₗ[F2] I)]
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
end
end OAI
end
-- [MOD 127] OAI.Computability.UniqueGames.Analysis.A5IndexCount
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Appendix.A5IndexCount
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
variable {V W : Type 0}
  [AddCommGroup V] [Module F2 V] [AddCommGroup W] [Module F2 W]
public def insideEquiv (A I : Submodule F2 V) (hIA : I ≤ A) :
    (I.comap A.subtype) ≃ₗ[F2] I where
  toFun i := ⟨i.val.val, i.property⟩
  invFun i := ⟨⟨i.val, hIA i.property⟩, i.property⟩
  left_inv _i := Subtype.ext (Subtype.ext rfl)
  right_inv _i := Subtype.ext rfl
  map_add' _i _j := Subtype.ext rfl
  map_smul' _c _i := Subtype.ext rfl
theorem internal_isCompl (A I A0 : Submodule F2 V) (hIA : I ≤ A)
    (hd : Disjoint A0 I) (hj : A0 ⊔ I = A) :
    IsCompl (I.comap A.subtype) (A0.comap A.subtype) := by
  have hA0 : A0 ≤ A := le_sup_left.trans hj.le
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · intro a hi h0
    exact Subtype.ext (Submodule.disjoint_def.mp hd a.val h0 hi)
  · apply eq_top_iff.mpr
    intro a _
    have ha : a.val ∈ A0 ⊔ I := by rw [hj]; exact a.property
    rcases Submodule.mem_sup.mp ha with ⟨v, hv, i, hi, hvi⟩
    refine Submodule.mem_sup.mpr ⟨⟨i, hIA hi⟩, hi, ⟨v, hA0 hv⟩, hv, ?_⟩
    apply Subtype.ext
    change i + v = a.val
    rw [add_comm]
    exact hvi
public def projectionA0 (A I A0 : Submodule F2 V) (hIA : I ≤ A)
    (hd : Disjoint A0 I) (hj : A0 ⊔ I = A) : A →ₗ[F2] I :=
  (insideEquiv A I hIA).toLinearMap.comp
    (((I.comap A.subtype).isComplEquivProj
      ⟨A0.comap A.subtype, internal_isCompl A I A0 hIA hd hj⟩).val)
public def fullRange {U L : Type 0} [AddCommGroup U] [Module F2 U]
    [AddCommGroup L] [Module F2 L] (S : U →ₗ[F2] L) (hS : S.range = ⊤) :
    L →ₗ[F2] S.range :=
  (LinearMap.id : L →ₗ[F2] L).codRestrict S.range (fun x => by rw [hS]; trivial)
theorem quotientRestriction_surjective (J B0 : Submodule F2 W) (hc : B0 ⊔ J = ⊤) :
    Function.Surjective (A4IndexCount.quotientRestriction J B0) := by
  intro z
  obtain ⟨w, rfl⟩ := J.mkQ_surjective z
  have hw : w ∈ B0 ⊔ J := by rw [hc]; trivial
  rcases Submodule.mem_sup.mp hw with ⟨b, hb, j, hj, hbj⟩
  refine ⟨⟨b, hb⟩, ?_⟩
  change J.mkQ b = J.mkQ w
  have hz : J.mkQ j = 0 := (Submodule.Quotient.mk_eq_zero J).mpr hj
  rw [← hbj, map_add, hz, add_zero]
theorem quotientRestriction_same_kernel (B J B0 : Submodule F2 W)
    (hm : B0 ⊓ J = B) :
    (A4IndexCount.quotientRestriction J B0).ker =
      (A4IndexCount.quotientRestriction B B0).ker := by
  rw [A4IndexCount.ker_quotientRestriction, A4IndexCount.ker_quotientRestriction]
  ext b
  change (b : W) ∈ J ↔ (b : W) ∈ B
  constructor
  · intro hj
    have hb : (b : W) ∈ B0 ⊓ J := ⟨b.property, hj⟩
    rwa [hm] at hb
  · intro hb
    exact (hm.symm.le.trans inf_le_right) hb
public def sectionB0 (B J B0 : Submodule F2 W)
    (hc : B0 ⊔ J = ⊤) (hm : B0 ⊓ J = B) : (W ⧸ J) →ₗ[F2] (W ⧸ B) :=
  (A4IndexCount.factorViaRange (A4IndexCount.quotientRestriction J B0)
    (A4IndexCount.quotientRestriction B B0)
    (quotientRestriction_same_kernel B J B0 hm).le).comp
      (fullRange (A4IndexCount.quotientRestriction J B0)
        (LinearMap.range_eq_top.mpr (quotientRestriction_surjective J B0 hc)))
variable [FiniteDimensional F2 V] [FiniteDimensional F2 W]
end UniqueGamesTheorem.Appendix.A5IndexCount
end
end
end OAI
end
-- [MOD 128] OAI.Computability.UniqueGames.Analysis.A5ReverseIndex
section
namespace OAI
section
namespace UniqueGamesTheorem.Appendix.A5ReverseIndex
open UniqueGamesTheorem.Integration.BinaryLinear
open scoped BigOperators
noncomputable section
open scoped Classical
variable {V W : Type 0} [AddCommGroup V] [Module F2 V]
  [AddCommGroup W] [Module F2 W]
public abbrev EarlierA (A' : Submodule F2 V) (i : ℕ) :=
  {A : Submodule F2 V // A ≤ A' ∧ Module.finrank F2 A = i}
public abbrev EarlierB (B' : Submodule F2 W) (j : ℕ) :=
  {B : Submodule F2 W // B' ≤ B ∧ Module.finrank F2 (W ⧸ B) = j}
public def frequencyEquiv (A A' : Submodule F2 V) (B' B : Submodule F2 W)
    (hA : A ≤ A') (hB : B' ≤ B) :
    (B' →ₗ[F2] (V ⧸ A')) ≃ₗ[F2]
      ((B'.comap B.subtype) →ₗ[F2] ((V ⧸ A) ⧸ A'.map A.mkQ)) :=
  LinearEquiv.arrowCongr
    (SubmoduleInterval.lowerIntervalSpaceEquiv B ⟨B', hB⟩)
    (Submodule.quotientQuotientEquivQuotient A A' hA).symm
public def relativeFrequency (A A' : Submodule F2 V) (B' B : Submodule F2 W)
    (hA : A ≤ A') (hB : B' ≤ B) (Y : B' →ₗ[F2] (V ⧸ A')) :=
  frequencyEquiv A A' B' B hA hB Y
public abbrev Ancestor (A' : Submodule F2 V) (B' : Submodule F2 W)
    (Y : B' →ₗ[F2] (V ⧸ A')) (i j : ℕ) :=
  Σ A : EarlierA A' i, Σ B : EarlierB B' j,
    AntecedentCount.Antecedent (B'.comap B.val.subtype) (A'.map A.val.mkQ)
      (relativeFrequency A.val A' B' B.val A.property.1 B.property.1 Y)
variable [FiniteDimensional F2 V] [FiniteDimensional F2 W]
variable [Finite V] [Finite W]
variable [Fintype (Submodule F2 V)] [Fintype (Submodule F2 W)]
end
end UniqueGamesTheorem.Appendix.A5ReverseIndex
end
end OAI
end
-- [MOD 129] OAI.Computability.UniqueGames.Analysis.A5FrequencyTransportLemmas
section
namespace OAI
noncomputable section
namespace UniqueGamesTheorem
namespace Appendix.A5FrequencyTransport
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Appendix.LinearIdentities
open UniqueGamesTheorem.Appendix.NaturalTransport
variable {V W : Type 0} [AddCommGroup V] [Module F2 V]
  [AddCommGroup W] [Module F2 W]
variable [FiniteDimensional F2 V] [FiniteDimensional F2 W]
  [Finite V] [Finite W]
end Appendix.A5FrequencyTransport
namespace Appendix.A5Passage
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Appendix.Derivatives
open scoped Classical

variable {E F : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F]
public abbrev OuterIndex (X : F →ₗ[F2] E) (e : Nat) :=
  HybridIndex (E := E ⧸ X.range) (F := X.ker) e
public def LiftedA (X : F →ₗ[F2] E) {e : Nat} (s : OuterIndex X e) : Submodule F2 E :=
  s.val.1.comap X.range.mkQ
public def LiftedB (X : F →ₗ[F2] E) {e : Nat} (s : OuterIndex X e) : Submodule F2 F :=
  s.val.2.map X.ker.subtype
public abbrev Pair (X : F →ₗ[F2] E) {e : Nat} (s : OuterIndex X e) :=
  OperatorPartitions.A5GeometricIndex X (LiftedA X s) (LiftedB X s)
public abbrev Passage (X : F →ₗ[F2] E) (e : Nat) :=
  Σ s : OuterIndex X e, Pair X s
variable [Finite E] [Finite F]
public instance pairFintype (X : F →ₗ[F2] E) {e : Nat} (s : OuterIndex X e) :
    Fintype (Pair X s) := by
  letI : Finite (Submodule F2 E) :=
    Finite.of_injective (fun A : Submodule F2 E => (A : Set E)) SetLike.coe_injective
  letI : Finite (Submodule F2 F) :=
    Finite.of_injective (fun B : Submodule F2 F => (B : Set F)) SetLike.coe_injective
  exact Fintype.ofFinite _
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
end Appendix.A5Passage
namespace Appendix.A5ForwardIndex
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Fourier.MatrixRestrictions (order)
open scoped BigOperators
open scoped Classical

variable {E F : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F] [Finite E] [Finite F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
public abbrev Index (d : ℕ) :=
  Σ r : A13Index.BoundedPositiveTriple (E := E) (F := F) d,
    A5Passage.Passage r.val.2.2 (d - A13Index.size r.val)
public def descendant {d : ℕ} (a : Index (E := E) (F := F) d) :
    A13Index.Triple (E := E) (F := F) :=
  ⟨a.2.2.val.1.comap a.1.val.1.mkQ, a.2.2.val.2.map a.1.val.2.1.subtype,
    NaturalTransport.dualFactor a.1.val.1 a.1.val.2.1 a.2.2.val.1 a.2.2.val.2
      (LinearIdentities.compress a.1.val.2.2 a.2.2.val.1 a.2.2.val.2)⟩
public def sourceI {d : ℕ} (a : Index (E := E) (F := F) d) : ℕ :=
  Module.finrank F2 a.1.val.1
public def sourceJ {d : ℕ} (a : Index (E := E) (F := F) d) : ℕ :=
  Module.finrank F2 (F ⧸ a.1.val.2.1)
public abbrev Fiber (d : ℕ) (r : A13Index.Triple (E := E) (F := F)) (i j : ℕ) :=
  {a : Index (E := E) (F := F) d //
    descendant a = r ∧ sourceI a = i ∧ sourceJ a = j}
variable [Fintype (Submodule F2 E)] [Fintype (Submodule F2 F)]
end Appendix.A5ForwardIndex
namespace Appendix.A5ReverseSum
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Fourier.MatrixRestrictions (order)
open Derivatives
open A5ForwardIndex
open scoped Classical

noncomputable local instance (priority := low) _ugc_li_11 {K V : Type 0} [DivisionRing K] [AddCommGroup V] [Module K V] [Finite V] : Fintype (Submodule K V) := by
  classical
  letI := Fintype.ofFinite V
  exact Fintype.ofInjective (fun S : Submodule K V => (S : Set V)) SetLike.coe_injective
variable {E F : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F] [Finite E] [Finite F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
public def actualMoment (f : (E →ₗ[F2] F) → ℝ)
    (r : A13Index.Triple (E := E) (F := F)) : ℝ :=
  𝔼 T, (𝔼 N, mapDerivative r.2.2 (hybridDerivative r.1 r.2.1 T f) N ^ 2) ^ 2
end Appendix.A5ReverseSum
namespace Appendix.A5Induction
open scoped BigOperators
open UniqueGamesTheorem.Fourier.MatrixCharacters UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Fourier.MatrixRestrictions
open UniqueGamesTheorem.Appendix.Derivatives UniqueGamesTheorem.Appendix.DerivativeDegree
open UniqueGamesTheorem.Appendix.LevelInequality (frequencyRank)
open scoped Classical

noncomputable local instance (priority := low) _ugc_li_14 {K V : Type 0} [DivisionRing K] [AddCommGroup V] [Module K V] [Finite V] : Fintype (Submodule K V) := by
  classical
  letI := Fintype.ofFinite V
  exact Fintype.ofInjective (fun S : Submodule K V => (S : Set V)) SetLike.coe_injective
variable {E : Type 0} {F : Type 0}
variable [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
variable [Finite E] [Finite F]
variable [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
public def dampedMapMoment (d : ℕ) (f : (E →ₗ[F2] F) → ℝ) : ℝ :=
  ∑ X : F →ₗ[F2] E,
    (1 / 2 : ℝ) ^ (31 * d * (frequencyRank X + 1) + 4 * d * frequencyRank X) *
      (𝔼 N, mapDerivative X f N ^ 2) ^ 2
end Appendix.A5Induction
end UniqueGamesTheorem
end
end OAI
end
-- [MOD 130] OAI.Computability.UniqueGames.Analysis.HybridCounting
section
namespace OAI
section
namespace UniqueGamesTheorem.Appendix.HybridCounting
open Module
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
variable {E F : Type 0} [AddCommGroup E] [AddCommGroup F]
  [Module F2 E] [Module F2 F] [FiniteDimensional F2 F]
variable [FiniteDimensional F2 E]
end UniqueGamesTheorem.Appendix.HybridCounting
end
end OAI
end
-- [MOD 131] OAI.Computability.UniqueGames.Inverse.KMSBasisComparisonLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparison
noncomputable section
open scoped Classical
public abbrev BasisMap (n ell : ℕ) := KMS.Ambient ell →ₗ[KMS.F2] KMS.Ambient n
public instance basisMapFinite (n ell : ℕ) : Finite (BasisMap n ell) :=
  Finite.of_injective (fun X : BasisMap n ell => (X : KMS.Ambient ell → KMS.Ambient n))
    DFunLike.coe_injective
public instance basisMapFintype (n ell : ℕ) : Fintype (BasisMap n ell) := Fintype.ofFinite _
public def InLift {n ell : ℕ} (S : Finset (KMS.Vertex n ell)) (X : BasisMap n ell) : Prop :=
  ∃ L ∈ S, LinearMap.range X = L.val
public def lift {n ell : ℕ} (S : Finset (KMS.Vertex n ell)) : Finset (BasisMap n ell) :=
  Finset.univ.filter (InLift S)
@[simp] theorem mem_lift {n ell : ℕ} (S : Finset (KMS.Vertex n ell))
    (X : BasisMap n ell) : X ∈ lift S ↔ InLift S X := by
  simp [lift]
public def liftedIndicator {n ell : ℕ} (S : Finset (KMS.Vertex n ell))
    (X : BasisMap n ell) : ℝ := if InLift S X then 1 else 0
theorem injective_of_inLift {n ell : ℕ} {S : Finset (KMS.Vertex n ell)}
    {X : BasisMap n ell} (h : InLift S X) : Function.Injective X := by
  obtain ⟨L, _, hL⟩ := h
  have hr : Module.finrank KMS.F2 (LinearMap.range X) = ell := by
    rw [hL]
    exact L.property
  have hd := X.finrank_range_add_finrank_ker
  have he : Module.finrank KMS.F2 (KMS.Ambient ell) = ell := by
    simp [KMS.Ambient]
  have hk : Module.finrank KMS.F2 (LinearMap.ker X) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)
public def rangeVertex {n ell : ℕ} (X : BasisMap n ell) (hX : Function.Injective X) :
    KMS.Vertex n ell :=
  ⟨LinearMap.range X, by
    rw [LinearMap.finrank_range_of_inj hX]
    simp [KMS.Ambient]⟩
theorem inLift_iff_rangeVertex_mem {n ell : ℕ} (S : Finset (KMS.Vertex n ell))
    (X : BasisMap n ell) (hX : Function.Injective X) :
    InLift S X ↔ rangeVertex X hX ∈ S := by
  constructor
  · rintro ⟨L, hL, hXL⟩
    have he : rangeVertex X hX = L := Subtype.ext hXL
    simpa only [he] using hL
  · intro h
    exact ⟨rangeVertex X hX, h, rfl⟩
end
end UniqueGamesTheorem.Inverse.KMSBasisComparison
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparison
noncomputable section
open scoped BigOperators Classical
section UniformFibers
variable {X Y G : Type 0}
end UniformFibers
section LinearFibers
variable {K E F : Type 0} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]
public def RangeFiber (L : Submodule K F) :=
  {X : E →ₗ[K] F // Function.Injective X ∧ LinearMap.range X = L}
public def rangeFiberEquiv (L : Submodule K F) : RangeFiber (E := E) L ≃ (E ≃ₗ[K] L) where
  toFun X := LinearEquiv.ofBijective
    (X.val.codRestrict L (fun x =>
      X.property.2.le (LinearMap.mem_range_self X.val x)))
    ⟨fun _ _ h => X.property.1 (congrArg Subtype.val h), by
      intro y
      have hy : (y : F) ∈ LinearMap.range X.val := X.property.2.ge y.property
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩⟩
  invFun e := ⟨L.subtype.comp e.toLinearMap,
    (Submodule.subtype_injective L).comp e.injective, by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact (e x).property
      · intro hy
        obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
        exact ⟨x, congrArg Subtype.val hx⟩⟩
  left_inv X := by
    apply Subtype.ext
    ext x
    rfl
  right_inv e := by
    ext x
    rfl
public def rangeFiberEquivAut {L : Submodule K F} (e : E ≃ₗ[K] L) :
    RangeFiber (E := E) L ≃ (E ≃ₗ[K] E) :=
  (rangeFiberEquiv L).trans
    { toFun := fun a => a.trans e.symm
      invFun := fun a => a.trans e
      left_inv := by intro a; ext x; simp
      right_inv := by intro a; ext x; simp }
end LinearFibers
public def vertexBasis {n ell : ℕ} (L : KMS.Vertex n ell) :
    KMS.Ambient ell ≃ₗ[KMS.F2] L.val :=
  LinearEquiv.ofFinrankEq _ _ (by simpa [KMS.Ambient] using L.property.symm)
public abbrev InjectiveBasisMap (n ell : ℕ) :=
  {X : BasisMap n ell // Function.Injective X}
public instance basisAutomorphismFinite (ell : ℕ) :
    Finite (KMS.Ambient ell ≃ₗ[KMS.F2] KMS.Ambient ell) :=
  Finite.of_injective
    (fun e : KMS.Ambient ell ≃ₗ[KMS.F2] KMS.Ambient ell =>
      (e : KMS.Ambient ell → KMS.Ambient ell)) DFunLike.coe_injective
public instance basisAutomorphismFintype (ell : ℕ) :
    Fintype (KMS.Ambient ell ≃ₗ[KMS.F2] KMS.Ambient ell) := Fintype.ofFinite _
public def injectiveRange {n ell : ℕ} (X : InjectiveBasisMap n ell) : KMS.Vertex n ell :=
  rangeVertex X.val X.property
public def injectiveRangeFiberEquiv {n ell : ℕ} (L : KMS.Vertex n ell) :
    {X : InjectiveBasisMap n ell // injectiveRange X = L} ≃
      RangeFiber (E := KMS.Ambient ell) L.val where
  toFun X := ⟨X.val.val, X.val.property, congrArg Subtype.val X.property⟩
  invFun X := ⟨⟨X.val, X.property.1⟩, Subtype.ext X.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public def liftRange {n ell : ℕ} (S : Finset (KMS.Vertex n ell))
    (X : lift S) : S :=
  ⟨rangeVertex X.val (injective_of_inLift ((mem_lift S X.val).mp X.property)),
    (inLift_iff_rangeVertex_mem S X.val _).mp ((mem_lift S X.val).mp X.property)⟩
public def liftRangeFiberEquiv {n ell : ℕ} (S : Finset (KMS.Vertex n ell)) (L : S) :
    {X : lift S // liftRange S X = L} ≃
      RangeFiber (E := KMS.Ambient ell) L.val.val where
  toFun X := ⟨X.val.val, injective_of_inLift ((mem_lift S X.val.val).mp X.val.property),
    congrArg (fun Z : S => Z.val.val) X.property⟩
  invFun X := ⟨⟨X.val, (mem_lift S X.val).mpr ⟨L.val, L.property, X.property.2⟩⟩,
    Subtype.ext (Subtype.ext X.property.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
public def liftRangeFiberAut {n ell : ℕ} (S : Finset (KMS.Vertex n ell)) (L : S) :
    {X : lift S // liftRange S X = L} ≃
      (KMS.Ambient ell ≃ₗ[KMS.F2] KMS.Ambient ell) :=
  (liftRangeFiberEquiv S L).trans (rangeFiberEquivAut (vertexBasis L.val))
end
end UniqueGamesTheorem.Inverse.KMSBasisComparison
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparison
noncomputable section
open scoped Classical
public abbrev Functional (ell : ℕ) := KMS.Ambient ell →ₗ[KMS.F2] KMS.F2
public instance functionalFinite (ell : ℕ) : Finite (Functional ell) :=
  Finite.of_injective (fun a : Functional ell => (a : KMS.Ambient ell → KMS.F2))
    DFunLike.coe_injective
public instance functionalFintype (ell : ℕ) : Fintype (Functional ell) := Fintype.ofFinite _
public def goodParameters {n ell : ℕ} (X : BasisMap n ell) :
    Finset (Functional ell × KMS.Ambient n) :=
  (Finset.univ.filter (fun a : Functional ell => a ≠ 0)) ×ˢ
    (Finset.univ.filter (fun y : KMS.Ambient n => y ∉ X.range))
end
end UniqueGamesTheorem.Inverse.KMSBasisComparison
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparison
noncomputable section
open scoped BigOperators Classical
variable {E F : Type 0}
  [AddCommGroup E] [Module (ZMod 2) E]
  [AddCommGroup F] [Module (ZMod 2) F]
  [FiniteDimensional (ZMod 2) E] [FiniteDimensional (ZMod 2) F]
public def outsideNeighborSample (X : E →ₗ[ZMod 2] F) (hX : Function.Injective X)
    (p : OutsideNeighborFactors X) : MatrixChart.GrassmannNeighbors X.range :=
  rankOneUpdateNeighbor X hX p.1.val p.1.property p.2.val p.2.property
end
end UniqueGamesTheorem.Inverse.KMSBasisComparison
end
end OAI
end
-- [MOD 132] OAI.Computability.UniqueGames.Inverse.KMSBasisComparisonNeighborsRetention
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparison
noncomputable section
open scoped BigOperators Classical
end
end UniqueGamesTheorem.Inverse.KMSBasisComparison
end
end OAI
end
-- [MOD 133] OAI.Computability.UniqueGames.Inverse.KMSBasisComparisonPseudorandomTupleMapLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom
noncomputable section
open scoped BigOperators Classical
open KMS KMSBasisComparison
variable {n q t : ℕ}
public def tupleBasis (q t : ℕ) : Module.Basis (Fin q ⊕ Fin t) F2 (Ambient (q + t)) :=
  (Pi.basisFun F2 (Fin (q + t))).reindex finSumFinEquiv.symm
public def tupleMapEquiv : ((Fin q ⊕ Fin t) → Ambient n) ≃ BasisMap n (q + t) :=
  ((tupleBasis q t).constr F2).toEquiv
public def tupleMap (x : (Fin q ⊕ Fin t) → Ambient n) : BasisMap n (q + t) :=
  (tupleBasis q t).constr F2 x
end
end UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom
end
section
namespace UniqueGamesTheorem.Inverse.KMSAffineRestriction
noncomputable section
open scoped BigOperators Classical
open KMS KMSBasisComparison KMSBasisComparisonPseudorandom
variable {n ell q t r : ℕ} {ε : ℝ}
public def affineCoordinates {E W : Type 0}
    [AddCommGroup E] [Module F2 E] [AddCommGroup W] [Module F2 W]
    (b : Module.Basis (Fin t) F2 E) (T : E →ₗ[F2] W) :
    (E →ₗ[F2] W) ≃ (Fin t → W) :=
  ((b.constr F2).toEquiv).symm.trans (Equiv.addLeft (fun i => T (b i)))
@[simp] theorem affineCoordinates_apply {E W : Type 0}
    [AddCommGroup E] [Module F2 E] [AddCommGroup W] [Module F2 W]
    (b : Module.Basis (Fin t) F2 E) (T H : E →ₗ[F2] W) (i : Fin t) :
    affineCoordinates b T H i = T (b i) + H (b i) := rfl
end
end UniqueGamesTheorem.Inverse.KMSAffineRestriction
end
section
namespace UniqueGamesTheorem.Inverse.KMSAffineRestriction
noncomputable section
open scoped BigOperators Classical
open KMS KMSBasisComparison KMSBasisComparisonPseudorandom
open UniqueGamesTheorem.Fourier.MatrixRestrictions
open KMSAffineRestrictionSplit
variable {n ell q t : ℕ}
public def complementBasis (U E0 : Submodule F2 (Ambient ell)) (hc : IsCompl U E0)
    (bU : Module.Basis (Fin q) F2 U) (b0 : Module.Basis (Fin t) F2 E0) :
    Module.Basis (Fin q ⊕ Fin t) F2 (Ambient ell) :=
  (bU.prod b0).map (Submodule.prodEquivOfIsCompl U E0 hc)
public def freeCenter (E0 : Submodule F2 (Ambient ell)) (W : Submodule F2 (Ambient n))
    (T : BasisMap n ell) (hE0 : E0 ≤ LinearMap.ker (W.mkQ.comp T)) : E0 →ₗ[F2] W :=
  (T.comp E0.subtype).codRestrict W fun x =>
    (Submodule.Quotient.mk_eq_zero W).mp (hE0 x.property)
@[simp] theorem freeCenter_coe (E0 : Submodule F2 (Ambient ell))
    (W : Submodule F2 (Ambient n)) (T : BasisMap n ell)
    (hE0 : E0 ≤ LinearMap.ker (W.mkQ.comp T)) (x : E0) :
    (freeCenter E0 W T hE0 x : Ambient n) = T x := rfl
end
end UniqueGamesTheorem.Inverse.KMSAffineRestriction
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparison
noncomputable section
open scoped BigOperators Classical
public def fullStepRetention {n ell : ℕ} (S : Finset (KMS.Vertex n ell))
    (X : BasisMap n ell) : ℝ :=
  𝔼 p : Functional ell × KMS.Ambient n,
    liftedIndicator S (rankOneUpdate X p.1 p.2)
public def liftRetention {n ell : ℕ} (S : Finset (KMS.Vertex n ell)) : ℝ :=
  𝔼 X : lift S, fullStepRetention S X.val
public def liftDensity {n ell : ℕ} (S : Finset (KMS.Vertex n ell)) : ℝ :=
  𝔼 X : BasisMap n ell, liftedIndicator S X
end
end UniqueGamesTheorem.Inverse.KMSBasisComparison
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparison
noncomputable section
open scoped Classical
open KMSBasisComparisonPseudorandom
public def LiftExpansionPrinciple : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∃ r ell₀ : ℕ, ∀ ell : ℕ, ell₀ ≤ ell →
        ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          ∀ S : Finset (KMS.Vertex n ell), S.Nonempty →
            TuplePseudorandom S r ε → liftRetention S ≤ ζ
end
end UniqueGamesTheorem.Inverse.KMSBasisComparison
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparison
noncomputable section
open scoped BigOperators Classical
public def familyLinearEquiv (n : ℕ) (ι : Type 0) [Fintype ι] :
    (ι → KMS.Ambient n) ≃ₗ[KMS.F2] ((ι → KMS.F2) →ₗ[KMS.F2] KMS.Ambient n) :=
  (Pi.basisFun KMS.F2 ι).constr KMS.F2
@[simp] theorem familyLinearEquiv_symm_apply (n : ℕ) (ι : Type 0) [Fintype ι]
    (X : (ι → KMS.F2) →ₗ[KMS.F2] KMS.Ambient n) (i : ι) :
    (familyLinearEquiv n ι).symm X i = X (Pi.basisFun KMS.F2 ι i) := rfl
public def tupleLinearEquiv (n ell : ℕ) :
    (Fin ell → KMS.Ambient n) ≃ₗ[KMS.F2] BasisMap n ell :=
  familyLinearEquiv n (Fin ell)
@[simp] theorem tupleLinearEquiv_symm_apply (n ell : ℕ)
    (X : BasisMap n ell) (i : Fin ell) :
    (tupleLinearEquiv n ell).symm X i = X (Pi.basisFun KMS.F2 (Fin ell) i) := rfl
end
end UniqueGamesTheorem.Inverse.KMSBasisComparison
end
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Fourier.MatrixRestrictions
open UniqueGamesTheorem.Appendix
open UniqueGamesTheorem.Appendix.Derivatives
open UniqueGamesTheorem.Appendix.DerivativeDegree
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Finite E] [Finite F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
end
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Inverse.KMSAnalytic
open UniqueGamesTheorem.Appendix
open UniqueGamesTheorem.Fourier.MatrixRestrictions
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
variable [Finite E] [Finite F]
end
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
end OAI
end
-- [MOD 134] OAI.Computability.UniqueGames.Inverse.KMSFourthMomentZoomInAlgebraLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
variable {E F J : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup J] [Module F2 J]
public def pointAppend (X : E →ₗ[F2] F) (a : F) : (E × F2) →ₗ[F2] F :=
  X.coprod (LinearMap.toSpanSingleton F2 F a)
@[simp] theorem pointAppend_apply (X : E →ₗ[F2] F) (a : F) (x : E) (c : F2) :
    pointAppend X a (x, c) = X x + c • a := rfl
public def pointRestrict (f : ((E × F2) →ₗ[F2] F) → ℝ) (a : F) :
    (E →ₗ[F2] F) → ℝ := fun X => f (pointAppend X a)
public def pointLift (ι : J →ₗ[F2] E) : (J × F2) →ₗ[F2] (E × F2) :=
  ι.prodMap LinearMap.id
public def pointPad (ι : J →ₗ[F2] E) : J →ₗ[F2] (E × F2) :=
  ι.prod 0
theorem ker_le_of_not_surjective_prod (T : F →ₗ[F2] J)
    (hT : Function.Surjective T) (ell : F →ₗ[F2] F2)
    (h : ¬ Function.Surjective (T.prod ell)) : T.ker ≤ ell.ker := by
  intro w hw
  change ell w = 0
  by_contra hn
  have hwT : T w = 0 := hw
  have hwell : ell w = 1 :=
    (UniqueGamesTheorem.Integration.BinaryLinear.scalar_cases (ell w)).resolve_left hn
  apply h
  rintro ⟨y, c⟩
  obtain ⟨x, hx⟩ := hT y
  refine ⟨x + (c - ell x) • w, ?_⟩
  apply Prod.ext
  · change T (x + (c - ell x) • w) = y
    simp [hx, hwT]
  · change ell (x + (c - ell x) • w) = c
    simp [hwell]
theorem not_surjective_prod_iff (T : F →ₗ[F2] J)
    (hT : Function.Surjective T) (ell : F →ₗ[F2] F2) :
    ¬ Function.Surjective (T.prod ell) ↔
      ∃! φ : J →ₗ[F2] F2, φ.comp T = ell := by
  constructor
  · intro h
    let φ := (T.ker.liftQ ell (ker_le_of_not_surjective_prod T hT ell h)).comp
      (T.quotKerEquivOfSurjective hT).symm.toLinearMap
    have hφ : φ.comp T = ell := by
      ext x
      simp [φ]
    refine ⟨φ, hφ, ?_⟩
    intro ψ hψ
    ext y
    obtain ⟨x, rfl⟩ := hT y
    exact (congrArg (fun L : F →ₗ[F2] F2 => L x) hψ).trans
      (congrArg (fun L : F →ₗ[F2] F2 => L x) hφ).symm
  · rintro ⟨φ, hφ, _⟩ hsurj
    obtain ⟨x, hx⟩ := hsurj (0, 1)
    have hTx : T x = 0 := congrArg Prod.fst hx
    have hellx : ell x = 1 := congrArg Prod.snd hx
    have he := congrArg (fun L : F →ₗ[F2] F2 => L x) hφ
    simp only [LinearMap.comp_apply, hTx, map_zero, hellx] at he
    exact zero_ne_one he
public def dependentRowEquiv (T : F →ₗ[F2] J) (hT : Function.Surjective T) :
    (J →ₗ[F2] F2) ≃ {ell : F →ₗ[F2] F2 // ¬ Function.Surjective (T.prod ell)} where
  toFun φ := ⟨φ.comp T, (not_surjective_prod_iff T hT _).mpr
    ⟨φ, rfl, fun ψ hψ => by
      ext y
      obtain ⟨x, rfl⟩ := hT y
      exact congrArg (fun L : F →ₗ[F2] F2 => L x) hψ⟩⟩
  invFun ell := Classical.choose ((not_surjective_prod_iff T hT ell.val).mp ell.property)
  left_inv φ := by
    exact (Classical.choose_spec ((not_surjective_prod_iff T hT (φ.comp T)).mp
      ((not_surjective_prod_iff T hT _).mpr
        ⟨φ, rfl, fun ψ hψ => by
          ext y
          obtain ⟨x, rfl⟩ := hT y
          exact congrArg (fun L : F →ₗ[F2] F2 => L x) hψ⟩))).2 φ rfl |>.symm
  right_inv ell := by
    apply Subtype.ext
    exact (Classical.choose_spec
      ((not_surjective_prod_iff T hT ell.val).mp ell.property)).1
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
variable [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype ((E × F2) →ₗ[F2] F)] [Fintype (F →ₗ[F2] (E × F2))]
  [Fintype (F →ₗ[F2] F2)]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
noncomputable section
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Inverse.KMSAnalytic
variable {E : Type 0} {F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
public def AffineDensityBound (r : ℕ) (ε : ℝ) (f : (E →ₗ[F2] F) → ℝ) : Prop :=
  ∀ (D : Type 0) [AddCommGroup D] [Module F2 D] [FiniteDimensional F2 D]
    (C : Type 0) [AddCommGroup C] [Module F2 C] [FiniteDimensional F2 C]
    [Fintype (D →ₗ[F2] C)],
    ∀ L : E →ₗ[F2] D, Function.Surjective L →
    ∀ J : C →ₗ[F2] F, Function.Injective J →
    ∀ T : E →ₗ[F2] F,
      Module.finrank F2 E + Module.finrank F2 F ≤
        Module.finrank F2 D + Module.finrank F2 C + r →
      (𝔼 X : D →ₗ[F2] C, f (T + J.comp (X.comp L)) ^ 2) ≤ ε
theorem AffineDensityBound.pointRestrict [FiniteDimensional F2 E]
    (r : ℕ) (ε : ℝ) (f : ((E × F2) →ₗ[F2] F) → ℝ)
    (hf : AffineDensityBound (r + 1) ε f) (a : F) :
    AffineDensityBound r ε (pointRestrict f a) := by
  intro D _ _ _ C _ _ _ _ L hL J hJ T hdim
  let L' : (E × F2) →ₗ[F2] D := L.comp (LinearMap.fst F2 E F2)
  have hL' : Function.Surjective L' := by
    intro y
    obtain ⟨x, hx⟩ := hL y
    exact ⟨(x, 0), hx⟩
  have hdim' : Module.finrank F2 (E × F2) + Module.finrank F2 F ≤
      Module.finrank F2 D + Module.finrank F2 C + (r + 1) := by
    rw [Module.finrank_prod, Module.finrank_self]
    omega
  have he (X : D →ₗ[F2] C) :
      pointAppend (T + J.comp (X.comp L)) a =
        pointAppend T a + J.comp (X.comp L') := by
    apply LinearMap.ext
    intro p
    rcases p with ⟨x, c⟩
    simp only [pointAppend_apply, LinearMap.add_apply, LinearMap.comp_apply,
      L', LinearMap.fst_apply]
    abel
  have h := hf D C L' hL' J hJ (pointAppend T a) hdim'
  simpa only [KMSAnalytic.pointRestrict, he] using h
end
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
section
namespace UniqueGamesTheorem.Inverse.KMSAffineRestriction
noncomputable section
open scoped BigOperators
open KMS KMSBasisComparison KMSBasisComparisonPseudorandom
open UniqueGamesTheorem.Fourier.MatrixRestrictions
end
end UniqueGamesTheorem.Inverse.KMSAffineRestriction
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparisonAffineDensity
noncomputable section
open scoped BigOperators Classical
open KMS KMSBasisComparison KMSBasisComparisonPseudorandom
open KMSAffineRestriction KMSAffineRestrictionSplit
open UniqueGamesTheorem.Fourier.MatrixRestrictions
variable {n ell q t r : ℕ} {ε : ℝ}
end
end UniqueGamesTheorem.Inverse.KMSBasisComparisonAffineDensity
end
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
noncomputable section
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
variable {E E' : Type 0} {F B : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup E'] [Module F2 E']
  [AddCommGroup F] [Module F2 F] [AddCommGroup B] [Module F2 B]
end
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
variable {E E' F I : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup E'] [Module F2 E']
  [AddCommGroup F] [Module F2 F] [AddCommGroup I] [Module F2 I]
variable [Fintype (E →ₗ[F2] F)] [Fintype (E' →ₗ[F2] F)]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 E']
  [FiniteDimensional F2 F] [FiniteDimensional F2 I]
  [Fintype (F →ₗ[F2] E)] [Fintype (F →ₗ[F2] E')]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
variable {E F B : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup B] [Module F2 B]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 B]
variable [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype (E →ₗ[F2] B)] [Fintype (B →ₗ[F2] E)]
end
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
end OAI
end
-- [MOD 135] OAI.Computability.UniqueGames.Inverse.KMSKernelOrbitsFourierLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.KMSKernelOrbitsFourier
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Inverse.KMSBasisInvariant
open UniqueGamesTheorem.Inverse.KMSKernelOrbits
noncomputable section
variable {E F : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [Fintype (E →ₗ[F2] F)]
end
end UniqueGamesTheorem.Inverse.KMSKernelOrbitsFourier
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
variable {E B : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup B] [Module F2 B]
public def hyperplaneExtend (z : B →ₗ[F2] E) (v : E) : (B × F2) →ₗ[F2] E :=
  z.coprod (LinearMap.toSpanSingleton F2 E v)
@[simp] theorem hyperplaneExtend_apply (z : B →ₗ[F2] E) (v : E) (b : B) (c : F2) :
    hyperplaneExtend z v (b, c) = z b + c • v := rfl
@[simp] theorem hyperplaneExtend_comp_inl (z : B →ₗ[F2] E) (v : E) :
    (hyperplaneExtend z v).comp (LinearMap.inl F2 B F2) = z :=
  LinearMap.coprod_inl _ _
@[simp] theorem hyperplaneExtend_new_coordinate (z : B →ₗ[F2] E) (v : E) :
    hyperplaneExtend z v (0, 1) = v := by simp
theorem hyperplaneExtend_recover (S : (B × F2) →ₗ[F2] E) :
    hyperplaneExtend (S.comp (LinearMap.inl F2 B F2)) (S (0, 1)) = S := by
  have h : LinearMap.toSpanSingleton F2 E (S (0, 1)) =
      S.comp (LinearMap.inr F2 B F2) := by
    ext
    simp
  rw [hyperplaneExtend, h, LinearMap.coprod_comp_inl_inr]
public def hyperplaneExtensionEquiv (z : B →ₗ[F2] E) :
    E ≃ {S : (B × F2) →ₗ[F2] E // S.comp (LinearMap.inl F2 B F2) = z} where
  toFun v := ⟨hyperplaneExtend z v, hyperplaneExtend_comp_inl z v⟩
  invFun S := S.1 (0, 1)
  left_inv v := hyperplaneExtend_new_coordinate z v
  right_inv S := by
    apply Subtype.ext
    change hyperplaneExtend z (S.1 (0, 1)) = S.1
    simpa only [S.2] using hyperplaneExtend_recover S.1
section Fourier
variable [FiniteDimensional F2 E] [Fintype (E →ₗ[F2] (B × F2))]
variable [Fintype E]
end Fourier
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
variable {E B J : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup B] [Module F2 B]
  [AddCommGroup J] [Module F2 J]
public def leftEmbedding (ι : (J × F2) →ₗ[F2] E) : J →ₗ[F2] E :=
  ι.comp (LinearMap.inl F2 J F2)
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Inverse.KMSBasisInvariant
open UniqueGamesTheorem.Inverse.KMSKernelOrbitsFourier
open UniqueGamesTheorem.Inverse.KMSKernelFiberCard (KernelClass FullFrequency RankFrequency
  fullKernel rankKernel fullKernel_surjective rankKernel_surjective
  fullKernel_fiber_card rankKernel_fiber_card)
open UniqueGamesTheorem.Inverse.KMSInjectionCount (beta)
variable {E F I : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup I] [Module F2 I]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 I]
  [Finite E] [Finite F] [Finite I]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
  [Fintype (KernelClass F I)]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixCharacters (linearTraceCharacter)
open UniqueGamesTheorem.Fourier.MatrixFourier
variable {E F I : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup I] [Module F2 I]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 I]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Appendix
open KMSAnalyticHybridCoordinates KMSAnalytic
variable {R A W D B C : Type 0} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]
  [AddCommGroup D] [Module R D] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
public abbrev Extension (z : B →ₗ[R] W) :=
  {ψ : (B × C) →ₗ[R] W // ψ.comp (LinearMap.inl R B C) = z}
public def coordinatesDataEquiv (z : B →ₗ[R] W) :
    Coordinates (A := A) (D := D) (C := C) z ≃
      ((B × C) →ₗ[R] A) × (Extension (C := C) z) × (C →ₗ[R] D) where
  toFun p := (p.alpha, ⟨p.psi, p.psi_left⟩, p.v)
  invFun p := ⟨p.1, p.2.1.val, p.2.1.property, p.2.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by rcases p with ⟨a, ⟨ψ, hψ⟩, v⟩; rfl
public def compressedFiberDataEquiv (z : B →ₗ[R] W) :
    {S : (B × C) →ₗ[R] (A × (W × D)) //
      compressBlock S = z.prod (0 : B →ₗ[R] D)} ≃
      ((B × C) →ₗ[R] A) × (Extension (C := C) z) × (C →ₗ[R] D) :=
  (compressedFiberEquiv z).trans (coordinatesDataEquiv z)
section Binary
variable [Module F2 A] [Module F2 W] [Module F2 D] [Module F2 B] [Module F2 C]
  [FiniteDimensional F2 A] [FiniteDimensional F2 W]
  [FiniteDimensional F2 D] [FiniteDimensional F2 B] [FiniteDimensional F2 C]
  [Fintype ((A × (W × D)) →ₗ[F2] (B × C))]
  [Fintype ((B × C) →ₗ[F2] (A × (W × D)))]
  [Fintype ((A × (W × C)) →ₗ[F2] (B × C))]
  [Fintype ((B × C) →ₗ[F2] (A × (W × C)))]
end Binary
end
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Appendix
section Extensions
variable {B C W : Type 0}
  [AddCommGroup B] [Module F2 B]
  [AddCommGroup C] [Module F2 C] [FiniteDimensional F2 C]
  [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
end Extensions
section Injections
variable {C D : Type 0}
  [AddCommGroup C] [Module F2 C] [FiniteDimensional F2 C]
  [AddCommGroup D] [Module F2 D] [FiniteDimensional F2 D]
end Injections
section Images
variable {U : Type 0} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
end Images
end
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Inverse.KMSBasisInvariant
variable {E F I J : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup I] [Module F2 I] [AddCommGroup J] [Module F2 J]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 I]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
public def fixedFrequencyEnergy (ι : I →ₗ[F2] E) (f : (E →ₗ[F2] F) → ℝ)
    (π : I →ₗ[F2] J) (A : F →ₗ[F2] J) : ℝ :=
  ∑ T with π.comp T = A, smallCoeff ι f T ^ 2
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
end OAI
end
-- [MOD 136] OAI.Computability.UniqueGames.Inverse.KMSAnalyticBlockFrequenciesLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
variable {B J K E : Type 0}
  [AddCommGroup B] [Module F2 B] [AddCommGroup J] [Module F2 J]
  [AddCommGroup K] [Module F2 K] [AddCommGroup E] [Module F2 E]
public def blockFrequency (z : B →ₗ[F2] J) (w : J) : (B × F2) →ₗ[F2] (J × F2) :=
  (hyperplaneExtend z w).prod (LinearMap.snd F2 B F2)
@[simp] theorem blockFrequency_apply (z : B →ₗ[F2] J) (w : J) (b : B) (c : F2) :
    blockFrequency z w (b, c) = (z b + c • w, c) := rfl
public def blockOld (T : (B × F2) →ₗ[F2] (J × F2)) : B →ₗ[F2] J :=
  ((LinearMap.fst F2 J F2).comp T).comp (LinearMap.inl F2 B F2)
public def blockNew (T : (B × F2) →ₗ[F2] (J × F2)) : J := (T (0, 1)).1
@[simp] theorem blockNew_blockFrequency (z : B →ₗ[F2] J) (w : J) :
    blockNew (blockFrequency z w) = w := by simp [blockNew]
public abbrev CompatibleBlockFrequency (π : J →ₗ[F2] K) (A : B →ₗ[F2] K) :=
  {T : (B × F2) →ₗ[F2] (J × F2) // Function.Surjective T ∧
    (π.prodMap (LinearMap.id : F2 →ₗ[F2] F2)).comp T =
      A.prodMap (LinearMap.id : F2 →ₗ[F2] F2)}
public abbrev CompatibleOldFrequency (π : J →ₗ[F2] K) (A : B →ₗ[F2] K) :=
  {z : B →ₗ[F2] J // Function.Surjective z ∧ π.comp z = A}
section Fourier
variable [FiniteDimensional F2 E] [Fintype (E →ₗ[F2] (B × F2))]
variable [FiniteDimensional F2 B] [FiniteDimensional F2 J] [Fintype J]
  [Fintype ((B × F2) →ₗ[F2] E)] [Fintype (B →ₗ[F2] J)]
  [Fintype ((J × F2) →ₗ[F2] (B × F2))]
  [Fintype ((B × F2) →ₗ[F2] (J × F2))]
end Fourier
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Inverse.KMSBasisInvariant
variable {E : Type 0} {F : Type 0} {I : Type 0} {J : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup I] [Module F2 I] [AddCommGroup J] [Module F2 J]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [FiniteDimensional F2 I] [FiniteDimensional F2 J]
  [Finite E] [Finite F] [Finite I]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
  [Fintype (KMSKernelFiberCard.KernelClass F I)]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
variable {E F F' I J : Type 0}
  [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F] [AddCommGroup F'] [Module F2 F']
  [AddCommGroup I] [Module F2 I] [AddCommGroup J] [Module F2 J]
public def codomainTransport (e : F ≃ₗ[F2] F') (f : (E →ₗ[F2] F) → ℝ) :
    (E →ₗ[F2] F') → ℝ := fun X => f (e.symm.toLinearMap.comp X)
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 F']
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype (E →ₗ[F2] F')] [Fintype (F' →ₗ[F2] E)]
variable [FiniteDimensional F2 I]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
  [Fintype (I →ₗ[F2] F')] [Fintype (F' →ₗ[F2] I)]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
variable {E B J K : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup B] [Module F2 B]
  [AddCommGroup J] [Module F2 J] [AddCommGroup K] [Module F2 K]
section Energy
variable [FiniteDimensional F2 E] [FiniteDimensional F2 B] [FiniteDimensional F2 J]
  [Fintype (E →ₗ[F2] (B × F2))] [Fintype ((B × F2) →ₗ[F2] E)]
  [Fintype (J →ₗ[F2] (B × F2))] [Fintype ((B × F2) →ₗ[F2] J)]
  [Fintype (B →ₗ[F2] J)]
end Energy
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
variable {E : Type 0} {F F' : Type 0} {I : Type 0} {J : Type 0} {J' : Type 0}
  [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F] [AddCommGroup F'] [Module F2 F']
  [AddCommGroup I] [Module F2 I]
  [AddCommGroup J] [Module F2 J] [AddCommGroup J'] [Module F2 J']
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [FiniteDimensional F2 I]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixCharacters
  (linearTraceCharacter linearTraceCharacter_apply linearTracePair)
variable {E F I I' J : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup I] [Module F2 I] [AddCommGroup I'] [Module F2 I']
  [AddCommGroup J] [Module F2 J]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [FiniteDimensional F2 I] [FiniteDimensional F2 I']
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
  [Fintype (I' →ₗ[F2] F)] [Fintype (F →ₗ[F2] I')]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
variable {E F J : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup J] [Module F2 J]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [FiniteDimensional F2 J]
  [Fintype ((E × F2) →ₗ[F2] F)]
variable [Fintype (F →ₗ[F2] F2)] [Fintype (J →ₗ[F2] F2)]
variable [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype (F →ₗ[F2] (E × F2))]
  [Fintype (J →ₗ[F2] F)] [Fintype (F →ₗ[F2] J)]
  [Fintype ((J × F2) →ₗ[F2] F)] [Fintype (F →ₗ[F2] (J × F2))]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
end OAI
end
-- [MOD 137] OAI.Computability.UniqueGames.Inverse.KMSFourthMomentMixedEnergyLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Inverse.KMSAnalytic
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
public def sliceEnergy (P : (F →ₗ[F2] E) → Prop) (f : (E →ₗ[F2] F) → ℝ) : ℝ :=
  ∑ T with P T, linearCoeff f T ^ 2
end
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
variable {A I F : Type 0}
  [AddCommGroup A] [Module F2 A]
  [AddCommGroup I] [Module F2 I]
  [AddCommGroup F] [Module F2 F]
public def partialRestrict (f : ((A × I) →ₗ[F2] F) → ℝ) (a : A →ₗ[F2] F) :
    (I →ₗ[F2] F) → ℝ := fun X => f (a.coprod X)
@[simp] theorem partialRestrict_apply
    (f : ((A × I) →ₗ[F2] F) → ℝ) (a : A →ₗ[F2] F)
    (X : I →ₗ[F2] F) : partialRestrict f a X = f (a.coprod X) := rfl
variable [FiniteDimensional F2 I] [FiniteDimensional F2 F]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
end
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Inverse.KMSAnalytic
open UniqueGamesTheorem.Inverse.KMSFourthMoment
open UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergyPhase
variable {A I F : Type 0}
  [AddCommGroup A] [Module F2 A]
  [AddCommGroup I] [Module F2 I]
  [AddCommGroup F] [Module F2 F]
variable [FiniteDimensional F2 A] [FiniteDimensional F2 I]
  [FiniteDimensional F2 F]
  [Fintype ((A × I) →ₗ[F2] F)] [Fintype (F →ₗ[F2] (A × I))]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
  [Fintype (F →ₗ[F2] A)]
end
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Appendix
open KMSAnalytic KMSAnalyticHybridCoordinates KMSAnalyticHybridEnergyPhase
open KMSFourthMoment
variable {A W D B C : Type 0}
  [AddCommGroup A] [Module F2 A] [AddCommGroup W] [Module F2 W]
  [AddCommGroup D] [Module F2 D] [AddCommGroup B] [Module F2 B]
  [AddCommGroup C] [Module F2 C]
public def primalA (T : (A × (W × D)) →ₗ[F2] (B × C)) : A →ₗ[F2] (B × C) :=
  T.comp (LinearMap.inl F2 A (W × D))
variable [Fintype ((B × C) →ₗ[F2] A)] [Fintype ((B × C) →ₗ[F2] W)]
  [Fintype (C →ₗ[F2] D)] [Fintype ((B × C) →ₗ[F2] (A × (W × D)))]
variable [FiniteDimensional F2 A] [FiniteDimensional F2 W]
  [FiniteDimensional F2 D] [FiniteDimensional F2 B] [FiniteDimensional F2 C]
  [Fintype ((A × (W × D)) →ₗ[F2] (B × C))]
  [Fintype ((A × (W × C)) →ₗ[F2] (B × C))]
  [Fintype ((B × C) →ₗ[F2] (A × (W × C)))]
  [Fintype ((W × C) →ₗ[F2] (B × C))]
  [Fintype ((B × C) →ₗ[F2] (W × C))]
end
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Inverse.KMSFourthMoment
section Slice
variable {F W C : Type 0}
  [AddCommGroup F] [Module F2 F]
  [AddCommGroup W] [Module F2 W]
  [AddCommGroup C] [Module F2 C]
  [FiniteDimensional F2 F] [FiniteDimensional F2 W] [FiniteDimensional F2 C]
  [Fintype ((W × C) →ₗ[F2] F)] [Fintype (F →ₗ[F2] (W × C))]
  [Fintype (F →ₗ[F2] W)]
end Slice
section HybridSlice
variable {B W C : Type 0}
  [AddCommGroup B] [Module F2 B]
  [AddCommGroup W] [Module F2 W]
  [AddCommGroup C] [Module F2 C]
  [FiniteDimensional F2 B] [FiniteDimensional F2 W] [FiniteDimensional F2 C]
  [Fintype ((W × C) →ₗ[F2] (B × C))]
  [Fintype ((B × C) →ₗ[F2] (W × C))]
  [Fintype ((B × C) →ₗ[F2] W)]
end HybridSlice
section Extensions
variable {R B W C M : Type 0} [Ring R]
  [AddCommGroup B] [Module R B]
  [AddCommGroup W] [Module R W]
  [AddCommGroup C] [Module R C]
  [AddCommMonoid M] [Fintype ((B × C) →ₗ[R] W)]
end Extensions
end
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Appendix
open KMSAnalytic KMSAnalyticHybridCoordinates KMSFourthMoment
variable {A W D B C : Type 0}
  [AddCommGroup A] [Module F2 A] [AddCommGroup W] [Module F2 W]
  [AddCommGroup D] [Module F2 D] [AddCommGroup B] [Module F2 B]
  [AddCommGroup C] [Module F2 C]
  [FiniteDimensional F2 A] [FiniteDimensional F2 W]
  [FiniteDimensional F2 D] [FiniteDimensional F2 B] [FiniteDimensional F2 C]
  [Fintype ((B × C) →ₗ[F2] A)] [Fintype ((B × C) →ₗ[F2] W)]
  [Fintype ((B × C) →ₗ[F2] C)]
  [Fintype (C →ₗ[F2] D)] [Fintype (C →ₗ[F2] W)] [Fintype (B →ₗ[F2] W)]
  [Fintype ((B × C) →ₗ[F2] (A × (W × D)))]
  [Fintype ((A × (W × D)) →ₗ[F2] (B × C))]
  [Fintype ((A × (W × C)) →ₗ[F2] (B × C))]
  [Fintype ((B × C) →ₗ[F2] (A × (W × C)))]
  [Fintype ((W × C) →ₗ[F2] (B × C))]
  [Fintype ((B × C) →ₗ[F2] (W × C))]
public def adaptedFiberCoefficient (z : B →ₗ[F2] W)
    (f : ((A × (W × D)) →ₗ[F2] (B × C)) → ℝ)
    (T : (A × (W × D)) →ₗ[F2] (B × C)) : ℝ :=
  ∑ S : {S : (B × C) →ₗ[F2] (A × (W × D)) //
      compressBlock S = z.prod (0 : B →ₗ[F2] D)},
    (if LinearIdentities.Hybrid S.val
        (LinearMap.range (LinearMap.inl F2 A (W × D)))
        (LinearMap.range (LinearMap.inl F2 B C)) then
      linearCoeff (rankComponent (Module.finrank F2 (A × (W × C))) f) S.val else 0) *
      (linearTraceCharacter S.val T).re
end
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Appendix
open KMSAnalyticHybridCoordinates
section LinearAlgebra
variable {R A W D B C : Type 0} [Field R]
  [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]
  [AddCommGroup D] [Module R D] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
end LinearAlgebra
section BinaryCoefficients
open UniqueGamesTheorem.Fourier.MatrixCharacters (F2)
variable {A W D B C : Type 0}
  [AddCommGroup A] [Module F2 A] [AddCommGroup W] [Module F2 W]
  [AddCommGroup D] [Module F2 D] [AddCommGroup B] [Module F2 B]
  [AddCommGroup C] [Module F2 C]
  [FiniteDimensional F2 A] [FiniteDimensional F2 W]
  [FiniteDimensional F2 D] [FiniteDimensional F2 B] [FiniteDimensional F2 C]
  [Fintype ((B × C) →ₗ[F2] (A × (W × D)))]
  [Fintype ((A × (W × D)) →ₗ[F2] (B × C))]
end BinaryCoefficients
end
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
end OAI
end
-- [MOD 138] OAI.Computability.UniqueGames.Inverse.KMSAnalyticHybridEnergyImageTransportLemmas
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixCharacters (linearTraceCharacter)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Appendix
open KMSAnalytic KMSAnalyticHybridCoordinates
variable {A U B C : Type 0}
  [AddCommGroup A] [Module F2 A] [AddCommGroup U] [Module F2 U]
  [AddCommGroup B] [Module F2 B] [AddCommGroup C] [Module F2 C]
  [FiniteDimensional F2 A] [FiniteDimensional F2 U]
  [FiniteDimensional F2 B] [FiniteDimensional F2 C]
  [Fintype ((A × U) →ₗ[F2] (B × C))] [Fintype ((B × C) →ₗ[F2] (A × U))]
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixCharacters (linearTraceCharacter)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Appendix UniqueGamesTheorem.Appendix.Derivatives
open KMSAnalytic KMSFourthMoment
local instance (priority := 2000) classicalSurjective {X Y : Type 0} :
    DecidablePred (Function.Surjective : (X → Y) → Prop) :=
  fun g => Classical.propDecidable (Function.Surjective g)
public instance mapFintype {V W : Type 0}
    [AddCommGroup V] [Module F2 V] [AddCommGroup W] [Module F2 W]
    [Fintype V] [Fintype W] : Fintype (V →ₗ[F2] W) :=
  Fintype.ofInjective (fun L : V →ₗ[F2] W => (L : V → W)) DFunLike.coe_injective
variable {A U B C : Type 0}
  [AddCommGroup A] [Module F2 A] [AddCommGroup U] [Module F2 U]
  [AddCommGroup B] [Module F2 B] [AddCommGroup C] [Module F2 C]
  [FiniteDimensional F2 A] [FiniteDimensional F2 U]
  [FiniteDimensional F2 B] [FiniteDimensional F2 C]
  [Fintype A] [Fintype U] [Fintype B] [Fintype C]
public def ProductMixedSliceBound (i : ℕ)
    (f : ((A × U) →ₗ[F2] (B × C)) → ℝ)
    (T : (A × U) →ₗ[F2] (B × C)) (L : ℝ) : Prop :=
  ∀ (W D : Submodule F2 U),
    Module.finrank F2 W = i - (Module.finrank F2 A + Module.finrank F2 C) →
    ∀ (hD : IsCompl W D)
      (κ : (A × (W × C)) →ₗ[F2] (A × (W × D))),
      Function.Injective κ →
      sliceEnergy (fun V : (B × C) →ₗ[F2] (W × C) =>
        (LinearMap.snd F2 W C).comp V = LinearMap.snd F2 B C)
        (partialRestrict (smallComponent κ (imagePullback W D hD f))
          (primalA (imageTranslate W D hD T))) ≤
        L / (2 : ℝ) ^ ((2 * Module.finrank F2 C +
          (i - (Module.finrank F2 A + Module.finrank F2 C))) *
            Module.finrank F2 (A × U))
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
end
end OAI
end
-- [MOD 139] OAI.Computability.UniqueGames.Inverse.KMSFourthMomentMixedBaseLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Inverse.KMSAnalytic
variable {A I : Type 0} [AddCommGroup A] [Module F2 A]
  [AddCommGroup I] [Module F2 I] [Subsingleton A]
variable {E F J : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup J] [Module F2 J]
  [FiniteDimensional F2 A] [FiniteDimensional F2 I]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype ((A × I) →ₗ[F2] F)] [Fintype (F →ₗ[F2] (A × I))]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
end
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Inverse.KMSAnalytic
variable {E F A I : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup A] [Module F2 A] [AddCommGroup I] [Module F2 I]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [FiniteDimensional F2 A] [FiniteDimensional F2 I]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype ((E × F2) →ₗ[F2] F)] [Fintype (F →ₗ[F2] (E × F2))]
  [Fintype ((A × I) →ₗ[F2] F)] [Fintype (F →ₗ[F2] (A × I))]
  [Fintype (((A × I) × F2) →ₗ[F2] F)]
  [Fintype (F →ₗ[F2] ((A × I) × F2))]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
  [Fintype (F →ₗ[F2] F2)] [Fintype ((A × I) →ₗ[F2] F2)]
end
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Inverse.KMSAnalytic
variable {E F I : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [AddCommGroup I] [Module F2 I]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 I]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype ((E × F2) →ₗ[F2] F)] [Fintype (F →ₗ[F2] (E × F2))]
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
  [Fintype ((I × F2) →ₗ[F2] F)] [Fintype (F →ₗ[F2] (I × F2))]
  [Fintype (F →ₗ[F2] F2)] [Fintype (I →ₗ[F2] F2)]
end
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
noncomputable section
open scoped Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Inverse.KMSAnalytic
variable {A0 A I F : Type 0}
  [AddCommGroup A0] [Module F2 A0]
  [AddCommGroup A] [Module F2 A]
  [AddCommGroup I] [Module F2 I]
  [AddCommGroup F] [Module F2 F]
public def pointShuffle (e : (A0 × F2) ≃ₗ[F2] A) :
    ((A0 × I) × F2) ≃ₗ[F2] (A × I) where
  toFun p := (e (p.1.1, p.2), p.1.2)
  invFun p := (((e.symm p.1).1, p.2), (e.symm p.1).2)
  left_inv p := by
    rcases p with ⟨⟨u, v⟩, c⟩
    simp
  right_inv p := by
    rcases p with ⟨u, v⟩
    simp
  map_add' p q := by
    apply Prod.ext
    · change e (p.1.1 + q.1.1, p.2 + q.2) =
        e (p.1.1, p.2) + e (q.1.1, q.2)
      exact map_add e (p.1.1, p.2) (q.1.1, q.2)
    · rfl
  map_smul' c p := by
    apply Prod.ext
    · change e (c • p.1.1, c • p.2) = c • e (p.1.1, p.2)
      exact map_smul e c (p.1.1, p.2)
    · rfl
@[simp] theorem pointShuffle_apply (e : (A0 × F2) ≃ₗ[F2] A)
    (u : A0) (v : I) (c : F2) :
    pointShuffle (I := I) e ((u, v), c) = (e (u, c), v) := rfl
@[simp] theorem pointShuffle_symm_apply (e : (A0 × F2) ≃ₗ[F2] A)
    (u : A) (v : I) :
    (pointShuffle (I := I) e).symm (u, v) =
      (((e.symm u).1, v), (e.symm u).2) := rfl
public def pointShuffleTransport (e : (A0 × F2) ≃ₗ[F2] A)
    (f : ((A × I) →ₗ[F2] F) → ℝ) :
    (((A0 × I) × F2) →ₗ[F2] F) → ℝ :=
  fun Y => f (Y.comp (pointShuffle e).symm.toLinearMap)
end
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Inverse.KMSAnalytic
variable {E B : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup B] [Module F2 B]
  [FiniteDimensional F2 E] [FiniteDimensional F2 B]
  [Fintype E]
  [Fintype (E →ₗ[F2] (B × F2))] [Fintype ((B × F2) →ₗ[F2] E)]
  [Fintype (E →ₗ[F2] B)] [Fintype (B →ₗ[F2] E)]
end
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Inverse.KMSBasisInvariant
open UniqueGamesTheorem.Inverse.KMSFourthMoment
variable {E B : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup B] [Module F2 B]
  [FiniteDimensional F2 E] [FiniteDimensional F2 B]
  [Fintype E]
  [Fintype (E →ₗ[F2] (B × F2))] [Fintype ((B × F2) →ₗ[F2] E)]
  [Fintype (E →ₗ[F2] B)] [Fintype (B →ₗ[F2] E)]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Inverse.KMSBasisInvariant
variable {E B J K : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup B] [Module F2 B]
  [AddCommGroup J] [Module F2 J] [AddCommGroup K] [Module F2 K]
  [FiniteDimensional F2 E] [FiniteDimensional F2 B] [FiniteDimensional F2 J]
  [Fintype E] [Fintype J]
  [Fintype (E →ₗ[F2] (B × F2))] [Fintype ((B × F2) →ₗ[F2] E)]
  [Fintype (E →ₗ[F2] B)] [Fintype (B →ₗ[F2] E)]
  [Fintype (J →ₗ[F2] (B × F2))] [Fintype ((B × F2) →ₗ[F2] J)]
  [Fintype (J →ₗ[F2] B)] [Fintype (B →ₗ[F2] J)]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Inverse.KMSBasisInvariant
variable {E B J K : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup B] [Module F2 B]
  [AddCommGroup J] [Module F2 J] [AddCommGroup K] [Module F2 K]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 B] [FiniteDimensional F2 J]
  [Fintype E] [Fintype J]
  [Fintype (E →ₗ[F2] (B × F2))] [Fintype ((B × F2) →ₗ[F2] E)]
  [Fintype (E →ₗ[F2] B)] [Fintype (B →ₗ[F2] E)]
  [Fintype (J →ₗ[F2] (B × F2))] [Fintype ((B × F2) →ₗ[F2] J)]
  [Fintype (J →ₗ[F2] B)] [Fintype (B →ₗ[F2] J)]
  [Fintype ((J × F2) →ₗ[F2] (B × F2))]
  [Fintype ((B × F2) →ₗ[F2] (J × F2))]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Inverse.KMSBasisInvariant
variable {E B J K : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup B] [Module F2 B]
  [AddCommGroup J] [Module F2 J] [AddCommGroup K] [Module F2 K]
  [FiniteDimensional F2 E] [FiniteDimensional F2 B]
  [FiniteDimensional F2 J] [FiniteDimensional F2 K]
  [Fintype E] [Fintype J]
  [Fintype (E →ₗ[F2] (B × F2))] [Fintype ((B × F2) →ₗ[F2] E)]
  [Fintype (E →ₗ[F2] B)] [Fintype (B →ₗ[F2] E)]
  [Fintype (J →ₗ[F2] (B × F2))] [Fintype ((B × F2) →ₗ[F2] J)]
  [Fintype (J →ₗ[F2] B)] [Fintype (B →ₗ[F2] J)]
  [Fintype ((J × F2) →ₗ[F2] (B × F2))]
  [Fintype ((B × F2) →ₗ[F2] (J × F2))]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
end OAI
end
-- [MOD 140] OAI.Computability.UniqueGames.Inverse.KMSAnalyticCharacterInduction
section
namespace OAI
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Inverse.KMSBasisInvariant
public instance mapFintype {V : Type 0} {W : Type 0}
    [AddCommGroup V] [Module F2 V] [AddCommGroup W] [Module F2 W]
    [Fintype V] [Fintype W] : Fintype (V →ₗ[F2] W) :=
  Fintype.ofInjective (fun L : V →ₗ[F2] W => (L : V → W)) DFunLike.coe_injective
variable {E : Type 0} [AddCommGroup E] [Module F2 E]
  [FiniteDimensional F2 E] [Fintype E]
end
end UniqueGamesTheorem.Inverse.KMSAnalytic
end OAI
end
-- [MOD 141] OAI.Computability.UniqueGames.Inverse.KMSAnalyticHybridEnergyTransportSmallMixed
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Appendix
open UniqueGamesTheorem.Inverse.KMSAnalytic
open UniqueGamesTheorem.Inverse.KMSFourthMoment
variable {A I J F F' : Type 0}
  [AddCommGroup A] [Module F2 A] [AddCommGroup I] [Module F2 I]
  [AddCommGroup J] [Module F2 J] [AddCommGroup F] [Module F2 F]
  [AddCommGroup F'] [Module F2 F']
variable [FiniteDimensional F2 I] [FiniteDimensional F2 F] [FiniteDimensional F2 F']
  [Fintype (I →ₗ[F2] F)] [Fintype (F →ₗ[F2] I)]
  [Fintype (I →ₗ[F2] F')] [Fintype (F' →ₗ[F2] I)]
variable {E E' : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup E'] [Module F2 E']
  [FiniteDimensional F2 E] [FiniteDimensional F2 E'] [FiniteDimensional F2 A]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype (E' →ₗ[F2] F')] [Fintype (F' →ₗ[F2] E')]
  [Fintype ((A × I) →ₗ[F2] F)] [Fintype (F →ₗ[F2] (A × I))]
  [Fintype ((A × I) →ₗ[F2] F')] [Fintype (F' →ₗ[F2] (A × I))]
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
end
end OAI
end
-- [MOD 142] OAI.Computability.UniqueGames.Inverse.KMSLowLevelLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.KMSLowLevel
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Fourier.MatrixNoise
open UniqueGamesTheorem.Decoder.PositiveMultiplier
open UniqueGamesTheorem.Inverse.KMSAnalytic
open UniqueGamesTheorem.Inverse.KMSMomentScalar
section FiniteCutoff
variable {I : Type 0} [Fintype I]
end FiniteCutoff
section ActualFourier
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype F] [Fintype (E →ₗ[F2] F2)]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
end ActualFourier
end
end UniqueGamesTheorem.Inverse.KMSLowLevel
end
section
namespace UniqueGamesTheorem.Inverse.KMSLowLevel
noncomputable section
open scoped BigOperators Classical
open KMSMomentScalar KMSAnalytic
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
section ActualFourier
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype F] [Fintype (E →ₗ[F2] F2)]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
end ActualFourier
end
end UniqueGamesTheorem.Inverse.KMSLowLevel
end
section
namespace UniqueGamesTheorem.Inverse.KMSMomentToExpansion
noncomputable section
open scoped BigOperators Classical
open KMS KMSBasisComparison KMSBasisComparisonPseudorandom
open KMSMomentScalar KMSAnalytic KMSLowLevel
end
end UniqueGamesTheorem.Inverse.KMSMomentToExpansion
end
section
namespace UniqueGamesTheorem.Inverse.KMSPointComplement
noncomputable section
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open KMSAnalytic (pointLift)
variable {E I : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup I] [Module F2 I]
end
end UniqueGamesTheorem.Inverse.KMSPointComplement
end
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
noncomputable section
open scoped Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Inverse.KMSAnalytic
variable {E E0 F A A0 I : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup E0] [Module F2 E0]
  [AddCommGroup F] [Module F2 F] [AddCommGroup A] [Module F2 A]
  [AddCommGroup A0] [Module F2 A0] [AddCommGroup I] [Module F2 I]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 E0]
  [FiniteDimensional F2 F] [FiniteDimensional F2 A]
  [FiniteDimensional F2 A0] [FiniteDimensional F2 I]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
  [Fintype ((E0 × F2) →ₗ[F2] F)] [Fintype (F →ₗ[F2] (E0 × F2))]
  [Fintype ((A × I) →ₗ[F2] F)] [Fintype (F →ₗ[F2] (A × I))]
  [Fintype (((A0 × I) × F2) →ₗ[F2] F)]
  [Fintype (F →ₗ[F2] ((A0 × I) × F2))]
end
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Inverse.KMSAnalytic
variable {F : Type 0} {I J : Type 0}
  [AddCommGroup F] [Module F2 F] [AddCommGroup I] [Module F2 I]
  [AddCommGroup J] [Module F2 J]
  [FiniteDimensional F2 F] [FiniteDimensional F2 I] [FiniteDimensional F2 J]
  [Fintype F] [Fintype I] [Fintype J]
end
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
section
namespace UniqueGamesTheorem.Inverse.KMSFourthMoment
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Inverse.KMSAnalytic

variable {E A I J : Type 0} {F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup A] [Module F2 A]
  [AddCommGroup I] [Module F2 I] [AddCommGroup J] [Module F2 J]
  [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 A]
  [FiniteDimensional F2 I] [FiniteDimensional F2 J] [FiniteDimensional F2 F]
  [Fintype E] [Fintype A] [Fintype I] [Fintype J] [Fintype F]
public def mixedRankConstant (R : ℕ) : ℝ := (2 : ℝ) ^ (4 * R * R) * mixedStepFactor R ^ R
end
end UniqueGamesTheorem.Inverse.KMSFourthMoment
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Inverse.KMSAnalytic
open UniqueGamesTheorem.Inverse.KMSFourthMoment
public def mixedMapFintype {V W : Type 0}
    [AddCommGroup V] [Module F2 V] [AddCommGroup W] [Module F2 W]
    [Fintype V] [Fintype W] : Fintype (V →ₗ[F2] W) :=
  Fintype.ofInjective (fun L : V →ₗ[F2] W => (L : V → W)) DFunLike.coe_injective

variable {E : Type 0} {F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype E] [Fintype F]
public def UniformMixedBound (r : ℕ) (L : ℝ) (f : (E →ₗ[F2] F) → ℝ) : Prop :=
  ∀ (A I J : Type 0)
    [AddCommGroup A] [Module F2 A] [FiniteDimensional F2 A] [Fintype A]
    [AddCommGroup I] [Module F2 I] [FiniteDimensional F2 I] [Fintype I]
    [AddCommGroup J] [Module F2 J] [FiniteDimensional F2 J] [Fintype J],
    ∀ (ι : (A × I) →ₗ[F2] E), Function.Injective ι →
    ∀ (a : A →ₗ[F2] F) (π : I →ₗ[F2] J), Function.Surjective π →
    ∀ (ν : F →ₗ[F2] J), Module.finrank F2 A + Module.finrank F2 I ≤ r →
      (2 : ℝ) ^ ((Module.finrank F2 I + Module.finrank F2 J) * Module.finrank F2 E) *
        sliceEnergy (fun T => π.comp T = ν)
          (partialRestrict (smallComponent ι f) a) ≤ L
section Transport
variable {E' : Type 0} {F' : Type 0}
  [AddCommGroup E'] [Module F2 E'] [AddCommGroup F'] [Module F2 F']
  [FiniteDimensional F2 E'] [FiniteDimensional F2 F']
  [Fintype E'] [Fintype F']
end Transport
end
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
end OAI
end
-- [MOD 143] OAI.Computability.UniqueGames.Inverse.KMSAnalyticHybridEnergyLemmas
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Appendix UniqueGamesTheorem.Appendix.Derivatives
open UniqueGamesTheorem.Fourier.MatrixRestrictions
open KMSAnalytic KMSFourthMoment

section Product
variable {A U B C : Type 0}
  [AddCommGroup A] [Module F2 A] [AddCommGroup U] [Module F2 U]
  [AddCommGroup B] [Module F2 B] [AddCommGroup C] [Module F2 C]
  [FiniteDimensional F2 A] [FiniteDimensional F2 U]
  [FiniteDimensional F2 B] [FiniteDimensional F2 C]
  [Fintype A] [Fintype U] [Fintype B] [Fintype C]
end Product
section General
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype E] [Fintype F]
end General
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Appendix.Derivatives
open KMSAnalytic KMSFourthMoment

variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype E] [Fintype F]
end
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
section
namespace UniqueGamesTheorem.Inverse.KMSMomentConstants
noncomputable section
open KMSFourthMoment
end
end UniqueGamesTheorem.Inverse.KMSMomentConstants
end
section
namespace UniqueGamesTheorem.Inverse.KMSMomentTheorem
noncomputable section
open scoped BigOperators Classical
open KMS KMSBasisComparison KMSBasisComparisonPseudorandom
open KMSAnalytic KMSFourthMoment KMSMomentConstants
end
end UniqueGamesTheorem.Inverse.KMSMomentTheorem
end
section
namespace UniqueGamesTheorem.Inverse.KMSExpansion
noncomputable section
end
end UniqueGamesTheorem.Inverse.KMSExpansion
end
section
namespace UniqueGamesTheorem.Inverse.RowErasureColumnMass
noncomputable section
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Decoder.AdviceFibers
open UniqueGamesTheorem.Inverse.RowErasureSliceQuotient
variable {E K R : Type 0}
  [AddCommGroup E] [Module F2 E] [FiniteDimensional F2 E]
  [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
  [AddCommGroup R] [Module F2 R]
end
end UniqueGamesTheorem.Inverse.RowErasureColumnMass
end
section
namespace UniqueGamesTheorem.Inverse.RowErasureDescriptionColumnMass
noncomputable section
open UniqueGamesTheorem.Inverse.Shortcode
open UniqueGamesTheorem.Inverse.RowErasureDescriptions
open UniqueGamesTheorem.Inverse.RowErasureMatrix
open scoped BigOperators Classical
end
end UniqueGamesTheorem.Inverse.RowErasureDescriptionColumnMass
end
section
namespace UniqueGamesTheorem.Inverse.RowErasure
noncomputable section
open scoped BigOperators
variable {X Y A S D : Type 0}
end
end UniqueGamesTheorem.Inverse.RowErasure
namespace UniqueGamesTheorem.Inverse.RowErasureMatrix
noncomputable section
open UniqueGamesTheorem.Inverse.Shortcode
open UniqueGamesTheorem.Inverse.RowErasure
open UniqueGamesTheorem.Inverse.RowErasureDescriptions
open UniqueGamesTheorem.Inverse.RowErasureDescriptionColumnMass
open scoped BigOperators
variable {ell m r : ℕ}
public def selectedEventMass (r : ℕ) (f : Mat ell m → Vector ell) (α : ℝ) : ℝ :=
  𝔼 A : RowMap ell r, uniformMass ((family ell m r).selectedEvent f α A)
public def selectedMatchMass (r : ℕ) (f : Mat ell m → Vector ell) (α : ℝ) : ℝ :=
  𝔼 A : RowMap ell r, uniformMass ((family ell m r).selectedMatch f α A)
end
end UniqueGamesTheorem.Inverse.RowErasureMatrix
end
end OAI
end
-- [MOD 144] OAI.Computability.UniqueGames.Decoding.ActualSpectralLemmas
section
namespace OAI
section
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction UniqueGamesTheorem.Reduction.ActualSource
open UniqueGamesTheorem.Fourier.MatrixNoise
namespace UniqueGamesTheorem.Decoder.ActualSpectral
open TableKeysGame PositiveMultiplier NoiseSampler SurrogateFibers
local instance homFintype {D F : Type 0}
    [AddCommGroup D] [Module F2 D] [AddCommGroup F] [Module F2 F]
    [Fintype D] [Fintype F] : Fintype (D →ₗ[F2] F) :=
  Fintype.ofInjective (fun M : D →ₗ[F2] F => (M : D → F)) DFunLike.coe_injective
public def eta (r : Nat) : ℝ := ((2 : ℝ) ^ r)⁻¹ / 16
end UniqueGamesTheorem.Decoder.ActualSpectral
end
end
section
namespace UniqueGamesTheorem.Decoder.ActualGoodRows
open Integration.BinaryLinear Reduction ActualSource
open Inverse Inverse.RowErasure
open Inverse.Shortcode (Mat HasAffineSlice)
open scoped BigOperators Classical
noncomputable section
local instance homFintype {D F : Type 0}
    [AddCommGroup D] [Module F2 D] [AddCommGroup F] [Module F2 F]
    [Fintype D] [Fintype F] : Fintype (D →ₗ[F2] F) :=
  Fintype.ofInjective (fun M : D →ₗ[F2] F => (M : D → F)) DFunLike.coe_injective
public def table (S : Source) (k s d : ℕ)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (U : ActualGame.Question S k) (T : ActualHomogeneous.E k →ₗ[F2] Vector d)
    (M : Mat s (1 + 2 * k)) : Vector s :=
  TableKeysGame.unfolded S k s d labeling
    (U, ((MatrixCoordinates.mapEquiv k s).symm M).prod T)
public def adviceMass (S : Source) (k s d r : ℕ)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s)) (α : ℝ) : ℝ :=
  𝔼 U : ActualGame.Question S k,
    𝔼 T : ActualHomogeneous.E k →ₗ[F2] Vector d,
      RowErasure.adviceMass
        ((RowErasureMatrix.family s (1 + 2 * k) r).goodAt (table S k s d labeling U T) α)
public def goodRowMass (rstar s r : ℕ) : ℝ :=
  10 * ActualSpectral.eta rstar ^ 2 / (2 : ℝ) ^ (s * r)
end
end UniqueGamesTheorem.Decoder.ActualGoodRows
end
section
namespace UniqueGamesTheorem.Decoder.ActualEvents
open Integration.BinaryLinear Reduction ActualSource Foundations.Games
open Inverse Inverse.RowErasure
open Inverse.Shortcode (Mat)
open scoped BigOperators Classical
noncomputable section
local instance homFintype {D F : Type 0}
    [AddCommGroup D] [Module F2 D] [AddCommGroup F] [Module F2 F]
    [Fintype D] [Fintype F] : Fintype (D →ₗ[F2] F) :=
  Fintype.ofInjective (fun M : D →ₗ[F2] F => (M : D → F)) DFunLike.coe_injective
public abbrev Context (S : Source) (k d : ℕ) :=
  ActualGame.Question S k × (ActualHomogeneous.E k →ₗ[F2] Vector d)
public abbrev Sample (S : Source) (k s d r : ℕ) :=
  Context S k d × (RowErasureDescriptions.RowMap s r × Mat s (1 + 2 * k))
public abbrev FullTableSample (S : Source) (k s d r : ℕ) :=
  (ActualGame.Question S k × (Alphabet s →ₗ[F2] Vector r)) × ActualGame.Map k s d
public def fullTableEquiv (S : Source) (k s d r : ℕ) :
    FullTableSample S k s d r ≃ Sample S k s d r where
  toFun p := ((p.1.1, (LinearMap.snd F2 (Alphabet s) (Vector d)).comp p.2),
    (LinearMap.toMatrix' p.1.2,
      MatrixCoordinates.mapEquiv k s ((LinearMap.fst F2 (Alphabet s) (Vector d)).comp p.2)))
  invFun q := ((q.1.1, Matrix.toLin' q.2.1),
    ((MatrixCoordinates.mapEquiv k s).symm q.2.2).prod q.1.2)
  left_inv p := by
    rcases p with ⟨⟨U, A⟩, P⟩
    apply Prod.ext
    · simp
    · apply LinearMap.ext
      intro x
      simp only [LinearEquiv.symm_apply_apply, LinearMap.prod_apply]
      rfl
  right_inv q := by
    rcases q with ⟨⟨U, T⟩, A, M⟩
    apply Prod.ext
    · apply Prod.ext rfl
      apply LinearMap.ext
      intro x
      rfl
    · apply Prod.ext
      · exact LinearMap.toMatrix'_toLin' A
      · change MatrixCoordinates.mapEquiv k s
          ((LinearMap.fst F2 (Alphabet s) (Vector d)).comp
            (((MatrixCoordinates.mapEquiv k s).symm M).prod T)) = M
        have hf : (LinearMap.fst F2 (Alphabet s) (Vector d)).comp
            (((MatrixCoordinates.mapEquiv k s).symm M).prod T) =
              (MatrixCoordinates.mapEquiv k s).symm M := by
          apply LinearMap.ext
          intro x
          rfl
        rw [hf, LinearEquiv.apply_symm_apply]
public def unrestricted (S : Source) (k s d r : ℕ) : FiniteDistribution (Sample S k s d r) :=
  FiniteDistribution.uniform _
public def sliceEvent (S : Source) (k s d r : ℕ)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (α : ℝ) (p : Sample S k s d r) : Bool :=
  decide ((RowErasureMatrix.family s (1 + 2 * k) r).selectedEvent
    (ActualGoodRows.table S k s d labeling p.1.1 p.1.2) α p.2.1 p.2.2)
public def targetHit (S : Source) (k s d r : ℕ)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (α : ℝ) (p : Sample S k s d r) : Bool :=
  decide ((RowErasureMatrix.family s (1 + 2 * k) r).selectedMatch
    (ActualGoodRows.table S k s d labeling p.1.1 p.1.2) α p.2.1 p.2.2)
end
end UniqueGamesTheorem.Decoder.ActualEvents
end
section
namespace UniqueGamesTheorem.Decoder.MatrixGapChoice
open Integration.BinaryLinear Reduction ActualSource
open Inverse.Shortcode (Mat HasAffineSlice InversePrinciple equalityAcceptance)
noncomputable section
public structure InverseParameters (rstar : ℕ) where
  α : ℝ
  positive : 0 < α
  bounded : α ≤ 1
  r : ℕ
  s : ℕ
  s_large : rstar ≤ s
  r_small : r < s
  trivial_small : 1 / (2 : ℝ) ^ (s - r) < α / 8
  tupleThreshold : ℕ
  inverse : ∀ k : ℕ, tupleThreshold ≤ k →
    ∀ f : Mat s (1 + 2 * k) → Vector s,
      ActualSpectral.eta rstar ≤ equalityAcceptance f → HasAffineSlice f α r
  advice : ∀ k : ℕ, tupleThreshold ≤ k →
    ∀ (S : Source) (d : ℕ) (g : SplitGadget s d)
      (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s)),
      (∀ L : Ambient s d →ₗ[F2] ActualHomogeneous.E k,
        rstar ≤ Module.finrank F2 (L.comp (alphabetEmbedding s d)).range →
        Integration.SplitGadget.kernelProbability g L ≤ 7 / 8) →
      (99 : ℚ) / 100 ≤ TableKeysGame.acceptanceProbability S k g labeling →
      ActualGoodRows.goodRowMass rstar s r ≤ ActualGoodRows.adviceMass S k s d r labeling α
end
end UniqueGamesTheorem.Decoder.MatrixGapChoice
end
end OAI
end
-- [MOD 145] OAI.Computability.UniqueGames.Decoding.VisiblePoliciesLemmas
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Decoder.VisiblePolicies
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction
open UniqueGamesTheorem.Soundness
open UniqueGamesTheorem.Foundations.Games
open ActualSource PrivateStrategy
open scoped BigOperators Classical
open scoped Classical
noncomputable local instance (priority := low) _ugc_li_19 {α : Type 0} [Finite α] : Fintype α := Fintype.ofFinite α
local instance homFintype {D F : Type 0}
    [AddCommGroup D] [Module F2 D] [AddCommGroup F] [Module F2 F]
    [Fintype D] [Fintype F] : Fintype (D →ₗ[F2] F) :=
  Fintype.ofInjective (fun M : D →ₗ[F2] F => (M : D → F)) DFunLike.coe_injective
public structure ResponseWitness (k : ℕ) where
  columns : Submodule F2 (ActualHomogeneous.E k)
  coefficient : ActualHomogeneous.E k
  firstBit : ActualHomogeneous.tau coefficient = 1
public def defaultWitness (k : ℕ) : ResponseWitness k :=
  ⟨⊥, ActualHomogeneous.hBasis k, ActualHomogeneous.tau_hBasis⟩
variable {k s d : ℕ} {R : Type} [AddCommGroup R] [Module F2 R]
public abbrev LeftInput (S : Source) (k s d : ℕ) (R : Type)
    [AddCommGroup R] [Module F2 R] :=
  AdviceExperiment.FullAdvice k (Fin S.occurrences) (Alphabet s) (Vector d) R
public abbrev RightInput (S : Source) (J : Finset (Fin k)) (s d : ℕ) (R : Type)
    [AddCommGroup R] [Module F2 R] :=
  AdviceExperiment.ProjectedAdvice (K := Alphabet s) (W := Vector d) (R := R)
    (ActualGame.names S) J
public def chosenWitness {S : Source}
    (good : LeftInput S k s d R → ResponseWitness k → Prop)
    (q : LeftInput S k s d R) : ResponseWitness k :=
  if h : ∃ w, good q w then Classical.choose h else defaultWitness k
public def leftPolicy {S : Source}
    (good : LeftInput S k s d R → ResponseWitness k → Prop)
    (q : LeftInput S k s d R) :
    FiniteDistribution (ActualAnswer (ActualHomogeneous.tau (dimension := k))) :=
  let w := chosenWitness good q
  candidateLaw w.columns w.coefficient ActualHomogeneous.tau w.firstBit
public def pointLaw {X : Type 0} [Fintype X] (x : X) : FiniteDistribution X where
  weight y := if y = x then 1 else 0
  nonnegative y := by split <;> norm_num
  normalized := by simp
public def rightPolicy (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (J : Finset (Fin k)) (q : RightInput S J s d R) :
    FiniteDistribution (ActualAnswer (TableKeys.visibleTau J)) :=
  if h : ∃ M : RawPartnerTarget.RawPoint J →ₗ[F2] Alphabet s,
      q.rowMap.comp M = q.rows then
    privateLaw
      (TableKeysPrivateRow.rowAnswer S labeling J q.question q.rowMap ⟨q.rows, h⟩ q.complement)
      q.rowMap.ker.subtype (TableKeys.visibleTau J) (TransferredDecoding.visibleFallback J)
  else pointLaw (TransferredDecoding.visibleFallback J)
public def observedAgreement (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (good : LeftInput S k s d R → ResponseWitness k → Prop)
    (draw : AdviceExperiment.Draw k (Fin S.occurrences) (Alphabet s) (Vector d) R) : ℝ :=
  ((leftPolicy good (AdviceExperiment.leftObservation (ActualGame.rhs S) draw)).product
    (rightPolicy S labeling draw.singletons
      (AdviceExperiment.rightObservation (ActualGame.names S) draw).2)).probability
    (fun answers => decide
      (AdviceExperiment.projection (ActualGame.rhs S) draw answers.1.1 = answers.2.1))
end UniqueGamesTheorem.Decoder.VisiblePolicies
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Decoder.SelectedPolicies
open UniqueGamesTheorem.Integration.BinaryLinear UniqueGamesTheorem.Reduction
open UniqueGamesTheorem.Inverse
open ActualSource VisiblePolicies MatrixCoordinates
open scoped BigOperators Classical
open scoped Classical
variable {k s d r : ℕ}
public def matrixTable (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (occ : ActualGame.Question S k)
    (T : ActualHomogeneous.E k →ₗ[F2] Vector d)
    (M : Shortcode.Mat s (1 + 2 * k)) : Alphabet s :=
  TableKeysGame.unfolded S k s d labeling
    (occ, ((mapEquiv k s).symm M).prod T)
public def fullTable (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (q : LeftInput S k s d (Vector r)) : Shortcode.Mat s (1 + 2 * k) → Alphabet s :=
  matrixTable S labeling q.occurrences q.complement
theorem matrixTable_fold (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (occ : ActualGame.Question S k)
    (T : ActualHomogeneous.E k →ₗ[F2] Vector d)
    (h : Alphabet s) (M : Shortcode.Mat s (1 + 2 * k)) :
    matrixTable S labeling occ T
        (M + Shortcode.rankOne h (Shortcode.functionalRow (coordinateTau k))) =
      matrixTable S labeling occ T M + h := by
  unfold matrixTable
  rw [mapEquiv_symm_firstBit_shift]
  have hprod : (((mapEquiv k s).symm M + ActualHomogeneous.tau.smulRight h).prod T) =
      ((mapEquiv k s).symm M).prod T +
        ActualHomogeneous.tau.smulRight (h, (0 : Vector d)) := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · rfl
    · simp
  rw [hprod]
  exact TableKeysGame.unfolded_equivariant S k s d labeling
    (occ, ((mapEquiv k s).symm M).prod T) h
public def GoodAdvice (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (α : ℝ) (q : LeftInput S k s d (Vector r)) : Prop :=
  (RowErasureMatrix.family s (1 + 2 * k) r).GoodAdvice (fullTable S labeling q) α
    (LinearMap.toMatrix' q.rowMap) (mapEquiv k r q.rows)
public def normalizedDescription (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (α : ℝ) (hα : 0 < α) (hsmall : 1 / (2 : ℝ) ^ (s - r) < α / 8)
    (q : LeftInput S k s d (Vector r)) (hgood : GoodAdvice S labeling α q) :
    RowErasureDescriptions.Description s (1 + 2 * k) r :=
  RowErasureMatrix.normalizedChosenDescription (fullTable S labeling q) α
    (LinearMap.toMatrix' q.rowMap) (mapEquiv k r q.rows) hgood (coordinateTau k)
    (matrixTable_fold S labeling q.occurrences q.complement) hα hsmall
theorem normalizedDescription_spec (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (α : ℝ) (hα : 0 < α) (hsmall : 1 / (2 : ℝ) ^ (s - r) < α / 8)
    (q : LeftInput S k s d (Vector r)) (hgood : GoodAdvice S labeling α q) :
    let F := RowErasureMatrix.family s (1 + 2 * k) r
    let D := normalizedDescription S labeling α hα hsmall q hgood
    let D₀ := F.chosenDescription (fullTable S labeling q) α
      (LinearMap.toMatrix' q.rowMap) (mapEquiv k r q.rows) hgood
    F.rowMap D = LinearMap.toMatrix' q.rowMap ∧
      F.rowValue D = mapEquiv k r q.rows ∧
      (F.points D).Nonempty ∧
      α / 2 ≤ F.agreement (fullTable S labeling q) D ∧
      coordinateTau k D.coefficient = 1 ∧
      D.toSlice = D₀.toSlice ∧
      F.agreement (fullTable S labeling q) D = F.agreement (fullTable S labeling q) D₀ ∧
      ∀ M, M ∈ F.points D₀ → F.target D M = F.target D₀ M :=
  RowErasureMatrix.normalizedChosenDescription_spec (fullTable S labeling q) α
    (LinearMap.toMatrix' q.rowMap) (mapEquiv k r q.rows) hgood (coordinateTau k)
    (matrixTable_fold S labeling q.occurrences q.complement) hα hsmall
public def normalizedResponse (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (α : ℝ) (hα : 0 < α) (hsmall : 1 / (2 : ℝ) ^ (s - r) < α / 8)
    (q : LeftInput S k s d (Vector r)) (hgood : GoodAdvice S labeling α q) :
    ResponseWitness k where
  columns := (normalizedDescription S labeling α hα hsmall q hgood).toSlice.columnSpan.map
    (domainCoordinates k).symm.toLinearMap
  coefficient := (domainCoordinates k).symm
    (normalizedDescription S labeling α hα hsmall q hgood).coefficient
  firstBit := (normalizedDescription_spec S labeling α hα hsmall q hgood).2.2.2.2.1
public def goodPredicate (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (α : ℝ) (hα : 0 < α) (hsmall : 1 / (2 : ℝ) ^ (s - r) < α / 8)
    (q : LeftInput S k s d (Vector r)) (w : ResponseWitness k) : Prop :=
  ∃ hgood : GoodAdvice S labeling α q,
    w = normalizedResponse S labeling α hα hsmall q hgood
end UniqueGamesTheorem.Decoder.SelectedPolicies
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Decoder.SelectedDecoding
open UniqueGamesTheorem.Integration.BinaryLinear UniqueGamesTheorem.Reduction UniqueGamesTheorem.Soundness
open UniqueGamesTheorem.Inverse
open ActualSource VisiblePolicies SelectedPolicies MatrixCoordinates
open scoped BigOperators Classical
open scoped Classical
noncomputable local instance (priority := low) _ugc_li_20 {α : Type 0} [Finite α] : Fintype α := Fintype.ofFinite α
public instance affineSliceFintype {E K L : Type 0}
    [AddCommGroup E] [Module F2 E] [AddCommGroup K] [Module F2 K]
    [AddCommGroup L] [Module F2 L] [Fintype (E →ₗ[F2] K)]
    (A : K →ₗ[F2] L) (Q : Submodule F2 E) (Mstar : E →ₗ[F2] K) :
    Fintype (RowErasureSliceQuotient.AffineSlice A Q Mstar) := by
  unfold RowErasureSliceQuotient.AffineSlice
  infer_instance
variable {k s d r : ℕ}
public def transferredAgreement (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (draw : AdviceExperiment.Draw k (Fin S.occurrences) (Alphabet s) (Vector d) (Vector r))
    (w : ResponseWitness k) (u : Alphabet s)
    (Mstar : RawPartnerTarget.RawPoint draw.singletons →ₗ[F2] Alphabet s) : ℝ :=
  𝔼 M : RowErasureSliceQuotient.AffineSlice draw.rowMap
      (w.columns.map (AdviceExperiment.projection (ActualGame.rhs S) draw)) Mstar,
    if TableKeysRestoration.projectedAnswer S k s d labeling draw.singletons
        (RawPrivateTable.supported draw.singletons (ActualGame.names S)
          draw.occurrences draw.positions) (M.val.prod draw.complement) =
      M.val (AdviceExperiment.projection (ActualGame.rhs S) draw w.coefficient) + u
    then (1 : ℝ) else 0
end UniqueGamesTheorem.Decoder.SelectedDecoding
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Decoder.ProjectedColumnSlice
open UniqueGamesTheorem.Integration.BinaryLinear UniqueGamesTheorem.Reduction UniqueGamesTheorem.Soundness
open UniqueGamesTheorem.Inverse
open ActualSource VisiblePolicies SelectedPolicies MatrixCoordinates
open scoped BigOperators Classical
open scoped Classical
variable {k s d r : ℕ}
section Algebra
variable {V : Type 0} [AddCommGroup V] [Module F2 V]
end Algebra
end UniqueGamesTheorem.Decoder.ProjectedColumnSlice
end
end
end OAI
end
-- [MOD 146] OAI.Computability.UniqueGames.Decoding.UniformConditioning
section
namespace OAI
section
namespace UniqueGamesTheorem.Decoder.UniformConditioning
open Foundations.Games
open scoped BigOperators Classical
noncomputable section
variable {Ω : Type 0} [Fintype Ω]
end
end UniqueGamesTheorem.Decoder.UniformConditioning
end
end OAI
end
-- [MOD 147] OAI.Computability.UniqueGames.Decoding.VisibleTransferLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Decoder.VisibleTransfer
open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators
noncomputable section
variable {Ω D : Type 0} [Fintype Ω] [Fintype D]
public def fiberEvent (observe : Ω → D) (d : D) (event : Ω → Bool) : Ω → Bool := by
  classical
  exact fun x => decide (observe x = d) && event x
public def fiberMass (μ : FiniteDistribution Ω) (observe : Ω → D)
    (d : D) (event : Ω → Bool) : ℝ :=
  μ.probability (fiberEvent observe d event)
public def visibleWitness (μ : FiniteDistribution Ω) (observe : Ω → D)
    (slice targetHit : Ω → Bool) (threshold : ℝ) (d : D) : Bool := by
  classical
  exact decide (0 < fiberMass μ observe d slice ∧
    threshold * fiberMass μ observe d slice ≤
      fiberMass μ observe d (fun x => slice x && targetHit x))
end
end UniqueGamesTheorem.Decoder.VisibleTransfer
end
section
namespace UniqueGamesTheorem.Decoder.UniformFibers
open Foundations.Games
open scoped BigOperators Classical
noncomputable section
variable {Ω D Y : Type 0}
end
end UniqueGamesTheorem.Decoder.UniformFibers
end
end OAI
end
-- [MOD 148] OAI.Computability.UniqueGames.Decoding.ActualAdviceUpperLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Decoder.ActualAdviceUpper
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction
open UniqueGamesTheorem.Soundness
open UniqueGamesTheorem.Foundations.Games
open ActualSource
open scoped BigOperators
noncomputable section
open scoped Classical
noncomputable local instance (priority := low) _ugc_li_21 {α : Type 0} [Finite α] : Fintype α := Fintype.ofFinite α
variable {k s d rs : Nat}
public instance publicMapFintype (s rs : Nat) : Fintype (Alphabet s →ₗ[F2] Vector rs) :=
  Fintype.ofInjective (fun A : Alphabet s →ₗ[F2] Vector rs => (A : Alphabet s → Vector rs))
    DFunLike.coe_injective
public def sourceIncidence (S : Source) :
    IncidenceExtraction.Incidence (Fin S.occurrences) (Fin S.variables) where
  name := ActualGame.names S
  rhs e := (S.equation e).rhs
public abbrev Visible (d : Nat) (A : Alphabet s →ₗ[F2] Vector rs) := Vector d × A.range
public def complementMap {E : Type} [AddCommGroup E] [Module F2 E]
    (A : Alphabet s →ₗ[F2] Vector rs) (Y : E →ₗ[F2] Visible d A) :
    E →ₗ[F2] Vector d :=
  (LinearMap.fst F2 (Vector d) A.range).comp Y
public def rowMap {E : Type} [AddCommGroup E] [Module F2 E]
    (A : Alphabet s →ₗ[F2] Vector rs) (Y : E →ₗ[F2] Visible d A) :
    E →ₗ[F2] Vector rs :=
  A.range.subtype.comp ((LinearMap.snd F2 (Vector d) A.range).comp Y)
public def fullInput (S : Source) (A : Alphabet s →ₗ[F2] Vector rs)
    (occ : Fin k → Fin S.occurrences)
    (Y : ActualHomogeneous.E k →ₗ[F2] Visible d A) :
    VisiblePolicies.LeftInput S k s d (Vector rs) where
  occurrences := occ
  rowMap := A
  complement := complementMap A Y
  rows := rowMap A Y
public def projectedInput (S : Source) (A : Alphabet s →ₗ[F2] Vector rs)
    (J : Finset (Fin k)) (O : RawPrivateTable.SupportedV J (ActualGame.names S))
    (Y : RawPartnerTarget.RawPoint J →ₗ[F2] Visible d A) :
    VisiblePolicies.RightInput S J s d (Vector rs) where
  question := O
  rowMap := A
  complement := complementMap A Y
  rows := rowMap A Y
public def actualDraw (S : Source) (A : Alphabet s →ₗ[F2] Vector rs)
    (J : Finset (Fin k)) (occ : Fin k → Fin S.occurrences)
    (slot : Fin k → PartnerProjection.Slot)
    (T : RawPartnerTarget.RawPoint J →ₗ[F2] Vector d)
    (M : RawPartnerTarget.RawPoint J →ₗ[F2] Alphabet s) :
    AdviceExperiment.Draw k (Fin S.occurrences) (Alphabet s) (Vector d) (Vector rs) where
  singletons := J
  occurrences := occ
  positions := slot
  rowMap := A
  hiddenMatrix := M
  complement := T
end
end UniqueGamesTheorem.Decoder.ActualAdviceUpper
end
section
namespace UniqueGamesTheorem.Decoder.ActualAdviceSampling
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction UniqueGamesTheorem.Soundness
open UniqueGamesTheorem.Foundations.Games
open ActualSource ActualAdviceUpper
noncomputable section
open scoped Classical
noncomputable local instance (priority := low) _ugc_li_22 {α : Type 0} [Finite α] : Fintype α := Fintype.ofFinite α
variable {k s d rs : Nat}
public def sampledAgreement (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (good : VisiblePolicies.LeftInput S k s d (Vector rs) →
      VisiblePolicies.ResponseWitness k → Prop)
    (μ : FiniteDistribution (Fin S.occurrences × Fin 3))
    (A : Alphabet s →ₗ[F2] Vector rs)
    (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) : ℝ :=
  ((Clean.bernoulli β hβ₀ hβ₁).iid k).expectation fun mask =>
    (FiniteDistribution.uniform
      ((RawPartnerTarget.RawPoint (Clean.NativeExperiment.maskSet mask) →ₗ[F2] Vector d) ×
        (RawPartnerTarget.RawPoint (Clean.NativeExperiment.maskSet mask) →ₗ[F2] Alphabet s))).expectation
      fun TM => (FiniteDistribution.table (fun _ : Fin k => μ)).expectation fun draw =>
        VisiblePolicies.observedAgreement S labeling good
          (actualDraw S A (Clean.NativeExperiment.maskSet mask) (fun j => (draw j).1)
            (fun j => Clean.ActualAdviceBridge.indexSlot (draw j).2) TM.1 TM.2)
end
end UniqueGamesTheorem.Decoder.ActualAdviceSampling
end
section
namespace UniqueGamesTheorem.Decoder.ActualConditionalLaw
open Integration.BinaryLinear Reduction ActualSource Foundations.Games
open scoped BigOperators Classical
noncomputable section
noncomputable local instance (priority := low) _ugc_li_23 {α : Type 0} [Finite α] : Fintype α := Fintype.ofFinite α
local instance homFintype {D F : Type 0}
    [AddCommGroup D] [Module F2 D] [AddCommGroup F] [Module F2 F]
    [Fintype D] [Fintype F] : Fintype (D →ₗ[F2] F) :=
  Fintype.ofInjective (fun M : D →ₗ[F2] F => (M : D → F)) DFunLike.coe_injective
section Conditioning
variable {k : ℕ} {Id K W R : Type}
    [Fintype Id] [AddCommGroup K] [Module F2 K] [Fintype K]
    [AddCommGroup W] [Module F2 W] [Fintype W]
    [AddCommGroup R] [Module F2 R] [Fintype R]
end Conditioning
section Policy
variable {k s d r : ℕ}
public def datumAgreement (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (good : VisiblePolicies.LeftInput S k s d (Vector r) → VisiblePolicies.ResponseWitness k → Prop)
    (data : AdviceLaw.CompleteData k (Fin S.occurrences) (Alphabet s) (Vector d) (Vector r)) : ℝ :=
  VisiblePolicies.observedAgreement S labeling good (AdviceLaw.completeDraw data 0)
end Policy
end
end UniqueGamesTheorem.Decoder.ActualConditionalLaw
end
section
namespace UniqueGamesTheorem.Decoder.ActualSeedEvents
open Integration.BinaryLinear Reduction ActualSource Foundations.Games
open scoped BigOperators Classical
noncomputable section
noncomputable local instance (priority := low) _ugc_li_24 {α : Type 0} [Finite α] : Fintype α := Fintype.ofFinite α
local instance homFintype {D F : Type 0}
    [AddCommGroup D] [Module F2 D] [AddCommGroup F] [Module F2 F]
    [Fintype D] [Fintype F] : Fintype (D →ₗ[F2] F) :=
  Fintype.ofInjective (fun M : D →ₗ[F2] F => (M : D → F)) DFunLike.coe_injective
public abbrev Seed (S : Source) (k s d r : ℕ) :=
  AdviceLaw.FullSeed k (Fin S.occurrences) (Alphabet s) (Vector d) (Vector r)
public abbrev Datum (S : Source) (k s d r : ℕ) :=
  AdviceLaw.CompleteData k (Fin S.occurrences) (Alphabet s) (Vector d) (Vector r)
public def law (S : Source) (k s d r : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    FiniteDistribution (Seed S k s d r) :=
  AdviceLaw.fullSeedLaw (V := Ambient s d)
    (FiniteDistribution.uniform (ActualGame.Question S k))
    (FiniteDistribution.uniform (Alphabet s →ₗ[F2] Vector r)) β hβ hβ'
public def draw {S : Source} {k s d r : ℕ} (x : Seed S k s d r) :=
  AdviceLaw.seedToActualDraw x.1.1 x.1.2 x.2
public def pad (S : Source) (k s d r : ℕ) (x : Seed S k s d r) : ActualEvents.Sample S k s d r :=
  ActualEvents.fullTableEquiv S k s d r
    (AdviceLaw.fullSeedPad (fun i => toBit (ActualGame.rhs S i)) x)
public def slice (S : Source) (k s d r : ℕ)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s)) (α : ℝ) :
    Seed S k s d r → Bool :=
  fun x => ActualEvents.sliceEvent S k s d r labeling α (pad S k s d r x)
public def targetHit (S : Source) (k s d r : ℕ)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s)) (α : ℝ) :
    Seed S k s d r → Bool :=
  fun x => ActualEvents.targetHit S k s d r labeling α (pad S k s d r x)
end
end UniqueGamesTheorem.Decoder.ActualSeedEvents
end
end OAI
end
-- [MOD 149] OAI.Computability.UniqueGames.Decoding.ActualSeedPointwise
section
namespace OAI
section
namespace UniqueGamesTheorem.Decoder.ActualSeedPointwise
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction UniqueGamesTheorem.Soundness
open UniqueGamesTheorem.Foundations.Games
open ActualSource
open scoped BigOperators
noncomputable section
open scoped Classical
noncomputable local instance (priority := low) _ugc_li_25 {α : Type 0} [Finite α] : Fintype α := Fintype.ofFinite α
variable {k s d rs : Nat}
end
end UniqueGamesTheorem.Decoder.ActualSeedPointwise
end
end OAI
end
-- [MOD 150] OAI.Computability.UniqueGames.Reduction.TableReduction
section
namespace OAI
namespace UniqueGamesTheorem.Integration.TableReduction
open BinaryLinear NoiseTables UniqueGamesTheorem.Reduction.ActualSource
open UniqueGamesTheorem.Reduction.ActualGame UniqueGamesTheorem.Foundations.Target
variable {s d : Nat}
public def tableEnumeration (T : Table s d) (f : Ambient s d → Alphabet s)
    (hf : ∀ x c, f (x + (c, 0)) = f x + c) : NoiseEnumeration (T.gadget f hf) where
  indices := List.finRange T.vectors.length
  nodup := List.nodup_finRange _
  complete i := List.mem_finRange i
public def tableSkeleton (T : Table s d) : SplitGadget s d :=
  T.gadget Prod.fst (fun _ _ => rfl)
public def output (S : Source) (k : Nat) (T : Table s d) : Instance (2 ^ s) :=
  outputInstanceWithEnumeration S k (tableSkeleton T)
    (tableEnumeration T Prod.fst (fun _ _ => rfl))
end UniqueGamesTheorem.Integration.TableReduction
end OAI
end
-- [MOD 151] OAI.Computability.UniqueGames.Decoding.TableKeysAddressGameLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Decoder.TableKeysAddressGame
open UniqueGamesTheorem.Reduction
open ActualSource Foundations.Target
open Integration.VertexEmbedding
public abbrev vertexCount (S : Source) (k s d : Nat) : Nat :=
  CanonicalAddress.capacity S.variables S.occurrences k s d
public def vertexAddress (S : Source) (k s d : Nat) (v : TableKeysGame.Vertex S k s d) :
    Fin (vertexCount S k s d) := CanonicalAddress.bodyAddress v.val
theorem vertexAddress_injective (S : Source) (k s d : Nat) :
    Function.Injective (vertexAddress S k s d) := by
  intro v w h
  apply Subtype.ext
  exact CanonicalAddress.bodyAddress_injective h
public def queryAddress (S : Source) (k s d : Nat) (q : TableKeysGame.Query S k s d) :
    Fin (vertexCount S k s d) :=
  CanonicalAddress.bodyAddress (ActualOrbit.body (TableKeysGame.canonical S k s d) q)
@[simp] theorem vertexAddress_query (S : Source) (k s d : Nat)
    (q : TableKeysGame.Query S k s d) :
    vertexAddress S k s d (TableKeysGame.vertex S k s d q) =
      queryAddress S k s d q := rfl
public def explicitToAddress (S : Source) (k s d : Nat) :
    Fin (TableKeysGame.explicitVertexCount S k s d) → Fin (vertexCount S k s d) :=
  fun i => vertexAddress S k s d ((TableKeysGame.explicitVertexEncoding S k s d).symm i)
theorem explicitToAddress_injective (S : Source) (k s d : Nat) :
    Function.Injective (explicitToAddress S k s d) :=
  (vertexAddress_injective S k s d).comp
    (TableKeysGame.explicitVertexEncoding S k s d).symm.injective
@[simp] theorem explicitToAddress_apply (S : Source) (k s d : Nat)
    (v : TableKeysGame.Vertex S k s d) :
    explicitToAddress S k s d (TableKeysGame.explicitVertexEncoding S k s d v) =
      vertexAddress S k s d v := by
  simp only [explicitToAddress, Equiv.symm_apply_apply]
public def addressEdge (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (ω : TableKeysGame.Outcome S k g) : Constraint (vertexCount S k s d) (2^s) where
  source := queryAddress S k s d (TableKeysGame.leftQuery S k g ω)
  target := queryAddress S k s d (TableKeysGame.rightQuery S k g ω)
  permutation := Encoding.translationTable
    (TableKeysGame.offset S k s d (TableKeysGame.leftQuery S k g ω))
    (TableKeysGame.offset S k s d (TableKeysGame.rightQuery S k g ω))
theorem addressEdge_eq_embed (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (ω : TableKeysGame.Outcome S k g) :
    addressEdge S k g ω = embedConstraint (explicitToAddress S k s d)
      (TableKeysGame.explicitEdge S k g ω) := by
  simp only [addressEdge, embedConstraint, TableKeysGame.explicitEdge,
    explicitToAddress_apply, vertexAddress_query]
public def outputInstance (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (en : NoiseEnumeration g) : Instance (2^s) where
  vertices := vertexCount S k s d
  constraints := (ActualGame.explicitOutcomes S k g en).map (addressEdge S k g)
  nonempty h := by
    have hempty := List.map_eq_nil_iff.mp h
    apply (TableKeysGame.outputInstanceWithEnumeration S k g en).nonempty
    change (ActualGame.explicitOutcomes S k g en).map (TableKeysGame.explicitEdge S k g) = []
    rw [hempty]
    rfl
theorem outputInstance_count (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g)
    (labeling : Fin (vertexCount S k s d) → Fin (2^s)) :
    countSatisfied labeling (outputInstance S k g en).constraints =
      countSatisfied (labeling ∘ explicitToAddress S k s d)
        (TableKeysGame.outputInstanceWithEnumeration S k g en).constraints := by
  simpa only [outputInstance, TableKeysGame.outputInstanceWithEnumeration, List.map_map,
    Function.comp_def, ← addressEdge_eq_embed] using
    count_map (explicitToAddress S k s d)
      ((ActualGame.explicitOutcomes S k g en).map (TableKeysGame.explicitEdge S k g)) labeling
theorem outputInstance_translations (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g) :
    Integration.TranslationTarget.IsTranslationInstance (Encoding.alphabetEquiv s).symm
      (outputInstance S k g en) := by
  intro constraint hconstraint
  obtain ⟨ω, _, rfl⟩ := List.mem_map.mp hconstraint
  refine ⟨TableKeysGame.offset S k s d (TableKeysGame.leftQuery S k g ω) +
    TableKeysGame.offset S k s d (TableKeysGame.rightQuery S k g ω), ?_⟩
  intro label
  have h := Encoding.translationTable_images
    (TableKeysGame.offset S k s d (TableKeysGame.leftQuery S k g ω))
    (TableKeysGame.offset S k s d (TableKeysGame.rightQuery S k g ω))
    ((Encoding.alphabetEquiv s).symm label)
  simpa only [addressEdge, Encoding.alphabetEquiv_apply_symm_apply,
    Encoding.alphabetEquiv_symm_apply_apply, add_assoc] using
    congrArg (Encoding.alphabetEquiv s).symm h
public def tableOutput (S : Source) (k : Nat) {s d : Nat} (T : Integration.NoiseTables.Table s d) :
    Instance (2^s) :=
  outputInstance S k (Integration.TableReduction.tableSkeleton T)
    (Integration.TableReduction.tableEnumeration T Prod.fst (fun _ _ => rfl))
theorem tableOutput_eq_with_witness (S : Source) (k : Nat) {s d : Nat}
    (T : Integration.NoiseTables.Table s d) (f : Ambient s d → Alphabet s)
    (hf : ∀ x c, f (x + (c, 0)) = f x + c) :
    tableOutput S k T = outputInstance S k (T.gadget f hf)
      (Integration.TableReduction.tableEnumeration T f hf) := by
  rfl
theorem tableOutput_translations (S : Source) (k : Nat) {s d : Nat}
    (T : Integration.NoiseTables.Table s d) :
    Integration.TranslationTarget.IsTranslationInstance (Encoding.alphabetEquiv s).symm
      (tableOutput S k T) := outputInstance_translations S k _ _
end UniqueGamesTheorem.Decoder.TableKeysAddressGame
end
section
namespace UniqueGamesTheorem.Decoder.MatrixGap
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction UniqueGamesTheorem.Foundations.Target
open UniqueGamesTheorem.Integration
open ActualSource
noncomputable section
theorem address_rate_eq_semantic_acceptance (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g)
    (labeling : Fin (TableKeysAddressGame.vertexCount S k s d) → Fin (2 ^ s)) :
    GapSemantics.satisfactionRate (TableKeysAddressGame.outputInstance S k g en) labeling =
      TableKeysGame.acceptanceProbability S k g
        ((labeling ∘ TableKeysAddressGame.explicitToAddress S k s d) ∘
          TableKeysGame.semanticToExplicitVertices S k s d) := by
  calc
    _ = GapSemantics.satisfactionRate
        (TableKeysGame.outputInstanceWithEnumeration S k g en)
        (labeling ∘ TableKeysAddressGame.explicitToAddress S k s d) := by
      unfold GapSemantics.satisfactionRate
      exact congrArg₂ (fun a b : Nat => (a : ℚ) / b)
        (TableKeysAddressGame.outputInstance_count S k g en labeling)
        (by simp only [TableKeysAddressGame.outputInstance,
          TableKeysGame.outputInstanceWithEnumeration, List.length_map])
    _ = GapSemantics.satisfactionRate (TableKeysGame.outputInstance S k g)
        ((labeling ∘ TableKeysAddressGame.explicitToAddress S k s d) ∘
          TableKeysGame.semanticToExplicitVertices S k s d) :=
      InstanceEquivalences.satisfactionRate_eq_of_rename_perm
        (TableKeysGame.outputInstance S k g)
        (TableKeysGame.outputInstanceWithEnumeration S k g en)
        (TableKeysGame.semanticToExplicitVertices S k s d)
        (TableKeysGame.explicitConstraints_perm_renamed S k g en) _
    _ = _ := (TableKeysGame.acceptanceProbability_eq_count S k g _).symm
end
end UniqueGamesTheorem.Decoder.MatrixGap
end
end OAI
end
-- [MOD 152] OAI.Computability.UniqueGames.Reduction.ActualCompleteness
section
namespace OAI
section
namespace UniqueGamesTheorem.Reduction.ActualCompleteness
open UniqueGamesTheorem.Integration.BinaryLinear
open scoped BigOperators
section Evaluation
variable {E R : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup R] [Module F2 R] [Fintype R] [Fintype (E →ₗ[F2] R)]
theorem expect_linear_eval (τ : E →ₗ[F2] F2) (x : E) (hx : τ x = 1)
    (g : R → ℚ) :
    (𝔼 X : E →ₗ[F2] R, g (X x)) = 𝔼 r : R, g r := by
  classical
  have hinv (r : R) : (𝔼 X : E →ₗ[F2] R, g (X x + r)) =
      𝔼 X : E →ₗ[F2] R, g (X x) := by
    let e : (E →ₗ[F2] R) ≃ (E →ₗ[F2] R) := Equiv.addRight (τ.smulRight r)
    apply Fintype.expect_equiv e
    intro X
    simp [e, hx]
  calc
    (𝔼 X : E →ₗ[F2] R, g (X x)) =
        𝔼 r : R, 𝔼 X : E →ₗ[F2] R, g (X x + r) := by simp only [hinv, Fintype.expect_const]
    _ = 𝔼 X : E →ₗ[F2] R, 𝔼 r : R, g (X x + r) := Finset.expect_comm _ _ _
    _ = 𝔼 r : R, g r := by
      have hshift (a : R) : (𝔼 r : R, g (a + r)) = 𝔼 r : R, g r := by
        apply Fintype.expect_equiv (Equiv.addLeft a)
        intro r
        rfl
      simp only [hshift, Fintype.expect_const]
end Evaluation
open ActualSource
section Noise
variable {E : Type 0} [AddCommGroup E] [Module F2 E] {s d : Nat}
  [Fintype (E →ₗ[F2] Ambient s d)] [Fintype (E →ₗ[F2] F2)]
public noncomputable def localNoiseFailure (g : SplitGadget s d) (x : E) : ℚ :=
  𝔼 X : E →ₗ[F2] Ambient s d, 𝔼 i : g.NoiseIndex, 𝔼 ell : E →ₗ[F2] F2,
    if g.f (X x + ell x • g.noise i) = g.f (X x) then 0 else 1
theorem localNoiseFailure_eq_half (g : SplitGadget s d)
    (τ : E →ₗ[F2] F2) (x : E) (hx : τ x = 1) :
    localNoiseFailure g x = g.stabilityError / 2 := by
  classical
  have hbit (r v : Ambient s d) :
      (𝔼 b : F2, if g.f (r + b • v) = g.f r then (0 : ℚ) else 1) =
        (if g.f (r + v) = g.f r then (0 : ℚ) else 1) / 2 := by
    have huniv : (Finset.univ : Finset F2) = {0, 1} := by decide
    by_cases h : g.f (r + v) = g.f r <;> simp [Finset.expect, huniv, h]
  have hinner (X : E →ₗ[F2] Ambient s d) (i : g.NoiseIndex) :
      (𝔼 ell : E →ₗ[F2] F2,
        if g.f (X x + ell x • g.noise i) = g.f (X x) then (0 : ℚ) else 1) =
      (if g.f (X x + g.noise i) = g.f (X x) then (0 : ℚ) else 1) / 2 := by
    exact (expect_linear_eval τ x hx
      (fun b => if g.f (X x + b • g.noise i) = g.f (X x) then (0 : ℚ) else 1)).trans
      (hbit (X x) (g.noise i))
  unfold localNoiseFailure
  simp_rw [hinner]
  rw [expect_linear_eval τ x hx (fun r => 𝔼 i : g.NoiseIndex,
    (if g.f (r + g.noise i) = g.f r then (0 : ℚ) else 1) / 2)]
  have hstab : g.stabilityError = 𝔼 r : Ambient s d, 𝔼 i : g.NoiseIndex,
      if g.f (r + g.noise i) = g.f r then (0 : ℚ) else 1 := by
    exact (Finset.expect_product Finset.univ Finset.univ
      (fun ri : Ambient s d × g.NoiseIndex =>
        if g.f (ri.1 + g.noise ri.2) = g.f ri.1 then (0 : ℚ) else 1))
  rw [hstab]
  simp only [div_eq_mul_inv]
  simp_rw [Finset.expect_mul]
end Noise
section Source
theorem expect_function_apply {I Ω : Type 0} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]
    (j : I) (f : Ω → ℚ) :
    (𝔼 U : I → Ω, f (U j)) = 𝔼 w : Ω, f w := by
  classical
  calc
    (𝔼 U : I → Ω, f (U j)) =
        𝔼 p : Ω × ({j' : I // j' ≠ j} → Ω), f p.1 := by
      apply Fintype.expect_equiv (Equiv.funSplitAt j Ω)
      intro U
      rfl
    _ = 𝔼 w : Ω, f w := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp only [Fintype.expect_const]
public noncomputable def tupleFailure (S : Source) (A : Fin S.variables → Bool) (k : Nat) : ℚ :=
  𝔼 U : Fin k → Fin S.occurrences,
    if ∀ j, S.satisfied A (U j) = true then 0 else 1
theorem tupleFailure_le (S : Source) (A : Fin S.variables → Bool) (k : Nat) :
    tupleFailure S A k ≤ k * S.failure A := by
  classical
  have hpoint (U : Fin k → Fin S.occurrences) :
      (if ∀ j, S.satisfied A (U j) = true then (0 : ℚ) else 1) ≤
        ∑ j : Fin k, if S.satisfied A (U j) then (0 : ℚ) else 1 := by
    by_cases hgood : ∀ j, S.satisfied A (U j) = true
    · simp [hgood]
    · have hex : ∃ j, S.satisfied A (U j) ≠ true := not_forall.mp hgood
      obtain ⟨j, hj⟩ := hex
      have hsum := Finset.single_le_sum
        (f := fun j : Fin k => if S.satisfied A (U j) then (0 : ℚ) else 1)
        (s := Finset.univ) (a := j) (by intro i _; split <;> norm_num)
        (Finset.mem_univ j)
      simpa [hgood, hj] using hsum
  calc
    tupleFailure S A k ≤ 𝔼 U : Fin k → Fin S.occurrences,
        ∑ j : Fin k, if S.satisfied A (U j) then (0 : ℚ) else 1 :=
      Finset.expect_le_expect (fun U _ => hpoint U)
    _ = ∑ j : Fin k, 𝔼 U : Fin k → Fin S.occurrences,
        if S.satisfied A (U j) then (0 : ℚ) else 1 := Finset.expect_sum_comm _ _ _
    _ = k * S.failure A := by
      have hcoord (j : Fin k) :
          (𝔼 U : Fin k → Fin S.occurrences,
            if S.satisfied A (U j) then (0 : ℚ) else 1) = S.failure A :=
        expect_function_apply j (fun e => if S.satisfied A e then (0 : ℚ) else 1)
      simp_rw [hcoord]
      simp
end Source
section HonestEvaluation
open ActualCanonical ActualHomogeneous
variable {Name Id R : Type 0} [AddCommGroup R] [Module F2 R] [DecidableEq R] {k : Nat}
public def evalTriple (names : Id → Fin 3 → Name) (A : Name → F2) (e : Id)
    (a : Fin 3 → R) : R := ∑ i, A (names e i) • a i
public def evalRecord (names : Id → Fin 3 → Name) (A : Name → F2) : Record Name Id R → R
  | .blank => 0
  | .single n c => A n • c
  | .full e a => evalTriple names A e a
public def evaluate (names : Id → Fin 3 → Name) (A : Name → F2)
    (d : Data k Name Id R) : R := d.1 + ∑ j, evalRecord names A (d.2 j)
theorem record_eval_normalized (names : Id → Fin 3 → Name) (A : Name → F2)
    (e : Id) (a : Fin 3 → R) :
    evalRecord names A (record names e a) = evalTriple names A e (ActualCanonical.normalize a) := by
  classical
  by_cases h01 : a 0 = a 1
  · by_cases h02 : a 0 = a 2
    · simp_all [record, evalRecord, evalTriple, ActualCanonical.normalize, ActualCanonical.translate, pivot,
        Fin.sum_univ_three, ActualCanonical.add_self]
    · simp_all [record, evalRecord, evalTriple, ActualCanonical.normalize, ActualCanonical.translate, pivot,
        Fin.sum_univ_three, ActualCanonical.add_self]
  · by_cases h02 : a 0 = a 2
    · simp_all [record, evalRecord, evalTriple, ActualCanonical.normalize, ActualCanonical.translate, pivot,
        Fin.sum_univ_three, ActualCanonical.add_self]
    · by_cases h12 : a 1 = a 2
      · simp_all [record, evalRecord, evalTriple, ActualCanonical.normalize, ActualCanonical.translate, pivot,
          Fin.sum_univ_three, ActualCanonical.add_self]
      · simp [record, h01, h02, h12, evalRecord]
theorem record_eval_adjustment (names : Id → Fin 3 → Name) (A : Name → F2)
    (rhs : Id → F2) (e : Id) (a : Fin 3 → R)
    (hvalid : ∑ i, A (names e i) = rhs e) :
    rhs e • pivot a + evalRecord names A (record names e a) = evalTriple names A e a := by
  rw [record_eval_normalized]
  simp only [evalTriple, ActualCanonical.normalize, ActualCanonical.translate, smul_add, Finset.sum_add_distrib,
    ← Finset.sum_smul, hvalid]
  calc
    _ = (∑ i, A (names e i) • a i) + (rhs e • pivot a + rhs e • pivot a) := by abel
    _ = _ := by rw [ActualCanonical.add_self, add_zero]
theorem evaluate_data (occ : Fin k → Id) (names : Id → Fin 3 → Name)
    (rhs : Id → F2) (A : Name → F2) (z : R) (a : Fin k → Fin 3 → R)
    (hvalid : ∀ j, ∑ i, A (names (occ j) i) = rhs (occ j)) :
    evaluate names A (data occ names rhs z a) =
      z + ∑ j, evalTriple names A (occ j) (a j) := by
  simp only [evaluate, data]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => record_eval_adjustment names A rhs (occ j) (a j) (hvalid j))
public def honestPoint (occ : Fin k → Id) (names : Id → Fin 3 → Name) (A : Name → F2) : E k :=
  (1, fun j => (A (names (occ j) 0), A (names (occ j) 1)))
@[simp] theorem honestPoint_tau (occ : Fin k → Id) (names : Id → Fin 3 → Name)
    (A : Name → F2) : tau (honestPoint occ names A) = 1 := rfl
theorem canonical_evaluate (occ : Fin k → Id) (names : Id → Fin 3 → Name)
    (rhs : Id → F2) (A : Name → F2) (X : E k →ₗ[F2] R)
    (hvalid : ∀ j, ∑ i, A (names (occ j) i) = rhs (occ j)) :
    evaluate names A (canonical occ names rhs X) = X (honestPoint occ names A) := by
  rw [canonical, evaluate_data occ names rhs A _ _ hvalid]
  conv_rhs => rw [ActualHomogeneous.linearMap_expansion]
  simp [honestPoint, evalTriple, standardTriple, Fin.sum_univ_three]
end HonestEvaluation
section ActualLabeling
noncomputable section
public def honestVertexLabel (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (A : Fin S.variables → Bool) (v : ActualGame.Vertex S k s d) : Alphabet s :=
  g.f ((0, v.val.1) + ∑ j, evalRecord (ActualGame.names S)
    (fun n => ofBit (A n)) (v.val.2 j))
public def honestLabeling (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (A : Fin S.variables → Bool) :
    Fin (ActualGame.vertexCount S k s d) → Fin (2^s) :=
  ActualGame.labelingOf S k s d (fun _ => honestVertexLabel S k g A)
theorem honest_unfolded (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (A : Fin S.variables → Bool) (side : Bool) (q : ActualGame.Query S k s d) :
    ActualGame.unfolded S k s d (honestLabeling S k g A) side q =
      g.f (evaluate (ActualGame.names S) (fun n => ofBit (A n))
        (ActualGame.canonical S k s d q)) := by
  simp only [honestLabeling, ActualGame.unfolded, ActualGame.sideLabel_labelingOf,
    ActualOrbit.unfold]
  let z := (ActualGame.canonical S k s d q).1
  let r := ∑ j, evalRecord (ActualGame.names S) (fun n => ofBit (A n))
    ((ActualGame.canonical S k s d q).2 j)
  change g.f ((0, z.2) + r) + z.1 = g.f (z + r)
  have hsplit : ((0, z.2) + r) + (z.1, 0) = z + r := by
    apply Prod.ext <;> simp [add_comm]
  have h := g.equivariant ((0, z.2) + r) z.1
  rw [hsplit] at h
  exact h.symm
public def sourcePoint (S : Source) (k : Nat) (A : Fin S.variables → Bool)
    (U : ActualGame.Question S k) : ActualHomogeneous.E k :=
  honestPoint U (ActualGame.names S) (fun n => ofBit (A n))
@[simp] theorem sourcePoint_tau (S : Source) (k : Nat) (A : Fin S.variables → Bool)
    (U : ActualGame.Question S k) : ActualHomogeneous.tau (sourcePoint S k A U) = 1 := rfl
theorem satisfied_parity (S : Source) (A : Fin S.variables → Bool)
    (e : Fin S.occurrences) (h : S.satisfied A e = true) :
    ∑ i : Fin 3, ofBit (A (ActualGame.names S e i)) = ActualGame.rhs S e := by
  have hb : ((A (S.equation e).first ^^ A (S.equation e).second) ^^
      A (S.equation e).third) = (S.equation e).rhs := by
    simpa [Source.satisfied, CloneGap.satisfied] using h
  have hf := congrArg ofBit hb
  simpa [Fin.sum_univ_three, ActualGame.names, ActualGame.rhs, ofBit_xor, add_assoc]
    using hf
theorem honest_unfolded_valid (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (A : Fin S.variables → Bool) (side : Bool) (q : ActualGame.Query S k s d)
    (hgood : ∀ j, S.satisfied A (q.1 j) = true) :
    ActualGame.unfolded S k s d (honestLabeling S k g A) side q =
      g.f (q.2 (sourcePoint S k A q.1)) := by
  rw [honest_unfolded]
  apply congrArg g.f
  exact canonical_evaluate q.1 (ActualGame.names S) (ActualGame.rhs S)
    (fun n => ofBit (A n)) q.2 (fun j => satisfied_parity S A (q.1 j) (hgood j))
theorem expect_pair {I J : Type 0} [Fintype I] [Fintype J] (f : I × J → ℚ) :
    (𝔼 p : I × J, f p) = 𝔼 i : I, 𝔼 j : J, f (i, j) :=
  Finset.expect_product _ _ _
theorem honest_acceptance_bound (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (A : Fin S.variables → Bool) :
    1 - (k : ℚ) * S.failure A - g.stabilityError / 2 ≤
      ActualGame.acceptanceProbability S k g (honestLabeling S k g A) := by
  classical
  let P (ω : ActualGame.Outcome S k g) : Prop :=
    ActualGame.unfolded S k s d (honestLabeling S k g A) false
        (ActualGame.leftQuery S k g ω) =
      ActualGame.unfolded S k s d (honestLabeling S k g A) true
        (ActualGame.rightQuery S k g ω)
  let bad (ω : ActualGame.Outcome S k g) : ℚ :=
    if ∀ j, S.satisfied A (ω.1.1 j) = true then 0 else 1
  let noiseBad (ω : ActualGame.Outcome S k g) : ℚ :=
    if g.f (ω.1.2 (sourcePoint S k A ω.1.1) +
        ω.2.2 (sourcePoint S k A ω.1.1) • g.noise ω.2.1) =
      g.f (ω.1.2 (sourcePoint S k A ω.1.1)) then 0 else 1
  have hpoint (ω : ActualGame.Outcome S k g) :
      (if P ω then (0 : ℚ) else 1) ≤ bad ω + noiseBad ω := by
    by_cases hgood : ∀ j, S.satisfied A (ω.1.1 j) = true
    · have hL := honest_unfolded_valid S k g A false (ActualGame.leftQuery S k g ω) hgood
      have hR := honest_unfolded_valid S k g A true (ActualGame.rightQuery S k g ω) hgood
      simp only [P, hL, hR, bad, if_pos hgood, zero_add]
      simp [noiseBad, ActualGame.leftQuery, ActualGame.rightQuery,
        LinearMap.add_apply, LinearMap.smulRight_apply, eq_comm]
      exact le_rfl
    · have hn : 0 ≤ noiseBad ω := by dsimp [noiseBad]; split <;> norm_num
      have hf : (if P ω then (0 : ℚ) else 1) ≤ 1 := by split <;> norm_num
      simpa only [bad, if_neg hgood] using hf.trans (le_add_of_nonneg_right hn)
  have hbad : (𝔼 ω : ActualGame.Outcome S k g, bad ω) = tupleFailure S A k := by
    simp only [expect_pair, bad]
    change (𝔼 U : ActualGame.Question S k, 𝔼 _X : ActualGame.Map k s d,
      𝔼 _i : g.NoiseIndex, 𝔼 _ell : ActualGame.Dual k,
      if ∀ j, S.satisfied A (U j) = true then (0 : ℚ) else 1) = _
    simp_rw [Fintype.expect_const]
    rfl
  have hnoise : (𝔼 ω : ActualGame.Outcome S k g, noiseBad ω) = g.stabilityError / 2 := by
    simp only [expect_pair]
    change (𝔼 U : ActualGame.Question S k, localNoiseFailure g (sourcePoint S k A U)) = _
    have hu (U : ActualGame.Question S k) := localNoiseFailure_eq_half g
      ActualHomogeneous.tau (sourcePoint S k A U) (sourcePoint_tau S k A U)
    simp only [hu, Fintype.expect_const]
  have hfailure : (𝔼 ω : ActualGame.Outcome S k g, if P ω then (0 : ℚ) else 1) ≤
      tupleFailure S A k + g.stabilityError / 2 := by
    calc
      _ ≤ 𝔼 ω : ActualGame.Outcome S k g, (bad ω + noiseBad ω) :=
        Finset.expect_le_expect (fun ω _ => hpoint ω)
      _ = _ := by rw [Finset.expect_add_distrib, hbad, hnoise]
  have hsum : ActualGame.acceptanceProbability S k g (honestLabeling S k g A) +
      (𝔼 ω : ActualGame.Outcome S k g, if P ω then (0 : ℚ) else 1) = 1 := by
    rw [ActualGame.acceptanceProbability_eq_test]
    change (𝔼 ω : ActualGame.Outcome S k g, if P ω then (1 : ℚ) else 0) + _ = _
    rw [← Finset.expect_add_distrib]
    have hp (ω : ActualGame.Outcome S k g) :
        (if P ω then (1 : ℚ) else 0) + (if P ω then (0 : ℚ) else 1) = 1 := by
      split <;> norm_num
    simp only [hp, Fintype.expect_const]
  have htuple := tupleFailure_le S A k
  linarith
theorem honest_acceptance_of_bounds (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (A : Fin S.variables → Bool) (γ η ε : ℚ)
    (hsource : S.failure A ≤ γ) (hstable : g.stabilityError ≤ η)
    (hbudget : (k : ℚ) * γ + η / 2 ≤ ε) :
    1 - ε ≤ ActualGame.acceptanceProbability S k g (honestLabeling S k g A) := by
  have hm := mul_le_mul_of_nonneg_left hsource (show (0 : ℚ) ≤ k by positivity)
  have hactual := honest_acceptance_bound S k g A
  linarith
end
end ActualLabeling
end UniqueGamesTheorem.Reduction.ActualCompleteness
end
end OAI
end
-- [MOD 153] OAI.Computability.UniqueGames.Decoding.TableKeysCompletenessLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Decoder.TableKeysCompleteness
open UniqueGamesTheorem.Integration.BinaryLinear UniqueGamesTheorem.Reduction
open ActualSource Foundations.Target
open TableKeysGame
open scoped BigOperators
noncomputable section
public def diagonalLabeling (S : Source) (k s d : Nat)
    (labeling : Fin (vertexCount S k s d) → Fin (2^s)) :
    Fin (ActualGame.vertexCount S k s d) → Fin (2^s) :=
  ActualGame.labelingOf S k s d (fun _ => vertexLabel S k s d labeling)
theorem diagonal_unfolded (S : Source) (k s d : Nat)
    (labeling : Fin (vertexCount S k s d) → Fin (2^s))
    (side : Bool) (q : Query S k s d) :
    ActualGame.unfolded S k s d (diagonalLabeling S k s d labeling) side q =
      unfolded S k s d labeling q := by
  simp only [diagonalLabeling, ActualGame.unfolded,
    ActualGame.sideLabel_labelingOf, unfolded, canonical]
theorem acceptanceProbability_eq_diagonal (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (labeling : Fin (vertexCount S k s d) → Fin (2^s)) :
    acceptanceProbability S k g labeling =
      ActualGame.acceptanceProbability S k g (diagonalLabeling S k s d labeling) := by
  rw [acceptanceProbability_eq_test, ActualGame.acceptanceProbability_eq_test]
  simp only [diagonal_unfolded, leftQuery, rightQuery]
public def honestLabeling (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (A : Fin S.variables → Bool) : Fin (vertexCount S k s d) → Fin (2^s) :=
  labelingOf S k s d (ActualCompleteness.honestVertexLabel S k g A)
theorem diagonal_honestLabeling (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (A : Fin S.variables → Bool) :
    diagonalLabeling S k s d (honestLabeling S k g A) =
      ActualCompleteness.honestLabeling S k g A := by
  simp only [diagonalLabeling, honestLabeling, vertexLabel_labelingOf,
    ActualCompleteness.honestLabeling]
theorem honest_unfolded (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (A : Fin S.variables → Bool) (q : Query S k s d) :
    unfolded S k s d (honestLabeling S k g A) q =
      g.f (ActualCompleteness.evaluate (ActualGame.names S) (fun n => ofBit (A n))
        (canonical S k s d q)) := by
  rw [← diagonal_unfolded S k s d _ false q, diagonal_honestLabeling]
  exact ActualCompleteness.honest_unfolded S k g A false q
theorem honest_unfolded_valid (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (A : Fin S.variables → Bool) (q : Query S k s d)
    (hgood : ∀ j, S.satisfied A (q.1 j) = true) :
    unfolded S k s d (honestLabeling S k g A) q =
      g.f (q.2 (ActualCompleteness.sourcePoint S k A q.1)) := by
  rw [← diagonal_unfolded S k s d _ false q, diagonal_honestLabeling]
  exact ActualCompleteness.honest_unfolded_valid S k g A false q hgood
theorem honest_acceptance_bound (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (A : Fin S.variables → Bool) :
    1 - (k : ℚ) * S.failure A - g.stabilityError / 2 ≤
      acceptanceProbability S k g (honestLabeling S k g A) := by
  rw [acceptanceProbability_eq_diagonal, diagonal_honestLabeling]
  exact ActualCompleteness.honest_acceptance_bound S k g A
theorem honest_acceptance_of_bounds (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (A : Fin S.variables → Bool) (ξ p ε : ℚ)
    (hsource : S.failure A ≤ ξ) (hstable : g.stabilityError ≤ p)
    (hbudget : (k : ℚ) * ξ + p / 2 ≤ ε) :
    1 - ε ≤ acceptanceProbability S k g (honestLabeling S k g A) := by
  have hm := mul_le_mul_of_nonneg_left hsource (show (0 : ℚ) ≤ k by positivity)
  have hactual := honest_acceptance_bound S k g A
  linarith
end
end UniqueGamesTheorem.Decoder.TableKeysCompleteness
end
section
namespace UniqueGamesTheorem.Decoder.MatrixGap
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction UniqueGamesTheorem.Foundations.Target
open UniqueGamesTheorem.Integration
open ActualSource
noncomputable section
theorem semantic_acceptance_le_address_value (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s)) :
    (TableKeysGame.acceptanceProbability S k g labeling : ℝ) ≤
      InstanceValue.value (TableKeysAddressGame.outputInstance S k g en) := by
  let e := TableKeysGame.semanticToExplicitVertices S k s d
  let addressLabel := VertexEmbedding.extendLabeling
    (TableKeysAddressGame.explicitToAddress S k s d) (labeling ∘ e.symm)
      (⟨0, by positivity⟩ : Fin (2 ^ s))
  have hrestrict : addressLabel ∘ TableKeysAddressGame.explicitToAddress S k s d =
      labeling ∘ e.symm :=
    VertexEmbedding.extendLabeling_comp _
      (TableKeysAddressGame.explicitToAddress_injective S k s d) _ _
  have hpullback : (addressLabel ∘ TableKeysAddressGame.explicitToAddress S k s d) ∘
      TableKeysGame.semanticToExplicitVertices S k s d = labeling := by
    rw [hrestrict]
    funext v
    exact congrArg labeling (e.symm_apply_apply v)
  have hrate := address_rate_eq_semantic_acceptance S k g en addressLabel
  rw [hpullback] at hrate
  have hvalue := InstanceValue.satisfactionRate_le_value
    (TableKeysAddressGame.outputInstance S k g en) addressLabel
  rw [hrate] at hvalue
  exact hvalue
theorem address_value_ge_of_near_assignment (S : Source) (k : Nat) {s d : Nat}
    (T : NoiseTables.Table s d) (f : Ambient s d → Alphabet s)
    (hf : ∀ x c, f (x + (c, 0)) = f x + c)
    (assignment : Fin S.variables → Bool) (ξ p : ℚ)
    (hfailure : S.failure assignment ≤ ξ)
    (hstable : (T.gadget f hf).stabilityError ≤ p) :
    (1 : ℝ) - ((k : ℝ) * (ξ : ℝ) + (p : ℝ) / 2) ≤
      InstanceValue.value (TableKeysAddressGame.tableOutput S k T) := by
  let g := T.gadget f hf
  have hrat := TableKeysCompleteness.honest_acceptance_of_bounds S k g assignment
    ξ p ((k : ℚ) * ξ + p / 2) hfailure hstable (le_refl _)
  have hreal : (1 : ℝ) - ((k : ℝ) * (ξ : ℝ) + (p : ℝ) / 2) ≤
      (TableKeysGame.acceptanceProbability S k g
        (TableKeysCompleteness.honestLabeling S k g assignment) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hrat
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_add, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat] using h
  rw [TableKeysAddressGame.tableOutput_eq_with_witness S k T f hf]
  exact hreal.trans (semantic_acceptance_le_address_value S k g
    (TableReduction.tableEnumeration T f hf)
    (TableKeysCompleteness.honestLabeling S k g assignment))
end
end UniqueGamesTheorem.Decoder.MatrixGap
end
end OAI
end
-- [MOD 154] OAI.Computability.UniqueGames.Decoding.ActualSeedSamplingLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Decoder.ActualSeedSampling
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction UniqueGamesTheorem.Soundness
open UniqueGamesTheorem.Foundations.Games
open ActualSource ActualAdviceUpper ActualAdviceSampling
noncomputable section
open scoped Classical
noncomputable local instance (priority := low) _ugc_li_26 {α : Type 0} [Finite α] : Fintype α := Fintype.ofFinite α
variable {k s d rs : Nat}
end
end UniqueGamesTheorem.Decoder.ActualSeedSampling
end
section
namespace UniqueGamesTheorem.Decoder.ActualSeedVariation
open Integration.BinaryLinear Reduction ActualSource Foundations.Games
open scoped BigOperators Classical
noncomputable section
noncomputable local instance (priority := low) _ugc_li_27 {α : Type 0} [Finite α] : Fintype α := Fintype.ofFinite α
end
end UniqueGamesTheorem.Decoder.ActualSeedVariation
end
section
namespace UniqueGamesTheorem.Decoder.MatrixGap
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction UniqueGamesTheorem.Foundations.Target
open UniqueGamesTheorem.Foundations.Games
open UniqueGamesTheorem.Integration
open ActualSource
noncomputable section
open scoped Classical
public structure Parameters (p : ℚ) where
  k : Nat
  s : Nat
  d : Nat
  k_pos : 1 ≤ k
  s_pos : 1 ≤ s
  T : NoiseTables.Table s d
  f : Ambient s d → Alphabet s
  equivariant : ∀ x c, f (x + (c, 0)) = f x + c
  stability : (T.gadget f equivariant).stabilityError ≤ p
  sound : ∀ S : Source, S.DistinctNames →
    Clean.IncidenceGap.parityValue (ActualAdviceUpper.sourceIncidence S)
      (FiniteDistribution.uniform (Fin S.occurrences)) ≤ (4 : ℝ) / 5 →
    InstanceValue.value (TableKeysAddressGame.tableOutput S k T) ≤ (99 : ℝ) / 100
namespace Parameters
variable {p : ℚ}
public def output (P : Parameters p) (S : Source) : Instance (2 ^ P.s) :=
  TableKeysAddressGame.tableOutput S P.k P.T
theorem completeness (P : Parameters p) (S : Source)
    (assignment : Fin S.variables → Bool) (ξ : ℚ)
    (hfailure : S.failure assignment ≤ ξ) :
    (1 : ℝ) - ((P.k : ℝ) * (ξ : ℝ) + (p : ℝ) / 2) ≤
      InstanceValue.value (TableKeysAddressGame.tableOutput S P.k P.T) :=
  address_value_ge_of_near_assignment S P.k P.T P.f P.equivariant assignment
    ξ p hfailure P.stability
theorem output_translations (P : Parameters p) (S : Source) :
    TranslationTarget.IsTranslationInstance (Encoding.alphabetEquiv P.s).symm
      (P.output S) :=
  TableKeysAddressGame.tableOutput_translations S P.k P.T
end Parameters
end
end UniqueGamesTheorem.Decoder.MatrixGap
end
end OAI
end
-- [MOD 155] OAI.Computability.UniqueGames.Decoding.SelectedFiberLaw
section
namespace OAI
noncomputable section
namespace UniqueGamesTheorem.Decoder.SelectedFiberLaw
open UniqueGamesTheorem.Integration.BinaryLinear UniqueGamesTheorem.Reduction UniqueGamesTheorem.Soundness
open UniqueGamesTheorem.Inverse UniqueGamesTheorem.Foundations.Games
open ActualSource VisiblePolicies SelectedPolicies MatrixCoordinates ActualSeedEvents
open scoped BigOperators Classical
open scoped Classical
noncomputable local instance (priority := low) _ugc_li_28 {α : Type 0} [Finite α] : Fintype α := Fintype.ofFinite α
variable {k s d r : ℕ}
public def datumLeft (S : Source) (data : Datum S k s d r) : LeftInput S k s d (Vector r) :=
  AdviceExperiment.leftObservation (ActualGame.rhs S) (AdviceLaw.completeDraw data 0)
public def datumMatrix (S : Source) (data : Datum S k s d r) (N : AdviceLaw.PrivateMap data) :=
  (AdviceLaw.completeDraw data N).hiddenMatrix
public def datumProjection (S : Source) (data : Datum S k s d r) :=
  AdviceExperiment.projection (ActualGame.rhs S) (AdviceLaw.completeDraw data 0)
end UniqueGamesTheorem.Decoder.SelectedFiberLaw
end
end OAI
end
-- [MOD 156] OAI.Computability.UniqueGames.Decoding.ActualProjectedTransfer
section
namespace OAI
section
namespace UniqueGamesTheorem.Decoder.ActualProjectedTransfer
open Integration.BinaryLinear Reduction ActualSource Foundations.Games
open scoped BigOperators Classical
noncomputable section
open scoped Classical
noncomputable local instance (priority := low) _ugc_li_29 {α : Type 0} [Finite α] : Fintype α := Fintype.ofFinite α
local instance homFintype {D F : Type 0}
    [AddCommGroup D] [Module F2 D] [AddCommGroup F] [Module F2 F]
    [Fintype D] [Fintype F] : Fintype (D →ₗ[F2] F) :=
  Fintype.ofInjective (fun M : D →ₗ[F2] F => (M : D → F)) DFunLike.coe_injective
variable {k s d r : ℕ}
public def slopeVariation (k s d : ℕ) (β : ℝ) : ℝ :=
  Foundations.Information.totalVariation
    (SparseLaw.independentWeights
      (SparseLaw.mixture β (SparseLaw.singletonPairWeights (Ambient s d))) k)
    (SparseLaw.uniformWeights (Fin k → Ambient s d × Ambient s d))
end
end UniqueGamesTheorem.Decoder.ActualProjectedTransfer
end
end OAI
end
-- [MOD 157] OAI.Computability.UniqueGames.PCP.Clone100Triples
section
namespace OAI
section
namespace UniqueGamesTheorem.Outer.Clone100Triples
public abbrev Index := Fin 100
public abbrev Triple := Index × Index × Index
public def good (t : Triple) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
public instance : DecidablePred good := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
public abbrev GoodTriple := {t : Triple // good t}
public def toEmbedding (t : GoodTriple) : Fin 3 ↪ Index where
  toFun := ![t.val.1, t.val.2.1, t.val.2.2]
  inj' := by
    have h01 := t.property.1
    have h02 := t.property.2.1
    have h12 := t.property.2.2
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
public def fromEmbedding (f : Fin 3 ↪ Index) : GoodTriple :=
  ⟨(f 0, f 1, f 2), by
    constructor
    · exact fun h => (by decide : (0 : Fin 3) ≠ 1) (f.injective h)
    constructor
    · exact fun h => (by decide : (0 : Fin 3) ≠ 2) (f.injective h)
    · exact fun h => (by decide : (1 : Fin 3) ≠ 2) (f.injective h)⟩
public def embeddingEquiv : GoodTriple ≃ (Fin 3 ↪ Index) where
  toFun := toEmbedding
  invFun := fromEmbedding
  left_inv t := by
    apply Subtype.ext
    rfl
  right_inv f := by
    ext i
    fin_cases i <;> rfl
theorem card_goodTriple : Fintype.card GoodTriple = 970200 := by
  rw [Fintype.card_congr embeddingEquiv, Fintype.card_embedding_eq]
  norm_num [Nat.descFactorial_succ]
public instance : Nonempty GoodTriple :=
  ⟨⟨(0, 1, 2), by decide⟩⟩
end UniqueGamesTheorem.Outer.Clone100Triples
end
end OAI
end
-- [MOD 158] OAI.Computability.UniqueGames.PCP.FoldedEquationLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Hastad.FoldedEquation
open UniqueGamesTheorem.Reduction.CloneGap
open scoped BigOperators
variable {I J : Type}
public abbrev Address (i₀ : I) (j₀ : J) := HalfCube i₀ ⊕ HalfCube j₀
public def storedAssignment {i₀ : I} {j₀ : J}
    (tableA : HalfCube i₀ → Bool) (tableB : HalfCube j₀ → Bool) :
    Address i₀ j₀ → Bool := Sum.elim tableA tableB
public def rhsCorrection (π : J → I) (i₀ : I) (j₀ : J)
    (f : Cube I) (μ : Cube J) : Bool := f i₀ ^^ f (π j₀) ^^ μ j₀
theorem correction_eq (π : J → I) (i₀ : I) (j₀ : J)
    (f : Cube I) (g μ : Cube J) :
    (f i₀ ^^ g j₀ ^^ thirdQuery π f g μ j₀) = rhsCorrection π i₀ j₀ f μ := by
  change (f i₀ ^^ g j₀ ^^ (g j₀ ^^ (f (π j₀) ^^ μ j₀))) =
    (f i₀ ^^ f (π j₀) ^^ μ j₀)
  cases f i₀ <;> cases g j₀ <;> cases f (π j₀) <;> cases μ j₀ <;> rfl
public def equation (π : J → I) (i₀ : I) (j₀ : J)
    (f : Cube I) (g μ : Cube J) : Equation (Address i₀ j₀) where
  first := .inl (canonicalInput i₀ f)
  second := .inr (canonicalInput j₀ g)
  third := .inr (canonicalInput j₀ (thirdQuery π f g μ))
  rhs := rhsCorrection π i₀ j₀ f μ
theorem xor_corrections (a b c u v w : Bool) :
    ((a ^^ b ^^ c) == (u ^^ v ^^ w)) =
      !((a ^^ u) ^^ (b ^^ v) ^^ (c ^^ w)) := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> rfl
theorem equation_satisfied (π : J → I) (i₀ : I) (j₀ : J)
    (tableA : HalfCube i₀ → Bool) (tableB : HalfCube j₀ → Bool)
    (f : Cube I) (g μ : Cube J) :
    satisfied (equation π i₀ j₀ f g μ) (storedAssignment tableA tableB) =
      !(foldedAnswer i₀ tableA f ^^ foldedAnswer j₀ tableB g ^^
        foldedAnswer j₀ tableB (thirdQuery π f g μ)) := by
  change ((tableA (canonicalInput i₀ f) ^^ tableB (canonicalInput j₀ g) ^^
      tableB (canonicalInput j₀ (thirdQuery π f g μ))) == rhsCorrection π i₀ j₀ f μ) = _
  rw [← correction_eq π i₀ j₀ f g μ]
  exact xor_corrections _ _ _ _ _ _
theorem satisfied_repeated_right {Name : Type} (e : Equation Name)
    (assignment : Name → Bool) (h : e.second = e.third) :
    satisfied e assignment = (assignment e.first == e.rhs) := by
  unfold satisfied
  rw [← h]
  cases assignment e.first <;> cases assignment e.second <;> cases e.rhs <;> rfl
theorem restrict_thirdQuery (valid : J → Bool) (π : J → I)
    (f : Cube I) (g μ : Cube J) :
    restrictQuery valid (thirdQuery π f g μ) =
      thirdQuery (fun j : {j : J // valid j = true} => π j.val) f
        (restrictQuery valid g) (restrictQuery valid μ) := rfl
public def conditionedEquation (valid : J → Bool) (π : J → I)
    (i₀ : I) (j₀ : {j : J // valid j = true})
    (f : Cube I) (g μ : Cube J) : Equation (Address i₀ j₀) :=
  equation (fun j => π j.val) i₀ j₀ f (restrictQuery valid g) (restrictQuery valid μ)
theorem conditionedEquation_satisfied (valid : J → Bool) (π : J → I)
    (i₀ : I) (j₀ : {j : J // valid j = true})
    (tableA : HalfCube i₀ → Bool) (tableB : HalfCube j₀ → Bool)
    (f : Cube I) (g μ : Cube J) :
    satisfied (conditionedEquation valid π i₀ j₀ f g μ) (storedAssignment tableA tableB) =
      !(foldedAnswer i₀ tableA f ^^ conditionedFoldedAnswer valid j₀ tableB g ^^
        conditionedFoldedAnswer valid j₀ tableB (thirdQuery π f g μ)) := by
  unfold conditionedEquation
  rw [equation_satisfied]
  simp only [conditionedFoldedAnswer, restrict_thirdQuery]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
noncomputable section
end
end UniqueGamesTheorem.Foundations.Hastad.FoldedEquation
end
section
namespace UniqueGamesTheorem.Foundations.Hastad
open UniqueGamesTheorem.Reduction.CloneGap
open scoped BigOperators
public def mapEquation {Name Name' : Type} (rename : Name → Name')
    (e : Equation Name) : Equation Name' where
  first := rename e.first
  second := rename e.second
  third := rename e.third
  rhs := e.rhs
theorem satisfied_mapEquation {Name Name' : Type} (rename : Name → Name')
    (e : Equation Name) (assignment : Name' → Bool) :
    satisfied (mapEquation rename e) assignment = satisfied e (assignment ∘ rename) := rfl
namespace EmptyContext
variable {I : Type}
public abbrev Address (i₀ : I) := HalfCube i₀ ⊕ Unit
public def equation (i₀ : I) (f : Cube I) : Equation (Address i₀) where
  first := .inl (canonicalInput i₀ f)
  second := .inr ()
  third := .inr ()
  rhs := f i₀
@[simp] theorem equation_second_eq_third (i₀ : I) (f : Cube I) :
    (equation i₀ f).second = (equation i₀ f).third := rfl
theorem equation_satisfied (i₀ : I) (assignment : Address i₀ → Bool) (f : Cube I) :
    satisfied (equation i₀ f) assignment =
      !(foldedAnswer i₀ (fun h => assignment (.inl h)) f) := by
  rw [FoldedEquation.satisfied_repeated_right (equation i₀ f) assignment rfl]
  change (assignment (.inl (canonicalInput i₀ f)) == f i₀) =
    !(assignment (.inl (canonicalInput i₀ f)) ^^ f i₀)
  cases assignment (.inl (canonicalInput i₀ f)) <;> cases f i₀ <;> rfl
variable [Fintype I] [DecidableEq I]
noncomputable section
end
end EmptyContext
end UniqueGamesTheorem.Foundations.Hastad
end
section
namespace UniqueGamesTheorem.Outer.Clone100Counting
open scoped BigOperators
public abbrev Index := Fin 100
public abbrev Triple := Index × Index × Index
public def sign (b : Bool) : ℚ := if b then -1 else 1
public def bias (f : Index → Bool) : ℚ := (∑ i, sign (f i)) / 100
public def majorityBit (f : Index → Bool) : Bool := decide (bias f < 0)
theorem majority_aligned_nonneg (f : Index → Bool) :
    0 ≤ sign (majorityBit f) * bias f := by
  by_cases h : bias f < 0
  · simp [majorityBit, h, sign]
    exact le_of_lt h
  · simpa [majorityBit, h, sign] using le_of_not_gt h
public def parityIndicator (a b c rhs : Bool) : ℚ :=
  if (xor (xor a b) c) == rhs then 1 else 0
theorem parityIndicator_nonneg (a b c rhs : Bool) :
    0 ≤ parityIndicator a b c rhs := by
  unfold parityIndicator
  split <;> norm_num
theorem parityIndicator_le_one (a b c rhs : Bool) :
    parityIndicator a b c rhs ≤ 1 := by
  unfold parityIndicator
  split <;> norm_num
theorem parityIndicator_eq (a b c rhs : Bool) :
    parityIndicator a b c rhs =
      (1 + sign rhs * sign a * sign b * sign c) / 2 := by
  cases a <;> cases b <;> cases c <;> cases rhs <;>
    norm_num [parityIndicator, sign]
public def unconditionedScore (p q r : Index → Bool) (rhs : Bool) : ℚ :=
  (∑ t : Triple, parityIndicator (p t.1) (q t.2.1) (r t.2.2) rhs) / 1000000
theorem independent_product_sum (p q r : Index → ℚ) :
    (∑ t : Triple, p t.1 * q t.2.1 * r t.2.2) =
      (∑ i, p i) * (∑ j, q j) * (∑ k, r k) := by
  simp only [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]
  simp_rw [← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]
theorem unconditionedScore_eq (p q r : Index → Bool) (rhs : Bool) :
    unconditionedScore p q r rhs =
      (1 + sign rhs * bias p * bias q * bias r) / 2 := by
  have hp := independent_product_sum
    (fun i => sign (p i)) (fun i => sign (q i)) (fun i => sign (r i))
  have hs : (∑ t : Triple, sign rhs * sign (p t.1) * sign (q t.2.1) * sign (r t.2.2)) =
      sign rhs * ((∑ i, sign (p i)) * (∑ j, sign (q j)) * (∑ k, sign (r k))) := by
    rw [← hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring
  unfold unconditionedScore
  simp_rw [parityIndicator_eq, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  unfold bias
  norm_num
  ring
theorem unconditionedScore_le_one (p q r : Index → Bool) (rhs : Bool) :
    unconditionedScore p q r rhs ≤ 1 := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset Triple))
    (fun t _ => parityIndicator_le_one (p t.1) (q t.2.1) (r t.2.2) rhs)
  norm_num [Fintype.card_prod, Fintype.card_fin] at h
  unfold unconditionedScore
  linarith
theorem signed_product_of_failure (a b c rhs : Bool) (x y z : ℚ)
    (h : (xor (xor a b) c == rhs) = false) :
    sign rhs * x * y * z = -((sign a * x) * (sign b * y) * (sign c * z)) := by
  cases a <;> cases b <;> cases c <;> cases rhs <;>
    simp_all [sign]
theorem unconditionedScore_le_half_of_failure (p q r : Index → Bool) (rhs : Bool)
    (h : (xor (xor (majorityBit p) (majorityBit q)) (majorityBit r) == rhs) = false) :
    unconditionedScore p q r rhs ≤ 1 / 2 := by
  have hn := mul_nonneg
    (mul_nonneg (majority_aligned_nonneg p) (majority_aligned_nonneg q))
    (majority_aligned_nonneg r)
  rw [unconditionedScore_eq,
    signed_product_of_failure (majorityBit p) (majorityBit q) (majorityBit r)
      rhs (bias p) (bias q) (bias r) h]
  linarith
theorem unconditionedScore_le (p q r : Index → Bool) (rhs : Bool) :
    unconditionedScore p q r rhs ≤
      (1 + parityIndicator (majorityBit p) (majorityBit q) (majorityBit r) rhs) / 2 := by
  cases h : (xor (xor (majorityBit p) (majorityBit q)) (majorityBit r) == rhs) with
  | false =>
    have hi : parityIndicator (majorityBit p) (majorityBit q) (majorityBit r) rhs = 0 := by
      unfold parityIndicator
      rw [h]
      rfl
    rw [hi, add_zero]
    exact unconditionedScore_le_half_of_failure p q r rhs h
  | true =>
    have hi : parityIndicator (majorityBit p) (majorityBit q) (majorityBit r) rhs = 1 := by
      unfold parityIndicator
      rw [h]
      rfl
    rw [hi]
    norm_num
    exact unconditionedScore_le_one p q r rhs
theorem condition_970200_le {T : Type 0} [Fintype T]
    (good : T → Prop) [DecidablePred good]
    (_hT : Fintype.card T = 1000000)
    (hgood : Fintype.card {t : T // good t} = 970200)
    (f : T → ℚ) (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∀ t, f t ≤ 1) :
    (∑ t : {t : T // good t}, f t.val) / 970200 ≤
      (∑ t : T, f t) / 1000000 + 3 / 100 := by
  classical
  have hsplit := Fintype.sum_subtype_add_sum_subtype good f
  have hn : 0 ≤ ∑ t : {t : T // ¬good t}, f t.val :=
    Finset.sum_nonneg (fun t _ => hf0 t.val)
  have hle : (∑ t : {t : T // good t}, f t.val) ≤ ∑ t : T, f t := by
    linarith
  have hcap := Finset.sum_le_sum (s := (Finset.univ : Finset {t : T // good t}))
    (fun t _ => hf1 t.val)
  simp only [Finset.sum_const, Finset.card_univ, hgood, nsmul_eq_mul] at hcap
  norm_num at hcap
  linarith
public def conditionedScore (good : Triple → Prop) [DecidablePred good]
    (p q r : Index → Bool) (rhs : Bool) : ℚ :=
  (∑ t : {t : Triple // good t},
    parityIndicator (p t.val.1) (q t.val.2.1) (r t.val.2.2) rhs) / 970200
theorem conditionedScore_le (good : Triple → Prop) [DecidablePred good]
    (hgood : Fintype.card {t : Triple // good t} = 970200)
    (p q r : Index → Bool) (rhs : Bool) :
    conditionedScore good p q r rhs ≤
      (1 + parityIndicator (majorityBit p) (majorityBit q) (majorityBit r) rhs) / 2 + 3 / 100 := by
  have hcond := condition_970200_le good
    (by norm_num [Fintype.card_prod, Fintype.card_fin]) hgood
    (fun t => parityIndicator (p t.1) (q t.2.1) (r t.2.2) rhs)
    (fun t => parityIndicator_nonneg _ _ _ _)
    (fun t => parityIndicator_le_one _ _ _ _)
  have hmaj := unconditionedScore_le p q r rhs
  change conditionedScore good p q r rhs ≤ unconditionedScore p q r rhs + 3 / 100 at hcond
  linarith
end UniqueGamesTheorem.Outer.Clone100Counting
end
end OAI
end
-- [MOD 159] OAI.Computability.UniqueGames.Reduction.MachineTransfer
section
namespace OAI
namespace UniqueGamesTheorem.Reduction.MachineTransfer
open Turing
public abbrev alphabet (α β : Type) : Bool → Type
  | false => α
  | true => β
variable {α β : Type} [Fintype α] [Fintype β]
public def loop (f : α → β) (fallback : β) :
    TM2.Stmt (alphabet α β) Unit (Option β) :=
  .pop false (fun _ head => head.map f)
    (.branch Option.isSome
      (.push true (fun state => state.getD fallback) (.goto fun _ => ()))
      .halt)
public def machine (f : α → β) (fallback : β) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := alphabet α β
  Λ := Unit
  main := ()
  σ := Option β
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype α)
  m _ := loop f fallback
public def tapeStacks (input : List α) (output : List β) :
    (side : Bool) → List (alphabet α β side)
  | false => input
  | true => output
public def running (f : α → β) (fallback : β) (input : List α) (output : List β)
    (state : Option β) : (machine f fallback).Cfg :=
  ⟨some (), state, tapeStacks input output⟩
public def halted (f : α → β) (fallback : β) (output : List β) : (machine f fallback).Cfg :=
  ⟨none, none, tapeStacks (α := α) [] output⟩
omit [Fintype α] [Fintype β] in
theorem update_input (input replacement : List α) (output : List β) :
    Function.update (tapeStacks input output) false replacement = tapeStacks replacement output := by
  funext side
  cases side <;> rfl
omit [Fintype α] [Fintype β] in
theorem update_output (input : List α) (output replacement : List β) :
    Function.update (tapeStacks input output) true replacement = tapeStacks input replacement := by
  funext side
  cases side <;> rfl
theorem step_empty (f : α → β) (fallback : β) (output : List β) (state : Option β) :
    (machine f fallback).step (running f fallback [] output state) =
      some (halted f fallback output) := by
  change some (TM2.stepAux (loop f fallback) state (tapeStacks (α := α) [] output)) = _
  simp [loop, TM2.stepAux, tapeStacks, halted, Function.update]
  rw [update_input]
  rfl
theorem step_cons (f : α → β) (fallback : β) (head : α) (input : List α)
    (output : List β) (state : Option β) :
    (machine f fallback).step (running f fallback (head :: input) output state) =
      some (running f fallback input (f head :: output) (some (f head))) := by
  change some (TM2.stepAux (loop f fallback) state (tapeStacks (head :: input) output)) = _
  simp [loop, TM2.stepAux, tapeStacks, running, Function.update]
  rw [update_input, update_output]
  rfl
public def next (f : α → β) (fallback : β) (configuration : Option (machine f fallback).Cfg) :
    Option (machine f fallback).Cfg := configuration.bind (machine f fallback).step
theorem transfer_steps (f : α → β) (fallback : β) (input : List α) (output : List β)
    (state : Option β) :
    (next f fallback)^[input.length + 1] (some (running f fallback input output state)) =
      some (halted f fallback (input.reverse.map f ++ output)) := by
  induction input generalizing output state with
  | nil =>
    simpa only [List.length_nil, Nat.zero_add, Function.iterate_one, next,
      Option.bind_some, List.reverse_nil, List.map_nil, List.nil_append]
      using step_empty f fallback output state
  | cons head input ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (next f fallback)^[input.length + 1]
      ((machine f fallback).step (running f fallback (head :: input) output state)) = _
    rw [step_cons, ih]
    simp only [List.reverse_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]
theorem initList_eq (f : α → β) (fallback : β) (input : List α) :
    initList (machine f fallback) input = running f fallback input [] none := by
  unfold initList running
  congr 1
  funext side
  cases side <;> rfl
theorem haltList_eq (f : α → β) (fallback : β) (output : List β) :
    haltList (machine f fallback) output = halted f fallback output := by
  unfold haltList halted
  congr 1
  funext side
  cases side <;> rfl
theorem transfer_init_steps (f : α → β) (fallback : β) (input : List α) :
    (next f fallback)^[input.length + 1] (some (initList (machine f fallback) input)) =
      some (haltList (machine f fallback) (input.reverse.map f)) := by
  calc
    _ = (next f fallback)^[input.length + 1]
        (some (running f fallback input [] none)) :=
      congrArg (fun c => (next f fallback)^[input.length + 1] (some c))
        (initList_eq f fallback input)
    _ = some (halted f fallback (input.reverse.map f)) := by
      simpa only [List.append_nil] using transfer_steps f fallback input [] none
    _ = _ := congrArg some (haltList_eq f fallback (input.reverse.map f)).symm
public def outputsInTime (f : α → β) (fallback : β) (input : List α) :
    TM2OutputsInTime (machine f fallback) input (some (input.reverse.map f))
      (input.length + 1) where
  steps := input.length + 1
  evals_in_steps := transfer_init_steps f fallback input
  steps_le_m := Nat.le_refl _
@[simp] theorem outputsInTime_steps (f : α → β) (fallback : β) (input : List α) :
    (outputsInTime f fallback input).steps = input.length + 1 := rfl
public noncomputable def computableInPolyTime (f : α → β) (fallback : β) :
    TM2ComputableInPolyTime (id : List α → List α) (id : List β → List β)
      (fun input => input.reverse.map f) where
  tm := machine f fallback
  inputAlphabet := Equiv.refl α
  outputAlphabet := Equiv.refl β
  time := Polynomial.X + 1
  outputsFun input := by
    change TM2OutputsInTime (machine f fallback) (input.map id)
      (some ((input.reverse.map f).map id))
      ((Polynomial.X + 1 : Polynomial Nat).eval input.length)
    have hi := @List.map_id ((machine f fallback).Γ (machine f fallback).k₀) input
    have ho := @List.map_id ((machine f fallback).Γ (machine f fallback).k₁)
      (input.reverse.map f)
    erw [hi, ho]
    simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      using outputsInTime f fallback input
variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
public def exitAt (dst : K) (exit : Option Λ) : TM2.Stmt Γ Λ (σ × Option (Γ dst)) :=
  match exit with
  | none => .halt
  | some label => .goto fun _ => label
public def loopAt (src dst : K) (f : Γ src → Γ dst) (fallback : Γ dst)
    (loopLabel : Λ) (exit : Option Λ) : TM2.Stmt Γ Λ (σ × Option (Γ dst)) :=
  .pop src (fun state head => (state.1, head.map f))
    (.branch (fun state => state.2.isSome)
      (.push dst (fun state => state.2.getD fallback) (.goto fun _ => loopLabel))
      (exitAt dst exit))
public def tapesAt (src dst : K) (base : (k : K) → List (Γ k))
    (input : List (Γ src)) (output : List (Γ dst)) : (k : K) → List (Γ k) :=
  Function.update (Function.update base src input) dst output
@[simp] theorem tapesAt_src (src dst : K) (distinct : src ≠ dst)
    (base : (k : K) → List (Γ k)) (input : List (Γ src)) (output : List (Γ dst)) :
    tapesAt src dst base input output src = input := by
  simp [tapesAt, distinct]
@[simp] theorem tapesAt_dst (src dst : K)
    (base : (k : K) → List (Γ k)) (input : List (Γ src)) (output : List (Γ dst)) :
    tapesAt src dst base input output dst = output := by
  simp [tapesAt]
theorem tapesAt_other (src dst k : K) (notSrc : k ≠ src) (notDst : k ≠ dst)
    (base : (k : K) → List (Γ k)) (input : List (Γ src)) (output : List (Γ dst)) :
    tapesAt src dst base input output k = base k := by
  simp [tapesAt, notSrc, notDst]
@[simp] theorem tapesAt_self (src dst : K) (base : (k : K) → List (Γ k)) :
    tapesAt src dst base (base src) (base dst) = base := by
  simp [tapesAt]
theorem update_tapesAt_src (src dst : K) (distinct : src ≠ dst)
    (base : (k : K) → List (Γ k)) (input replacement : List (Γ src))
    (output : List (Γ dst)) :
    Function.update (tapesAt src dst base input output) src replacement =
      tapesAt src dst base replacement output := by
  funext k
  by_cases hs : k = src
  · subst k
    simp [tapesAt, distinct]
  · by_cases hd : k = dst
    · subst k
      simp [tapesAt, Ne.symm distinct]
    · simp [tapesAt, hs, hd]
theorem update_tapesAt_dst (src dst : K)
    (base : (k : K) → List (Γ k)) (input : List (Γ src))
    (output replacement : List (Γ dst)) :
    Function.update (tapesAt src dst base input output) dst replacement =
      tapesAt src dst base input replacement := by
  funext k
  by_cases hd : k = dst
  · subst k
    simp [tapesAt]
  · simp [tapesAt, hd]
public def nextAt (dst : K) (program : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (configuration : Option (TM2.Cfg Γ Λ (σ × Option (Γ dst)))) :
    Option (TM2.Cfg Γ Λ (σ × Option (Γ dst))) :=
  configuration.bind (TM2.step program)
theorem stepAt_empty (src dst : K) (distinct : src ≠ dst)
    (f : Γ src → Γ dst) (fallback : Γ dst) (loopLabel : Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (atLoop : program loopLabel = loopAt src dst f fallback loopLabel exit)
    (base : (k : K) → List (Γ k)) (output : List (Γ dst))
    (ambient : σ) (register : Option (Γ dst)) :
    TM2.step program ⟨some loopLabel, (ambient, register), tapesAt src dst base [] output⟩ =
      some ⟨exit, (ambient, none), tapesAt src dst base [] output⟩ := by
  change some (TM2.stepAux (program loopLabel) (ambient, register)
    (tapesAt src dst base [] output)) = _
  rw [atLoop]
  cases exit <;>
    simp [loopAt, exitAt, TM2.stepAux, tapesAt_src, distinct, update_tapesAt_src]
theorem stepAt_cons (src dst : K) (distinct : src ≠ dst)
    (f : Γ src → Γ dst) (fallback : Γ dst) (loopLabel : Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (atLoop : program loopLabel = loopAt src dst f fallback loopLabel exit)
    (base : (k : K) → List (Γ k)) (head : Γ src) (input : List (Γ src))
    (output : List (Γ dst)) (ambient : σ) (register : Option (Γ dst)) :
    TM2.step program
      ⟨some loopLabel, (ambient, register), tapesAt src dst base (head :: input) output⟩ =
      some ⟨some loopLabel, (ambient, some (f head)),
        tapesAt src dst base input (f head :: output)⟩ := by
  change some (TM2.stepAux (program loopLabel) (ambient, register)
    (tapesAt src dst base (head :: input) output)) = _
  rw [atLoop]
  simp [loopAt, TM2.stepAux, tapesAt_src, tapesAt_dst, distinct,
    update_tapesAt_src, update_tapesAt_dst]
theorem transferAt_steps (src dst : K) (distinct : src ≠ dst)
    (f : Γ src → Γ dst) (fallback : Γ dst) (loopLabel : Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (atLoop : program loopLabel = loopAt src dst f fallback loopLabel exit)
    (base : (k : K) → List (Γ k)) (input : List (Γ src)) (output : List (Γ dst))
    (ambient : σ) (register : Option (Γ dst)) :
    (nextAt dst program)^[input.length + 1]
      (some ⟨some loopLabel, (ambient, register), tapesAt src dst base input output⟩) =
      some ⟨exit, (ambient, none), tapesAt src dst base [] (input.reverse.map f ++ output)⟩ := by
  induction input generalizing output register with
  | nil =>
    simpa only [List.length_nil, Nat.zero_add, Function.iterate_one, nextAt,
      Option.bind_some, List.reverse_nil, List.map_nil, List.nil_append]
      using stepAt_empty src dst distinct f fallback loopLabel exit program atLoop base output
        ambient register
  | cons head input ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (nextAt dst program)^[input.length + 1]
      (TM2.step program
        ⟨some loopLabel, (ambient, register), tapesAt src dst base (head :: input) output⟩) = _
    rw [stepAt_cons src dst distinct f fallback loopLabel exit program atLoop, ih]
    simp only [List.reverse_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]
theorem transferAt_fromTapes (src dst : K) (distinct : src ≠ dst)
    (f : Γ src → Γ dst) (fallback : Γ dst) (loopLabel : Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (atLoop : program loopLabel = loopAt src dst f fallback loopLabel exit)
    (base : (k : K) → List (Γ k)) (ambient : σ) (register : Option (Γ dst)) :
    (nextAt dst program)^[(base src).length + 1]
      (some ⟨some loopLabel, (ambient, register), base⟩) =
      some ⟨exit, (ambient, none),
        tapesAt src dst base [] ((base src).reverse.map f ++ base dst)⟩ := by
  simpa only [tapesAt_self] using
    transferAt_steps src dst distinct f fallback loopLabel exit program atLoop base
      (base src) (base dst) ambient register
public def transferAtInTime (src dst : K) (distinct : src ≠ dst)
    (f : Γ src → Γ dst) (fallback : Γ dst) (loopLabel : Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt Γ Λ (σ × Option (Γ dst)))
    (atLoop : program loopLabel = loopAt src dst f fallback loopLabel exit)
    (base : (k : K) → List (Γ k)) (ambient : σ) (register : Option (Γ dst)) :
    StateTransition.EvalsToInTime (TM2.step program)
      ⟨some loopLabel, (ambient, register), base⟩
      (some ⟨exit, (ambient, none),
        tapesAt src dst base [] ((base src).reverse.map f ++ base dst)⟩)
      ((base src).length + 1) where
  steps := (base src).length + 1
  evals_in_steps := transferAt_fromTapes src dst distinct f fallback loopLabel exit
    program atLoop base ambient register
  steps_le_m := Nat.le_refl _
end UniqueGamesTheorem.Reduction.MachineTransfer
end OAI
end
-- [MOD 160] OAI.Computability.UniqueGames.Machines.MachineUnaryAddAt
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachineUnaryAddAt
open Turing
open Reduction.MachineTransfer
variable {K Λ σ : Type} [DecidableEq K]
public abbrev Alphabet (_ : K) := Bool
public def finish (destination : K) (exit : Option Λ) :
    TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool) :=
  .load (fun state => (state.1, none)) (exitAt destination exit)
public def loop (source destination : K) (loopLabel : Λ) (exit : Option Λ) :
    TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool) :=
  .pop source (fun state head => (state.1, head))
    (.branch (fun state => state.2.getD false)
      (.push destination (fun _ => true) (.goto fun _ => loopLabel))
      (.branch (fun state => state.2.isSome)
        (.push source (fun _ => false) (finish destination exit))
        (finish destination exit)))
public def unaryTapes (source destination : K) (base : K → List Bool) (a b : Nat)
    (sourceSuffix destinationSuffix : List Bool) : K → List Bool :=
  tapesAt source destination base (encodeWord a ++ sourceSuffix)
    (encodeWord b ++ destinationSuffix)
@[simp] theorem unaryTapes_source (source destination : K) (distinct : source ≠ destination)
    (base : K → List Bool) (a b : Nat) (sourceSuffix destinationSuffix : List Bool) :
    unaryTapes source destination base a b sourceSuffix destinationSuffix source =
      encodeWord a ++ sourceSuffix := by
  simp [unaryTapes, distinct]
@[simp] theorem unaryTapes_destination (source destination : K)
    (base : K → List Bool) (a b : Nat) (sourceSuffix destinationSuffix : List Bool) :
    unaryTapes source destination base a b sourceSuffix destinationSuffix destination =
      encodeWord b ++ destinationSuffix := by
  simp [unaryTapes]
theorem update_source (source destination : K) (distinct : source ≠ destination)
    (base : K → List Bool) (input output replacement : List Bool) :
    Function.update (tapesAt source destination base input output) source replacement =
      tapesAt source destination base replacement output := by
  funext k
  by_cases hs : k = source
  · subst k
    simp [tapesAt, distinct]
  · by_cases hd : k = destination
    · subst k
      simp [tapesAt, Ne.symm distinct]
    · simp [tapesAt, hs, hd]
theorem update_destination (source destination : K)
    (base : K → List Bool) (input output replacement : List Bool) :
    Function.update (tapesAt source destination base input output) destination replacement =
      tapesAt source destination base input replacement := by
  funext k
  by_cases hd : k = destination
  · subst k
    simp [tapesAt]
  · simp [tapesAt, hd]
theorem stepAux_true (source destination : K) (distinct : source ≠ destination)
    (loopLabel : Λ) (exit : Option Λ) (base : K → List Bool)
    (input output : List Bool) (ambient : σ) (register : Option Bool) :
    TM2.stepAux (loop source destination loopLabel exit) (ambient, register)
      (tapesAt source destination base (true :: input) output) =
      ⟨some loopLabel, (ambient, some true),
        tapesAt source destination base input (true :: output)⟩ := by
  simp [loop, TM2.stepAux, distinct, update_source, update_destination]
theorem stepAux_false (source destination : K) (distinct : source ≠ destination)
    (loopLabel : Λ) (exit : Option Λ) (base : K → List Bool)
    (input output : List Bool) (ambient : σ) (register : Option Bool) :
    TM2.stepAux (loop source destination loopLabel exit) (ambient, register)
      (tapesAt source destination base (false :: input) output) =
      ⟨exit, (ambient, none), tapesAt source destination base (false :: input) output⟩ := by
  cases exit <;> simp [loop, finish, exitAt, TM2.stepAux, distinct, update_source]
theorem stepAux_succ (source destination : K) (distinct : source ≠ destination)
    (loopLabel : Λ) (exit : Option Λ) (base : K → List Bool) (a b : Nat)
    (sourceSuffix destinationSuffix : List Bool) (ambient : σ) (register : Option Bool) :
    TM2.stepAux (loop source destination loopLabel exit) (ambient, register)
      (unaryTapes source destination base (a + 1) b sourceSuffix destinationSuffix) =
      ⟨some loopLabel, (ambient, some true),
        unaryTapes source destination base a (b + 1) sourceSuffix destinationSuffix⟩ := by
  simpa only [unaryTapes, encodeWord, List.replicate_succ, List.cons_append] using
    stepAux_true source destination distinct loopLabel exit base
      (encodeWord a ++ sourceSuffix) (encodeWord b ++ destinationSuffix) ambient register
theorem stepAux_zero (source destination : K) (distinct : source ≠ destination)
    (loopLabel : Λ) (exit : Option Λ) (base : K → List Bool) (b : Nat)
    (sourceSuffix destinationSuffix : List Bool) (ambient : σ) (register : Option Bool) :
    TM2.stepAux (loop source destination loopLabel exit) (ambient, register)
      (unaryTapes source destination base 0 b sourceSuffix destinationSuffix) =
      ⟨exit, (ambient, none),
        unaryTapes source destination base 0 b sourceSuffix destinationSuffix⟩ := by
  simpa only [unaryTapes, encodeWord, List.replicate_zero, List.nil_append,
    List.singleton_append] using
    stepAux_false source destination distinct loopLabel exit base sourceSuffix
      (encodeWord b ++ destinationSuffix) ambient register
theorem step_succ (source destination : K) (distinct : source ≠ destination)
    (loopLabel : Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool))
    (atLoop : program loopLabel = loop source destination loopLabel exit)
    (base : K → List Bool) (a b : Nat) (sourceSuffix destinationSuffix : List Bool)
    (ambient : σ) (register : Option Bool) :
    TM2.step program ⟨some loopLabel, (ambient, register),
      unaryTapes source destination base (a + 1) b sourceSuffix destinationSuffix⟩ =
      some ⟨some loopLabel, (ambient, some true),
        unaryTapes source destination base a (b + 1) sourceSuffix destinationSuffix⟩ := by
  change some (TM2.stepAux (program loopLabel) (ambient, register)
    (unaryTapes source destination base (a + 1) b sourceSuffix destinationSuffix)) = _
  rw [atLoop, stepAux_succ source destination distinct]
theorem step_zero (source destination : K) (distinct : source ≠ destination)
    (loopLabel : Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool))
    (atLoop : program loopLabel = loop source destination loopLabel exit)
    (base : K → List Bool) (b : Nat) (sourceSuffix destinationSuffix : List Bool)
    (ambient : σ) (register : Option Bool) :
    TM2.step program ⟨some loopLabel, (ambient, register),
      unaryTapes source destination base 0 b sourceSuffix destinationSuffix⟩ =
      some ⟨exit, (ambient, none),
        unaryTapes source destination base 0 b sourceSuffix destinationSuffix⟩ := by
  change some (TM2.stepAux (program loopLabel) (ambient, register)
    (unaryTapes source destination base 0 b sourceSuffix destinationSuffix)) = _
  rw [atLoop, stepAux_zero source destination distinct]
theorem addTrace (source destination : K) (distinct : source ≠ destination)
    (loopLabel : Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool))
    (atLoop : program loopLabel = loop source destination loopLabel exit)
    (base : K → List Bool) (a b : Nat) (sourceSuffix destinationSuffix : List Bool)
    (ambient : σ) (register : Option Bool) :
    (MachineComposition.advance (TM2.step program))^[a + 1]
      (some ⟨some loopLabel, (ambient, register),
        unaryTapes source destination base a b sourceSuffix destinationSuffix⟩) =
      some ⟨exit, (ambient, none),
        unaryTapes source destination base 0 (a + b) sourceSuffix destinationSuffix⟩ := by
  induction a generalizing b register with
  | zero =>
    simpa only [Nat.zero_add, Function.iterate_one, MachineComposition.advance_some] using
      step_zero source destination distinct loopLabel exit program atLoop
        base b sourceSuffix destinationSuffix ambient register
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    change (MachineComposition.advance (TM2.step program))^[a + 1]
      (TM2.step program ⟨some loopLabel, (ambient, register),
        unaryTapes source destination base (a + 1) b sourceSuffix destinationSuffix⟩) = _
    rw [step_succ source destination distinct loopLabel exit program atLoop]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (b + 1) (some true)
theorem addFromTapes (source destination : K) (distinct : source ≠ destination)
    (loopLabel : Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool))
    (atLoop : program loopLabel = loop source destination loopLabel exit)
    (base : K → List Bool) (a b : Nat) (sourceSuffix destinationSuffix : List Bool)
    (sourceInput : base source = encodeWord a ++ sourceSuffix)
    (destinationInput : base destination = encodeWord b ++ destinationSuffix)
    (ambient : σ) (register : Option Bool) :
    (MachineComposition.advance (TM2.step program))^[a + 1]
      (some ⟨some loopLabel, (ambient, register), base⟩) =
      some ⟨exit, (ambient, none),
        unaryTapes source destination base 0 (a + b) sourceSuffix destinationSuffix⟩ := by
  have hbase : unaryTapes source destination base a b sourceSuffix destinationSuffix =
      base := by
    simp only [unaryTapes, ← sourceInput, ← destinationInput, tapesAt_self]
  have h := addTrace source destination distinct loopLabel exit program atLoop
    base a b sourceSuffix destinationSuffix ambient register
  rw [hbase] at h
  exact h
end UniqueGamesTheorem.Foundations.Complexity.MachineUnaryAddAt
end
end OAI
end
-- [MOD 161] OAI.Computability.UniqueGames.Machines.MachineTupleOdometer
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineTupleOdometer
open Turing
open Reduction.MachineTransfer
variable {K Λ σ : Type} [DecidableEq K]
public abbrev Alphabet (_ : K) := Bool
public abbrev digitTapes (current remaining : K) (base : K → List Bool) (d r : ℕ)
    (currentSuffix remainingSuffix : List Bool) : K → List Bool :=
  MachineUnaryAddAt.unaryTapes current remaining base d r currentSuffix remainingSuffix
public def increment (current remaining : K) (doneLabel resetLabel : Λ) :
    TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool) :=
  .peek remaining (fun state head => (state.1, head))
    (.branch (fun state => state.2.getD false)
      (.pop remaining (fun state _ => (state.1, none))
        (.push current (fun _ => true) (.goto fun _ => doneLabel)))
      (.load (fun state => (state.1, none)) (.goto fun _ => resetLabel)))
public def reset (current remaining : K) (resetLabel carryLabel : Λ) :
    TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool) :=
  MachineUnaryAddAt.loop current remaining resetLabel (some carryLabel)
theorem update_current (current remaining : K) (distinct : current ≠ remaining)
    (base : K → List Bool) (input output replacement : List Bool) :
    Function.update (tapesAt current remaining base input output) current replacement =
      tapesAt current remaining base replacement output := by
  funext k
  by_cases hc : k = current
  · subst k; simp [tapesAt, distinct]
  · by_cases hr : k = remaining
    · subst k; simp [tapesAt, Ne.symm distinct]
    · simp [tapesAt, hc, hr]
theorem update_remaining (current remaining : K)
    (base : K → List Bool) (input output replacement : List Bool) :
    Function.update (tapesAt current remaining base input output) remaining replacement =
      tapesAt current remaining base input replacement := by
  simp [tapesAt]
theorem stepAux_increment_succ (current remaining : K) (distinct : current ≠ remaining)
    (doneLabel resetLabel : Λ) (base : K → List Bool) (d r : ℕ)
    (currentSuffix remainingSuffix : List Bool) (ambient : σ) (register : Option Bool) :
    TM2.stepAux (increment current remaining doneLabel resetLabel) (ambient, register)
      (digitTapes current remaining base d (r + 1) currentSuffix remainingSuffix) =
      ⟨some doneLabel, (ambient, none),
        digitTapes current remaining base (d + 1) r currentSuffix remainingSuffix⟩ := by
  simp [increment, TM2.stepAux, digitTapes, MachineUnaryAddAt.unaryTapes,
    distinct, encodeWord, List.replicate_succ, update_current, update_remaining]
theorem stepAux_increment_zero (current remaining : K) (distinct : current ≠ remaining)
    (doneLabel resetLabel : Λ) (base : K → List Bool) (d : ℕ)
    (currentSuffix remainingSuffix : List Bool) (ambient : σ) (register : Option Bool) :
    TM2.stepAux (increment current remaining doneLabel resetLabel) (ambient, register)
      (digitTapes current remaining base d 0 currentSuffix remainingSuffix) =
      ⟨some resetLabel, (ambient, none),
        digitTapes current remaining base d 0 currentSuffix remainingSuffix⟩ := by
  simp [increment, TM2.stepAux, digitTapes, MachineUnaryAddAt.unaryTapes,
    distinct, encodeWord]
theorem incrementStep_succ (current remaining : K) (distinct : current ≠ remaining)
    (checkLabel doneLabel resetLabel : Λ)
    (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool))
    (atCheck : program checkLabel = increment current remaining doneLabel resetLabel)
    (base : K → List Bool) (d r : ℕ) (currentSuffix remainingSuffix : List Bool)
    (ambient : σ) (register : Option Bool) :
    TM2.step program ⟨some checkLabel, (ambient, register),
      digitTapes current remaining base d (r + 1) currentSuffix remainingSuffix⟩ =
      some ⟨some doneLabel, (ambient, none),
        digitTapes current remaining base (d + 1) r currentSuffix remainingSuffix⟩ := by
  change some (TM2.stepAux (program checkLabel) (ambient, register) _) = _
  rw [atCheck, stepAux_increment_succ current remaining distinct]
theorem incrementStep_zero (current remaining : K) (distinct : current ≠ remaining)
    (checkLabel doneLabel resetLabel : Λ)
    (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool))
    (atCheck : program checkLabel = increment current remaining doneLabel resetLabel)
    (base : K → List Bool) (d : ℕ) (currentSuffix remainingSuffix : List Bool)
    (ambient : σ) (register : Option Bool) :
    TM2.step program ⟨some checkLabel, (ambient, register),
      digitTapes current remaining base d 0 currentSuffix remainingSuffix⟩ =
      some ⟨some resetLabel, (ambient, none),
        digitTapes current remaining base d 0 currentSuffix remainingSuffix⟩ := by
  change some (TM2.stepAux (program checkLabel) (ambient, register) _) = _
  rw [atCheck, stepAux_increment_zero current remaining distinct]
theorem resetTrace (current remaining : K) (distinct : current ≠ remaining)
    (resetLabel carryLabel : Λ)
    (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool))
    (atReset : program resetLabel = reset current remaining resetLabel carryLabel)
    (base : K → List Bool) (d r : ℕ) (currentSuffix remainingSuffix : List Bool)
    (ambient : σ) (register : Option Bool) :
    (MachineComposition.advance (TM2.step program))^[d + 1]
      (some ⟨some resetLabel, (ambient, register),
        digitTapes current remaining base d r currentSuffix remainingSuffix⟩) =
      some ⟨some carryLabel, (ambient, none),
        digitTapes current remaining base 0 (d + r) currentSuffix remainingSuffix⟩ :=
  MachineUnaryAddAt.addTrace current remaining distinct resetLabel (some carryLabel)
    program atReset base d r currentSuffix remainingSuffix ambient register
theorem carryTrace (current remaining : K) (distinct : current ≠ remaining)
    (checkLabel doneLabel resetLabel carryLabel : Λ)
    (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool))
    (atCheck : program checkLabel = increment current remaining doneLabel resetLabel)
    (atReset : program resetLabel = reset current remaining resetLabel carryLabel)
    (base : K → List Bool) (d : ℕ) (currentSuffix remainingSuffix : List Bool)
    (ambient : σ) (register : Option Bool) :
    (MachineComposition.advance (TM2.step program))^[d + 2]
      (some ⟨some checkLabel, (ambient, register),
        digitTapes current remaining base d 0 currentSuffix remainingSuffix⟩) =
      some ⟨some carryLabel, (ambient, none),
        digitTapes current remaining base 0 d currentSuffix remainingSuffix⟩ := by
  rw [show d + 2 = (d + 1) + 1 by omega, Function.iterate_succ_apply]
  change (MachineComposition.advance (TM2.step program))^[d + 1]
    (TM2.step program ⟨some checkLabel, (ambient, register),
      digitTapes current remaining base d 0 currentSuffix remainingSuffix⟩) = _
  rw [incrementStep_zero current remaining distinct checkLabel doneLabel resetLabel
    program atCheck]
  simpa only [Nat.add_zero] using resetTrace current remaining distinct resetLabel carryLabel
    program atReset base d 0 currentSuffix remainingSuffix ambient none
public def digitSteps (d r : ℕ) : ℕ := if r = 0 then d + 2 else 1
theorem digitTrace (current remaining : K) (distinct : current ≠ remaining)
    (checkLabel doneLabel resetLabel carryLabel : Λ)
    (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool))
    (atCheck : program checkLabel = increment current remaining doneLabel resetLabel)
    (atReset : program resetLabel = reset current remaining resetLabel carryLabel)
    (base : K → List Bool) (d r : ℕ) (currentSuffix remainingSuffix : List Bool)
    (ambient : σ) (register : Option Bool) :
    (MachineComposition.advance (TM2.step program))^[digitSteps d r]
      (some ⟨some checkLabel, (ambient, register),
        digitTapes current remaining base d r currentSuffix remainingSuffix⟩) =
      some ⟨some (if r = 0 then carryLabel else doneLabel), (ambient, none),
        digitTapes current remaining base (if r = 0 then 0 else d + 1)
          (if r = 0 then d else r - 1) currentSuffix remainingSuffix⟩ := by
  cases r with
  | zero =>
    simpa only [digitSteps, ↓reduceIte] using carryTrace current remaining distinct
      checkLabel doneLabel resetLabel carryLabel program atCheck atReset base d
      currentSuffix remainingSuffix ambient register
  | succ r =>
    simpa only [digitSteps, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Function.iterate_one, MachineComposition.advance_some] using
        incrementStep_succ current remaining distinct checkLabel doneLabel resetLabel
          program atCheck base d r currentSuffix remainingSuffix ambient register
omit [DecidableEq K] in
theorem digitSteps_le (n d r : ℕ) (hn : 0 < n) (budget : d + r = n - 1) :
    digitSteps d r ≤ n + 1 := by
  unfold digitSteps
  split <;> omega
public def digitInTime (current remaining : K) (distinct : current ≠ remaining)
    (checkLabel doneLabel resetLabel carryLabel : Λ)
    (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool))
    (atCheck : program checkLabel = increment current remaining doneLabel resetLabel)
    (atReset : program resetLabel = reset current remaining resetLabel carryLabel)
    (base : K → List Bool) (n d r : ℕ) (hn : 0 < n) (budget : d + r = n - 1)
    (currentSuffix remainingSuffix : List Bool) (ambient : σ) (register : Option Bool) :
    StateTransition.EvalsToInTime (TM2.step program)
      ⟨some checkLabel, (ambient, register),
        digitTapes current remaining base d r currentSuffix remainingSuffix⟩
      (some ⟨some (if r = 0 then carryLabel else doneLabel), (ambient, none),
        digitTapes current remaining base (if r = 0 then 0 else d + 1)
          (if r = 0 then d else r - 1) currentSuffix remainingSuffix⟩) (n + 1) where
  steps := digitSteps d r
  evals_in_steps := digitTrace current remaining distinct checkLabel doneLabel resetLabel
    carryLabel program atCheck atReset base d r currentSuffix remainingSuffix ambient register
  steps_le_m := digitSteps_le n d r hn budget
section AscendingCycle
open scoped BigOperators
public def bodyConfiguration (current remaining : K) (bodyLabel : Λ)
    (maximum remainder : ℕ) (currentSuffix remainingSuffix : List Bool)
    (ambient : ℕ → σ) (base : ℕ → K → List Bool) :
    TM2.Cfg (Alphabet (K := K)) Λ (σ × Option Bool) :=
  ⟨some bodyLabel, (ambient (remainder + 1), none),
    digitTapes current remaining (base (remainder + 1)) (maximum - remainder)
      remainder currentSuffix remainingSuffix⟩
public def checkConfiguration (current remaining : K) (checkLabel : Λ)
    (maximum remainder : ℕ) (currentSuffix remainingSuffix : List Bool)
    (ambient : ℕ → σ) (register : ℕ → Option Bool) (base : ℕ → K → List Bool) :
    TM2.Cfg (Alphabet (K := K)) Λ (σ × Option Bool) :=
  ⟨some checkLabel, (ambient remainder, register remainder),
    digitTapes current remaining (base remainder) (maximum - remainder)
      remainder currentSuffix remainingSuffix⟩
public def cycleExit (current remaining : K) (exitLabel : Λ)
    (maximum : ℕ) (currentSuffix remainingSuffix : List Bool)
    (ambient : ℕ → σ) (base : ℕ → K → List Bool) :
    TM2.Cfg (Alphabet (K := K)) Λ (σ × Option Bool) :=
  ⟨some exitLabel, (ambient 0, none),
    digitTapes current remaining (base 0) 0 maximum currentSuffix remainingSuffix⟩
public def VisitTraces (current remaining : K) (bodyLabel checkLabel : Λ)
    (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool))
    (maximum count : ℕ) (currentSuffix remainingSuffix : List Bool)
    (ambient : ℕ → σ) (register : ℕ → Option Bool) (base : ℕ → K → List Bool)
    (cost : ℕ → ℕ) : Prop :=
  ∀ r, r ≤ count → (MachineComposition.advance (TM2.step program))^[cost r]
    (some (bodyConfiguration current remaining bodyLabel maximum r
      currentSuffix remainingSuffix ambient base)) =
    some (checkConfiguration current remaining checkLabel maximum r
      currentSuffix remainingSuffix ambient register base)
public def cycleSteps (cost : ℕ → ℕ) (maximum count : ℕ) : ℕ :=
  (∑ r ∈ Finset.range (count + 1), cost r) + count + maximum + 2
theorem cycleSteps_zero (cost : ℕ → ℕ) (maximum : ℕ) :
    cycleSteps cost maximum 0 = (maximum + 2) + cost 0 := by
  simp [cycleSteps, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
theorem cycleSteps_succ (cost : ℕ → ℕ) (maximum count : ℕ) :
    cycleSteps cost maximum (count + 1) =
      (cycleSteps cost maximum count + 1) + cost (count + 1) := by
  simp only [cycleSteps, Finset.sum_range_succ]
  omega
theorem cycleTrace (current remaining : K) (distinct : current ≠ remaining)
    (bodyLabel checkLabel resetLabel exitLabel : Λ)
    (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool))
    (atCheck : program checkLabel = increment current remaining bodyLabel resetLabel)
    (atReset : program resetLabel = reset current remaining resetLabel exitLabel)
    (maximum count : ℕ) (hcount : count ≤ maximum)
    (currentSuffix remainingSuffix : List Bool) (ambient : ℕ → σ)
    (register : ℕ → Option Bool) (base : ℕ → K → List Bool) (cost : ℕ → ℕ)
    (visits : VisitTraces current remaining bodyLabel checkLabel program maximum count
      currentSuffix remainingSuffix ambient register base cost) :
    (MachineComposition.advance (TM2.step program))^[cycleSteps cost maximum count]
      (some (bodyConfiguration current remaining bodyLabel maximum count
        currentSuffix remainingSuffix ambient base)) =
      some (cycleExit current remaining exitLabel maximum
        currentSuffix remainingSuffix ambient base) := by
  induction count with
  | zero =>
    rw [cycleSteps_zero, Function.iterate_add_apply, visits 0 (Nat.le_refl 0)]
    simpa only [checkConfiguration, cycleExit, Nat.sub_zero] using
      carryTrace current remaining distinct checkLabel bodyLabel resetLabel exitLabel
        program atCheck atReset (base 0) maximum currentSuffix remainingSuffix
        (ambient 0) (register 0)
  | succ count ih =>
    rw [cycleSteps_succ, Function.iterate_add_apply, visits (count + 1) (Nat.le_refl _),
      Function.iterate_succ_apply]
    change (MachineComposition.advance (TM2.step program))^[cycleSteps cost maximum count]
      (TM2.step program ⟨some checkLabel, (ambient (count + 1), register (count + 1)),
        digitTapes current remaining (base (count + 1)) (maximum - (count + 1))
          (count + 1) currentSuffix remainingSuffix⟩) = _
    rw [incrementStep_succ current remaining distinct checkLabel bodyLabel resetLabel
      program atCheck]
    have hnext : maximum - (count + 1) + 1 = maximum - count := by omega
    rw [hnext]
    exact ih (by omega) (fun r hr => visits r (by omega))
public def ascendingCycleInTime (current remaining : K) (distinct : current ≠ remaining)
    (bodyLabel checkLabel resetLabel exitLabel : Λ)
    (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool))
    (atCheck : program checkLabel = increment current remaining bodyLabel resetLabel)
    (atReset : program resetLabel = reset current remaining resetLabel exitLabel)
    (n : ℕ) (hn : 0 < n) (currentSuffix remainingSuffix : List Bool)
    (ambient : ℕ → σ) (register : ℕ → Option Bool) (base : ℕ → K → List Bool)
    (cost : ℕ → ℕ) (B : ℕ)
    (visits : VisitTraces current remaining bodyLabel checkLabel program (n - 1) (n - 1)
      currentSuffix remainingSuffix ambient register base cost)
    (bodyBound : ∀ r, r < n → cost r ≤ B) :
    StateTransition.EvalsToInTime (TM2.step program)
      (bodyConfiguration current remaining bodyLabel (n - 1) (n - 1)
        currentSuffix remainingSuffix ambient base)
      (some (cycleExit current remaining exitLabel (n - 1)
        currentSuffix remainingSuffix ambient base)) (n * (B + 2)) where
  steps := cycleSteps cost (n - 1) (n - 1)
  evals_in_steps := cycleTrace current remaining distinct bodyLabel checkLabel resetLabel exitLabel
    program atCheck atReset (n - 1) (n - 1) (Nat.le_refl _) currentSuffix remainingSuffix
    ambient register base cost visits
  steps_le_m := by
    have hsum : (∑ r ∈ Finset.range n, cost r) ≤ n * B := by
      calc
        _ ≤ ∑ _r ∈ Finset.range n, B :=
          Finset.sum_le_sum (fun r hr => bodyBound r (Finset.mem_range.mp hr))
        _ = _ := by simp
    have hn' : n - 1 + 1 = n := by omega
    simp only [cycleSteps, hn', Nat.mul_add] at *
    omega
end AscendingCycle
section Order
omit [DecidableEq K]
open scoped BigOperators
public def tupleOrder (n q : ℕ) : List (Fin q → Fin n) :=
  List.ofFn (finFunctionFinEquiv (m := n) (n := q)).symm
theorem tupleOrder_dimension_zero (n : ℕ) :
    tupleOrder n 0 = [fun i => Fin.elim0 i] := by
  simp only [tupleOrder, pow_zero, List.ofFn_succ, List.ofFn_zero, List.cons.injEq,
    and_true]
  funext i
  exact Fin.elim0 i
theorem tupleRank_snoc {n q : ℕ} (tail : Fin q → Fin n) (d : Fin n) :
    (finFunctionFinEquiv (Fin.snoc tail d)).val =
      (finFunctionFinEquiv tail).val + d.val * n ^ q := by
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  rfl
theorem tupleOrder_snoc (n q : ℕ) :
    tupleOrder n (q + 1) = (List.ofFn (fun d : Fin n => d)).flatMap
      (fun d => (tupleOrder n q).map (fun tail => Fin.snoc tail d)) := by
  change List.ofFn (fun rank : Fin (n ^ q * n) =>
    (finFunctionFinEquiv (m := n) (n := q + 1)).symm rank) = _
  rw [List.ofFn_mul']
  simp only [tupleOrder, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext d
  apply congrArg List.ofFn
  funext rank
  dsimp only [Function.comp_apply]
  apply finFunctionFinEquiv.injective
  apply Fin.ext
  erw [Equiv.apply_symm_apply, tupleRank_snoc, Equiv.apply_symm_apply]
  simp [Nat.mul_comm, Nat.add_comm]
end Order
section Nested
open scoped BigOperators
public structure CycleSchedule (K σ : Type) where
  currentSuffix : List Bool
  remainingSuffix : List Bool
  ambient : ℕ → σ
  register : ℕ → Option Bool
  base : ℕ → K → List Bool
public abbrev Configuration (K Λ σ : Type) :=
  TM2.Cfg (Alphabet (K := K)) Λ (σ × Option Bool)
public inductive NestedCycle (n : ℕ) (current remaining : ℕ → K) (bodyLabel : Λ)
    (checkLabel resetLabel : ℕ → Λ)
    (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool)) :
    ℕ → Λ → Configuration K Λ σ → Configuration K Λ σ → Type where
  | leaf (exitLabel : Λ) (start finish : Configuration K Λ σ) (count : ℕ)
      (atBody : start.l = some bodyLabel) (atExit : finish.l = some exitLabel)
      (run : (MachineComposition.advance (TM2.step program))^[count] (some start) = some finish) :
      NestedCycle n current remaining bodyLabel checkLabel resetLabel program
        0 exitLabel start finish
  | node (depth : ℕ) (exitLabel : Λ) (positive : 0 < n)
      (distinct : current depth ≠ remaining depth)
      (atCheck : program (checkLabel depth) =
        increment (current depth) (remaining depth) bodyLabel (resetLabel depth))
      (atReset : program (resetLabel depth) =
        reset (current depth) (remaining depth) (resetLabel depth) exitLabel)
      (s : CycleSchedule K σ)
      (children : ∀ r : Fin n,
        NestedCycle n current remaining bodyLabel checkLabel resetLabel program
          depth (checkLabel depth)
          (bodyConfiguration (current depth) (remaining depth) bodyLabel (n - 1) r.val
            s.currentSuffix s.remainingSuffix s.ambient s.base)
          (checkConfiguration (current depth) (remaining depth) (checkLabel depth) (n - 1) r.val
            s.currentSuffix s.remainingSuffix s.ambient s.register s.base)) :
      NestedCycle n current remaining bodyLabel checkLabel resetLabel program
        (depth + 1) exitLabel
        (bodyConfiguration (current depth) (remaining depth) bodyLabel (n - 1) (n - 1)
          s.currentSuffix s.remainingSuffix s.ambient s.base)
        (cycleExit (current depth) (remaining depth) exitLabel (n - 1)
          s.currentSuffix s.remainingSuffix s.ambient s.base)
omit [DecidableEq K] in
public def counterOverhead (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => n * (counterOverhead n q + 2)
namespace NestedCycle
variable {n : ℕ} {current remaining : ℕ → K} {bodyLabel : Λ}
  {checkLabel resetLabel : ℕ → Λ}
  {program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool)}
public def steps {depth : ℕ} {exitLabel : Λ} {start finish : Configuration K Λ σ}
    (tree : NestedCycle n current remaining bodyLabel checkLabel resetLabel program
      depth exitLabel start finish) : ℕ :=
  match tree with
  | .leaf _ _ _ count _ _ _ => count
  | .node _ _ _ _ _ _ _ children =>
    cycleSteps (fun r => if hr : r < n then steps (children ⟨r, hr⟩) else 0) (n - 1) (n - 1)
termination_by depth
public def LeafBound (B : ℕ) {depth : ℕ} {exitLabel : Λ} {start finish : Configuration K Λ σ}
    (tree : NestedCycle n current remaining bodyLabel checkLabel resetLabel program
      depth exitLabel start finish) : Prop :=
  match tree with
  | .leaf _ _ _ count _ _ _ => count ≤ B
  | .node _ _ _ _ _ _ _ children => ∀ r, LeafBound B (children r)
termination_by depth
public def reverseDigit (d : Fin n) : Fin n := ⟨n - 1 - d.val, by omega⟩
public def order {depth : ℕ} {exitLabel : Λ} {start finish : Configuration K Λ σ}
    (tree : NestedCycle n current remaining bodyLabel checkLabel resetLabel program
      depth exitLabel start finish) : List (Fin depth → Fin n) :=
  match tree with
  | .leaf _ _ _ _ _ _ _ => [fun i => Fin.elim0 i]
  | .node _ _ _ _ _ _ _ children =>
    (List.ofFn (fun d : Fin n => d)).flatMap (fun d =>
      (order (children (reverseDigit d))).map (fun tail => Fin.snoc tail d))
termination_by depth
theorem trace {depth : ℕ} {exitLabel : Λ} {start finish : Configuration K Λ σ}
    (tree : NestedCycle n current remaining bodyLabel checkLabel resetLabel program
      depth exitLabel start finish) :
    (MachineComposition.advance (TM2.step program))^[tree.steps] (some start) = some finish := by
  induction tree with
  | leaf exitLabel start finish count atBody atExit run => simpa only [steps] using run
  | node depth exitLabel positive distinct atCheck atReset s children ih =>
    simp only [steps]
    apply cycleTrace (current depth) (remaining depth) distinct bodyLabel (checkLabel depth)
      (resetLabel depth) exitLabel program atCheck atReset (n - 1) (n - 1)
      (Nat.le_refl _) s.currentSuffix s.remainingSuffix s.ambient s.register s.base
      (fun r => if hr : r < n then steps (children ⟨r, hr⟩) else 0)
    intro r hr
    have hlt : r < n := by omega
    simpa only [dif_pos hlt] using ih ⟨r, hlt⟩
theorem steps_le {depth : ℕ} {exitLabel : Λ} {start finish : Configuration K Λ σ}
    (tree : NestedCycle n current remaining bodyLabel checkLabel resetLabel program
      depth exitLabel start finish) (B : ℕ) (bounded : tree.LeafBound B) :
    tree.steps ≤ n ^ depth * B + counterOverhead n depth := by
  induction tree with
  | leaf exitLabel start finish count atBody atExit run =>
    simpa only [steps, LeafBound, counterOverhead, pow_zero, Nat.one_mul, Nat.add_zero] using bounded
  | node depth exitLabel positive distinct atCheck atReset s children ih =>
    simp only [LeafBound] at bounded
    have visits : VisitTraces (current depth) (remaining depth) bodyLabel (checkLabel depth)
        program (n - 1) (n - 1) s.currentSuffix s.remainingSuffix s.ambient s.register s.base
        (fun r => if hr : r < n then steps (children ⟨r, hr⟩) else 0) := by
      intro r hr
      have hlt : r < n := by omega
      simpa only [dif_pos hlt] using (children ⟨r, hlt⟩).trace
    have bodyBound : ∀ r, r < n →
        (if hr : r < n then steps (children ⟨r, hr⟩) else 0) ≤
          n ^ depth * B + counterOverhead n depth := by
      intro r hr
      simpa only [dif_pos hr] using ih ⟨r, hr⟩ (bounded ⟨r, hr⟩)
    have h := (ascendingCycleInTime (current depth) (remaining depth) distinct bodyLabel
      (checkLabel depth) (resetLabel depth) exitLabel program atCheck atReset n positive
      s.currentSuffix s.remainingSuffix s.ambient s.register s.base
      (fun r => if hr : r < n then steps (children ⟨r, hr⟩) else 0)
      (n ^ depth * B + counterOverhead n depth) visits bodyBound).steps_le_m
    change cycleSteps _ (n - 1) (n - 1) ≤ _ at h
    simpa only [steps, counterOverhead, pow_succ, Nat.mul_add, Nat.add_mul,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc] using h
public def inTime {depth : ℕ} {exitLabel : Λ} {start finish : Configuration K Λ σ}
    (tree : NestedCycle n current remaining bodyLabel checkLabel resetLabel program
      depth exitLabel start finish) (B : ℕ) (bounded : tree.LeafBound B) :
    StateTransition.EvalsToInTime (TM2.step program) start (some finish)
      (n ^ depth * B + counterOverhead n depth) where
  steps := tree.steps
  evals_in_steps := tree.trace
  steps_le_m := tree.steps_le B bounded
end NestedCycle
omit [DecidableEq K] in
theorem counterOverhead_le (n q : ℕ) (hn : 0 < n) :
    counterOverhead n q ≤ 2 * q * n ^ q := by
  induction q with
  | zero => simp [counterOverhead]
  | succ q ih =>
    have hp : 1 ≤ n ^ q := by apply Nat.one_le_pow; exact hn
    have h := Nat.mul_le_mul_left n (Nat.add_le_add_right ih 2)
    have htwo : 2 ≤ 2 * n ^ q := Nat.mul_le_mul_left 2 hp
    have hinner : 2 * q * n ^ q + 2 ≤ 2 * (q + 1) * n ^ q := by
      rw [Nat.mul_add, Nat.add_mul]
      omega
    exact h.trans (by
      simpa only [counterOverhead, pow_succ, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] using Nat.mul_le_mul_left n hinner)
namespace NestedCycle
variable {n : ℕ} {current remaining : ℕ → K} {bodyLabel : Λ}
  {checkLabel resetLabel : ℕ → Λ}
  {program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool)}
theorem steps_le_power {depth : ℕ} {exitLabel : Λ} {start finish : Configuration K Λ σ}
    (tree : NestedCycle n current remaining bodyLabel checkLabel resetLabel program
      depth exitLabel start finish) (hn : 0 < n) (B : ℕ) (bounded : tree.LeafBound B) :
    tree.steps ≤ (B + 2 * depth) * n ^ depth := by
  have h := (tree.steps_le B bounded).trans
    (Nat.add_le_add_left (counterOverhead_le n depth hn) (n ^ depth * B))
  simpa only [Nat.add_mul, Nat.mul_add, Nat.mul_comm] using h
end NestedCycle
end Nested
public def entry (q : ℕ) (radix : K) (bodyLabel exitLabel : Λ) :
    TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool) :=
  if q = 0 then
    .load (fun state => (state.1, none)) (.goto fun _ => bodyLabel)
  else
    .peek radix (fun state head => (state.1, head))
      (.branch (fun state => state.2.getD false)
        (.load (fun state => (state.1, none)) (.goto fun _ => bodyLabel))
        (.load (fun state => (state.1, none)) (.goto fun _ => exitLabel)))
namespace Control
public abbrev Label (q : ℕ) := Fin q ⊕ (Fin q ⊕ Option Bool)
public def start (q : ℕ) : Label q := .inr (.inr none)
public def body (q : ℕ) : Label q := .inr (.inr (some false))
public def exit (q : ℕ) : Label q := .inr (.inr (some true))
public def check {q : ℕ} (i : Fin q) : Label q := .inl i
public def resetLabel {q : ℕ} (i : Fin q) : Label q := .inr (.inl i)
public def carry {q : ℕ} (i : Fin q) : Label q :=
  if h : i.val + 1 < q then check ⟨i.val + 1, h⟩ else exit q
public def program (q : ℕ) (current remaining : Fin q → K) (radix : K)
    (emitter : TM2.Stmt (Alphabet (K := K)) (Label q) (σ × Option Bool)) :
    Label q → TM2.Stmt (Alphabet (K := K)) (Label q) (σ × Option Bool)
  | .inl i => increment (current i) (remaining i) (body q) (resetLabel i)
  | .inr (.inl i) => reset (current i) (remaining i) (resetLabel i) (carry i)
  | .inr (.inr none) => entry q radix (body q) (exit q)
  | .inr (.inr (some false)) => emitter
  | .inr (.inr (some true)) => .halt
end Control
end UniqueGamesTheorem.Foundations.Complexity.MachineTupleOdometer
end OAI
end

public class UgcCut3 : Prop where
  t0 : ∀ {k s d r : Nat} (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (labeling : Fin (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.vertexCount S k s d) → Fin (HPow.hPow (2 : Nat) s)) (α g₀ β : Real) (hα : LT.lt (0 : Real) α) (hsmall : LT.lt (HDiv.hDiv (1 : Real) (HPow.hPow (2 : Real) (HSub.hSub s r))) (HDiv.hDiv α (8 : Real))) (hβ : LE.le (0 : Real) β) (hβ' : LE.le β (1 : Real)), LE.le g₀ (OAI.UniqueGamesTheorem.Decoder.ActualGoodRows.adviceMass S k s d r labeling α) → LE.le (OAI.UniqueGamesTheorem.Decoder.ActualProjectedTransfer.slopeVariation k s d β) (OAI.UniqueGamesTheorem.Decoder.ConstantSelection.variationBudget α g₀ s r) → LE.le (OAI.UniqueGamesTheorem.Decoder.ConstantSelection.decodingMass α g₀ s r) (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Decoder.ActualSeedEvents.law S k s d r β hβ hβ') fun (seed : OAI.UniqueGamesTheorem.Decoder.ActualSeedEvents.Seed S k s d r) => OAI.UniqueGamesTheorem.Decoder.VisiblePolicies.observedAgreement S labeling (OAI.UniqueGamesTheorem.Decoder.SelectedPolicies.goodPredicate S labeling α hα hsmall) (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.seedToActualDraw (Prod.fst (Prod.fst seed)) (Prod.snd (Prod.fst seed)) (Prod.snd seed)))
  t1 : ∀ {k s d rs : Nat} (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (labeling : Fin (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.vertexCount S k s d) → Fin (HPow.hPow (2 : Nat) s)) (good : OAI.UniqueGamesTheorem.Decoder.VisiblePolicies.LeftInput S k s d (OAI.UniqueGamesTheorem.Integration.BinaryLinear.Vector rs) → OAI.UniqueGamesTheorem.Decoder.VisiblePolicies.ResponseWitness k → Prop) (β : Real) (hβ₀ : LE.le (0 : Real) β) (hβ₁ : LE.le β (1 : Real)), (∀ (o : Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.occurrences S)) (i j : Fin (3 : Nat)), Eq (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name (OAI.UniqueGamesTheorem.Decoder.ActualAdviceUpper.sourceIncidence S) o i) (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name (OAI.UniqueGamesTheorem.Decoder.ActualAdviceUpper.sourceIncidence S) o j) → Eq i j) → LE.le (OAI.UniqueGamesTheorem.Clean.IncidenceGap.parityValue (OAI.UniqueGamesTheorem.Decoder.ActualAdviceUpper.sourceIncidence S) (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.uniform (Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.occurrences S)))) (4 / 5 : Real) → LE.le (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.fullSeedLaw (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.uniform (Fin k → Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.occurrences S))) (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.uniform (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Reduction.ActualSource.Alphabet s) (OAI.UniqueGamesTheorem.Integration.BinaryLinear.Vector rs))) β hβ₀ hβ₁) fun (seed : Prod (Prod (Fin k → Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.occurrences S)) (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Reduction.ActualSource.Alphabet s) (OAI.UniqueGamesTheorem.Integration.BinaryLinear.Vector rs))) (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.ProjectionSeed k (Prod (OAI.UniqueGamesTheorem.Reduction.ActualSource.Alphabet s) (OAI.UniqueGamesTheorem.Integration.BinaryLinear.Vector d)))) => OAI.UniqueGamesTheorem.Decoder.VisiblePolicies.observedAgreement S labeling good (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.seedToActualDraw (Prod.fst (Prod.fst seed)) (Prod.snd (Prod.fst seed)) (Prod.snd seed))) (HPow.hPow (HSub.hSub (1 : Real) (HDiv.hDiv (HDiv.hDiv β (HPow.hPow (2 : Real) (HAdd.hAdd d rs))) (3600 : Real))) k)
  t2 : ∀ (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (T : OAI.UniqueGamesTheorem.Integration.NoiseTables.Table s d) (f : OAI.UniqueGamesTheorem.Reduction.ActualSource.Ambient s d → OAI.UniqueGamesTheorem.Reduction.ActualSource.Alphabet s) (hf : ∀ (x : OAI.UniqueGamesTheorem.Reduction.ActualSource.Ambient s d) (c : OAI.UniqueGamesTheorem.Reduction.ActualSource.Alphabet s), Eq (f (HAdd.hAdd x { fst := c, snd := (0 : OAI.UniqueGamesTheorem.Integration.BinaryLinear.Vector d) })) (HAdd.hAdd (f x) c)), (∀ (labeling : Fin (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.vertexCount S k s d) → Fin (HPow.hPow (2 : Nat) s)), LE.le (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.acceptanceProbability S k (OAI.UniqueGamesTheorem.Integration.NoiseTables.Table.gadget T f hf) labeling) (99 / 100 : Rat)) → LE.le (OAI.UniqueGamesTheorem.Integration.InstanceValue.value (OAI.UniqueGamesTheorem.Decoder.TableKeysAddressGame.tableOutput S k T)) (99 / 100 : Real)
  t3 : ∀ {rstar : Nat} (P : OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters rstar) (d : Nat), Exists fun (m : Nat) => And (LT.lt (0 : Nat) m) (And (LE.le (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters.tupleThreshold P) (HPow.hPow m (3 : Nat))) (And (LE.le (0 : Real) (HDiv.hDiv (1 : Real) (HPow.hPow (Nat.cast m) (2 : Nat)))) (And (LE.le (HDiv.hDiv (1 : Real) (HPow.hPow (Nat.cast m) (2 : Nat))) (1 : Real)) (And (LE.le (OAI.UniqueGamesTheorem.Foundations.Information.totalVariation (OAI.UniqueGamesTheorem.Decoder.SparseLaw.independentWeights (OAI.UniqueGamesTheorem.Decoder.SparseLaw.mixture (HDiv.hDiv (1 : Real) (HPow.hPow (Nat.cast m) (2 : Nat))) (OAI.UniqueGamesTheorem.Decoder.SparseLaw.singletonPairWeights (OAI.UniqueGamesTheorem.Reduction.ActualSource.Ambient (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters.s P) d))) (HPow.hPow m (3 : Nat))) (OAI.UniqueGamesTheorem.Decoder.SparseLaw.uniformWeights (Fin (HPow.hPow m (3 : Nat)) → Prod (OAI.UniqueGamesTheorem.Reduction.ActualSource.Ambient (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters.s P) d) (OAI.UniqueGamesTheorem.Reduction.ActualSource.Ambient (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters.s P) d)))) (OAI.UniqueGamesTheorem.Decoder.ConstantSelection.variationBudget (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters.α P) (OAI.UniqueGamesTheorem.Decoder.ActualGoodRows.goodRowMass rstar (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters.s P) (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters.r P)) (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters.s P) (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters.r P))) (LT.lt (HPow.hPow (HSub.hSub (1 : Real) (HDiv.hDiv (HDiv.hDiv (HDiv.hDiv (1 : Real) (HPow.hPow (Nat.cast m) (2 : Nat))) (HPow.hPow (2 : Real) (HAdd.hAdd d (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters.r P)))) (3600 : Real))) (HPow.hPow m (3 : Nat))) (OAI.UniqueGamesTheorem.Decoder.ConstantSelection.decodingMass (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters.α P) (OAI.UniqueGamesTheorem.Decoder.ActualGoodRows.goodRowMass rstar (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters.s P) (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters.r P)) (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters.s P) (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters.r P)))))))
  t4 : OAI.UniqueGamesTheorem.Inverse.Shortcode.InversePrinciple → ∀ (rstar : Nat), Nonempty (OAI.UniqueGamesTheorem.Decoder.MatrixGapChoice.InverseParameters rstar)
  t5 : ∀ {K Λ σ : Type} [inst : DecidableEq K] {n : Nat} {current remaining : Nat → K} {bodyLabel : Λ} {checkLabel resetLabel : Nat → Λ} {program : Λ → Turing.TM2.Stmt OAI.UniqueGamesTheorem.Foundations.Complexity.MachineTupleOdometer.Alphabet Λ (Prod σ (Option Bool))} {depth : Nat} {exitLabel : Λ} {start finish : OAI.UniqueGamesTheorem.Foundations.Complexity.MachineTupleOdometer.Configuration K Λ σ} (tree : OAI.UniqueGamesTheorem.Foundations.Complexity.MachineTupleOdometer.NestedCycle n current remaining bodyLabel checkLabel resetLabel program depth exitLabel start finish), Eq (OAI.UniqueGamesTheorem.Foundations.Complexity.MachineTupleOdometer.NestedCycle.order tree) (OAI.UniqueGamesTheorem.Foundations.Complexity.MachineTupleOdometer.tupleOrder n depth)
  t6 : ∀ {s d : Nat} (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) (T : OAI.UniqueGamesTheorem.Integration.NoiseTables.Table s d) (f : OAI.UniqueGamesTheorem.Reduction.ActualSource.Ambient s d → OAI.UniqueGamesTheorem.Reduction.ActualSource.Alphabet s) (hf : ∀ (x : OAI.UniqueGamesTheorem.Reduction.ActualSource.Ambient s d) (c : OAI.UniqueGamesTheorem.Reduction.ActualSource.Alphabet s), Eq (f (HAdd.hAdd x { fst := c, snd := (0 : OAI.UniqueGamesTheorem.Integration.BinaryLinear.Vector d) })) (HAdd.hAdd (f x) c)), Iff (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Integration.TableReduction.output S k T)) (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstance S k (OAI.UniqueGamesTheorem.Integration.NoiseTables.Table.gadget T f hf)))
  t7 : OAI.UniqueGamesTheorem.Inverse.KMS.ExpansionPrinciple
  t8 : ∀ (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (A : Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.variables S) → Bool) (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError), LE.le (HAdd.hAdd (HMul.hMul (Nat.cast k) (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.failure S A)) (HDiv.hDiv (OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget.stabilityError g) (2 : Rat))) (OAI.UniqueGamesTheorem.Integration.GapSemantics.errorValue error) → OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstance S k g)
end

section
namespace OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
def H1 : Prop := ∀ [_c0 : UgcCut0] [_c1 : UgcCut1] [_c2 : UgcCut2], UgcCut3
def H2 : Prop := ∀ [_c0 : UgcCut0] [_c1 : UgcCut1] [_c2 : UgcCut2], UgcCut3 → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε δ : ℝ, 0 < ε → ε < ε₀ → 0 < δ → δ < ε₀ → ∃ (k : ℕ) (g : List Bool → OMA.S_wp_unique_games_conjecture.Instance k), OMA.S_wp_unique_games_conjecture.PolyTime id OMA.S_wp_unique_games_conjecture.Instance.bits g ∧ ∀ x : List Bool, ((∃ cs : List (Fin 3 → ℕ × Bool), x = (cs.flatMap fun c => true :: (List.finRange 3).flatMap fun t => (c t).2 :: ((c t).1.bits.flatMap fun b => [true, b]) ++ [false]) ++ [false] ∧ ∃ a : ℕ → Bool, ∀ c ∈ cs, ∃ t, a (c t).1 = (c t).2) → ∃ a, 1 - δ ≤ (g x).fraction a) ∧ (¬ (∃ cs : List (Fin 3 → ℕ × Bool), x = (cs.flatMap fun c => true :: (List.finRange 3).flatMap fun t => (c t).2 :: ((c t).1.bits.flatMap fun b => [true, b]) ++ [false]) ++ [false] ∧ ∃ a : ℕ → Bool, ∀ c ∈ cs, ∃ t, a (c t).1 = (c t).2) → ∀ a, (g x).fraction a ≤ ε)
theorem main : H1 → H2 → OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 :=
  fun h1 h2 _c0 _c1 _c2 => @h2 _c0 _c1 _c2 (@h1 _c0 _c1 _c2)
end OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
end
