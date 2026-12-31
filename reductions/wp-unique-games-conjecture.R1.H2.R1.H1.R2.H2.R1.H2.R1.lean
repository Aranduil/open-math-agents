import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/Computability/UniqueGames (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 skeleton block B02 R: mods 69..114)
-/
section
open scoped Classical BigOperators
variable [_c0 : UgcCut0] [_c1 : UgcCut1]
namespace OAI.UniqueGamesTheorem.Foundations.Complexity
private theorem encodeWords_injective : ∀ {xs ys : List Nat}, Eq (OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords xs) (OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords ys) → Eq xs ys := _c0.t1
end OAI.UniqueGamesTheorem.Foundations.Complexity
namespace OAI.UniqueGamesTheorem.Foundations.Games.Game
private theorem exists_deterministic_ge_stochastic : ∀ {Q₁ : Type 0} {Q₂ : Type 0} {A₁ : Type 0} {A₂ : Type 0} [inst : Fintype Q₁] [inst_1 : Fintype Q₂] [inst_2 : Fintype A₁] [inst_3 : Fintype A₂] [DecidableEq Q₁] [DecidableEq Q₂] [Nonempty A₁] [Nonempty A₂] (G : OAI.UniqueGamesTheorem.Foundations.Games.Game Q₁ Q₂ A₁ A₂) (responses₁ : Q₁ → OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution A₁) (responses₂ : Q₂ → OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution A₂), Exists fun (strategy : OAI.UniqueGamesTheorem.Foundations.Games.Strategy Q₁ Q₂ A₁ A₂) => LE.le (OAI.UniqueGamesTheorem.Foundations.Games.Game.stochasticSuccess G responses₁ responses₂) (OAI.UniqueGamesTheorem.Foundations.Games.Game.success G strategy) := _c0.t6
end OAI.UniqueGamesTheorem.Foundations.Games.Game
namespace OAI.UniqueGamesTheorem.Foundations.Repetition
private theorem totalVariation_append_kernel : ∀ {α : Type 0} {β : Type 0} [inst : Fintype α] [inst_1 : Fintype β] (p q : α → Real) (kernel : α → β → Real), (∀ (a : α), OAI.UniqueGamesTheorem.Foundations.Information.IsProbability (kernel a)) → Eq (OAI.UniqueGamesTheorem.Foundations.Information.totalVariation (fun (ab : Prod α β) => HMul.hMul (p (Prod.fst ab)) (kernel (Prod.fst ab) (Prod.snd ab))) fun (ab : Prod α β) => HMul.hMul (q (Prod.fst ab)) (kernel (Prod.fst ab) (Prod.snd ab))) (OAI.UniqueGamesTheorem.Foundations.Information.totalVariation p q) := _c0.t7
end OAI.UniqueGamesTheorem.Foundations.Repetition
namespace OAI.UniqueGamesTheorem.Gadget.LinearKernelCount
private theorem zero_event_finset_count_mul_pow_rank : ∀ {V : Type 0} {P : Type 0} [inst : AddCommGroup V] [inst_1 : Module (ZMod (2 : Nat)) V] [FiniteDimensional (ZMod (2 : Nat)) V] [inst_3 : AddCommGroup P] [inst_4 : Module (ZMod (2 : Nat)) P] [inst_5 : Fintype V] [inst_6 : DecidableEq P] (f : LinearMap (RingHom.id (ZMod (2 : Nat))) V P), Eq (HMul.hMul (Finset.card (Finset.filter (fun (x : V) => Eq (DFunLike.coe f x) (0 : P)) Finset.univ)) (HPow.hPow (2 : Nat) (Module.finrank (ZMod (2 : Nat)) (Subtype fun (x : P) => Membership.mem (LinearMap.range f) x)))) (Fintype.card V) := _c0.t27
end OAI.UniqueGamesTheorem.Gadget.LinearKernelCount
namespace OAI.UniqueGamesTheorem.Integration.InstanceEquivalences
private theorem completeAt_iff_of_rename_perm : ∀ {q : Nat} (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (g h : OAI.UniqueGamesTheorem.Foundations.Target.Instance q) (e : Equiv (Fin (OAI.UniqueGamesTheorem.Foundations.Target.Instance.vertices g)) (Fin (OAI.UniqueGamesTheorem.Foundations.Target.Instance.vertices h))), List.Perm (OAI.UniqueGamesTheorem.Foundations.Target.Instance.constraints h) (List.map (OAI.UniqueGamesTheorem.Integration.InstanceEquivalences.renameConstraint e) (OAI.UniqueGamesTheorem.Foundations.Target.Instance.constraints g)) → Iff (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error h) (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error g) := _c0.t33
end OAI.UniqueGamesTheorem.Integration.InstanceEquivalences
namespace OAI.UniqueGamesTheorem.Integration.InstanceEquivalences
private theorem soundAt_iff_of_rename_perm : ∀ {q : Nat} (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (g h : OAI.UniqueGamesTheorem.Foundations.Target.Instance q) (e : Equiv (Fin (OAI.UniqueGamesTheorem.Foundations.Target.Instance.vertices g)) (Fin (OAI.UniqueGamesTheorem.Foundations.Target.Instance.vertices h))), List.Perm (OAI.UniqueGamesTheorem.Foundations.Target.Instance.constraints h) (List.map (OAI.UniqueGamesTheorem.Integration.InstanceEquivalences.renameConstraint e) (OAI.UniqueGamesTheorem.Foundations.Target.Instance.constraints g)) → Iff (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error h) (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error g) := _c0.t34
end OAI.UniqueGamesTheorem.Integration.InstanceEquivalences
namespace OAI.UniqueGamesTheorem.Reduction.ActualCanonical
private theorem extension_coefficients : ∀ {R : Type 0} {k : Nat} [inst : AddCommGroup R] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] (b : Fin k → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (z : R) (a : Fin k → Fin (3 : Nat) → R) (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Reduction.ActualHomogeneous.E k) R), OAI.UniqueGamesTheorem.Reduction.ActualCanonical.Represents b z a X → And (Eq (DFunLike.coe X (OAI.UniqueGamesTheorem.Reduction.ActualHomogeneous.hBasis k)) (HAdd.hAdd z (Finset.sum Finset.univ fun (j : Fin k) => HSMul.hSMul (b j) (a j (2 : Fin (3 : Nat)))))) (∀ (j : Fin k), And (Eq (DFunLike.coe X (OAI.UniqueGamesTheorem.Reduction.ActualHomogeneous.firstBasis j)) (HAdd.hAdd (a j (0 : Fin (3 : Nat))) (a j (2 : Fin (3 : Nat))))) (Eq (DFunLike.coe X (OAI.UniqueGamesTheorem.Reduction.ActualHomogeneous.secondBasis j)) (HAdd.hAdd (a j (1 : Fin (3 : Nat))) (a j (2 : Fin (3 : Nat)))))) := _c0.t38
end OAI.UniqueGamesTheorem.Reduction.ActualCanonical
namespace OAI.UniqueGamesTheorem.Soundness.ActualCanonicalPullback
private theorem raw_represents : ∀ {k : Nat} (rhsB : Fin k → Bool) (J : Finset (Fin k)) (R : Type) [inst : AddCommGroup R] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] (gamma : OAI.UniqueGamesTheorem.Soundness.ConditionalIncidences.RawCoefficients J R) (slot : Fin k → OAI.UniqueGamesTheorem.Soundness.PartnerProjection.Slot), OAI.UniqueGamesTheorem.Reduction.ActualCanonical.Represents (fun (j : Fin k) => OAI.UniqueGamesTheorem.Integration.BinaryLinear.ofBit (rhsB j)) (gamma Option.none) (OAI.UniqueGamesTheorem.Soundness.ActualCanonicalPullback.ambientCoefficients J R gamma slot) (OAI.UniqueGamesTheorem.Soundness.ActualCanonicalPullback.freePullback rhsB J R gamma slot) := _c0.t44
end OAI.UniqueGamesTheorem.Soundness.ActualCanonicalPullback
namespace OAI.UniqueGamesTheorem.Soundness.ActualInputRows
private theorem firstMap_actual : ∀ {k : Nat} {Q Id : Type} [Fintype Q] [DecidableEq Q] (J : Finset (Fin k)) (rhs : Id → Bool) (occ : Fin k → Id) (slot : Fin k → OAI.UniqueGamesTheorem.Soundness.PartnerProjection.Slot) (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint J) (Q → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2)), Eq (OAI.UniqueGamesTheorem.Soundness.ActualInputRows.firstMap rhs (OAI.UniqueGamesTheorem.Soundness.ConditionalIncidences.actualFirst J (OAI.UniqueGamesTheorem.Soundness.BinaryRowTransport.rowCoefficients J (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.gammaOfRawMap J Y)) fun (j : Fin k) => { fst := occ j, snd := OAI.UniqueGamesTheorem.Soundness.ConcreteExtraction.slotIndex (slot j) })) (LinearMap.comp Y (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.rawProjection (fun (j : Fin k) => rhs (occ j)) J slot)) := _c0.t45
end OAI.UniqueGamesTheorem.Soundness.ActualInputRows
namespace OAI.UniqueGamesTheorem.Soundness.ActualInputRows
private theorem secondMap_actual : ∀ {k : Nat} {Q Id Name : Type} [Fintype Q] [DecidableEq Q] (J : Finset (Fin k)) (names : Id → Fin (3 : Nat) → Name) (draw : OAI.UniqueGamesTheorem.Soundness.ConditionalIncidences.Draw (Fin k) Id) (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint J) (Q → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2)), Eq (OAI.UniqueGamesTheorem.Soundness.ActualInputRows.secondMap J (OAI.UniqueGamesTheorem.Soundness.ConditionalIncidences.actualSecond J names (OAI.UniqueGamesTheorem.Soundness.BinaryRowTransport.rowCoefficients J (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.gammaOfRawMap J Y)) draw)) Y := _c0.t46
end OAI.UniqueGamesTheorem.Soundness.ActualInputRows
namespace OAI.UniqueGamesTheorem.Soundness.PartnerLinear
private theorem projection_surjective : ∀ {P : Type} (rhs active : P → Bool) (slot : P → OAI.UniqueGamesTheorem.Soundness.PartnerProjection.Slot), Function.Surjective (DFunLike.coe (OAI.UniqueGamesTheorem.Soundness.PartnerLinear.projection rhs active slot)) := _c0.t61
end OAI.UniqueGamesTheorem.Soundness.PartnerLinear
namespace OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget
private theorem rawMap_pullback : ∀ {k : Nat} {R : Type} [inst : AddCommGroup R] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] (rhsB : Fin k → Bool) (J : Finset (Fin k)) (slot : Fin k → OAI.UniqueGamesTheorem.Soundness.PartnerProjection.Slot) (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint J) R), Eq (LinearMap.comp Y (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.rawProjection rhsB J slot)) (OAI.UniqueGamesTheorem.Soundness.ActualCanonicalPullback.freePullback rhsB J R (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.gammaOfRawMap J Y) slot) := _c0.t62
end OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget
namespace OAI.UniqueGamesTheorem.Soundness.RawPrivateTable
private theorem canonical_same_display : ∀ {k : Nat} {Id Name : Type} (J : Finset (Fin k)) (names : Id → Fin (3 : Nat) → Name) (rhs : Id → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) {R : Type} [inst : AddCommGroup R] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] [inst_2 : DecidableEq R] [DecidableEq Id] [DecidableEq Name] (occ occ' : Fin k → Id) (slot slot' : Fin k → OAI.UniqueGamesTheorem.Soundness.PartnerProjection.Slot) (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint J) R), Eq (OAI.UniqueGamesTheorem.Soundness.RawPrivateTable.displayed J names occ slot) (OAI.UniqueGamesTheorem.Soundness.RawPrivateTable.displayed J names occ' slot') → Eq (OAI.UniqueGamesTheorem.Reduction.ActualCanonical.canonical occ names rhs (LinearMap.comp Y (OAI.UniqueGamesTheorem.Soundness.RawPrivateTable.projection J rhs occ slot))) (OAI.UniqueGamesTheorem.Reduction.ActualCanonical.canonical occ' names rhs (LinearMap.comp Y (OAI.UniqueGamesTheorem.Soundness.RawPrivateTable.projection J rhs occ' slot'))) := _c0.t63
end OAI.UniqueGamesTheorem.Soundness.RawPrivateTable
namespace OAI.UniqueGamesTheorem.Soundness.RawPrivateTable
private theorem representative_display : ∀ {k : Nat} {Id Name : Type} {J : Finset (Fin k)} {names : Id → Fin (3 : Nat) → Name} (V : OAI.UniqueGamesTheorem.Soundness.RawPrivateTable.SupportedV J names), Eq (OAI.UniqueGamesTheorem.Soundness.RawPrivateTable.displayed J names (Prod.fst (OAI.UniqueGamesTheorem.Soundness.RawPrivateTable.representative V)) (Prod.snd (OAI.UniqueGamesTheorem.Soundness.RawPrivateTable.representative V))) (Subtype.val V) := _c0.t64
end OAI.UniqueGamesTheorem.Soundness.RawPrivateTable
namespace OAI.UniqueGamesTheorem.Clean.AnswerBridge
private theorem extendSupportedPolicy_apply : ∀ {k : Nat} {Id Name D : Type} [inst : AddCommGroup D] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 D] (J : Finset (Fin k)) (names : Id → Fin (3 : Nat) → Name) (policy : OAI.UniqueGamesTheorem.Soundness.RawPrivateTable.SupportedV J names → LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint J) D → OAI.UniqueGamesTheorem.Clean.AnswerBridge.TargetAnswer J) (V : OAI.UniqueGamesTheorem.Soundness.RawPrivateTable.SupportedV J names) (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint J) D), Eq (OAI.UniqueGamesTheorem.Clean.AnswerBridge.extendSupportedPolicy J names policy (Subtype.val V) Y) (policy V Y) := _c1.t0
end OAI.UniqueGamesTheorem.Clean.AnswerBridge
namespace OAI.UniqueGamesTheorem.Clean.AnswerBridge
private theorem rowPointStrategies_first_actual : ∀ {k : Nat} {Q Id Name D : Type} [inst : AddCommGroup D] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 D] [Fintype Q] [DecidableEq Q] (coordinates : LinearEquiv (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) D (Q → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2)) (J : Finset (Fin k)) (rhs : Id → Bool) (first : (Fin k → Id) → LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Reduction.ActualHomogeneous.E k) D → OAI.UniqueGamesTheorem.Clean.AnswerBridge.SourceAnswer k) (second : (Fin k → Sum Id Name) → LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint J) D → OAI.UniqueGamesTheorem.Clean.AnswerBridge.TargetAnswer J) (occ : Fin k → Id) (slot : Fin k → OAI.UniqueGamesTheorem.Soundness.PartnerProjection.Slot) (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint J) D), Eq (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Strategies.first (OAI.UniqueGamesTheorem.Clean.AnswerBridge.rowPointStrategies coordinates J rhs first second) (OAI.UniqueGamesTheorem.Soundness.ConditionalIncidences.actualFirst J (OAI.UniqueGamesTheorem.Soundness.BinaryRowTransport.rowCoefficients J (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.gammaOfRawMap J (LinearMap.comp (LinearEquiv.toLinearMap coordinates) Y))) fun (j : Fin k) => { fst := occ j, snd := OAI.UniqueGamesTheorem.Soundness.ConcreteExtraction.slotIndex (slot j) })) (first occ (LinearMap.comp Y (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.rawProjection (fun (j : Fin k) => rhs (occ j)) J slot))) := _c1.t1
end OAI.UniqueGamesTheorem.Clean.AnswerBridge
namespace OAI.UniqueGamesTheorem.Clean.Experiment
private theorem success_le_of_repetition : ∀ {R O N : Type} [inst : Fintype R] [inst_1 : DecidableEq R] [inst_2 : Fintype O] [DecidableEq O] [inst_4 : Fintype N] [DecidableEq N] (k : Nat) (μ : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution (Prod O (Fin (3 : Nat)))) (g : OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence O N) (extraLaw : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution (OAI.UniqueGamesTheorem.Clean.Experiment.Additional k R)) (β : Real) (hβ₀ : LE.le (0 : Real) β) (hβ₁ : LE.le β (1 : Real)) (strategy : OAI.UniqueGamesTheorem.Clean.Experiment.Additional k R → OAI.UniqueGamesTheorem.Clean.Experiment.SparseSeed k R → OAI.UniqueGamesTheorem.Clean.Experiment.LocalStrategies k R O N), (∀ (o : O) (i j : Fin (3 : Nat)), Eq (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name g o i) (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name g o j) → Eq i j) → ∀ (ρ : Real), (∀ (n : Nat), LE.le (OAI.UniqueGamesTheorem.Foundations.Games.Game.value (OAI.UniqueGamesTheorem.Foundations.Games.Game.repetition (OAI.UniqueGamesTheorem.Soundness.ConditionalSimulation.incidenceGame g (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.pushforward μ (OAI.UniqueGamesTheorem.Soundness.ConditionalIncidences.incidence (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name g)))) n)) (HPow.hPow ρ n)) → LE.le (OAI.UniqueGamesTheorem.Clean.Experiment.success k μ g extraLaw β hβ₀ hβ₁ strategy) (HPow.hPow (HSub.hSub (1 : Real) (HMul.hMul (HDiv.hDiv β (Nat.cast (Fintype.card (OAI.UniqueGamesTheorem.Clean.Experiment.Coefficient R)))) (HSub.hSub (1 : Real) ρ))) k) := _c1.t2
end OAI.UniqueGamesTheorem.Clean.Experiment
namespace OAI.UniqueGamesTheorem.Clean.IncidenceGap
private theorem game_isProjection : ∀ {O N : Type} [inst : Fintype O] [inst_1 : Fintype N] (g : OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence O N) (ω : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution O), (∀ (o : O) (i j : Fin (3 : Nat)), Eq (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name g o i) (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name g o j) → Eq i j) → OAI.UniqueGamesTheorem.Repetition.IsProjection (OAI.UniqueGamesTheorem.Clean.IncidenceGap.game g ω) := _c1.t5
end OAI.UniqueGamesTheorem.Clean.IncidenceGap
namespace OAI.UniqueGamesTheorem.Clean.IncidenceGap
private theorem game_value_le_fourteen_fifteenths : ∀ {O N : Type} [inst : Fintype O] [inst_1 : Fintype N] (g : OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence O N) (ω : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution O), (∀ (o : O) (i j : Fin (3 : Nat)), Eq (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name g o i) (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name g o j) → Eq i j) → LE.le (OAI.UniqueGamesTheorem.Clean.IncidenceGap.parityValue g ω) (4 / 5 : Real) → LE.le (OAI.UniqueGamesTheorem.Foundations.Games.Game.value (OAI.UniqueGamesTheorem.Clean.IncidenceGap.game g ω)) (14 / 15 : Real) := _c1.t6
end OAI.UniqueGamesTheorem.Clean.IncidenceGap
namespace OAI.UniqueGamesTheorem.Clean.NativeExperiment
private theorem expectation_iid_product : ∀ {X : Type 0} {Y : Type 0} [inst : Fintype X] [inst_1 : Fintype Y] (μ : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution X) (ν : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution Y) (k : Nat) (f : (Fin k → Prod X Y) → Real), Eq (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.iid (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.product μ ν) k) f) (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.iid μ k) fun (x : Fin k → X) => OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.iid ν k) fun (y : Fin k → Y) => f fun (i : Fin k) => { fst := x i, snd := y i }) := _c1.t7
end OAI.UniqueGamesTheorem.Clean.NativeExperiment
namespace OAI.UniqueGamesTheorem.Clean.NativeExperiment
private theorem success_eq_flat : ∀ {R O N : Type} [inst : Fintype R] [inst_1 : DecidableEq R] [inst_2 : Fintype O] (k : Nat) (μ : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution (Prod O (Fin (3 : Nat)))) (g : OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence O N) (β : Real) (hβ₀ : LE.le (0 : Real) β) (hβ₁ : LE.le β (1 : Real)) (strategy : OAI.UniqueGamesTheorem.Clean.NativeExperiment.MaskStrategy k R O N), Eq (OAI.UniqueGamesTheorem.Clean.NativeExperiment.success k μ g β hβ₀ hβ₁ strategy) (OAI.UniqueGamesTheorem.Clean.Experiment.success k μ g (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.uniform (OAI.UniqueGamesTheorem.Clean.Experiment.Additional k R)) β hβ₀ hβ₁ (OAI.UniqueGamesTheorem.Clean.NativeExperiment.liftStrategy strategy)) := _c1.t8
end OAI.UniqueGamesTheorem.Clean.NativeExperiment
namespace OAI.UniqueGamesTheorem.Clean.UpperBound
private theorem fixed_advice_success_le_repeated_value : ∀ {P R O N : Type} [inst : Fintype P] [inst_1 : DecidableEq P] [inst_2 : Fintype R] [DecidableEq R] [inst_4 : Fintype O] [DecidableEq O] [inst_6 : Fintype N] [DecidableEq N] (μ : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution (Prod O (Fin (3 : Nat)))) (J : Finset P) (g : OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence O N) (gamma : OAI.UniqueGamesTheorem.Soundness.ConditionalIncidences.RawCoefficients J (OAI.UniqueGamesTheorem.Soundness.ZeroInformation.Bits R)) (strategy : OAI.UniqueGamesTheorem.Soundness.ConditionalGameLaw.OuterStrategy), (∀ (o : O) (i j : Fin (3 : Nat)), Eq (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name g o i) (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name g o j) → Eq i j) → LE.le (OAI.UniqueGamesTheorem.Clean.UpperBound.fixedAdviceSuccess μ J g gamma strategy) (OAI.UniqueGamesTheorem.Foundations.Games.Game.value (OAI.UniqueGamesTheorem.Foundations.Games.Game.repetition (OAI.UniqueGamesTheorem.Soundness.ConditionalSimulation.incidenceGame g (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.pushforward μ (OAI.UniqueGamesTheorem.Soundness.ConditionalIncidences.incidence (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name g)))) (Finset.card (OAI.UniqueGamesTheorem.Soundness.ConditionalIncidences.zeroSet J gamma)))) := _c1.t9
end OAI.UniqueGamesTheorem.Clean.UpperBound
namespace OAI.UniqueGamesTheorem.Clean
private theorem clean_mask_moment : ∀ {E : Type 0} [inst : Fintype E] [inst_1 : Nonempty E] (β : Real) (hβ₀ : LE.le (0 : Real) β) (hβ₁ : LE.le β (1 : Real)) (origin : E) (k : Nat) (ρ : Real), Eq (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.iid (OAI.UniqueGamesTheorem.Clean.singletonSlopeLaw β hβ₀ hβ₁) k) fun (sample : Fin k → Prod Bool E) => HPow.hPow ρ (OAI.UniqueGamesTheorem.Clean.maskCount fun (i : Fin k) => OAI.UniqueGamesTheorem.Clean.cleanBit origin (sample i))) (HPow.hPow (HSub.hSub (1 : Real) (HMul.hMul (OAI.UniqueGamesTheorem.Clean.cleanProbability β E) (HSub.hSub (1 : Real) ρ))) k) := _c1.t10
end OAI.UniqueGamesTheorem.Clean
namespace OAI.UniqueGamesTheorem.Clean
private theorem clean_mask_moment_le_dimension : ∀ {E : Type 0} [inst : Fintype E] [inst_1 : Nonempty E] (β : Real) (hβ₀ : LE.le (0 : Real) β) (hβ₁ : LE.le β (1 : Real)) (origin : E) (k dimW rs : Nat), LE.le (Fintype.card E) (HPow.hPow (2 : Nat) (HAdd.hAdd dimW rs)) → LE.le (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.iid (OAI.UniqueGamesTheorem.Clean.singletonSlopeLaw β hβ₀ hβ₁) k) fun (sample : Fin k → Prod Bool E) => HPow.hPow (HSub.hSub (1 : Real) (1 / 3600 : Real)) (OAI.UniqueGamesTheorem.Clean.maskCount fun (i : Fin k) => OAI.UniqueGamesTheorem.Clean.cleanBit origin (sample i))) (HPow.hPow (HSub.hSub (1 : Real) (HDiv.hDiv (HDiv.hDiv β (HPow.hPow (2 : Real) (HAdd.hAdd dimW rs))) (3600 : Real))) k) := _c1.t11
end OAI.UniqueGamesTheorem.Clean
namespace OAI.UniqueGamesTheorem.Clean
private theorem cube_mask_rate_le_exp : ∀ {n : Nat}, LE.le (1 : Nat) n → ∀ {N : Real}, LE.le (1 : Real) N → LE.le (HPow.hPow (HSub.hSub (1 : Real) (HDiv.hDiv (HDiv.hDiv (HPow.hPow (HDiv.hDiv (1 : Real) (Nat.cast n)) (2 : Nat)) N) (3600 : Real))) (HPow.hPow n (3 : Nat))) (Real.exp (HDiv.hDiv (Neg.neg (Nat.cast n)) (HMul.hMul (3600 : Real) N))) := _c1.t12
end OAI.UniqueGamesTheorem.Clean
namespace OAI.UniqueGamesTheorem.Clean
private theorem exists_cube_exponential_lt : ∀ {N error : Real}, LT.lt (0 : Real) N → LT.lt (0 : Real) error → Exists fun (n : Nat) => And (LE.le (1 : Nat) n) (LT.lt (Real.exp (HDiv.hDiv (Neg.neg (Nat.cast n)) (HMul.hMul (3600 : Real) N))) error) := _c1.t13
end OAI.UniqueGamesTheorem.Clean
namespace OAI.UniqueGamesTheorem.Gadget.StageNoiseRecurrence
private theorem average_eq_expect : ∀ {A : Type 0} [inst : Fintype A] (f : A → Rat), Eq (OAI.UniqueGamesTheorem.Gadget.StageNoiseRecurrence.average f) (Finset.expect Finset.univ fun (a : A) => f a) := _c1.t20
end OAI.UniqueGamesTheorem.Gadget.StageNoiseRecurrence
namespace OAI.UniqueGamesTheorem.Repetition
private theorem clean_repetition_value : ∀ {Q₁ : Type 0} {Q₂ : Type 0} {A₁ : Type 0} {A₂ : Type 0} [inst : Fintype Q₁] [inst_1 : Fintype Q₂] [inst_2 : Fintype A₁] [inst_3 : Fintype A₂] [inst_4 : Nonempty A₁] [inst_5 : Nonempty A₂] (G : OAI.UniqueGamesTheorem.Foundations.Games.Game Q₁ Q₂ A₁ A₂), OAI.UniqueGamesTheorem.Repetition.IsProjection G → ∀ (n : Nat), LE.le (OAI.UniqueGamesTheorem.Foundations.Games.Game.value G) (14 / 15 : Real) → LE.le (OAI.UniqueGamesTheorem.Foundations.Games.Game.value (OAI.UniqueGamesTheorem.Foundations.Games.Game.repetition G n)) (HPow.hPow (HSub.hSub (1 : Real) (1 / 3600 : Real)) n) := _c1.t28
end OAI.UniqueGamesTheorem.Repetition
-- [MOD 069] OAI.Computability.UniqueGames.Decoding.ActualAdviceBridgeLemmas
section
namespace OAI
noncomputable section
namespace UniqueGamesTheorem
namespace Clean.ActualAdviceBridge
open scoped BigOperators
open Foundations.Games Integration.BinaryLinear Reduction
open Soundness Soundness.ConditionalIncidences Soundness.ConditionalGameLaw
open Soundness.RawPartnerTarget Soundness.BinaryRowTransport
open AnswerBridge
open scoped Classical
variable {k : ℕ} {D Q O N : Type} [AddCommGroup D] [Module F2 D]
public def indexSlot (i : Fin 3) : PartnerProjection.Slot :=
  if i = 0 then .first else if i = 1 then .second else .third
public structure Policies (k : ℕ) (g : IncidenceExtraction.Incidence O N) (D : Type)
    [AddCommGroup D] [Module F2 D] where
  first : (J : Finset (Fin k)) → (Fin k → O) →
    (ActualHomogeneous.E k →ₗ[F2] D) → SourceAnswer k
  second : (J : Finset (Fin k)) → RawPrivateTable.SupportedV J g.name →
    (RawPoint J →ₗ[F2] D) → TargetAnswer J
public def projection (g : IncidenceExtraction.Incidence O N)
    (J : Finset (Fin k)) (draw : Draw (Fin k) O) :
    ActualHomogeneous.E k →ₗ[F2] RawPoint J :=
  rawProjection (fun j => g.rhs (draw j).1) J (fun j => indexSlot (draw j).2)
public def displayedQuestion (g : IncidenceExtraction.Incidence O N)
    (J : Finset (Fin k)) (draw : Draw (Fin k) O) : RawPrivateTable.SupportedV J g.name :=
  RawPrivateTable.supported J g.name (fun j => (draw j).1) (fun j => indexSlot (draw j).2)
public def agrees (g : IncidenceExtraction.Incidence O N) (policy : Policies k g D)
    (J : Finset (Fin k)) (Y : RawPoint J →ₗ[F2] D) (draw : Draw (Fin k) O) : Prop :=
  projection g J draw
      (policy.first J (fun j => (draw j).1) (Y.comp (projection g J draw))).val =
    (policy.second J (displayedQuestion g J draw) Y).val
public def strategy (coordinates : D ≃ₗ[F2] (Q → F2))
    (g : IncidenceExtraction.Incidence O N) (policy : Policies k g D)
    (J : Finset (Fin k)) : OuterStrategy (P := Fin k) (R := Q) (O := O) (N := N) :=
  toOuterStrategy J g (rowPointStrategies coordinates J g.rhs (policy.first J)
    (extendSupportedPolicy J g.name (policy.second J)))
public def encodedMapCoefficients (coordinates : D ≃ₗ[F2] (Q → F2))
    (J : Finset (Fin k)) (Y : RawPoint J →ₗ[F2] D) :
    RawCoefficients J (ZeroInformation.Bits Q) :=
  rowCoefficients J (gammaOfRawMap J (coordinates.toLinearMap.comp Y))
variable [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O]
  [Fintype N] [DecidableEq N] [Fintype D]
public def fixedMapSuccess (μ : FiniteDistribution (O × Fin 3))
    (g : IncidenceExtraction.Incidence O N) (policy : Policies k g D)
    (J : Finset (Fin k)) (Y : RawPoint J →ₗ[F2] D) : ℝ :=
  (FiniteDistribution.table (fun _ : Fin k => μ)).probability
    (fun draw => decide (agrees g policy J Y draw))
public def nativeStrategy (coordinates : D ≃ₗ[F2] (Q → F2))
    (g : IncidenceExtraction.Incidence O N) (policy : Policies k g D) :
    NativeExperiment.MaskStrategy k Q O N :=
  fun mask _ => strategy coordinates g policy (NativeExperiment.maskSet mask)
public def success (μ : FiniteDistribution (O × Fin 3))
    (g : IncidenceExtraction.Incidence O N) (policy : Policies k g D)
    (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) : ℝ :=
  ((bernoulli β hβ₀ hβ₁).iid k).expectation fun mask =>
    (FiniteDistribution.uniform (RawPoint (NativeExperiment.maskSet mask) →ₗ[F2] D)).expectation
      (fun Y => fixedMapSuccess μ g policy (NativeExperiment.maskSet mask) Y)
end Clean.ActualAdviceBridge
namespace Clean.Bound
open Foundations.Games
open Soundness
open Soundness.ConditionalIncidences Soundness.ConditionalSimulation
open Experiment
variable {R O N : Type} [Fintype R] [DecidableEq R]
  [Fintype O] [DecidableEq O] [Fintype N] [DecidableEq N]
end Clean.Bound
end UniqueGamesTheorem
end
end OAI
end
-- [MOD 070] OAI.Computability.UniqueGames.Decoding.AdviceImageLaw
section
namespace OAI
section
namespace UniqueGamesTheorem.Clean.AdviceImageLaw
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Soundness.ConditionalIncidences
open UniqueGamesTheorem.Soundness.PartnerMapCoordinates
open UniqueGamesTheorem.Foundations.Games
noncomputable section
open scoped Classical
variable {K S W : Type} [AddCommGroup K] [Module F2 K]
  [AddCommGroup S] [Module F2 S]
public def rangePoint (A : K →ₗ[F2] S) (m : K) : A.range :=
  ⟨A m, ⟨m, rfl⟩⟩
public def selectedLift (A : K →ₗ[F2] S) (z : A.range) : K :=
  Classical.choose z.property
theorem selectedLift_spec (A : K →ₗ[F2] S) (z : A.range) :
    A (selectedLift A z) = (z : S) :=
  Classical.choose_spec z.property
theorem rangePoint_lift_add_kernel (A : K →ₗ[F2] S) (z : A.range) (k : A.ker) :
    rangePoint A (selectedLift A z + (k : K)) = z := by
  apply Subtype.ext
  change A (selectedLift A z + (k : K)) = (z : S)
  rw [map_add, selectedLift_spec, k.property, add_zero]
public def imageKernelEquiv (A : K →ₗ[F2] S) : K ≃ A.range × A.ker where
  toFun m := (rangePoint A m,
    ⟨m - selectedLift A (rangePoint A m), by
      change A (m - selectedLift A (rangePoint A m)) = 0
      rw [map_sub, selectedLift_spec]
      exact sub_self _⟩)
  invFun p := selectedLift A p.1 + (p.2 : K)
  left_inv m := by
    change selectedLift A (rangePoint A m) + (m - selectedLift A (rangePoint A m)) = m
    rw [add_comm, sub_add_cancel]
  right_inv p := by
    apply Prod.ext
    · exact rangePoint_lift_add_kernel A p.1 p.2
    · apply Subtype.ext
      change selectedLift A p.1 + (p.2 : K) -
        selectedLift A (rangePoint A (selectedLift A p.1 + (p.2 : K))) = (p.2 : K)
      rw [rangePoint_lift_add_kernel]
      exact add_sub_cancel_left _ _
public def columnImage (A : K →ₗ[F2] S) (column : W × K) : W × A.range :=
  (column.1, rangePoint A column.2)
public def columnSplitEquiv (A : K →ₗ[F2] S) : (W × K) ≃ (W × A.range) × A.ker :=
  (Equiv.prodCongr (Equiv.refl W) (imageKernelEquiv A)).trans
    (Equiv.prodAssoc W A.range A.ker).symm
public def visibleCoefficients {I : Type} (A : K →ₗ[F2] S)
    (columns : I → W × K) : I → W × A.range :=
  fun i => columnImage A (columns i)
public instance rangeFintype [Fintype S] (A : K →ₗ[F2] S) : Fintype A.range :=
  Fintype.ofFinite _
public instance kernelFintype [Fintype K] (A : K →ₗ[F2] S) : Fintype A.ker :=
  Fintype.ofFinite _
section ActualMaps
variable {P : Type} [Fintype P] [DecidableEq P]
  [AddCommGroup W] [Module F2 W]
  (rhs : P → Bool) (J : Finset P)
public abbrev PartnerSpace := UniqueGamesTheorem.Soundness.PartnerProjection.PartnerPoint rhs (activeOf J)
end ActualMaps
end
end UniqueGamesTheorem.Clean.AdviceImageLaw
end
end OAI
end
-- [MOD 071] OAI.Computability.UniqueGames.Decoding.SparseLawLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Decoder.SparseLaw
open scoped BigOperators
open UniqueGamesTheorem.Foundations.Information
noncomputable section
variable {α : Type 0} [Fintype α]
public def uniformWeights (α : Type 0) [Fintype α] : α → ℝ :=
  fun _ => 1 / Fintype.card α
theorem uniformWeights_pos [Nonempty α] (a : α) : 0 < uniformWeights α a := by
  exact div_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
theorem uniformWeights_isProbability [Nonempty α] :
    IsProbability (uniformWeights α) := by
  constructor
  · exact fun a => (uniformWeights_pos a).le
  · simp [uniformWeights, Fintype.card_ne_zero]
public def mixture (β : ℝ) (p : α → ℝ) : α → ℝ :=
  fun a => (1 - β) * uniformWeights α a + β * p a
public def independentWeights (p : α → ℝ) (k : ℕ) : (Fin k → α) → ℝ :=
  fun x => ∏ i, p (x i)
theorem independentWeights_isProbability (p : α → ℝ) (hp : IsProbability p)
    (k : ℕ) : IsProbability (independentWeights p k) := by
  constructor
  · intro x
    exact Finset.prod_nonneg fun i _ => hp.1 (x i)
  · change (∑ x : Fin k → α, ∏ i, p (x i)) = 1
    rw [← Fintype.sum_pow, hp.2, one_pow]
section Singleton
variable (V : Type 0) [Fintype V] [Zero V] [DecidableEq V]
public def lineCount (z : V × V) : ℝ :=
  (if z.2 = 0 then 1 else 0) + (if z.1 = 0 then 1 else 0) +
    (if z.1 = z.2 then 1 else 0)
public def singletonPairWeights (z : V × V) : ℝ := lineCount V z / (3 * Fintype.card V)
public def singletonSamplerWeights (z : V × V) : ℝ :=
  ((∑ a : V, if (a, 0) = z then uniformWeights V a else 0) +
    (∑ a : V, if (0, a) = z then uniformWeights V a else 0) +
    (∑ a : V, if (a, a) = z then uniformWeights V a else 0)) / 3
end Singleton
section Intercept
variable {V : Type 0} [Fintype V] [AddGroup V] [DecidableEq V]
end Intercept
end
end UniqueGamesTheorem.Decoder.SparseLaw
end
section
namespace UniqueGamesTheorem.Decoder.ConstantSelection
open UniqueGamesTheorem.Foundations.Information
open SparseLaw
noncomputable section
public def visibleMass (α g₀ : ℝ) (ell r : ℕ) : ℝ :=
  α * g₀ / (8 * (2 : ℝ) ^ (ell * r))
public def conditionalMass (α : ℝ) (ell r : ℕ) : ℝ :=
  (α / 8) ^ 2 / (2 : ℝ) ^ (ell * r) / (2 : ℝ) ^ r
public def decodingMass (α g₀ : ℝ) (ell r : ℕ) : ℝ :=
  visibleMass α g₀ ell r * conditionalMass α ell r
public def variationBudget (α g₀ : ℝ) (ell r : ℕ) : ℝ :=
  visibleMass α g₀ ell r / (1 + α / 4)
end
end UniqueGamesTheorem.Decoder.ConstantSelection
end
end OAI
end
-- [MOD 072] OAI.Computability.UniqueGames.PCP.SourceNoiseParameterLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Hastad.SourceNoiseParameter
public def noiseDenominator (ξ : ℚ) : ℕ := ξ.den + 2
theorem noiseDenominator_ge_two (ξ : ℚ) : 2 ≤ noiseDenominator ξ := by
  unfold noiseDenominator
  omega
theorem noiseDenominator_pos (ξ : ℚ) : 0 < noiseDenominator ξ :=
  lt_of_lt_of_le (by decide) (noiseDenominator_ge_two ξ)
theorem noiseDenominator_inv_le {ξ : ℚ} (hξ : 0 < ξ) :
    (noiseDenominator ξ : ℚ)⁻¹ ≤ ξ := by
  have hn : (1 : ℤ) ≤ ξ.num := by
    have h := Rat.num_pos.mpr hξ
    omega
  have hnq : (1 : ℚ) ≤ (ξ.num : ℚ) := by exact_mod_cast hn
  have hd : (0 : ℚ) < (ξ.den : ℚ) := by exact_mod_cast ξ.den_pos
  calc
    (noiseDenominator ξ : ℚ)⁻¹ = 1 / (noiseDenominator ξ : ℚ) := inv_eq_one_div _
    _ ≤ 1 / (ξ.den : ℚ) := by
      apply one_div_le_one_div_of_le hd
      exact_mod_cast (show ξ.den ≤ noiseDenominator ξ by
        unfold noiseDenominator
        omega)
    _ ≤ (ξ.num : ℚ) / (ξ.den : ℚ) := div_le_div_of_nonneg_right hnq hd.le
    _ = ξ := ξ.num_div_den
end UniqueGamesTheorem.Foundations.Hastad.SourceNoiseParameter
end
section
noncomputable section
namespace UniqueGamesTheorem.Foundations.Hastad
open scoped BigOperators
open Finset
public abbrev Cube (I : Type 0) := I → Bool
public def bitSign (b : Bool) : ℝ := if b then -1 else 1
@[simp] theorem bitSign_sq (b : Bool) : bitSign b ^ 2 = 1 := by
  cases b <;> norm_num [bitSign]
theorem bitSign_xor (b c : Bool) :
    bitSign (b ^^ c) = bitSign b * bitSign c := by
  cases b <;> cases c <;> norm_num [bitSign]
public def cubeXor {I : Type 0} (x y : Cube I) : Cube I := fun i => x i ^^ y i
public def walsh {I : Type 0} [Fintype I] [DecidableEq I] (s x : Cube I) : ℝ :=
  ∏ i, bitSign (s i && x i)
theorem walsh_symm {I : Type 0} [Fintype I] [DecidableEq I] (s x : Cube I) :
    walsh s x = walsh x s := by
  simp [walsh, Bool.and_comm]
theorem walsh_xor {I : Type 0} [Fintype I] [DecidableEq I] (s x y : Cube I) :
    walsh s (cubeXor x y) = walsh s x * walsh s y := by
  simp only [walsh, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [cubeXor]
  cases s i <;> cases x i <;> cases y i <;> norm_num [bitSign]
theorem coordinate_orthogonality (s t : Bool) :
    (∑ x : Bool, bitSign (s && x) * bitSign (t && x)) =
      if s = t then 2 else 0 := by
  cases s <;> cases t <;> norm_num [bitSign, Fintype.sum_bool]
theorem walsh_sum_orthogonality {I : Type 0} [Fintype I] [DecidableEq I]
    (s t : Cube I) :
    (∑ x, walsh s x * walsh t x) =
      if s = t then (Fintype.card (Cube I) : ℝ) else 0 := by
  classical
  simp only [walsh, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : I) (b : Bool) =>
    bitSign (s i && b) * bitSign (t i && b))]
  simp only [coordinate_orthogonality]
  by_cases h : s = t
  · subst t
    simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg hi
theorem walsh_orthogonality {I : Type 0} [Fintype I] [DecidableEq I]
    (s t : Cube I) :
    (𝔼 x, walsh s x * walsh t x) = if s = t then 1 else 0 := by
  classical
  rw [Fintype.expect_eq_sum_div_card, walsh_sum_orthogonality]
  split_ifs <;> simp
public def coefficient {I : Type 0} [Fintype I] [DecidableEq I] (f : Cube I → ℝ) (s : Cube I) : ℝ :=
  𝔼 x, f x * walsh s x
theorem walsh_inversion {I : Type 0} [Fintype I] [DecidableEq I] (f : Cube I → ℝ) (x : Cube I) :
    (∑ s, coefficient f s * walsh s x) = f x := by
  classical
  unfold coefficient
  simp_rw [Finset.expect_mul]
  rw [← Finset.expect_sum_comm]
  have h (y : Cube I) :
      (∑ s, (f y * walsh s y) * walsh s x) =
        f y * (if y = x then (Fintype.card (Cube I) : ℝ) else 0) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [walsh_symm (x := y), walsh_symm (x := x)]
    exact walsh_sum_orthogonality y x
  simp_rw [h]
  rw [Fintype.expect_eq_sum_div_card]
  simp
theorem walsh_inner {I : Type 0} [Fintype I] [DecidableEq I] (f g : Cube I → ℝ) :
    (∑ s, coefficient f s * coefficient g s) = 𝔼 x, f x * g x := by
  classical
  unfold coefficient
  simp_rw [Finset.mul_expect]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro x _
  have h : (∑ s, (𝔼 y, f y * walsh s y) * (g x * walsh s x)) =
      g x * (∑ s, coefficient f s * walsh s x) := by
    simp only [Finset.mul_sum, coefficient]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [h, walsh_inversion]
  ring
theorem walsh_parseval {I : Type 0} [Fintype I] [DecidableEq I] (f : Cube I → ℝ) :
    (∑ s, coefficient f s ^ 2) = 𝔼 x, f x ^ 2 := by
  simpa [pow_two] using walsh_inner f f
theorem sign_parseval {I : Type 0} [Fintype I] [DecidableEq I] (f : Cube I → Bool) :
    (∑ s, coefficient (fun x => bitSign (f x)) s ^ 2) = 1 := by
  rw [walsh_parseval]
  simp
end UniqueGamesTheorem.Foundations.Hastad
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Foundations.Hastad
open scoped BigOperators
open Finset
variable {I J : Type 0} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
public def support (s : Cube I) : Finset I := Finset.univ.filter fun i => s i = true
public def noiseWeight (ε : ℝ) (μ : Cube I) : ℝ :=
  ∏ i, if μ i then ε else 1 - ε
theorem noiseWeight_sum (ε : ℝ) : (∑ μ : Cube I, noiseWeight ε μ) = 1 := by
  unfold noiseWeight
  rw [← Fintype.prod_sum (fun (_ : I) (b : Bool) => if b then ε else 1 - ε)]
  simp
theorem noise_walsh (ε : ℝ) (s : Cube I) :
    (∑ μ, noiseWeight ε μ * walsh s μ) = (1 - 2 * ε) ^ (support s).card := by
  unfold noiseWeight walsh
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b =>
    (if b then ε else 1 - ε) * bitSign (s i && b))]
  have hc (i : I) : (∑ b : Bool,
      (if b then ε else 1 - ε) * bitSign (s i && b)) =
        if s i then 1 - 2 * ε else 1 := by
    cases s i <;> simp [bitSign]
    ring
  simp_rw [hc]
  simp [support, Finset.prod_ite]
public def thirdQuery (π : J → I) (f : Cube I) (g μ : Cube J) : Cube J :=
  cubeXor g (cubeXor (fun y => f (π y)) μ)
theorem walsh_autocorrelation (B : Cube J → ℝ) (h : Cube J) :
    (𝔼 g, B g * B (cubeXor g h)) =
      ∑ s, coefficient B s ^ 2 * walsh s h := by
  conv_lhs =>
    enter [2, g, 2]
    rw [← walsh_inversion B (cubeXor g h)]
  simp_rw [Finset.mul_sum, walsh_xor]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have hterm : (fun g => B g * (coefficient B s * (walsh s g * walsh s h))) =
      (fun g => (coefficient B s * walsh s h) * (B g * walsh s g)) := by
    funext g
    ring
  rw [hterm, ← Finset.mul_expect]
  change (coefficient B s * walsh s h) * coefficient B s = _
  ring
public def projectedCoefficient (π : J → I) (A : Cube I → ℝ) (s : Cube J) : ℝ :=
  𝔼 f, A f * walsh s (fun y => f (π y))
public def testBias (ε : ℝ) (π : J → I) (A : Cube I → ℝ) (B : Cube J → ℝ) : ℝ :=
  𝔼 f, ∑ μ, noiseWeight ε μ * A f *
    (𝔼 g, B g * B (thirdQuery π f g μ))
theorem testBias_fourier (ε : ℝ) (π : J → I)
    (A : Cube I → ℝ) (B : Cube J → ℝ) :
    testBias ε π A B = ∑ s,
      projectedCoefficient π A s * coefficient B s ^ 2 *
        (1 - 2 * ε) ^ (support s).card := by
  unfold testBias thirdQuery
  simp_rw [walsh_autocorrelation, Finset.mul_sum]
  conv_lhs =>
    enter [2, f]
    rw [Finset.sum_comm]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have hterm (f : Cube I) :
      (∑ μ, noiseWeight ε μ * A f *
        (coefficient B s ^ 2 * walsh s (cubeXor (fun y => f (π y)) μ))) =
      (A f * walsh s (fun y => f (π y))) * coefficient B s ^ 2 *
        (1 - 2 * ε) ^ (support s).card := by
    simp_rw [walsh_xor]
    have heq (μ : Cube J) : noiseWeight ε μ * A f *
        (coefficient B s ^ 2 * (walsh s (fun y => f (π y)) * walsh s μ)) =
      ((A f * walsh s (fun y => f (π y))) * coefficient B s ^ 2) *
        (noiseWeight ε μ * walsh s μ) := by ring
    simp_rw [heq]
    rw [← Finset.mul_sum, noise_walsh]
  simp_rw [hterm, ← Finset.expect_mul]
  rfl
public def testAcceptance (ε : ℝ) (π : J → I)
    (A : Cube I → Bool) (B : Cube J → Bool) : ℝ :=
  𝔼 f, ∑ μ, noiseWeight ε μ *
    (𝔼 g, if A f ^^ B g ^^ B (thirdQuery π f g μ) then 0 else 1)
theorem threeBit_indicator (a b c : Bool) :
    (if a ^^ b ^^ c then (0 : ℝ) else 1) =
      (1 + bitSign a * bitSign b * bitSign c) / 2 := by
  cases a <;> cases b <;> cases c <;> norm_num [bitSign]
theorem testAcceptance_eq (ε : ℝ) (π : J → I)
    (A : Cube I → Bool) (B : Cube J → Bool) :
    testAcceptance ε π A B =
      (1 + testBias ε π (fun f => bitSign (A f)) (fun g => bitSign (B g))) / 2 := by
  unfold testAcceptance testBias
  simp_rw [threeBit_indicator, div_eq_mul_inv,
    ← Finset.expect_mul, Finset.expect_add_distrib]
  simp only [Fintype.expect_const]
  have hterm (f : Cube I) (μ : Cube J) :
      noiseWeight ε μ * ((1 + 𝔼 g,
        bitSign (A f) * bitSign (B g) * bitSign (B (thirdQuery π f g μ))) * 2⁻¹) =
      (noiseWeight ε μ + noiseWeight ε μ * bitSign (A f) *
        (𝔼 g, bitSign (B g) * bitSign (B (thirdQuery π f g μ)))) * 2⁻¹ := by
    simp_rw [mul_assoc (bitSign (A f)), ← Finset.mul_expect]
    ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, noiseWeight_sum,
    ← Finset.expect_mul, Finset.expect_add_distrib]
  simp
end UniqueGamesTheorem.Foundations.Hastad
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Foundations.Hastad
open scoped BigOperators
open Finset
variable {I : Type 0} [Fintype I] [DecidableEq I]
public def cubeFlip (f : Cube I) : Cube I := fun i => !(f i)
omit [Fintype I] [DecidableEq I] in
@[simp] theorem cubeFlip_cubeFlip (f : Cube I) : cubeFlip (cubeFlip f) = f := by
  funext i
  simp [cubeFlip]
@[simp] theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> norm_num [bitSign]
theorem sum_cubeFlip (F : Cube I → ℝ) : (∑ f, F (cubeFlip f)) = ∑ f, F f := by
  refine Finset.sum_bij (fun f _ => cubeFlip f) ?_ ?_ ?_ ?_
  · intro f _
    exact Finset.mem_univ _
  · intro f _ g _ h
    have h' := congrArg cubeFlip h
    simpa only [cubeFlip_cubeFlip] using h'
  · intro g _
    exact ⟨cubeFlip g, Finset.mem_univ _, cubeFlip_cubeFlip g⟩
  · intro f _
    rfl
theorem coefficient_zero_of_odd (F : Cube I → ℝ)
    (hF : ∀ f, F (cubeFlip f) = -F f) :
    coefficient F (fun _ => false) = 0 := by
  have hs : (∑ f, F f) = 0 := by
    have h := sum_cubeFlip F
    simp_rw [hF, Finset.sum_neg_distrib] at h
    linarith
  simp [coefficient, walsh, bitSign, Fintype.expect_eq_sum_div_card, hs]
theorem coefficient_sign_zero_of_folded (A : Cube I → Bool)
    (hA : ∀ f, A (cubeFlip f) = !(A f)) :
    coefficient (fun f => bitSign (A f)) (fun _ => false) = 0 := by
  apply coefficient_zero_of_odd
  intro f
  rw [hA, bitSign_not]
public def representative (i₀ : I) (f : Cube I) : Cube I :=
  if f i₀ then cubeFlip f else f
omit [Fintype I] [DecidableEq I] in
theorem representative_at (i₀ : I) (f : Cube I) :
    representative i₀ f i₀ = false := by
  cases hf : f i₀ <;> simp [representative, cubeFlip, hf]
omit [Fintype I] [DecidableEq I] in
theorem representative_flip (i₀ : I) (f : Cube I) :
    representative i₀ (cubeFlip f) = representative i₀ f := by
  cases hf : f i₀ <;> simp [representative, cubeFlip, hf]
public abbrev HalfCube (i₀ : I) := {f : Cube I // f i₀ = false}
public def canonicalInput (i₀ : I) (f : Cube I) : HalfCube i₀ :=
  ⟨representative i₀ f, representative_at i₀ f⟩
omit [Fintype I] [DecidableEq I] in
theorem canonicalInput_flip (i₀ : I) (f : Cube I) :
    canonicalInput i₀ (cubeFlip f) = canonicalInput i₀ f := by
  apply Subtype.ext
  exact representative_flip i₀ f
public def foldedAnswer (i₀ : I) (table : HalfCube i₀ → Bool) (f : Cube I) : Bool :=
  table (canonicalInput i₀ f) ^^ f i₀
omit [Fintype I] [DecidableEq I] in
theorem foldedAnswer_flip (i₀ : I) (table : HalfCube i₀ → Bool) (f : Cube I) :
    foldedAnswer i₀ table (cubeFlip f) = !(foldedAnswer i₀ table f) := by
  unfold foldedAnswer
  rw [canonicalInput_flip]
  change (table (canonicalInput i₀ f) ^^ !(f i₀)) =
    !(table (canonicalInput i₀ f) ^^ f i₀)
  cases table (canonicalInput i₀ f) <;> cases f i₀ <;> rfl
theorem foldedAnswer_zero_coefficient (i₀ : I) (table : HalfCube i₀ → Bool) :
    coefficient (fun f => bitSign (foldedAnswer i₀ table f)) (fun _ => false) = 0 :=
  coefficient_sign_zero_of_folded _ (foldedAnswer_flip i₀ table)
omit [Fintype I] [DecidableEq I] in
theorem foldedAnswer_dictator (i₀ i : I) (f : Cube I) :
    foldedAnswer i₀ (fun h => h.val i) f = f i := by
  cases hf : f i₀ <;> cases hi : f i <;>
    simp [foldedAnswer, canonicalInput, representative, cubeFlip, hf, hi]
public def coordinateMask (i : I) : Cube I := fun j => decide (j = i)
public def cubeToggle (i : I) (f : Cube I) : Cube I :=
  cubeXor f (coordinateMask i)
omit [Fintype I] in
@[simp] theorem cubeToggle_twice (i : I) (f : Cube I) :
    cubeToggle i (cubeToggle i f) = f := by
  funext j
  change ((f j ^^ coordinateMask i j) ^^ coordinateMask i j) = f j
  cases f j <;> cases coordinateMask i j <;> rfl
theorem walsh_coordinateMask (s : Cube I) (i : I) :
    walsh s (coordinateMask i) = bitSign (s i) := by
  unfold walsh
  rw [Finset.prod_eq_single i]
  · simp [coordinateMask]
  · intro j _ hj
    simp [coordinateMask, hj, bitSign]
  · intro h
    exact False.elim (h (Finset.mem_univ _))
theorem walsh_cubeToggle (s : Cube I) (i : I) (f : Cube I) (hs : s i = true) :
    walsh s (cubeToggle i f) = -walsh s f := by
  rw [cubeToggle, walsh_xor, walsh_coordinateMask, hs]
  simp [bitSign]
theorem sum_cubeToggle (i : I) (F : Cube I → ℝ) :
    (∑ f, F (cubeToggle i f)) = ∑ f, F f := by
  refine Finset.sum_bij (fun f _ => cubeToggle i f) ?_ ?_ ?_ ?_
  · intro f _
    exact Finset.mem_univ _
  · intro f _ g _ h
    have h' := congrArg (cubeToggle i) h
    simpa only [cubeToggle_twice] using h'
  · intro g _
    exact ⟨cubeToggle i g, Finset.mem_univ _, cubeToggle_twice i g⟩
  · intro f _
    rfl
public def restrictQuery (valid : I → Bool) (f : Cube I) :
    Cube {i : I // valid i = true} := fun i => f i.val
omit [Fintype I] in
theorem restrictQuery_cubeToggle (valid : I → Bool) (i : I)
    (hi : valid i = false) (f : Cube I) :
    restrictQuery valid (cubeToggle i f) = restrictQuery valid f := by
  funext j
  have hj : j.val ≠ i := by
    intro heq
    have hp := j.property
    rw [heq, hi] at hp
    contradiction
  simp [restrictQuery, cubeToggle, cubeXor, coordinateMask, hj]
theorem conditioned_coefficient_zero_invalid (valid : I → Bool)
    (B : Cube {i : I // valid i = true} → ℝ) (s : Cube I) (i : I)
    (hi : valid i = false) (hs : s i = true) :
    coefficient (fun f => B (restrictQuery valid f)) s = 0 := by
  have hsum := sum_cubeToggle i (fun f => B (restrictQuery valid f) * walsh s f)
  simp_rw [restrictQuery_cubeToggle valid i hi, walsh_cubeToggle s i _ hs,
    mul_neg, Finset.sum_neg_distrib] at hsum
  have hz : (∑ f, B (restrictQuery valid f) * walsh s f) = 0 := by linarith
  simp [coefficient, Fintype.expect_eq_sum_div_card, hz]
theorem conditioned_coefficient_support (valid : I → Bool)
    (B : Cube {i : I // valid i = true} → ℝ) (s : Cube I)
    (hne : coefficient (fun f => B (restrictQuery valid f)) s ≠ 0) :
    ∀ i ∈ support s, valid i = true := by
  intro i hi
  have hs := (Finset.mem_filter.mp hi).2
  cases hv : valid i
  · exact False.elim (hne (conditioned_coefficient_zero_invalid valid B s i hv hs))
  · rfl
public def conditionedFoldedAnswer (valid : I → Bool) (i₀ : {i : I // valid i = true})
    (table : HalfCube i₀ → Bool) (f : Cube I) : Bool :=
  foldedAnswer i₀ table (restrictQuery valid f)
omit [Fintype I] [DecidableEq I] in
theorem conditionedFoldedAnswer_dictator (valid : I → Bool)
    (i₀ i : {i : I // valid i = true}) (f : Cube I) :
    conditionedFoldedAnswer valid i₀ (fun h => h.val i) f = f i.val := by
  exact foldedAnswer_dictator i₀ i (restrictQuery valid f)
end UniqueGamesTheorem.Foundations.Hastad
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Foundations.Hastad
open scoped BigOperators
open Finset
variable {I J : Type 0} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
public def parityProjection (π : J → I) (s : Cube J) : Cube I := fun i =>
  decide (Odd ((support s).filter fun y => π y = i).card)
theorem walsh_support (s x : Cube I) :
    walsh s x = ∏ i ∈ support s, bitSign (x i) := by
  unfold walsh support
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  cases s i <;> simp [bitSign]
theorem sign_power_parity (b : Bool) (n : Nat) :
    bitSign b ^ n = bitSign (decide (Odd n) && b) := by
  cases b
  · simp [bitSign]
  · simp only [Bool.and_true, bitSign, ite_true, decide_eq_true_eq]
    rw [neg_one_pow_eq_ite]
    by_cases h : Even n
    · simp [h, Nat.not_odd_iff_even.mpr h]
    · simp [h, Nat.not_even_iff_odd.mp h]
theorem walsh_pullback (π : J → I) (s : Cube J) (f : Cube I) :
    walsh s (fun y => f (π y)) = walsh (parityProjection π s) f := by
  rw [walsh_support]
  rw [← Finset.prod_fiberwise' (support s) π (fun i => bitSign (f i))]
  unfold walsh parityProjection
  apply Finset.prod_congr rfl
  intro i _
  simp only [Finset.prod_const]
  exact sign_power_parity (f i) _
theorem projectedCoefficient_eq (π : J → I) (A : Cube I → ℝ) (s : Cube J) :
    projectedCoefficient π A s = coefficient A (parityProjection π s) := by
  simp only [projectedCoefficient, coefficient, walsh_pullback]
omit [DecidableEq J] in
theorem projection_has_preimage (π : J → I) (s : Cube J) (i : I)
    (hi : i ∈ support (parityProjection π s)) :
    ∃ y ∈ support s, π y = i := by
  have hodd : Odd ((support s).filter fun y => π y = i).card := by
    have hbit := (Finset.mem_filter.mp hi).2
    simpa only [parityProjection, decide_eq_true_eq] using hbit
  have hp : 0 < ((support s).filter fun y => π y = i).card := by
    obtain ⟨n, hn⟩ := hodd
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hp
  exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
theorem scaled_geometric_power_le_one {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (n : Nat) :
    (n : ℝ) * (1 - t) * t ^ n ≤ 1 := by
  have hsum : (n : ℝ) * t ^ n ≤ ∑ j ∈ Finset.range n, t ^ j := by
    calc
      (n : ℝ) * t ^ n = ∑ _j ∈ Finset.range n, t ^ n := by simp
      _ ≤ ∑ j ∈ Finset.range n, t ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        exact pow_le_pow_of_le_one ht ht' (Nat.le_of_lt (Finset.mem_range.mp hj))
  have hm := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr ht')
  rw [geom_sum_mul_neg] at hm
  have hp : 0 ≤ t ^ n := pow_nonneg ht _
  nlinarith
theorem noise_decay_bound {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    {k : Nat} (hk : 0 < k) :
    4 * ε * ((1 - 2 * ε) ^ k) ^ 2 ≤ 1 / (k : ℝ) := by
  have h := scaled_geometric_power_le_one (t := 1 - 2 * ε)
    (by linarith) (by linarith) (2 * k)
  have hkp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  apply (le_div_iff₀ hkp).mpr
  have hpow : (1 - 2 * ε) ^ (2 * k) = ((1 - 2 * ε) ^ k) ^ 2 := by
    rw [Nat.mul_comm, pow_mul]
  rw [hpow] at h
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at h
  nlinarith
public def zeroMask : Cube I := fun _ => false
omit [DecidableEq I] in
theorem support_eq_empty_iff (s : Cube I) : support s = ∅ ↔ s = zeroMask := by
  constructor
  · intro h
    funext i
    have hi : i ∉ support s := by rw [h]; simp
    have : s i ≠ true := by simpa [support] using hi
    cases hs : s i <;> simp_all [zeroMask]
  · intro h
    subst s
    simp [zeroMask, support]
omit [Fintype I] [DecidableEq J] in
theorem parityProjection_zero (π : J → I) :
    parityProjection π (zeroMask : Cube J) = zeroMask := by
  funext i
  simp [parityProjection, support, zeroMask]
public def agreementProbability (π : J → I) (a : Cube I) (b : Cube J) : ℝ :=
  (∑ i ∈ support a, (((support b).filter fun y => π y = i).card : ℝ)) /
    ((support a).card * (support b).card : ℝ)
omit [DecidableEq J] in
theorem agreementProbability_nonneg (π : J → I) (a : Cube I) (b : Cube J) :
    0 ≤ agreementProbability π a b := by
  unfold agreementProbability
  apply div_nonneg
  · exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
omit [DecidableEq J] in
theorem agreementProbability_projection (π : J → I) (b : Cube J)
    (ha : (support (parityProjection π b)).Nonempty) :
    1 / ((support b).card : ℝ) ≤ agreementProbability π (parityProjection π b) b := by
  have hca : (0 : ℝ) < (support (parityProjection π b)).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ha)
  have hb : (support b).Nonempty := by
    obtain ⟨i, hi⟩ := ha
    obtain ⟨y, hy, _⟩ := projection_has_preimage π b i hi
    exact ⟨y, hy⟩
  have hcb : (0 : ℝ) < (support b).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hb)
  have hsum : ((support (parityProjection π b)).card : ℝ) ≤
      ∑ i ∈ support (parityProjection π b),
        (((support b).filter fun y => π y = i).card : ℝ) := by
    calc
      _ = ∑ _i ∈ support (parityProjection π b), (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨y, hy, hπ⟩ := projection_has_preimage π b i hi
        have hp : 0 < ((support b).filter fun y => π y = i).card :=
          Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hπ⟩⟩
        exact_mod_cast hp
  unfold agreementProbability
  apply (div_le_div_iff₀ hcb (mul_pos hca hcb)).mpr
  nlinarith
public def decoderSuccess (π : J → I) (A : Cube I → Bool) (B : Cube J → Bool) : ℝ :=
  ∑ b, coefficient (fun g => bitSign (B g)) b ^ 2 *
    (∑ a, coefficient (fun f => bitSign (A f)) a ^ 2 * agreementProbability π a b)
public def decodingEnergy (π : J → I) (A : Cube I → ℝ) (B : Cube J → ℝ) : ℝ :=
  ∑ b, projectedCoefficient π A b ^ 2 * coefficient B b ^ 2 / (support b).card
theorem decodingEnergy_le_success (π : J → I) (A : Cube I → Bool) (B : Cube J → Bool)
    (hzero : coefficient (fun f => bitSign (A f)) zeroMask = 0) :
    decodingEnergy π (fun f => bitSign (A f)) (fun g => bitSign (B g)) ≤
      decoderSuccess π A B := by
  unfold decodingEnergy decoderSuccess
  apply Finset.sum_le_sum
  intro b _
  rw [projectedCoefficient_eq]
  have hsum :
      coefficient (fun f => bitSign (A f)) (parityProjection π b) ^ 2 *
        agreementProbability π (parityProjection π b) b ≤
      ∑ a, coefficient (fun f => bitSign (A f)) a ^ 2 * agreementProbability π a b := by
    apply Finset.single_le_sum (s := Finset.univ)
      (f := fun a => coefficient (fun f => bitSign (A f)) a ^ 2 * agreementProbability π a b)
    · intro a _
      exact mul_nonneg (sq_nonneg _) (agreementProbability_nonneg π a b)
    · exact Finset.mem_univ _
  have hm := mul_le_mul_of_nonneg_left hsum
    (sq_nonneg (coefficient (fun g => bitSign (B g)) b))
  by_cases ha : (support (parityProjection π b)).Nonempty
  · have hagree := agreementProbability_projection π b ha
    have ht := mul_le_mul_of_nonneg_left hagree
      (mul_nonneg (sq_nonneg (coefficient (fun f => bitSign (A f))
        (parityProjection π b))) (sq_nonneg (coefficient (fun g => bitSign (B g)) b)))
    have heq : coefficient (fun f => bitSign (A f)) (parityProjection π b) ^ 2 *
        coefficient (fun g => bitSign (B g)) b ^ 2 / (support b).card =
      (coefficient (fun f => bitSign (A f)) (parityProjection π b) ^ 2 *
        coefficient (fun g => bitSign (B g)) b ^ 2) * (1 / (support b).card) := by ring
    rw [heq]
    exact ht.trans (by convert hm using 1; ring)
  · have hempty : support (parityProjection π b) = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
    have hz := (support_eq_empty_iff _).mp hempty
    simpa [hz, hzero] using hm
theorem bias_sq_le_weighted_energy (ε : ℝ) (π : J → I)
    (A : Cube I → ℝ) (B : Cube J → Bool) :
    testBias ε π A (fun g => bitSign (B g)) ^ 2 ≤
      ∑ b, (projectedCoefficient π A b * coefficient (fun g => bitSign (B g)) b *
        (1 - 2 * ε) ^ (support b).card) ^ 2 := by
  rw [testBias_fourier]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun b => projectedCoefficient π A b * coefficient (fun g => bitSign (B g)) b *
      (1 - 2 * ε) ^ (support b).card)
    (fun b => coefficient (fun g => bitSign (B g)) b)
  rw [sign_parseval, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  exact congrArg (· ^ 2) (Finset.sum_congr rfl fun b _ => by ring)
theorem decoder_four_epsilon_bias_sq (ε : ℝ) (π : J → I)
    (A : Cube I → Bool) (B : Cube J → Bool)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hzero : coefficient (fun f => bitSign (A f)) zeroMask = 0) :
    4 * ε * testBias ε π (fun f => bitSign (A f)) (fun g => bitSign (B g)) ^ 2 ≤
      decoderSuccess π A B := by
  apply le_trans _ (decodingEnergy_le_success π A B hzero)
  have hcs := mul_le_mul_of_nonneg_left
    (bias_sq_le_weighted_energy ε π (fun f => bitSign (A f)) B)
    (by linarith : 0 ≤ 4 * ε)
  apply hcs.trans
  rw [Finset.mul_sum]
  unfold decodingEnergy
  apply Finset.sum_le_sum
  intro b _
  by_cases hk : 0 < (support b).card
  · have hd := noise_decay_bound hε hε' hk
    have hm := mul_le_mul_of_nonneg_left hd
      (mul_nonneg (sq_nonneg (projectedCoefficient π (fun f => bitSign (A f)) b))
        (sq_nonneg (coefficient (fun g => bitSign (B g)) b)))
    convert hm using 1 <;> ring
  · have hb : support b = ∅ := Finset.card_eq_zero.mp (by omega)
    have hbzero := (support_eq_empty_iff b).mp hb
    subst b
    simp [projectedCoefficient_eq, parityProjection_zero, hzero, support, zeroMask]
theorem folded_decoder_bound (ε : ℝ) (π : J → I)
    (i₀ : I) (table : HalfCube i₀ → Bool) (B : Cube J → Bool)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    4 * ε * testBias ε π (fun f => bitSign (foldedAnswer i₀ table f))
      (fun g => bitSign (B g)) ^ 2 ≤ decoderSuccess π (foldedAnswer i₀ table) B := by
  exact decoder_four_epsilon_bias_sq ε π (foldedAnswer i₀ table) B hε hε'
    (foldedAnswer_zero_coefficient i₀ table)
public def validAgreementProbability (valid : J → Bool) (π : J → I)
    (a : Cube I) (b : Cube J) : ℝ :=
  (∑ i ∈ support a,
    (((support b).filter fun y => π y = i ∧ valid y = true).card : ℝ)) /
    ((support a).card * (support b).card : ℝ)
omit [DecidableEq J] in
theorem validAgreementProbability_eq (valid : J → Bool) (π : J → I)
    (a : Cube I) (b : Cube J) (hb : ∀ y ∈ support b, valid y = true) :
    validAgreementProbability valid π a b = agreementProbability π a b := by
  unfold validAgreementProbability agreementProbability
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro y hy
  simp [hb y hy]
public def validDecoderSuccess (valid : J → Bool) (π : J → I)
    (A : Cube I → Bool) (B : Cube J → Bool) : ℝ :=
  ∑ b, coefficient (fun g => bitSign (B g)) b ^ 2 *
    (∑ a, coefficient (fun f => bitSign (A f)) a ^ 2 *
      validAgreementProbability valid π a b)
theorem conditioned_validDecoderSuccess (valid : J → Bool) (π : J → I)
    (A : Cube I → Bool) (j₀ : {j : J // valid j = true})
    (table : HalfCube j₀ → Bool) :
    validDecoderSuccess valid π A (conditionedFoldedAnswer valid j₀ table) =
      decoderSuccess π A (conditionedFoldedAnswer valid j₀ table) := by
  unfold validDecoderSuccess decoderSuccess
  apply Finset.sum_congr rfl
  intro b _
  by_cases hc : coefficient (fun g => bitSign (conditionedFoldedAnswer valid j₀ table g)) b = 0
  · simp [hc]
  · have hb : ∀ y ∈ support b, valid y = true := by
      apply conditioned_coefficient_support valid (fun g => bitSign (foldedAnswer j₀ table g)) b
      exact hc
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [validAgreementProbability_eq valid π a b hb]
theorem conditioned_folded_decoder_bound (ε : ℝ) (π : J → I) (valid : J → Bool)
    (i₀ : I) (tableA : HalfCube i₀ → Bool)
    (j₀ : {j : J // valid j = true}) (tableB : HalfCube j₀ → Bool)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    4 * ε * testBias ε π (fun f => bitSign (foldedAnswer i₀ tableA f))
      (fun g => bitSign (conditionedFoldedAnswer valid j₀ tableB g)) ^ 2 ≤
      validDecoderSuccess valid π (foldedAnswer i₀ tableA)
        (conditionedFoldedAnswer valid j₀ tableB) := by
  rw [conditioned_validDecoderSuccess]
  exact folded_decoder_bound ε π i₀ tableA
    (conditionedFoldedAnswer valid j₀ tableB) hε hε'
end UniqueGamesTheorem.Foundations.Hastad
end
end
end OAI
end
-- [MOD 073] OAI.Computability.UniqueGames.Reduction.EncodingLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Reduction.Encoding
open Integration.BinaryLinear
open Foundations.Target
public def sideEquiv (n : Nat) : Bool × Fin n ≃ Fin (2*n) :=
  (finTwoEquiv.symm.prodCongr (Equiv.refl (Fin n))).trans finProdFinEquiv
@[simp] theorem sideEquiv_false_val {count : Nat} (i : Fin count) :
    (sideEquiv count (false, i)).val = i.val := by
  simp [sideEquiv, finProdFinEquiv, finTwoEquiv]
@[simp] theorem sideEquiv_true_val {count : Nat} (i : Fin count) :
    (sideEquiv count (true, i)).val = count + i.val := by
  simp [sideEquiv, finProdFinEquiv, finTwoEquiv, Nat.add_comm]
public def alphabetEquiv (s : Nat) : Integration.BinaryLinear.Vector s ≃ Fin (2^s) :=
  (coordinatesEquiv s).symm.trans
    { toFun := BitVec.toFin
      invFun := BitVec.ofFin
      left_inv := BitVec.ofFin_toFin
      right_inv := BitVec.toFin_ofFin }
@[simp] theorem alphabetEquiv_symm_apply_apply (s : Nat)
    (c : Integration.BinaryLinear.Vector s) :
    (alphabetEquiv s).symm (alphabetEquiv s c) = c :=
  (alphabetEquiv s).symm_apply_apply c
@[simp] theorem alphabetEquiv_apply_symm_apply (s : Nat) (c : Fin (2^s)) :
    alphabetEquiv s ((alphabetEquiv s).symm c) = c :=
  (alphabetEquiv s).apply_symm_apply c
public def translate {s : Nat} (a b : Integration.BinaryLinear.Vector s)
    (c : Fin (2^s)) : Fin (2^s) :=
  alphabetEquiv s ((alphabetEquiv s).symm c + a + b)
theorem translate_involutive {s : Nat} (a b : Integration.BinaryLinear.Vector s) :
    Function.Involutive (translate a b) := by
  intro c
  simp only [translate, alphabetEquiv_symm_apply_apply]
  have h : (alphabetEquiv s).symm c + a + b + a + b = (alphabetEquiv s).symm c := by
    ext i
    simp only [Pi.add_apply]
    rw [show (alphabetEquiv s).symm c i + a i + b i + a i + b i =
      (alphabetEquiv s).symm c i + (a i + a i) + (b i + b i) by abel]
    simp [CharTwo.add_self_eq_zero]
  rw [h, alphabetEquiv_apply_symm_apply]
public def translationTable {s : Nat} (a b : Integration.BinaryLinear.Vector s) :
    PermutationTable (2^s) where
  images := _root_.Vector.ofFn (translate a b)
  inverseImages := _root_.Vector.ofFn (translate a b)
  leftInverse c := by simpa using translate_involutive a b c
  rightInverse c := by simpa using translate_involutive a b c
@[simp] theorem translationTable_images {s : Nat}
    (a b c : Integration.BinaryLinear.Vector s) :
    (translationTable a b).images[alphabetEquiv s c] = alphabetEquiv s (c + a + b) := by
  simp [translationTable, translate]
theorem translationTable_satisfied_iff {s : Nat}
    (a b cLeft cRight : Integration.BinaryLinear.Vector s) :
    (translationTable a b).images[alphabetEquiv s cLeft] = alphabetEquiv s cRight ↔
      cLeft + a + b = cRight := by
  rw [translationTable_images]
  exact (alphabetEquiv s).injective.eq_iff
section ImageNumbering
variable {Q V : Type 0} [DecidableEq V]
public def imageVertices (queries : List Q) (body : Q → V) : List V :=
  (queries.map body).dedup
theorem mem_imageVertices {queries : List Q} {body : Q → V} {v : V} :
    v ∈ imageVertices queries body ↔ ∃ q ∈ queries, body q = v := by
  simp [imageVertices]
theorem imageVertices_nodup (queries : List Q) (body : Q → V) :
    (imageVertices queries body).Nodup := List.nodup_dedup _
public abbrev ImageVertex (queries : List Q) (body : Q → V) :=
  {v : V // v ∈ imageVertices queries body}
public def imageEquiv (queries : List Q) (body : Q → V) :
    ImageVertex queries body ≃ Fin (imageVertices queries body).length :=
  (List.Nodup.getEquiv _ (imageVertices_nodup queries body)).symm
public def imageVertex (queries : List Q) (body : Q → V) (q : Q) (hq : q ∈ queries) :
    ImageVertex queries body := ⟨body q, mem_imageVertices.mpr ⟨q, hq, rfl⟩⟩
theorem imageVertices_range (queries : List Q) (body : Q → V)
    (full : ∀ q, q ∈ queries) (v : V) :
    v ∈ imageVertices queries body ↔ v ∈ Set.range body := by
  simp [mem_imageVertices, full, Set.mem_range]
end ImageNumbering
end UniqueGamesTheorem.Reduction.Encoding
end
section
namespace UniqueGamesTheorem.Reduction.ActualOrbit
open UniqueGamesTheorem.Integration.BinaryLinear
variable {Q : Type 0} {T : Type 0} {s d : Nat}
public abbrev Ambient (s d : Nat) := Vector s × Vector d
public def body (can : Q → Ambient s d × T) (q : Q) : Vector d × T :=
  ((can q).1.2, (can q).2)
public def offset (can : Q → Ambient s d × T) (q : Q) : Vector s := (can q).1.1
public def Vertex (can : Q → Ambient s d × T) := {o : Vector d × T // ∃ q, body can q = o}
public def vertex (can : Q → Ambient s d × T) (q : Q) : Vertex can :=
  ⟨body can q, q, rfl⟩
theorem vertex_surjective (can : Q → Ambient s d × T) :
    Function.Surjective (vertex can) := by
  rintro ⟨o, q, hq⟩
  exact ⟨q, Subtype.ext hq⟩
public noncomputable instance vertexFintype [Fintype Q] (can : Q → Ambient s d × T) :
    Fintype (Vertex can) := by
  classical
  exact Fintype.ofSurjective (vertex can) (vertex_surjective can)
theorem vertex_eq_iff (can : Q → Ambient s d × T) (q r : Q) :
    vertex can q = vertex can r ↔ body can q = body can r := by
  constructor
  · exact congrArg Subtype.val
  · intro h
    exact Subtype.ext h
public abbrev TwoSidedVertex (can : Q → Ambient s d × T) := Bool × Vertex can
public noncomputable def vertexEquiv [Fintype Q] (can : Q → Ambient s d × T) :
    TwoSidedVertex can ≃ Fin (Fintype.card (TwoSidedVertex can)) :=
  Fintype.equivFin _
public def explicitVertexEquiv [DecidableEq (Vector d × T)]
    (can : Q → Ambient s d × T) (queries : List Q) (full : ∀ q, q ∈ queries) :
    Vertex can ≃ Fin (Encoding.imageVertices queries (body can)).length :=
  let e : Vertex can ≃ Encoding.ImageVertex queries (body can) :=
    { toFun v := ⟨v.val, (Encoding.imageVertices_range queries (body can) full v.val).mpr
        v.property⟩
      invFun v := ⟨v.val, (Encoding.imageVertices_range queries (body can) full v.val).mp
        v.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  e.trans (Encoding.imageEquiv queries (body can))
public def unfold (can : Q → Ambient s d × T) (label : Vertex can → Vector s) (q : Q) :
    Vector s := label (vertex can q) + offset can q
theorem add_self_vector (c : Vector s) : c + c = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (c i)
theorem add_cancel_vector (a b : Vector s) : (a + b) + b = a := by
  rw [add_assoc, add_self_vector, add_zero]
theorem constraint_iff_unfolded (can : Q → Ambient s d × T)
    (labelL labelR : Vertex can → Vector s) (q r : Q) :
    (labelL (vertex can q) + offset can q) + offset can r = labelR (vertex can r) ↔
      unfold can labelL q = unfold can labelR r := by
  constructor
  · intro h
    have h' := congrArg (fun c => c + offset can r) h
    simpa only [add_cancel_vector, unfold] using h'
  · intro h
    have h' := congrArg (fun c => c + offset can r) h
    simpa only [add_cancel_vector, unfold] using h'
end UniqueGamesTheorem.Reduction.ActualOrbit
end
section
namespace UniqueGamesTheorem.Reduction.CanonicalEncoding
open Integration.BinaryLinear
open Foundations.Complexity
public abbrev Ambient (s d : Nat) := Integration.BinaryLinear.Vector s × Integration.BinaryLinear.Vector d
public abbrev Record (n m s d : Nat) := ActualCanonical.Record (Fin n) (Fin m) (Ambient s d)
public abbrev Body (n m k s d : Nat) := Integration.BinaryLinear.Vector d × (Fin k → Record n m s d)
public def vectorWord {s : Nat} (v : Integration.BinaryLinear.Vector s) : Nat :=
  (Encoding.alphabetEquiv s v).val
theorem vectorWord_lt {s : Nat} (v : Integration.BinaryLinear.Vector s) :
    vectorWord v < 2^s := (Encoding.alphabetEquiv s v).isLt
theorem vectorWord_injective {s : Nat} :
    Function.Injective (vectorWord (s := s)) := by
  intro x y h
  apply (Encoding.alphabetEquiv s).injective
  exact Fin.ext h
@[simp] theorem vectorWord_eq_iff {s : Nat} (x y : Integration.BinaryLinear.Vector s) :
    vectorWord x = vectorWord y ↔ x = y := vectorWord_injective.eq_iff
public def recordWords {n m s d : Nat} : Record n m s d → List Nat
  | .blank => [0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .single name coefficient =>
      [1, name.val, 0, vectorWord coefficient.1, vectorWord coefficient.2, 0, 0, 0, 0]
  | .full occurrence coefficients =>
      [2, 0, occurrence.val,
        vectorWord (coefficients 0).1, vectorWord (coefficients 0).2,
        vectorWord (coefficients 1).1, vectorWord (coefficients 1).2,
        vectorWord (coefficients 2).1, vectorWord (coefficients 2).2]
@[simp] theorem recordWords_length {n m s d : Nat} (r : Record n m s d) :
    (recordWords r).length = 9 := by
  cases r <;> rfl
theorem recordWords_injective {n m s d : Nat} :
    Function.Injective (recordWords (n := n) (m := m) (s := s) (d := d)) := by
  intro r t h
  cases r with
  | blank => cases t <;> simp_all [recordWords]
  | single name coefficient =>
    cases t with
    | blank => simp [recordWords] at h
    | single name' coefficient' =>
      simp [recordWords] at h
      rcases h with ⟨hn, hc, hd⟩
      have hp : coefficient = coefficient' := Prod.ext hc hd
      have hn' : name = name' := Fin.ext hn
      cases hn'
      cases hp
      rfl
    | full occurrence coefficients => simp [recordWords] at h
  | full occurrence coefficients =>
    cases t with
    | blank => simp [recordWords] at h
    | single name coefficient => simp [recordWords] at h
    | full occurrence' coefficients' =>
      simp [recordWords] at h
      rcases h with ⟨hi, h0c, h0d, h1c, h1d, h2c, h2d⟩
      have hp : coefficients = coefficients' := by
        funext i
        fin_cases i
        · exact Prod.ext h0c h0d
        · exact Prod.ext h1c h1d
        · exact Prod.ext h2c h2d
      have hi' : occurrence = occurrence' := Fin.ext hi
      cases hi'
      cases hp
      rfl
public def recordsWords {n m s d : Nat} (rs : List (Record n m s d)) : List Nat :=
  rs.flatMap recordWords
@[simp] theorem recordsWords_nil {n m s d : Nat} :
    recordsWords ([] : List (Record n m s d)) = [] := rfl
@[simp] theorem recordsWords_cons {n m s d : Nat} (r : Record n m s d)
    (rs : List (Record n m s d)) :
    recordsWords (r :: rs) = recordWords r ++ recordsWords rs := rfl
@[simp] theorem recordsWords_length {n m s d : Nat} (rs : List (Record n m s d)) :
    (recordsWords rs).length = 9 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [ih, Nat.mul_add, Nat.add_comm]
theorem recordsWords_take_head {n m s d : Nat} (r : Record n m s d)
    (rs : List (Record n m s d)) :
    (recordsWords (r :: rs)).take 9 = recordWords r := by
  change (recordWords r ++ recordsWords rs).take 9 = recordWords r
  simpa only [recordWords_length] using
    (List.take_append_length (l₁ := recordWords r) (l₂ := recordsWords rs))
theorem recordsWords_injective {n m s d : Nat} :
    Function.Injective (recordsWords (n := n) (m := m) (s := s) (d := d)) := by
  intro rs
  induction rs with
  | nil =>
    intro ts h
    cases ts with
    | nil => rfl
    | cons t ts =>
      have hl := congrArg List.length h
      simp only [recordsWords_length, List.length_nil, List.length_cons] at hl
      omega
  | cons r rs ih =>
    intro ts h
    cases ts with
    | nil =>
      have hl := congrArg List.length h
      simp only [recordsWords_length, List.length_nil, List.length_cons] at hl
      omega
    | cons t ts =>
      have hh := congrArg (List.take 9) h
      simp only [recordsWords_take_head] at hh
      have hr := recordWords_injective hh
      subst t
      apply congrArg (List.cons r)
      apply ih
      exact List.append_cancel_left (by simpa only [recordsWords_cons] using h)
public def bodyWords {n m k s d : Nat} (body : Body n m k s d) : List Nat :=
  vectorWord body.1 :: recordsWords (List.ofFn body.2)
@[simp] theorem bodyWords_length {n m k s d : Nat} (body : Body n m k s d) :
    (bodyWords body).length = 1 + 9*k := by
  simp [bodyWords, Nat.add_comm]
theorem bodyWords_injective {n m k s d : Nat} :
    Function.Injective (bodyWords (n := n) (m := m) (k := k) (s := s) (d := d)) := by
  intro x y h
  have hh := List.cons.inj h
  apply Prod.ext
  · exact vectorWord_injective hh.1
  · exact List.ofFn_injective (recordsWords_injective hh.2)
public def wordBound (n m s d : Nat) : Nat := n + m + 2^s + 2^d + 3
theorem recordWords_bounded {n m s d : Nat} (r : Record n m s d)
    (w : Nat) (hw : w ∈ recordWords r) : w ≤ wordBound n m s d := by
  unfold wordBound
  cases r with
  | blank =>
    simp [recordWords] at hw
    subst w
    exact Nat.zero_le _
  | single name coefficient =>
    have hn := name.isLt
    have hc := vectorWord_lt coefficient.1
    have hd := vectorWord_lt coefficient.2
    simp only [recordWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h | h | h | h | h <;> omega
  | full occurrence coefficients =>
    have hi := occurrence.isLt
    have h0c := vectorWord_lt (coefficients 0).1
    have h0d := vectorWord_lt (coefficients 0).2
    have h1c := vectorWord_lt (coefficients 1).1
    have h1d := vectorWord_lt (coefficients 1).2
    have h2c := vectorWord_lt (coefficients 2).1
    have h2d := vectorWord_lt (coefficients 2).2
    simp only [recordWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h | h | h | h | h <;> omega
theorem bodyWords_bounded {n m k s d : Nat} (body : Body n m k s d)
    (w : Nat) (hw : w ∈ bodyWords body) : w ≤ wordBound n m s d := by
  rcases List.mem_cons.mp hw with h | h
  · subst w
    have hv := vectorWord_lt body.1
    have hs : 0 < (2 : Nat)^s := pow_pos (by decide) _
    unfold wordBound
    omega
  · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp h
    exact recordWords_bounded r w hr
public def bodyBits {n m k s d : Nat} (body : Body n m k s d) : List Bool :=
  encodeWords (bodyWords body)
end UniqueGamesTheorem.Reduction.CanonicalEncoding
end
section
namespace UniqueGamesTheorem.Reduction.CanonicalAddress
open CanonicalEncoding
public def radix (B : Nat) (words : List Nat) : Nat := Nat.ofDigits B words.reverse
theorem radix_eq_foldl (B : Nat) (words : List Nat) :
    radix B words = words.foldl (fun acc digit => B * acc + digit) 0 := by
  unfold radix
  rw [Nat.ofDigits_eq_foldr, List.foldr_reverse]
  simp only [Nat.cast_id, Nat.add_comm]
@[simp] theorem radix_nil (B : Nat) : radix B [] = 0 := rfl
theorem radix_lt_pow_length {B : Nat} (hB : 1 < B) (words : List Nat)
    (bounded : ∀ w ∈ words, w < B) : radix B words < B ^ words.length := by
  unfold radix
  simpa only [List.length_reverse] using
    Nat.ofDigits_lt_base_pow_length hB
      (fun w hw => bounded w (List.mem_reverse.mp hw))
theorem radix_injective_of_length_eq {B : Nat} (hB : 1 < B)
    {xs ys : List Nat} (sameLength : xs.length = ys.length)
    (xsBounded : ∀ w ∈ xs, w < B) (ysBounded : ∀ w ∈ ys, w < B)
    (sameAddress : radix B xs = radix B ys) : xs = ys := by
  have reversed : xs.reverse = ys.reverse :=
    Nat.ofDigits_inj_of_len_eq hB (by simpa only [List.length_reverse] using sameLength)
      (fun w hw => xsBounded w (List.mem_reverse.mp hw))
      (fun w hw => ysBounded w (List.mem_reverse.mp hw)) sameAddress
  have h := congrArg List.reverse reversed
  simpa only [List.reverse_reverse] using h
public def base (n m s d : Nat) : Nat := wordBound n m s d + 1
@[simp] theorem base_eq (n m s d : Nat) :
    base n m s d = n + m + 2^s + 2^d + 4 := by
  simp [base, wordBound, Nat.add_assoc]
theorem one_lt_base (n m s d : Nat) : 1 < base n m s d := by
  have h : 3 ≤ wordBound n m s d := by
    unfold wordBound
    exact Nat.le_add_left 3 _
  unfold base
  omega
theorem bodyWords_lt_base {n m k s d : Nat} (body : Body n m k s d)
    (w : Nat) (hw : w ∈ bodyWords body) : w < base n m s d :=
  Nat.lt_succ_of_le (bodyWords_bounded body w hw)
public def capacity (n m k s d : Nat) : Nat := (base n m s d) ^ (1 + 9*k)
public def bodyAddress {n m k s d : Nat} (body : Body n m k s d) :
    Fin (capacity n m k s d) :=
  ⟨radix (base n m s d) (bodyWords body), by
    simpa only [capacity, bodyWords_length] using
      radix_lt_pow_length (one_lt_base n m s d) (bodyWords body) (bodyWords_lt_base body)⟩
@[simp] theorem bodyAddress_val {n m k s d : Nat} (body : Body n m k s d) :
    (bodyAddress body).val = radix (base n m s d) (bodyWords body) := rfl
theorem bodyAddress_injective {n m k s d : Nat} :
    Function.Injective (bodyAddress (n := n) (m := m) (k := k) (s := s) (d := d)) := by
  intro x y h
  apply bodyWords_injective
  exact radix_injective_of_length_eq (one_lt_base n m s d)
    (by simp only [bodyWords_length]) (bodyWords_lt_base x) (bodyWords_lt_base y)
    (congrArg Fin.val h)
public noncomputable def capacityPolynomial (k s d : Nat) : Polynomial Nat :=
  (Polynomial.X + Polynomial.C (2^s + 2^d + 4)) ^ (1 + 9*k)
end UniqueGamesTheorem.Reduction.CanonicalAddress
end
section
namespace UniqueGamesTheorem.Reduction.CanonicalWordTemplate
open Foundations.Complexity CanonicalEncoding
public inductive Token
  | literal (value : Nat)
  | name (index : Fin 3)
  | occurrence
  deriving DecidableEq, Repr
public def evalToken (names : Fin 3 → Nat) (occurrence : Nat) : Token → Nat
  | .literal value => value
  | .name index => names index
  | .occurrence => occurrence
public def evalTemplate (names : Fin 3 → Nat) (occurrence : Nat)
    (tokens : List Token) : List Nat :=
  tokens.map (evalToken names occurrence)
public def isVariable : Token → Bool
  | .literal _ => false
  | .name _ => true
  | .occurrence => true
public def variableTokens (tokens : List Token) : List Token := tokens.filter isVariable
public def blankTemplate : List Token :=
  [.literal 0, .literal 0, .literal 0, .literal 0, .literal 0,
    .literal 0, .literal 0, .literal 0, .literal 0]
public def singleTemplate {s d : Nat} (index : Fin 3) (coefficient : Ambient s d) : List Token :=
  [.literal 1, .name index, .literal 0,
    .literal (vectorWord coefficient.1), .literal (vectorWord coefficient.2),
    .literal 0, .literal 0, .literal 0, .literal 0]
public def fullTemplate {s d : Nat} (coefficients : Fin 3 → Ambient s d) : List Token :=
  [.literal 2, .literal 0, .occurrence,
    .literal (vectorWord (coefficients 0).1), .literal (vectorWord (coefficients 0).2),
    .literal (vectorWord (coefficients 1).1), .literal (vectorWord (coefficients 1).2),
    .literal (vectorWord (coefficients 2).1), .literal (vectorWord (coefficients 2).2)]
public def template {s d : Nat} (a : Fin 3 → Ambient s d) : List Token :=
  if a 0 = a 1 then
    if a 0 = a 2 then blankTemplate else singleTemplate 2 (a 2 + a 0)
  else if a 0 = a 2 then singleTemplate 1 (a 1 + a 0)
  else if a 1 = a 2 then singleTemplate 0 (a 0 + a 2)
  else fullTemplate (ActualCanonical.normalize a)
@[simp] theorem blankTemplate_length : blankTemplate.length = 9 := rfl
@[simp] theorem singleTemplate_length {s d : Nat} (index : Fin 3)
    (coefficient : Ambient s d) : (singleTemplate index coefficient).length = 9 := rfl
@[simp] theorem fullTemplate_length {s d : Nat} (coefficients : Fin 3 → Ambient s d) :
    (fullTemplate coefficients).length = 9 := rfl
@[simp] theorem template_length {s d : Nat} (a : Fin 3 → Ambient s d) :
    (template a).length = 9 := by
  unfold template
  split_ifs <;> rfl
theorem eval_template {n m s d : Nat} (names : Fin m → Fin 3 → Fin n)
    (occurrence : Fin m) (a : Fin 3 → Ambient s d) :
    evalTemplate (fun j => (names occurrence j).val) occurrence.val (template a) =
      recordWords (ActualCanonical.record names occurrence a) := by
  unfold template ActualCanonical.record
  split_ifs <;> rfl
@[simp] theorem variableTokens_blankTemplate : variableTokens blankTemplate = [] := rfl
@[simp] theorem variableTokens_singleTemplate {s d : Nat} (index : Fin 3)
    (coefficient : Ambient s d) :
    variableTokens (singleTemplate index coefficient) = [.name index] := rfl
@[simp] theorem variableTokens_fullTemplate {s d : Nat}
    (coefficients : Fin 3 → Ambient s d) :
    variableTokens (fullTemplate coefficients) = [.occurrence] := rfl
end UniqueGamesTheorem.Reduction.CanonicalWordTemplate
end
end OAI
end
-- [MOD 074] OAI.Computability.UniqueGames.Reduction.ExplicitLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Reduction.Explicit
variable {α β : Type 0}
public def pairs (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)
theorem length_pairs (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp only [pairs, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons] at *
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
theorem mem_pairs {xs : List α} {ys : List β} {x : α} {y : β} :
    (x, y) ∈ pairs xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [pairs]
public def words (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => (pairs alphabet (words alphabet k)).map fun p => p.1 :: p.2
public abbrev CoordinateOutcome := (List Nat × List Nat) × (Nat × List Nat)
public def edgeCount (m k dimR noiseCount : Nat) : Nat :=
  m^k * 2^((2*k + 1)*(dimR + 1)) * noiseCount
end UniqueGamesTheorem.Reduction.Explicit
end
section
namespace UniqueGamesTheorem.Reduction.ActualEnumeration
open Integration.BinaryLinear
open ActualHomogeneous
open UniqueGamesTheorem.Reduction.Explicit
open scoped BigOperators
variable {α β N : Type 0} {m n k s d noiseCount : Nat}
theorem nodup_pairs {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (pairs xs ys).Nodup := hx.product hy
public def functions (values : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n + 1 => (pairs values (functions values n)).map
      (fun p => Fin.cons p.1 p.2)
theorem length_functions (values : List α) (n : Nat) :
    (functions values n).length = values.length^n := by
  induction n with
  | zero => simp [functions]
  | succ n ih => simp [functions, length_pairs, ih, pow_succ, Nat.mul_comm]
theorem mem_functions {values : List α} (full : ∀ a, a ∈ values)
    (f : Fin n → α) : f ∈ functions values n := by
  induction n with
  | zero =>
    have : f = Fin.elim0 := by funext i; exact Fin.elim0 i
    simp [functions, this]
  | succ n ih =>
    apply List.mem_map.mpr
    exact ⟨(f 0, Fin.tail f), mem_pairs.mpr ⟨full _, ih _⟩, Fin.cons_self_tail f⟩
theorem nodup_functions {values : List α} (distinct : values.Nodup) (n : Nat) :
    (functions values n).Nodup := by
  induction n with
  | zero => simp [functions]
  | succ n ih =>
    apply (nodup_pairs distinct ih).map
    intro x y h
    apply Prod.ext
    · exact congrFun h 0
    · funext i
      exact congrFun h i.succ
section Coefficients
variable (k : Nat) (R : Type 0) [AddCommGroup R] [Module F2 R]
public abbrev Coefficients := R × (Fin k → R × R)
public def fromCoefficients (a : Coefficients k R) : E k →ₗ[F2] R where
  toFun x := x.1 • a.1 + ∑ j : Fin k,
    ((x.2 j).1 • (a.2 j).1 + (x.2 j).2 • (a.2 j).2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul]
    simp only [add_add_add_comm, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      mul_smul, smul_add, Finset.smul_sum, RingHom.id_apply]
public def toCoefficients (X : E k →ₗ[F2] R) : Coefficients k R :=
  (X (hBasis k), fun j => (X (firstBasis j), X (secondBasis j)))
theorem to_fromCoefficients (a : Coefficients k R) :
    toCoefficients k R (fromCoefficients k R a) = a := by
  apply Prod.ext
  · simp [toCoefficients, fromCoefficients, hBasis]
  · funext j
    apply Prod.ext <;>
      simp [toCoefficients, fromCoefficients, firstBasis, secondBasis, Pi.single_apply,
        apply_ite]
theorem from_toCoefficients (X : E k →ₗ[F2] R) :
    fromCoefficients k R (toCoefficients k R X) = X := by
  apply LinearMap.ext
  intro x
  exact (linearMap_expansion X x).symm
public def coefficientEquiv : Coefficients k R ≃ (E k →ₗ[F2] R) where
  toFun := fromCoefficients k R
  invFun := toCoefficients k R
  left_inv := to_fromCoefficients k R
  right_inv := from_toCoefficients k R
public def allLinearMaps (values : List R) : List (E k →ₗ[F2] R) :=
  (pairs values (functions (pairs values values) k)).map (coefficientEquiv k R)
theorem length_allLinearMaps (values : List R) :
    (allLinearMaps k R values).length = values.length^(2*k+1) := by
  simp only [allLinearMaps, List.length_map, length_pairs, length_functions]
  rw [show values.length * values.length = values.length^2 by simp [pow_two],
    ← pow_mul, pow_succ]
  exact Nat.mul_comm _ _
theorem mem_allLinearMaps {values : List R} (full : ∀ a, a ∈ values)
    (X : E k →ₗ[F2] R) : X ∈ allLinearMaps k R values := by
  apply List.mem_map.mpr
  refine ⟨toCoefficients k R X, ?_, from_toCoefficients k R X⟩
  apply mem_pairs.mpr
  exact ⟨full _, mem_functions (fun a => mem_pairs.mpr ⟨full _, full _⟩) _⟩
theorem nodup_allLinearMaps {values : List R} (distinct : values.Nodup) :
    (allLinearMaps k R values).Nodup :=
  (nodup_pairs distinct (nodup_functions (nodup_pairs distinct distinct) k)).map
    (coefficientEquiv k R).injective
end Coefficients
public def vectors (s : Nat) : List (Integration.BinaryLinear.Vector s) :=
  (List.finRange (2^s)).map (Encoding.alphabetEquiv s).symm
theorem length_vectors (s : Nat) : (vectors s).length = 2^s := by
  simp [vectors]
theorem mem_vectors (v : Integration.BinaryLinear.Vector s) : v ∈ vectors s := by
  exact List.mem_map.mpr ⟨Encoding.alphabetEquiv s v, List.mem_finRange _,
    (Encoding.alphabetEquiv s).symm_apply_apply v⟩
theorem nodup_vectors (s : Nat) : (vectors s).Nodup :=
  (List.nodup_finRange _).map (Encoding.alphabetEquiv s).symm.injective
public abbrev Ambient (s d : Nat) :=
  Integration.BinaryLinear.Vector s × Integration.BinaryLinear.Vector d
public def ambientVectors (s d : Nat) : List (Ambient s d) := pairs (vectors s) (vectors d)
theorem length_ambientVectors (s d : Nat) : (ambientVectors s d).length = 2^(s+d) := by
  simp [ambientVectors, length_pairs, length_vectors, pow_add]
theorem mem_ambientVectors (v : Ambient s d) : v ∈ ambientVectors s d :=
  mem_pairs.mpr ⟨mem_vectors v.1, mem_vectors v.2⟩
theorem nodup_ambientVectors (s d : Nat) : (ambientVectors s d).Nodup :=
  nodup_pairs (nodup_vectors s) (nodup_vectors d)
public abbrev Query (m k s d : Nat) := (Fin k → Fin m) × (E k →ₗ[F2] Ambient s d)
public def queries (m k s d : Nat) : List (Query m k s d) :=
  pairs (functions (List.finRange m) k) (allLinearMaps k _ (ambientVectors s d))
theorem mem_queries (q : Query m k s d) : q ∈ queries m k s d :=
  mem_pairs.mpr ⟨mem_functions (fun i => List.mem_finRange i) _,
    mem_allLinearMaps k _ mem_ambientVectors _⟩
theorem nodup_queries (m k s d : Nat) : (queries m k s d).Nodup :=
  nodup_pairs (nodup_functions (List.nodup_finRange _) _)
    (nodup_allLinearMaps k _ (nodup_ambientVectors s d))
public abbrev Outcome (m k s d noiseCount : Nat) :=
  Query m k s d ×
    (Fin noiseCount × (E k →ₗ[F2] F2))
public def outcomes (m k s d noiseCount : Nat) : List (Outcome m k s d noiseCount) :=
  pairs
    (queries m k s d)
    (pairs (List.finRange noiseCount) (allLinearMaps k F2 [0, 1]))
theorem length_outcomes (m k s d noiseCount : Nat) :
    (outcomes m k s d noiseCount).length = edgeCount m k (s+d) noiseCount := by
  simp only [outcomes, queries, length_pairs, length_functions, List.length_finRange,
    length_allLinearMaps, length_ambientVectors, List.length_cons, List.length_nil,
    edgeCount, ← pow_mul]
  change m^k * 2^((s+d)*(2*k+1)) * (noiseCount * 2^(2*k+1)) =
    m^k * 2^((2*k+1)*(s+d+1)) * noiseCount
  rw [show (2*k+1)*(s+d+1) = (s+d)*(2*k+1)+(2*k+1) by ring, pow_add]
  ring
theorem mem_outcomes (ω : Outcome m k s d noiseCount) :
    ω ∈ outcomes m k s d noiseCount := by
  apply mem_pairs.mpr
  constructor
  · exact mem_pairs.mpr ⟨mem_functions (fun i => List.mem_finRange i) _,
      mem_allLinearMaps k _ mem_ambientVectors _⟩
  · exact mem_pairs.mpr ⟨List.mem_finRange _, mem_allLinearMaps k F2
      (fun a => by rcases scalar_cases a with rfl | rfl <;> simp) _⟩
public def indexedOutcomes (m k s d : Nat) (indices : List N) :
    List (Query m k s d × (N × (E k →ₗ[F2] F2))) :=
  pairs (queries m k s d) (pairs indices (allLinearMaps k F2 [0, 1]))
theorem length_indexedOutcomes (m k s d : Nat) (indices : List N) :
    (indexedOutcomes m k s d indices).length = edgeCount m k (s+d) indices.length := by
  rw [← length_outcomes m k s d indices.length]
  simp only [indexedOutcomes, outcomes, length_pairs, List.length_finRange]
theorem mem_indexedOutcomes {indices : List N} (full : ∀ i, i ∈ indices)
    (ω : Query m k s d × (N × (E k →ₗ[F2] F2))) :
    ω ∈ indexedOutcomes m k s d indices := by
  apply mem_pairs.mpr
  exact ⟨mem_queries _, mem_pairs.mpr ⟨full _, mem_allLinearMaps k F2
    (fun a => by rcases scalar_cases a with rfl | rfl <;> simp) _⟩⟩
theorem nodup_indexedOutcomes {indices : List N} (distinct : indices.Nodup)
    (m k s d : Nat) : (indexedOutcomes m k s d indices).Nodup :=
  nodup_pairs (nodup_queries m k s d)
    (nodup_pairs distinct (nodup_allLinearMaps k F2 (by simp)))
end UniqueGamesTheorem.Reduction.ActualEnumeration
end
section
namespace UniqueGamesTheorem.Reduction.FiniteNoise
open scoped BigOperators
open UniqueGamesTheorem.Foundations.Hastad (noiseWeight)
public def realizedBit {D : Nat} (z : Fin D) : Bool := decide (z.val = 0)
public def realizedNoise {A : Type 0} {D : Nat} (z : A → Fin D) : A → Bool :=
  fun a => realizedBit (z a)
theorem realizedBit_eq_true_iff {D : Nat} (positive : 0 < D) (z : Fin D) :
    realizedBit z = true ↔ z = ⟨0, positive⟩ := by
  simp [realizedBit, Fin.ext_iff]
theorem coordinate_fiber_sum {D : Nat} (positive : 0 < D) (b : Bool) :
    (∑ z : Fin D, if realizedBit z = b then (D : ℝ)⁻¹ else 0) =
      if b then (D : ℝ)⁻¹ else 1 - (D : ℝ)⁻¹ := by
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  have ht : (∑ z : Fin D, if realizedBit z = true then (D : ℝ)⁻¹ else 0) =
      (D : ℝ)⁻¹ := by
    simp_rw [realizedBit_eq_true_iff positive]
    simp
  have htotal :
      (∑ z : Fin D, if realizedBit z = false then (D : ℝ)⁻¹ else 0) +
      (∑ z : Fin D, if realizedBit z = true then (D : ℝ)⁻¹ else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have he (z : Fin D) :
        (if realizedBit z = false then (D : ℝ)⁻¹ else 0) +
          (if realizedBit z = true then (D : ℝ)⁻¹ else 0) = (D : ℝ)⁻¹ := by
      cases realizedBit z <;> simp
    simp_rw [he]
    simp [hd]
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · linarith
  · exact ht
variable {A : Type 0} [Fintype A] [DecidableEq A]
theorem noiseWeight_eq_fiber_sum {D : Nat} (positive : 0 < D) (μ : A → Bool) :
    noiseWeight ((D : ℝ)⁻¹) μ =
      ∑ z : A → Fin D,
        ∏ a, if realizedBit (z a) = μ a then (D : ℝ)⁻¹ else 0 := by
  rw [← Fintype.prod_sum (fun (a : A) (z : Fin D) =>
    if realizedBit z = μ a then (D : ℝ)⁻¹ else 0)]
  unfold noiseWeight
  apply Finset.prod_congr rfl
  intro a _
  exact (coordinate_fiber_sum positive (μ a)).symm
omit [DecidableEq A] in
theorem fiber_product_eq_indicator {D : Nat} (z : A → Fin D) (μ : A → Bool) :
    (∏ a, if realizedBit (z a) = μ a then (D : ℝ)⁻¹ else 0) =
      if realizedNoise z = μ then ((D : ℝ)⁻¹) ^ Fintype.card A else 0 := by
  classical
  by_cases h : realizedNoise z = μ
  · rw [if_pos h]
    have ha (a : A) : realizedBit (z a) = μ a := congrFun h a
    simp [ha]
  · rw [if_neg h]
    obtain ⟨a, ha⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    exact if_neg ha
theorem expect_realizedNoise {D : Nat} (positive : 0 < D) (H : (A → Bool) → ℝ) :
    (𝔼 z : A → Fin D, H (realizedNoise z)) =
      ∑ μ : A → Bool, noiseWeight ((D : ℝ)⁻¹) μ * H μ := by
  classical
  symm
  simp_rw [noiseWeight_eq_fiber_sum positive, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [fiber_product_eq_indicator]
  have he (z : A → Fin D) :
      (∑ μ : A → Bool,
        (if realizedNoise z = μ then ((D : ℝ)⁻¹) ^ Fintype.card A else 0) * H μ) =
      ((D : ℝ)⁻¹) ^ Fintype.card A * H (realizedNoise z) := by
    simp [eq_comm]
  simp_rw [he]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [div_eq_mul_inv, inv_pow]
  rw [← Finset.mul_sum]
  exact mul_comm _ _
end UniqueGamesTheorem.Reduction.FiniteNoise
end
end OAI
end
-- [MOD 075] OAI.Computability.UniqueGames.Decoding.PaddedLaw
section
namespace OAI
section
namespace UniqueGamesTheorem.Decoder.PaddedLaw
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction
open UniqueGamesTheorem.Soundness
open ConditionalIncidences PartnerProjection RawPartnerTarget RawMapLaw
open ActualCanonicalPullback
open SparseLaw
noncomputable section
open scoped Classical
section FinitePushforward
variable {α B : Type 0} [Fintype α]
public def pushforwardWeight (p : α → ℝ) (f : α → B) (y : B) : ℝ :=
  ∑ x, if f x = y then p x else 0
end FinitePushforward
variable {k : ℕ} {V : Type} [AddCommGroup V] [Module F2 V]
public abbrev BlockDraw (V : Type) := (V × V) ⊕ (Fin 3 × V)
public def decodeSlot (i : Fin 3) : Slot :=
  if i = 0 then .first else if i = 1 then .second else .third
public def blockAmbient : BlockDraw V → Fin 3 → V
  | .inl ab => ![ab.1, ab.2, 0]
  | .inr ia => Pi.single ia.1 ia.2
public def blockThird (d : BlockDraw V) : V := blockAmbient d 2
public def singletonPositions (d : Fin k → BlockDraw V) : Finset (Fin k) :=
  Finset.univ.filter fun j => (d j).isRight
public def drawSlots (d : Fin k → BlockDraw V) (j : Fin k) : Slot :=
  match d j with
  | .inl _ => .first
  | .inr ia => decodeSlot ia.1
public def drawCoefficients (d : Fin k → BlockDraw V) (z : V) :
    RawCoefficients (singletonPositions d) V
  | none => z
  | some (.inl (j, i)) =>
      match d j.val with
      | .inl ab => if i = 0 then ab.1 else ab.2
      | .inr _ => 0
  | some (.inr j) =>
      match d j.val with
      | .inl _ => 0
      | .inr ia => ia.2
public def paddedMap (rhs : Fin k → Bool) (d : Fin k → BlockDraw V) (z : V) :
    ActualHomogeneous.E k →ₗ[F2] V :=
  (rawMap (singletonPositions d) V (drawCoefficients d z)).comp
    (rawProjection rhs (singletonPositions d) (drawSlots d))
public abbrev RawTuple (J : Finset (Fin k)) (V : Type) :=
  V × ((PositionOutside J → V × V) × (PositionInside J → V))
section Law
variable [Fintype V]
public def blockWeights (β : ℝ) : BlockDraw V → ℝ
  | .inl ab => (1 - β) * uniformWeights (V × V) ab
  | .inr ia => (β / 3) * uniformWeights V ia.2
omit [Module F2 V] in
theorem blockWeights_isProbability (β : ℝ) (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    UniqueGamesTheorem.Foundations.Information.IsProbability (blockWeights (V := V) β) := by
  constructor
  · intro d
    cases d with
    | inl ab => exact mul_nonneg (sub_nonneg.mpr hβ') (uniformWeights_pos ab).le
    | inr ia => exact mul_nonneg (div_nonneg hβ (by norm_num)) (uniformWeights_pos ia.2).le
  · rw [Fintype.sum_sum_type]
    simp only [blockWeights, ← Finset.mul_sum,
      (uniformWeights_isProbability (α := V × V)).2, mul_one, Fintype.sum_prod_type,
      (uniformWeights_isProbability (α := V)).2]
    simp
public def drawWeights (β : ℝ) (k : ℕ) : ((Fin k → BlockDraw V) × V) → ℝ :=
  fun dz => independentWeights (blockWeights β) k dz.1 * uniformWeights V dz.2
public abbrev ProjectionChoice := Option (Fin 3)
public def choiceWeight (β : ℝ) : ProjectionChoice → ℝ
  | none => 1 - β
  | some _ => β / 3
theorem choiceWeight_isProbability (β : ℝ) (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    UniqueGamesTheorem.Foundations.Information.IsProbability (choiceWeight β) := by
  constructor
  · intro c
    cases c with
    | none => exact sub_nonneg.mpr hβ'
    | some i => exact div_nonneg hβ (by norm_num)
  · rw [Fintype.sum_option]
    simp [choiceWeight]
    ring
public def blockKernel : ProjectionChoice → BlockDraw V → ℝ
  | none, .inl ab => uniformWeights (V × V) ab
  | some i, .inr ja => if i = ja.1 then uniformWeights V ja.2 else 0
  | _, _ => 0
public def choiceTupleWeight (β : ℝ) (c : Fin k → ProjectionChoice) : ℝ :=
  ∏ j, choiceWeight β (c j)
theorem choiceTupleWeight_isProbability (β : ℝ) (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    UniqueGamesTheorem.Foundations.Information.IsProbability (choiceTupleWeight (k := k) β) := by
  exact independentWeights_isProbability (choiceWeight β)
    (choiceWeight_isProbability β hβ hβ') k
public def ChoiceValue (V : Type) : ProjectionChoice → Type
  | none => V × V
  | some _ => V
public def choiceMask (c : Fin k → ProjectionChoice) : Finset (Fin k) :=
  Finset.univ.filter fun j => (c j).isSome
public def choiceSlot : ProjectionChoice → Slot
  | none => .first
  | some i => decodeSlot i
public def choiceSlots (c : Fin k → ProjectionChoice) (j : Fin k) : Slot :=
  choiceSlot (c j)
theorem not_mem_choiceMask (c : Fin k → ProjectionChoice) (j : Fin k) :
    j ∉ choiceMask c ↔ c j = none := by
  cases h : c j <;> simp [choiceMask, h]
public def fullChoiceValue : (c : ProjectionChoice) → ChoiceValue V c → V × V
  | none, x => x
  | some _, _ => (0, 0)
public def singleChoiceValue : (c : ProjectionChoice) → ChoiceValue V c → V
  | none, _ => 0
  | some _, x => x
public def readChoiceValue (q : ProjectionChoice) (full : q = none → V × V)
    (single : q.isSome = true → V) : ChoiceValue V q := by
  cases q with
  | none => exact full rfl
  | some i => exact single rfl
public def choiceValuesToRawTuple (c : Fin k → ProjectionChoice)
    (fz : (∀ j, ChoiceValue V (c j)) × V) : RawTuple (choiceMask c) V :=
  (fz.2,
    (fun j => fullChoiceValue (c j.val) (fz.1 j.val)),
      fun j => singleChoiceValue (c j.val) (fz.1 j.val))
public def rawTupleToChoiceValues (c : Fin k → ProjectionChoice)
    (a : RawTuple (choiceMask c) V) (j : Fin k) : ChoiceValue V (c j) :=
  readChoiceValue (c j)
    (fun h => a.2.1 ⟨j, (not_mem_choiceMask c j).mpr h⟩)
    (fun h => a.2.2 ⟨j, by simpa [choiceMask] using h⟩)
section MapSpace
variable [Fintype (ActualHomogeneous.E k →ₗ[F2] V)]
end MapSpace
end Law
end
end UniqueGamesTheorem.Decoder.PaddedLaw
end
end OAI
end
-- [MOD 076] OAI.Computability.UniqueGames.Decoding.StochasticBound
section
namespace OAI
section
namespace UniqueGamesTheorem.Clean.StochasticBound
open Foundations.Games
open Soundness
open Soundness.ConditionalIncidences Soundness.ConditionalSimulation
open Soundness.ConditionalGameLaw Soundness.RepeatedGameBounds
open scoped BigOperators
noncomputable section
variable {P R O N : Type}
  [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
  [Fintype O] [DecidableEq O] [Fintype N] [DecidableEq N]
public def actualGame (μ : FiniteDistribution (O × Fin 3)) (J : Finset P)
    (g : IncidenceExtraction.Incidence O N)
    (gamma : RawCoefficients J (ZeroInformation.Bits R)) :
    Game (ZeroInformation.FirstInput P R O) (ZeroInformation.SecondInput P R O N)
      (ActualProjection.FirstAnswer P) (ActualProjection.SecondAnswer P) :=
  Simulation.weightedGame (ActualProjection.predicateGame (R := R) g (membershipBool J))
    ((FiniteDistribution.table (fun _ : P => μ)).pushforward fun draw =>
      (actualFirst J gamma draw, actualSecond J g.name gamma draw))
public abbrev fixedAdviceGame := @actualGame
public abbrev Responses (P R O N : Type) [Fintype P] [DecidableEq P] :=
  (ZeroInformation.FirstInput P R O → FiniteDistribution (ActualProjection.FirstAnswer P)) ×
  (ZeroInformation.SecondInput P R O N → FiniteDistribution (ActualProjection.SecondAnswer P))
public def nativeStochasticSuccess (k : ℕ) (μ : FiniteDistribution (O × Fin 3))
    (g : IncidenceExtraction.Incidence O N)
    (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (responses : (mask : Fin k → Bool) →
      RawCoefficients (NativeExperiment.maskSet mask) (ZeroInformation.Bits R) →
      Responses (Fin k) R O N) : ℝ :=
  ((bernoulli β hβ₀ hβ₁).iid k).expectation fun mask =>
    (FiniteDistribution.uniform
      (RawCoefficients (NativeExperiment.maskSet mask) (ZeroInformation.Bits R))).expectation
      fun gamma => (actualGame μ (NativeExperiment.maskSet mask) g gamma).stochasticSuccess
        (responses mask gamma).1 (responses mask gamma).2
end
end UniqueGamesTheorem.Clean.StochasticBound
end
end OAI
end
-- [MOD 077] OAI.Computability.UniqueGames.Analysis.ParityLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Fourier.Parity
public def finiteSum {ι : Type} (indices : List ι) (f : ι → Rat) : Rat :=
  match indices with
  | [] => 0
  | i :: rest => f i + finiteSum rest f
end UniqueGamesTheorem.Fourier.Parity
end
section
noncomputable section
open scoped BigOperators
namespace UniqueGamesTheorem.Fourier.SplitMaps
variable {K E C D : Type 0} [CommSemiring K]
    [AddCommMonoid E] [Module K E]
    [AddCommMonoid C] [Module K C]
    [AddCommMonoid D] [Module K D]
end UniqueGamesTheorem.Fourier.SplitMaps
end
end
end OAI
end
-- [MOD 078] OAI.Computability.UniqueGames.Analysis.MatrixCharactersLemmas
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Fourier.MatrixCharacters
open scoped BigOperators Classical
open UniqueGamesTheorem.Integration.BinaryLinear
public abbrev F2 := UniqueGamesTheorem.Integration.BinaryLinear.F2
public def tracePair {n m : Nat} (X : Matrix (Fin n) (Fin m) F2)
    (S : Matrix (Fin m) (Fin n) F2) : F2 := Matrix.trace (X * S)
@[simp] theorem tracePair_zero_left {n m : Nat} (S : Matrix (Fin m) (Fin n) F2) :
    tracePair (0 : Matrix (Fin n) (Fin m) F2) S = 0 := by simp [tracePair]
@[simp] theorem tracePair_zero_right {n m : Nat} (X : Matrix (Fin n) (Fin m) F2) :
    tracePair X (0 : Matrix (Fin m) (Fin n) F2) = 0 := by simp [tracePair]
theorem tracePair_add_left {n m : Nat} (X Y : Matrix (Fin n) (Fin m) F2)
    (S : Matrix (Fin m) (Fin n) F2) :
    tracePair (X + Y) S = tracePair X S + tracePair Y S := by
  simp [tracePair, Matrix.add_mul]
theorem tracePair_ext_right {n m : Nat} {S T : Matrix (Fin m) (Fin n) F2}
    (h : ∀ X, tracePair X S = tracePair X T) : S = T :=
  Matrix.ext_iff_trace_mul_left.mpr h
public def binarySign (a : F2) : ℂ := if a = 0 then 1 else -1
@[simp] theorem binarySign_zero : binarySign 0 = 1 := by simp [binarySign]
@[simp] theorem binarySign_one : binarySign 1 = -1 := by simp [binarySign]
theorem binarySign_add (a b : F2) : binarySign (a + b) = binarySign a * binarySign b := by
  have htwo : (1 : F2) + 1 = 0 := by decide
  rcases scalar_cases a with rfl | rfl <;>
    rcases scalar_cases b with rfl | rfl <;> simp [htwo]
theorem binarySign_injective : Function.Injective binarySign := by
  intro a b h
  rcases scalar_cases a with rfl | rfl <;>
    rcases scalar_cases b with rfl | rfl
  · rfl
  · have hf : (1 : ℂ) = -1 := by simpa using h
    exact False.elim (one_ne_zero ((CharZero.eq_neg_self_iff).mp hf))
  · have hf : (1 : ℂ) = -1 := by simpa using h.symm
    exact False.elim (one_ne_zero ((CharZero.eq_neg_self_iff).mp hf))
  · rfl
theorem binarySign_real (a : F2) : ((binarySign a).re : ℂ) = binarySign a := by
  unfold binarySign
  split <;> simp
@[simp] theorem binarySign_im (a : F2) : (binarySign a).im = 0 := by
  unfold binarySign
  split <;> simp
section LinearFunctionals
variable {E : Type 0} [AddCommGroup E] [Module F2 E]
public def linearFunctionalCharacter (φ : E →ₗ[F2] F2) : AddChar E ℂ where
  toFun x := binarySign (φ x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [map_add, binarySign_add]
@[simp] theorem linearFunctionalCharacter_apply (φ : E →ₗ[F2] F2) (x : E) :
    linearFunctionalCharacter φ x = binarySign (φ x) := rfl
@[simp] theorem linearFunctionalCharacter_zero :
    linearFunctionalCharacter (0 : E →ₗ[F2] F2) = 0 := by
  ext x
  simp
theorem linearFunctionalCharacter_injective :
    Function.Injective (linearFunctionalCharacter (E := E)) := by
  intro φ ψ h
  ext x
  apply binarySign_injective
  exact congrArg (fun χ : AddChar E ℂ => χ x) h
theorem linearFunctionalCharacter_eq_zero_iff (φ : E →ₗ[F2] F2) :
    linearFunctionalCharacter φ = 0 ↔ φ = 0 := by
  rw [← linearFunctionalCharacter_zero, linearFunctionalCharacter_injective.eq_iff]
theorem sum_linearFunctionalCharacter [Fintype E] (φ : E →ₗ[F2] F2) :
    ∑ x, linearFunctionalCharacter φ x =
      if φ = 0 then (Fintype.card E : ℂ) else 0 := by
  rw [AddChar.sum_eq_ite]
  simp only [linearFunctionalCharacter_eq_zero_iff]
theorem expect_linearFunctionalCharacter [Fintype E] (φ : E →ₗ[F2] F2) :
    (𝔼 x, linearFunctionalCharacter φ x) = if φ = 0 then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, sum_linearFunctionalCharacter]
  split_ifs <;> simp [Fintype.card_ne_zero]
end LinearFunctionals
public def traceCharacter {n m : Nat} (S : Matrix (Fin m) (Fin n) F2) :
    AddChar (Matrix (Fin n) (Fin m) F2) ℂ where
  toFun X := binarySign (tracePair X S)
  map_zero_eq_one' := by simp
  map_add_eq_mul' X Y := by rw [tracePair_add_left, binarySign_add]
section LinearMaps
variable {E F : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F]
public def linearTracePair (X : E →ₗ[F2] F) (S : F →ₗ[F2] E) : F2 :=
  LinearMap.trace F2 F (X.comp S)
theorem linearTracePair_eq_matrix_tracePair {n m : Nat}
    (bE : Module.Basis (Fin m) F2 E) (bF : Module.Basis (Fin n) F2 F)
    (X : E →ₗ[F2] F) (S : F →ₗ[F2] E) :
    linearTracePair X S =
      tracePair (LinearMap.toMatrix bE bF X) (LinearMap.toMatrix bF bE S) := by
  change LinearMap.trace F2 F (X.comp S) =
    Matrix.trace (LinearMap.toMatrix bE bF X * LinearMap.toMatrix bF bE S)
  rw [LinearMap.trace_eq_matrix_trace F2 bF, LinearMap.toMatrix_comp bF bE bF]
@[simp] theorem linearTracePair_zero_left (S : F →ₗ[F2] E) :
    linearTracePair (0 : E →ₗ[F2] F) S = 0 := by simp [linearTracePair]
@[simp] theorem linearTracePair_zero_right (X : E →ₗ[F2] F) :
    linearTracePair X (0 : F →ₗ[F2] E) = 0 := by simp [linearTracePair]
theorem linearTracePair_add_left (X Y : E →ₗ[F2] F) (S : F →ₗ[F2] E) :
    linearTracePair (X + Y) S = linearTracePair X S + linearTracePair Y S := by
  simp [linearTracePair, LinearMap.add_comp]
theorem linearTracePair_add_right (X : E →ₗ[F2] F) (S T : F →ₗ[F2] E) :
    linearTracePair X (S + T) = linearTracePair X S + linearTracePair X T := by
  simp [linearTracePair, LinearMap.comp_add]
public def linearTraceCharacter (S : F →ₗ[F2] E) : AddChar (E →ₗ[F2] F) ℂ where
  toFun X := binarySign (linearTracePair X S)
  map_zero_eq_one' := by simp
  map_add_eq_mul' X Y := by rw [linearTracePair_add_left, binarySign_add]
@[simp] theorem linearTraceCharacter_apply (S : F →ₗ[F2] E) (X : E →ₗ[F2] F) :
    linearTraceCharacter S X = binarySign (linearTracePair X S) := rfl
theorem linearTraceCharacter_real (S : F →ₗ[F2] E) (X : E →ₗ[F2] F) :
    ((linearTraceCharacter S X).re : ℂ) = linearTraceCharacter S X := binarySign_real _
theorem linearTraceCharacter_add (S T : F →ₗ[F2] E) :
    linearTraceCharacter (S + T) = linearTraceCharacter S + linearTraceCharacter T := by
  ext X
  simp only [linearTraceCharacter_apply, linearTracePair_add_right, binarySign_add,
    AddChar.add_apply]
@[simp] theorem linearTraceCharacter_zero :
    linearTraceCharacter (0 : F →ₗ[F2] E) = 0 := by
  ext X
  simp
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
theorem linearTracePair_swap (X : E →ₗ[F2] F) (S : F →ₗ[F2] E) :
    linearTracePair X S = linearTracePair S X :=
  LinearMap.trace_comp_comm' S X
theorem linearTraceCharacter_swap (S : F →ₗ[F2] E) (X : E →ₗ[F2] F) :
    linearTraceCharacter S X = linearTraceCharacter X S := by
  simp only [linearTraceCharacter_apply, linearTracePair_swap X S]
theorem linearTracePair_ext_right {S T : F →ₗ[F2] E}
    (h : ∀ X, linearTracePair X S = linearTracePair X T) : S = T := by
  classical
  let bE := Module.finBasis F2 E
  let bF := Module.finBasis F2 F
  apply (LinearMap.toMatrix bF bE).injective
  apply tracePair_ext_right
  intro X
  obtain ⟨X', rfl⟩ := (LinearMap.toMatrix bE bF).surjective X
  exact (linearTracePair_eq_matrix_tracePair bE bF X' S).symm.trans
    ((h X').trans (linearTracePair_eq_matrix_tracePair bE bF X' T))
theorem linearTraceCharacter_injective :
    Function.Injective (linearTraceCharacter (E := E) (F := F)) := by
  intro S T h
  apply linearTracePair_ext_right
  intro X
  apply binarySign_injective
  exact congrArg (fun ψ : AddChar (E →ₗ[F2] F) ℂ => ψ X) h
theorem linearTraceCharacter_eq_zero_iff (S : F →ₗ[F2] E) :
    linearTraceCharacter S = 0 ↔ S = 0 := by
  rw [← linearTraceCharacter_zero, linearTraceCharacter_injective.eq_iff]
theorem sum_linearTraceCharacter [Fintype (E →ₗ[F2] F)] (S : F →ₗ[F2] E) :
    ∑ X, linearTraceCharacter S X =
      if S = 0 then (Fintype.card (E →ₗ[F2] F) : ℂ) else 0 := by
  classical
  rw [AddChar.sum_eq_ite]
  simp only [linearTraceCharacter_eq_zero_iff]
end LinearMaps
end UniqueGamesTheorem.Fourier.MatrixCharacters
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Fourier.MatrixFourier
open scoped Classical
open scoped BigOperators ComplexConjugate
open Finset
open UniqueGamesTheorem.Fourier.MatrixCharacters
section FiniteGroup
variable {G : Type 0} [AddCommGroup G] [Fintype G]
public def fourierCoeff (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  𝔼 x, f x * star (ψ x)
omit [AddCommGroup G] in
theorem star_expect (f : G → ℂ) :
    star (𝔼 x, f x) = 𝔼 x, star (f x) := by
  simp [Fintype.expect_eq_sum_div_card]
theorem star_fourierCoeff (f : G → ℂ) (ψ : AddChar G ℂ) :
    star (fourierCoeff f ψ) = 𝔼 x, star (f x) * ψ x := by
  rw [fourierCoeff, star_expect]
  simp [star_mul, mul_comm]
end FiniteGroup
section LinearMaps
variable {E F : Type 0}
variable [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
variable [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
public def linearCoeff (f : (E →ₗ[F2] F) → ℝ) (S : F →ₗ[F2] E) : ℝ :=
  𝔼 X, f X * (linearTraceCharacter S X).re
theorem card_linearMap_reverse :
    Fintype.card (F →ₗ[F2] E) = Fintype.card (E →ₗ[F2] F) := by
  classical
  let bE := Module.finBasis F2 E
  let bF := Module.finBasis F2 F
  calc
    Fintype.card (F →ₗ[F2] E) =
        Fintype.card (Matrix (Fin (Module.finrank F2 E))
          (Fin (Module.finrank F2 F)) F2) :=
      Fintype.card_congr (LinearMap.toMatrix bF bE).toEquiv
    _ = Fintype.card (Matrix (Fin (Module.finrank F2 F))
          (Fin (Module.finrank F2 E)) F2) := by
      exact Fintype.card_congr
        { toFun := Matrix.transpose
          invFun := Matrix.transpose
          left_inv := Matrix.transpose_transpose
          right_inv := Matrix.transpose_transpose }
    _ = Fintype.card (E →ₗ[F2] F) :=
      (Fintype.card_congr (LinearMap.toMatrix bE bF).toEquiv).symm
omit [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)] in
theorem linearTraceCharacter_star (S : F →ₗ[F2] E) (X : E →ₗ[F2] F) :
    star (linearTraceCharacter S X) = linearTraceCharacter S X := by
  calc
    _ = star (((linearTraceCharacter S X).re : ℝ) : ℂ) :=
      congrArg star (linearTraceCharacter_real S X).symm
    _ = ((linearTraceCharacter S X).re : ℂ) := by simp
    _ = linearTraceCharacter S X := linearTraceCharacter_real S X
omit [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)] in
theorem linearMap_add_eq_zero_iff (X Y : E →ₗ[F2] F) :
    X + Y = 0 ↔ X = Y := by
  have htwo : (1 + 1 : F2) = 0 := by decide
  have hself : Y + Y = 0 := by
    have h := congrArg (fun c : F2 => c • Y) htwo
    simpa only [add_smul, one_smul, zero_smul] using h
  have hneg : -Y = Y := neg_eq_iff_add_eq_zero.mpr hself
  rw [add_eq_zero_iff_eq_neg, hneg]
theorem linear_character_kernel (X Y : E →ₗ[F2] F) :
    ∑ S : F →ₗ[F2] E, star (linearTraceCharacter S X) * linearTraceCharacter S Y =
      if X = Y then (Fintype.card (E →ₗ[F2] F) : ℂ) else 0 := by
  classical
  calc
    _ = ∑ S : F →ₗ[F2] E, linearTraceCharacter S (X + Y) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [linearTraceCharacter_star, AddChar.map_add_eq_mul]
    _ = ∑ S : F →ₗ[F2] E, linearTraceCharacter (X + Y) S := by
      apply Finset.sum_congr rfl
      intro S _
      exact linearTraceCharacter_swap S (X + Y)
    _ = if X + Y = 0 then (Fintype.card (F →ₗ[F2] E) : ℂ) else 0 :=
      sum_linearTraceCharacter (X + Y)
    _ = _ := by rw [linearMap_add_eq_zero_iff, card_linearMap_reverse]
theorem linear_complex_inversion (f : (E →ₗ[F2] F) → ℂ) (Y : E →ₗ[F2] F) :
    ∑ S : F →ₗ[F2] E, fourierCoeff f (linearTraceCharacter S) *
      linearTraceCharacter S Y = f Y := by
  classical
  simp only [fourierCoeff]
  simp_rw [Finset.expect_mul, mul_assoc]
  rw [← Finset.expect_sum_comm]
  simp_rw [← Finset.mul_sum, linear_character_kernel]
  rw [Finset.expect_eq_sum_div_card]
  simp [mul_ite]
theorem linear_complex_parseval (f g : (E →ₗ[F2] F) → ℂ) :
    ∑ S : F →ₗ[F2] E, star (fourierCoeff f (linearTraceCharacter S)) *
      fourierCoeff g (linearTraceCharacter S) = 𝔼 X, star (f X) * g X := by
  simp_rw [star_fourierCoeff, Finset.expect_mul]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro X _
  calc
    (∑ S : F →ₗ[F2] E, (star (f X) * linearTraceCharacter S X) *
        fourierCoeff g (linearTraceCharacter S)) =
        star (f X) * ∑ S : F →ₗ[F2] E,
          fourierCoeff g (linearTraceCharacter S) * linearTraceCharacter S X := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      ac_rfl
    _ = star (f X) * g X := by rw [linear_complex_inversion]
theorem complex_ofReal_expect {J : Type 0} [Fintype J] (f : J → ℝ) :
    ((𝔼 j, f j : ℝ) : ℂ) = 𝔼 j, (f j : ℂ) := by
  simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_natCast]
  congr 1
  exact map_sum Complex.ofRealHom f Finset.univ
omit [FiniteDimensional F2 E] [FiniteDimensional F2 F] [Fintype (F →ₗ[F2] E)] in
theorem linearCoeff_complex (f : (E →ₗ[F2] F) → ℝ) (S : F →ₗ[F2] E) :
    (linearCoeff f S : ℂ) =
      fourierCoeff (fun X => (f X : ℂ)) (linearTraceCharacter S) := by
  rw [linearCoeff, complex_ofReal_expect, fourierCoeff]
  apply Finset.expect_congr rfl
  intro X _
  rw [Complex.ofReal_mul, linearTraceCharacter_real, linearTraceCharacter_star]
theorem linear_parseval_inner (f g : (E →ₗ[F2] F) → ℝ) :
    ∑ S : F →ₗ[F2] E, linearCoeff f S * linearCoeff g S =
      𝔼 X, f X * g X := by
  apply Complex.ofReal_injective
  calc
    ((∑ S : F →ₗ[F2] E, linearCoeff f S * linearCoeff g S : ℝ) : ℂ) =
        ∑ S : F →ₗ[F2] E,
          star (fourierCoeff (fun X => (f X : ℂ)) (linearTraceCharacter S)) *
            fourierCoeff (fun X => (g X : ℂ)) (linearTraceCharacter S) := by
      change Complex.ofRealHom (∑ S : F →ₗ[F2] E, linearCoeff f S * linearCoeff g S) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro S _
      rw [← linearCoeff_complex, ← linearCoeff_complex]
      simp
    _ = 𝔼 X, star (f X : ℂ) * (g X : ℂ) := linear_complex_parseval _ _
    _ = ((𝔼 X, f X * g X : ℝ) : ℂ) := by
      rw [complex_ofReal_expect]
      simp
theorem linear_parseval (f : (E →ₗ[F2] F) → ℝ) :
    ∑ S : F →ₗ[F2] E, linearCoeff f S ^ 2 = 𝔼 X, f X ^ 2 := by
  simpa only [pow_two] using linear_parseval_inner f f
theorem linear_fourier_inversion (f : (E →ₗ[F2] F) → ℝ) (X : E →ₗ[F2] F) :
    ∑ S : F →ₗ[F2] E, linearCoeff f S * (linearTraceCharacter S X).re = f X := by
  apply Complex.ofReal_injective
  calc
    ((∑ S : F →ₗ[F2] E, linearCoeff f S * (linearTraceCharacter S X).re : ℝ) : ℂ) =
        ∑ S : F →ₗ[F2] E,
          fourierCoeff (fun Y => (f Y : ℂ)) (linearTraceCharacter S) *
            linearTraceCharacter S X := by
      change Complex.ofRealHom (∑ S : F →ₗ[F2] E,
        linearCoeff f S * (linearTraceCharacter S X).re) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro S _
      change ((linearCoeff f S * (linearTraceCharacter S X).re : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, linearCoeff_complex, linearTraceCharacter_real]
    _ = (f X : ℂ) := linear_complex_inversion _ X
end LinearMaps
end UniqueGamesTheorem.Fourier.MatrixFourier
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Appendix.DegreeZero
open scoped BigOperators
open UniqueGamesTheorem.Fourier.MatrixCharacters UniqueGamesTheorem.Fourier.MatrixFourier
variable {E F : Type 0}
  [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
variable [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
end UniqueGamesTheorem.Appendix.DegreeZero
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Fourier.MatrixParity
open UniqueGamesTheorem.Integration.BinaryLinear
open scoped Matrix BigOperators Classical
section LinearMaps
variable {E C : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup C] [Module F2 C]
theorem trace_smulRight_comp [FiniteDimensional F2 C]
    (τ : E →ₗ[F2] F2) (c : C) (S : C →ₗ[F2] E) :
    LinearMap.trace F2 C ((τ.smulRight c).comp S) = τ (S c) := by
  have heq : (τ.smulRight c).comp S = (τ.comp S).smulRight c := by
    ext x
    rfl
  rw [heq, LinearMap.trace_smulRight, LinearMap.comp_apply]
theorem card_linearMaps [FiniteDimensional F2 E] [FiniteDimensional F2 C]
    [Fintype (C →ₗ[F2] E)] :
    Fintype.card (C →ₗ[F2] E) =
      2 ^ (Module.finrank F2 C * Module.finrank F2 E) := by
  classical
  let bC := Module.finBasis F2 C
  let bE := Module.finBasis F2 E
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (LinearMap.toMatrix bC bE).toEquiv]
  change Nat.card (Fin (Module.finrank F2 E) → Fin (Module.finrank F2 C) → F2) = _
  rw [Nat.card_fun, Nat.card_fun]
  simp [F2, Integration.BinaryLinear.F2, Nat.card_eq_fintype_card, ← pow_mul,
    Nat.mul_comm]
end LinearMaps
section Folding
variable {E C D : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup C] [Module F2 C] [Fintype C]
  [AddCommGroup D] [Module F2 D]
end Folding
section ShiftCharacters
open MatrixCharacters hiding F2
variable {E C : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup C] [Module F2 C]
end ShiftCharacters
end UniqueGamesTheorem.Fourier.MatrixParity
end
end
end OAI
end
-- [MOD 079] OAI.Computability.UniqueGames.Analysis.FiberEnergyLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Appendix.FiberEnergy
open scoped BigOperators
variable {α β R : Type 0} [Fintype β] [DecidableEq β] [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R]
end UniqueGamesTheorem.Appendix.FiberEnergy
end
section
namespace UniqueGamesTheorem.Appendix.F1Gram
open scoped BigOperators
end UniqueGamesTheorem.Appendix.F1Gram
end
section
namespace UniqueGamesTheorem.Appendix.Induction
end UniqueGamesTheorem.Appendix.Induction
end
section
namespace UniqueGamesTheorem.Appendix.Level
end UniqueGamesTheorem.Appendix.Level
namespace UniqueGamesTheorem.Appendix.Level.LinearRank
open Module LinearMap
open scoped Classical
variable {K W V : Type 0} [Field K] [AddCommGroup W] [AddCommGroup V]
  [Module K W] [Module K V] [FiniteDimensional K W] [FiniteDimensional K V]
public def compress (A : Submodule K V) (B : Submodule K W) (Y : W →ₗ[K] V) :
    B →ₗ[K] V ⧸ A := A.mkQ.comp (Y.comp B.subtype)
end UniqueGamesTheorem.Appendix.Level.LinearRank
end
section
namespace UniqueGamesTheorem.Appendix.RankAdditivity
open Module LinearMap
variable {K W V : Type 0} [Field K] [AddCommGroup W] [AddCommGroup V]
  [Module K W] [Module K V]
variable [FiniteDimensional K W]
public def RankBelow (X Y : W →ₗ[K] V) : Prop :=
  finrank K (LinearMap.range Y) =
    finrank K (LinearMap.range X) + finrank K (LinearMap.range (Y - X))
end UniqueGamesTheorem.Appendix.RankAdditivity
end
end OAI
end
-- [MOD 080] OAI.Computability.UniqueGames.Analysis.SubspaceCountingLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Appendix.SubspaceCounting
open Module
variable {K V : Type 0} [Field K] [AddCommGroup V] [Module K V]
  [Module.Finite K V]
variable {U : Type 0} [AddCommGroup U] [Module K U] [Module.Finite K U]
section BinaryPredecessors
variable {U V : Type 0} [AddCommGroup U] [AddCommGroup V]
  [Module (ZMod 2) U] [Module (ZMod 2) V]
  [Module.Finite (ZMod 2) U] [Module.Finite (ZMod 2) V]
end BinaryPredecessors
end UniqueGamesTheorem.Appendix.SubspaceCounting
end
section
namespace UniqueGamesTheorem.Appendix.SubspaceExtensions
open scoped BigOperators
open LinearMap Submodule
noncomputable section
variable {K V : Type 0} [Field K] [AddCommGroup V] [Module K V]
public def horizontal (B : Submodule K V) : Submodule K (V × K) := B.prod ⊥
public def scalarMap {Q : Type 0} [AddCommGroup Q] [Module K Q] (q : Q) : K →ₗ[K] Q where
  toFun t := t • q
  map_add' a b := add_smul a b q
  map_smul' a b := by change (a*b) • q = a • (b • q); exact mul_smul a b q
public def extension (B : Submodule K V) (q : V ⧸ B) : Submodule K (V × K) :=
  LinearMap.ker (B.mkQ.comp (LinearMap.fst K V K) -
    (scalarMap q).comp (LinearMap.snd K V K))
public def encode : (Submodule K V) ⊕ (Σ B : Submodule K V, V ⧸ B) → Submodule K (V × K)
  | .inl B => horizontal B
  | .inr ⟨B,q⟩ => extension B q
local instance subspaceFintype [Finite V] : Fintype (Submodule K V) := by
  classical
  letI := Fintype.ofFinite V
  exact Fintype.ofInjective (fun B : Submodule K V => (B : Set V)) SetLike.coe_injective
public def weightedTotal [Finite V] (w : Nat → ℤ) : ℤ := ∑ B : Submodule K V, w (Module.finrank K B)
public def mobiusWeight (q : Nat) : Nat → ℤ
  | 0 => 1
  | n+1 => -(q:ℤ)^n * mobiusWeight q n
variable {W : Type 0} [AddCommGroup W] [Module K W]
end
end UniqueGamesTheorem.Appendix.SubspaceExtensions
end
section
namespace UniqueGamesTheorem.Appendix.SubmoduleInterval
open Module
variable {𝕜 V : Type 0} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
public def lowerIntervalEquiv (I : Submodule 𝕜 V) :
    {A : Submodule 𝕜 V // A ≤ I} ≃ Submodule 𝕜 I where
  toFun A := A.val.comap I.subtype
  invFun B := ⟨B.map I.subtype, by
    intro x hx
    rcases Submodule.mem_map.mp hx with ⟨b, hb, rfl⟩
    exact b.property⟩
  left_inv A := by
    apply Subtype.ext
    change (A.val.comap I.subtype).map I.subtype = A.val
    ext x
    constructor
    · intro hx
      rcases Submodule.mem_map.mp hx with ⟨b, hb, rfl⟩
      exact hb
    · intro hx
      exact Submodule.mem_map.mpr ⟨⟨x, A.property hx⟩, hx, rfl⟩
  right_inv B := by
    change (B.map I.subtype).comap I.subtype = B
    ext b
    constructor
    · intro hb
      change (b : V) ∈ B.map I.subtype at hb
      rcases Submodule.mem_map.mp hb with ⟨c, hc, hcb⟩
      have h : c = b := Subtype.ext hcb
      simpa only [h] using hc
    · intro hb
      exact Submodule.mem_map.mpr ⟨b, hb, rfl⟩
public def lowerIntervalSpaceEquiv (I : Submodule 𝕜 V)
    (A : {A : Submodule 𝕜 V // A ≤ I}) :
    A.val ≃ₗ[𝕜] A.val.comap I.subtype where
  toFun a := ⟨⟨a.val, A.property a.property⟩, a.property⟩
  invFun b := ⟨b.val.val, b.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)
  map_smul' _ _ := Subtype.ext (Subtype.ext rfl)
open scoped BigOperators
open scoped Classical
local instance submoduleFinite [Finite V] : Finite (Submodule 𝕜 V) :=
  Finite.of_injective (fun S : Submodule 𝕜 V => (S : Set V)) SetLike.coe_injective
public noncomputable def lowerWeightedTotal [Finite V] (I : Submodule 𝕜 V) (w : Nat → ℤ) : ℤ := by
  classical
  letI := Fintype.ofFinite {A : Submodule 𝕜 V // A ≤ I}
  exact ∑ A : {A : Submodule 𝕜 V // A ≤ I}, w (finrank 𝕜 A.val)
end UniqueGamesTheorem.Appendix.SubmoduleInterval
end
section
namespace UniqueGamesTheorem.Fourier.Deletion
public def trueCount {Ω : Type 0} (f : Ω → Bool) : List Ω → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + trueCount f xs
public structure RestrictionSystem (Ω : Type 0) (Row : Type 0) (Witness : Type 0) where
  samples : Witness → List Ω
  samples_nonempty : ∀ t, samples t ≠ []
  admissible : Witness → Prop
  row : Row → Ω → Prop
  containingRow : Witness → Row
  contained : ∀ t x, x ∈ samples t → row (containingRow t) x
variable {Ω : Type 0} {Row : Type 0} {Witness : Type 0}
public def Dense (S : RestrictionSystem Ω Row Witness) (H : Ω → Bool)
    (p q : Nat) (t : Witness) : Prop :=
  p * (S.samples t).length < q * trueCount H (S.samples t)
public def BadRow (S : RestrictionSystem Ω Row Witness) (H : Ω → Bool)
    (p q : Nat) (r : Row) : Prop :=
  ∃ t, S.admissible t ∧ S.containingRow t = r ∧ Dense S H p q t
public def DeletedSet (S : RestrictionSystem Ω Row Witness) (H : Ω → Bool)
    (p q : Nat) (x : Ω) : Prop :=
  ∃ r, BadRow S H p q r ∧ S.row r x
public noncomputable def remainder (S : RestrictionSystem Ω Row Witness)
    (H : Ω → Bool) (p q : Nat) (x : Ω) : Bool := by
  classical
  exact if DeletedSet S H p q x then false else H x
public noncomputable def removed (S : RestrictionSystem Ω Row Witness)
    (H : Ω → Bool) (p q : Nat) (x : Ω) : Bool := by
  classical
  exact if DeletedSet S H p q x then H x else false
end UniqueGamesTheorem.Fourier.Deletion
end
end OAI
end
-- [MOD 081] OAI.Computability.UniqueGames.Analysis.MatrixRestrictions
section
namespace OAI
section
namespace UniqueGamesTheorem.Fourier.MatrixRestrictions
open UniqueGamesTheorem.Integration.BinaryLinear
open scoped BigOperators
public abbrev Ambient (m n : Nat) := Vector m →ₗ[F2] Vector n
variable {E C : Type 0} [AddCommGroup E] [Module F2 E]
    [AddCommGroup C] [Module F2 C]
public abbrev Parameter (W : Submodule F2 E)
    (C' : Submodule F2 C) := (E ⧸ W) →ₗ[F2] C'
public def embed (W : Submodule F2 E)
    (C' : Submodule F2 C) (A : Parameter W C') : (E →ₗ[F2] C) :=
  C'.subtype.comp (A.comp W.mkQ)
@[simp] theorem embed_apply (W : Submodule F2 E)
    (C' : Submodule F2 C) (A : Parameter W C') (x : E) :
    embed W C' A x = (A (W.mkQ x) : C) := rfl
theorem embed_injective (W : Submodule F2 E)
    (C' : Submodule F2 C) : Function.Injective (embed W C') := by
  intro A B h
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := W.mkQ_surjective x
  apply Subtype.ext
  exact congrArg (fun f : (E →ₗ[F2] C) => f y) h
theorem quotient_embed_zero (W : Submodule F2 E)
    (C' : Submodule F2 C) (A : Parameter W C') :
    C'.mkQ.comp (embed W C' A) = 0 := by
  apply LinearMap.ext
  intro x
  change C'.mkQ (embed W C' A x) = 0
  exact (Submodule.Quotient.mk_eq_zero C').mpr (A (W.mkQ x)).property
public def translate (W : Submodule F2 E)
    (C' : Submodule F2 C) (X : (E →ₗ[F2] C))
    (A : Parameter W C') : (E →ₗ[F2] C) := X + embed W C' A
theorem quotient_translate (W : Submodule F2 E)
    (C' : Submodule F2 C) (X : (E →ₗ[F2] C))
    (A : Parameter W C') :
    C'.mkQ.comp (translate W C' X A) = C'.mkQ.comp X := by
  apply LinearMap.ext
  intro x
  change C'.mkQ (X x + embed W C' A x) = C'.mkQ (X x)
  rw [map_add]
  have h : C'.mkQ (embed W C' A x) = 0 :=
    congrArg (fun f : E →ₗ[F2] (C ⧸ C') => f x)
    (quotient_embed_zero W C' A)
  rw [h, add_zero]
public def embedding (W : Submodule F2 E) (C' : Submodule F2 C) :
    Parameter W C' →ₗ[F2] (E →ₗ[F2] C) where
  toFun := embed W C'
  map_add' A B := by
    apply LinearMap.ext
    intro x
    rfl
  map_smul' a A := by
    apply LinearMap.ext
    intro x
    rfl
public noncomputable def order (W : Submodule F2 E) (C' : Submodule F2 C) : Nat :=
  Module.finrank F2 W + Module.finrank F2 (C ⧸ C')
public def restrict (f : (E →ₗ[F2] C) → ℝ) (W : Submodule F2 E)
    (C' : Submodule F2 C) (X : E →ₗ[F2] C) : Parameter W C' → ℝ :=
  fun A => f (translate W C' X A)
public noncomputable instance parameterFintype [Finite E] [Finite C]
    (W : Submodule F2 E) (C' : Submodule F2 C) : Fintype (Parameter W C') := by
  classical
  letI : Fintype E := Fintype.ofFinite E
  letI : Fintype C' := Fintype.ofFinite C'
  exact Fintype.ofInjective (fun A : Parameter W C' => (A : (E ⧸ W) → C'))
    DFunLike.coe_injective
theorem parameter_card_pos [Finite E] [Finite C]
    (W : Submodule F2 E) (C' : Submodule F2 C) :
    0 < Fintype.card (Parameter W C') := Fintype.card_pos
public structure Row (E C : Type 0) [AddCommGroup E] [Module F2 E]
    [AddCommGroup C] [Module F2 C] where
  target : Submodule F2 C
  value : E →ₗ[F2] (C ⧸ target)
public structure Witness (E C : Type 0) [AddCommGroup E] [Module F2 E]
    [AddCommGroup C] [Module F2 C] where
  vanishing : Submodule F2 E
  target : Submodule F2 C
  base : E →ₗ[F2] C
public noncomputable def samples [Finite E] [Finite C] (t : Witness E C) :
    List (E →ₗ[F2] C) :=
  (Finset.univ : Finset (Parameter t.vanishing t.target)).toList.map
    (translate t.vanishing t.target t.base)
theorem samples_length [Finite E] [Finite C] (t : Witness E C) :
    (samples t).length = Fintype.card (Parameter t.vanishing t.target) := by
  simp [samples]
theorem samples_nonempty [Finite E] [Finite C] (t : Witness E C) :
    samples t ≠ [] := by
  intro h
  have hp := parameter_card_pos t.vanishing t.target
  rw [← samples_length t, h] at hp
  exact Nat.not_lt_zero 0 hp
theorem mem_samples_iff [Finite E] [Finite C] (t : Witness E C)
    (X : E →ₗ[F2] C) : X ∈ samples t ↔
      ∃ A : Parameter t.vanishing t.target,
        translate t.vanishing t.target t.base A = X := by
  classical
  simp [samples]
public noncomputable def system [Finite E] [Finite C] (r : Nat) :
    Deletion.RestrictionSystem (E →ₗ[F2] C) (Row E C) (Witness E C) where
  samples := samples
  samples_nonempty := samples_nonempty
  admissible t := order t.vanishing t.target ≤ r
  row t X := t.target.mkQ.comp X = t.value
  containingRow t := ⟨t.target, t.target.mkQ.comp t.base⟩
  contained t X hX := by
    obtain ⟨A, rfl⟩ := (mem_samples_iff t X).mp hX
    exact quotient_translate t.vanishing t.target t.base A
public def quotientKernelEquiv (W : Submodule F2 E) :
    {T : C →ₗ[F2] E // W.mkQ.comp T = 0} ≃ (C →ₗ[F2] W) where
  toFun T := T.val.codRestrict W (fun x => by
    apply (Submodule.Quotient.mk_eq_zero W).mp
    exact congrArg (fun f : C →ₗ[F2] (E ⧸ W) => f x) T.property)
  invFun T := ⟨W.subtype.comp T, by
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero W).mpr (T x).property⟩
  left_inv T := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rfl
  right_inv T := by
    apply LinearMap.ext
    intro x
    rfl
theorem quotientKernel_card (W : Submodule F2 E)
    [Fintype {T : C →ₗ[F2] E // W.mkQ.comp T = 0}]
    [Fintype (C →ₗ[F2] W)] :
    Fintype.card {T : C →ₗ[F2] E // W.mkQ.comp T = 0} =
      Fintype.card (C →ₗ[F2] W) :=
  Fintype.card_congr (quotientKernelEquiv W)
end UniqueGamesTheorem.Fourier.MatrixRestrictions
end
end OAI
end
-- [MOD 082] OAI.Computability.UniqueGames.Analysis.DegreeCover
section
namespace OAI
section
namespace UniqueGamesTheorem.Appendix.DegreeCover
public abbrev F2 := ZMod 2
variable {W V : Type 0} [AddCommGroup W] [Module F2 W]
  [AddCommGroup V] [Module F2 V]
@[simp] theorem binary_add_self (v : V) : v + v = 0 := by
  have h : (1 + 1 : F2) = 0 := by decide
  simpa only [add_smul, one_smul, zero_smul] using congrArg (fun c : F2 => c • v) h
end UniqueGamesTheorem.Appendix.DegreeCover
end
end OAI
end
-- [MOD 083] OAI.Computability.UniqueGames.Analysis.Identities
section
namespace OAI
section
namespace UniqueGamesTheorem.Appendix.Identities
public abbrev Vector (n : Nat) := Fin n → Bool
public def add {n : Nat} (v w : Vector n) : Vector n := fun i => v i ^^ w i
public def zero (n : Nat) : Vector n := fun _ => false
theorem add_assoc {n : Nat} (u v w : Vector n) :
    add (add u v) w = add u (add v w) := by
  funext i
  exact Bool.xor_assoc (u i) (v i) (w i)
theorem add_zero {n : Nat} (u : Vector n) : add u (zero n) = u := by
  funext i
  exact Bool.xor_false (u i)
theorem zero_add {n : Nat} (u : Vector n) : add (zero n) u = u := by
  funext i
  exact Bool.false_xor (u i)
theorem add_comm {n : Nat} (u v : Vector n) : add u v = add v u := by
  funext i
  exact Bool.xor_comm (u i) (v i)
public structure Subspace (n : Nat) where
  mem : Vector n → Prop
  zero_mem : mem (zero n)
  add_mem : ∀ {u v}, mem u → mem v → mem (add u v)
public structure LinearMap (n m : Nat) where
  apply : Vector n → Vector m
  map_zero : apply (zero n) = zero m
  map_add : ∀ u v, apply (add u v) = add (apply u) (apply v)
end UniqueGamesTheorem.Appendix.Identities
namespace UniqueGamesTheorem.Appendix.LinearIdentities
variable {K W V : Type 0} [Field K] [AddCommGroup W] [AddCommGroup V]
  [Module K W] [Module K V]
public def Hybrid (Y : W →ₗ[K] V) (A : Submodule K V) (B : Submodule K W) : Prop :=
  A ≤ LinearMap.range Y ∧ A.comap Y ≤ B
public def compress (Y : W →ₗ[K] V) (A : Submodule K V) (B : Submodule K W) :
    B →ₗ[K] (V ⧸ A) := A.mkQ.comp (Y.domRestrict B)
@[simp] theorem compress_apply (Y : W →ₗ[K] V) (A : Submodule K V)
    (B : Submodule K W) (b : B) : compress Y A B b = A.mkQ (Y b) := rfl
variable [FiniteDimensional K W]
public def A5PairSurvives (X Y : W →ₗ[K] V) (A : Submodule K V) (B : Submodule K W)
    (p : Submodule K V × Submodule K W) : Prop :=
  Hybrid Y p.1 p.2 ∧ Disjoint p.1 (LinearMap.range X) ∧
  p.1 ⊔ LinearMap.range X = A ∧ p.2 ⊔ LinearMap.ker X = ⊤ ∧
  p.2 ⊓ LinearMap.ker X = B ∧
  RankAdditivity.RankBelow (compress X p.1 p.2) (compress Y p.1 p.2)
public abbrev A4Index := Σ A₀ : Submodule K V, Σ B₀ : Submodule K W, B₀ →ₗ[K] (V ⧸ A₀)
public def A4Survives (Y : W →ₗ[K] V) (A : Submodule K V) (B : Submodule K W)
    (p : A4Index (K := K) (W := W) (V := V)) : Prop :=
  p.1 ≤ A ∧ B ≤ p.2.1 ∧ Hybrid Y p.1 p.2.1 ∧
    LinearMap.ker p.2.2 = B.comap p.2.1.subtype ∧
    LinearMap.range p.2.2 = A.map p.1.mkQ ∧
    RankAdditivity.RankBelow p.2.2 (compress Y p.1 p.2.1)
end UniqueGamesTheorem.Appendix.LinearIdentities
namespace UniqueGamesTheorem.Appendix.BinaryA4
open LinearIdentities
public abbrev F2 := DegreeCover.F2
variable {W V : Type 0} [AddCommGroup W] [Module F2 W]
  [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 W]
end UniqueGamesTheorem.Appendix.BinaryA4
end
end OAI
end
-- [MOD 084] OAI.Computability.UniqueGames.Analysis.CompressionCountLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Appendix.CompressionCount
open Module
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
variable (U : Type 0) (K : Type 0) (C : Type 0)
variable [AddCommGroup U] [Module F2 U]
variable [AddCommGroup K] [Module F2 K]
variable [AddCommGroup C] [Module F2 C]
public def base : (U × K) →ₗ[F2] (U × C) :=
  (LinearMap.inl F2 U C).comp (LinearMap.fst F2 U K)
@[simp] theorem base_apply (p : U × K) : base U K C p = (p.1, 0) := rfl
variable {U K C}
public def compress (Y : (U × K) →ₗ[F2] (U × C)) : K →ₗ[F2] C :=
  (LinearMap.snd F2 U C).comp (Y.comp (LinearMap.inr F2 U K))
@[simp] theorem compress_apply (Y : (U × K) →ₗ[F2] (U × C)) (k : K) :
    compress Y k = (Y (0, k)).2 := rfl
public def Fiber (Z : K →ₗ[F2] C) :=
  {Y : (U × K) →ₗ[F2] (U × C) //
    finrank F2 Y.range = finrank F2 U + finrank F2 (Y - base U K C).range ∧
      compress Y = Z}
public abbrev Parameters (Z : K →ₗ[F2] C) :=
  (Z.range →ₗ[F2] U) × (U →ₗ[F2] Z.range)
public def graph (Z : K →ₗ[F2] C) (F : Z.range →ₗ[F2] U) :
    Z.range →ₗ[F2] (U × C) := F.prod Z.range.subtype
public def inclusion (Z : K →ₗ[F2] C) : (U × Z.range) →ₗ[F2] (U × C) :=
  (LinearMap.id : U →ₗ[F2] U).prodMap Z.range.subtype
public def lower (Z : K →ₗ[F2] C) (H : U →ₗ[F2] Z.range) :
    (U × K) →ₗ[F2] Z.range := H.coprod Z.rangeRestrict
public def lift (Z : K →ₗ[F2] C) (P : Parameters (U := U) Z) :
    (U × K) →ₗ[F2] (U × C) :=
  base U K C + (graph Z P.1).comp (lower Z P.2)
@[simp] theorem lift_apply (Z : K →ₗ[F2] C) (P : Parameters (U := U) Z)
    (p : U × K) :
    lift Z P p = (p.1 + P.1 (P.2 p.1 + Z.rangeRestrict p.2),
      ((P.2 p.1 : Z.range) : C) + Z p.2) := by
  simp [lift, graph, lower]
@[simp] theorem compress_lift (Z : K →ₗ[F2] C) (P : Parameters (U := U) Z) :
    compress (lift Z P) = Z := by
  ext k
  simp
theorem graph_injective (Z : K →ₗ[F2] C) (F : Z.range →ₗ[F2] U) :
    Function.Injective (graph Z F) := by
  intro a b h
  exact Subtype.ext (congrArg Prod.snd h)
theorem inclusion_injective (Z : K →ₗ[F2] C) :
    Function.Injective (inclusion (U := U) Z) := by
  intro a b h
  exact Prod.ext (by simpa [inclusion] using congrArg Prod.fst h)
    (Subtype.ext (by simpa [inclusion] using congrArg Prod.snd h))
theorem lower_surjective (Z : K →ₗ[F2] C) (H : U →ₗ[F2] Z.range) :
    Function.Surjective (lower Z H) := by
  intro c
  obtain ⟨k, hk⟩ := Z.surjective_rangeRestrict c
  refine ⟨(0, k), ?_⟩
  simpa [lower] using hk
theorem range_lift_sub_base (Z : K →ₗ[F2] C) (P : Parameters (U := U) Z) :
    (lift Z P - base U K C).range = (graph Z P.1).range := by
  rw [lift, add_sub_cancel_left]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (lower_surjective Z P.2))
theorem range_lift (Z : K →ₗ[F2] C) (P : Parameters (U := U) Z) :
    (lift Z P).range = (inclusion (U := U) Z).range := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    refine ⟨(p.1 + P.1 (P.2 p.1 + Z.rangeRestrict p.2),
      P.2 p.1 + Z.rangeRestrict p.2), ?_⟩
    simp [inclusion]
  · rintro _ ⟨⟨u, c⟩, rfl⟩
    obtain ⟨k, hk⟩ := Z.surjective_rangeRestrict (c - P.2 (u - P.1 c))
    refine ⟨(u - P.1 c, k), ?_⟩
    have hc : P.2 (u - P.1 c) + Z.rangeRestrict k = c := by rw [hk]; abel
    apply Prod.ext
    · change u - P.1 c + P.1 (P.2 (u - P.1 c) + Z.rangeRestrict k) = u
      rw [hc]
      abel
    · simpa [inclusion] using congrArg Subtype.val hc
variable [FiniteDimensional F2 U] [FiniteDimensional F2 K]
theorem lift_rank_order (Z : K →ₗ[F2] C) (P : Parameters (U := U) Z) :
    finrank F2 (lift Z P).range =
      finrank F2 U + finrank F2 (lift Z P - base U K C).range := by
  rw [range_lift, range_lift_sub_base,
    LinearMap.finrank_range_of_inj (inclusion_injective (U := U) Z),
    LinearMap.finrank_range_of_inj (graph_injective Z P.1), Module.finrank_prod]
public def toFiber (Z : K →ₗ[F2] C) (P : Parameters (U := U) Z) : Fiber (U := U) Z :=
  ⟨lift Z P, lift_rank_order Z P, compress_lift Z P⟩
public noncomputable def linearSection (Z : K →ₗ[F2] C) : Z.range →ₗ[F2] K :=
  Classical.choose
    (Z.rangeRestrict.exists_rightInverse_of_surjective Z.range_rangeRestrict)
end UniqueGamesTheorem.Appendix.CompressionCount
end
section
noncomputable section
namespace UniqueGamesTheorem.Appendix.A4IndexCount
section Generic
variable {K : Type 0} [Field K]
public def factorViaRange {U L T : Type 0}
    [AddCommGroup U] [Module K U] [AddCommGroup L] [Module K L]
    [AddCommGroup T] [Module K T]
    (X : U →ₗ[K] L) (P : U →ₗ[K] T) (hker : X.ker ≤ P.ker) :
    X.range →ₗ[K] T :=
  (X.ker.liftQ P hker).comp X.quotKerEquivRange.symm.toLinearMap
variable {V W : Type 0}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
public def quotientRestriction (B B0 : Submodule K W) : B0 →ₗ[K] (W ⧸ B) :=
  B.mkQ.comp B0.subtype
theorem ker_quotientRestriction (B B0 : Submodule K W) :
    (quotientRestriction B B0).ker = B.comap B0.subtype := by
  ext b
  change B.mkQ (b : W) = 0 ↔ (b : W) ∈ B
  exact Submodule.Quotient.mk_eq_zero B
public def aToRange (A A0 : Submodule K V) (B0 : Submodule K W)
    (X : B0 →ₗ[K] (V ⧸ A0)) (hR : X.range = A.map A0.mkQ) : A →ₗ[K] X.range :=
  (A0.mkQ.comp A.subtype).codRestrict X.range (by
    intro a
    rw [hR]
    exact Submodule.mem_map.mpr ⟨a.val, a.property, rfl⟩)
public def encodeFixed (A A0 : Submodule K V) (B B0 : Submodule K W)
    (X : B0 →ₗ[K] (V ⧸ A0)) (hK : X.ker = B.comap B0.subtype)
    (hR : X.range = A.map A0.mkQ) : A →ₗ[K] (W ⧸ B) :=
  (factorViaRange X (quotientRestriction B B0)
    (hK.trans (ker_quotientRestriction B B0).symm).le).comp
      (aToRange A A0 B0 X hR)
public def Valid (A : Submodule K V) (B : Submodule K W)
    (p : LinearIdentities.A4Index (K := K) (W := W) (V := V)) : Prop :=
  p.1 ≤ A ∧ B ≤ p.2.1 ∧ p.2.2.ker = B.comap p.2.1.subtype ∧
    p.2.2.range = A.map p.1.mkQ
public abbrev Index (A : Submodule K V) (B : Submodule K W) :=
  {p : LinearIdentities.A4Index (K := K) (W := W) (V := V) // Valid A B p}
end Generic
section Binary
open Integration.BinaryLinear
variable {V W : Type 0} [AddCommGroup V] [Module F2 V]
  [AddCommGroup W] [Module F2 W]
  [FiniteDimensional F2 V] [FiniteDimensional F2 W]
end Binary
end UniqueGamesTheorem.Appendix.A4IndexCount
end
end
section
namespace UniqueGamesTheorem.Appendix.CoordinateTransport
noncomputable section
variable {𝕜 E F : Type 0} [Field 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
public def complementRangeEquiv (X : E →ₗ[𝕜] F) (P : Submodule 𝕜 E)
    (hP : IsCompl X.ker P) : P ≃ₗ[𝕜] X.range :=
  (X.ker.quotientEquivOfIsCompl P hP).symm.trans X.quotKerEquivRange
public def domainEquiv (X : E →ₗ[𝕜] F) (P : Submodule 𝕜 E)
    (hP : IsCompl X.ker P) : (X.range × X.ker) ≃ₗ[𝕜] E :=
  (LinearEquiv.prodCongr (complementRangeEquiv X P hP).symm
    (LinearEquiv.refl 𝕜 X.ker)).trans (P.prodEquivOfIsCompl X.ker hP.symm)
public def codomainEquiv (X : E →ₗ[𝕜] F) (C : Submodule 𝕜 F)
    (hC : IsCompl X.range C) : (X.range × C) ≃ₗ[𝕜] F :=
  X.range.prodEquivOfIsCompl C hC
public def toBlocks (X : E →ₗ[𝕜] F) (P : Submodule 𝕜 E)
    (hP : IsCompl X.ker P) (C : Submodule 𝕜 F) (hC : IsCompl X.range C) :
    (E →ₗ[𝕜] F) ≃ₗ[𝕜] ((X.range × X.ker) →ₗ[𝕜] (X.range × C)) :=
  LinearEquiv.arrowCongr (domainEquiv X P hP).symm (codomainEquiv X C hC).symm
section RankTransport
variable {U V : Type 0} [AddCommGroup U] [Module 𝕜 U]
  [AddCommGroup V] [Module 𝕜 V]
public def rangeTransport (e : E ≃ₗ[𝕜] U) (f : F ≃ₗ[𝕜] V) (Y : E →ₗ[𝕜] F) :
    Y.range ≃ₗ[𝕜] (LinearEquiv.arrowCongr e f Y).range where
  toFun y := ⟨f y, by
    obtain ⟨w, hw⟩ := y.property
    exact ⟨e w, by simp [LinearEquiv.arrowCongr_apply, hw]⟩⟩
  invFun z := ⟨f.symm z, by
    obtain ⟨u, hu⟩ := z.property
    refine ⟨e.symm u, ?_⟩
    have h := congrArg f.symm hu
    simpa only [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply] using h⟩
  left_inv y := by apply Subtype.ext; simp
  right_inv z := by apply Subtype.ext; simp
  map_add' y z := by apply Subtype.ext; simp
  map_smul' c y := by apply Subtype.ext; simp
theorem finrank_range_transport (e : E ≃ₗ[𝕜] U) (f : F ≃ₗ[𝕜] V)
    (Y : E →ₗ[𝕜] F) :
    Module.finrank 𝕜 (LinearEquiv.arrowCongr e f Y).range =
      Module.finrank 𝕜 Y.range :=
  (rangeTransport e f Y).finrank_eq.symm
end RankTransport
end
end UniqueGamesTheorem.Appendix.CoordinateTransport
end
end OAI
end
-- [MOD 085] OAI.Computability.UniqueGames.Analysis.MatrixSubspaceCount
section
namespace OAI
section
namespace UniqueGamesTheorem.Fourier.MatrixSubspaceCount
open Module
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
section GeneralField
variable {K V : Type 0} [Field K] [AddCommGroup V] [Module K V]
end GeneralField
section BinaryField
variable {C : Type 0} [AddCommGroup C] [Module F2 C] [Module.Finite F2 C]
end BinaryField
end UniqueGamesTheorem.Fourier.MatrixSubspaceCount
end
end OAI
end
-- [MOD 086] OAI.Computability.UniqueGames.Analysis.MatrixEnergy
section
namespace OAI
section
namespace UniqueGamesTheorem.Fourier.MatrixEnergy
open scoped BigOperators
variable {Q : Type 0} {I : Q → Type 0} [Fintype Q] [∀ q, Fintype (I q)]
public noncomputable def energy (weight : Q → ℝ) (a : (q : Q) → I q → ℝ) : ℝ :=
  ∑ q, weight q * ∑ i, a q i ^ 2
public noncomputable def cutoffEnergy (weight : Q → ℝ) (keep : (q : Q) → I q → Prop)
    (a : (q : Q) → I q → ℝ) : ℝ := by
  classical
  exact ∑ q, weight q * ∑ i, if keep q i then a q i ^ 2 else 0
public noncomputable def spectralEnergy (weight : Q → ℝ) (eigen a : (q : Q) → I q → ℝ) : ℝ :=
  ∑ q, weight q * ∑ i, eigen q i * a q i ^ 2
section LinearMaps
open MatrixCharacters MatrixFourier
variable {E F : Type 0}
variable [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
variable [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
public noncomputable def linearRankOn (C : Submodule F2 F) (S : F →ₗ[F2] E) : ℕ :=
  Module.finrank F2 (LinearMap.range (S.comp C.subtype))
public noncomputable def colorIndicator {X Y : Type 0} (label : X → Y) (y : Y) : X → ℝ := by
  classical
  exact fun x => if label x = y then 1 else 0
public noncomputable def labelingCoeff {Y : Type 0}
    (label : Q → (E →ₗ[F2] F) → Y) (qy : Q × Y) (S : F →ₗ[F2] E) : ℝ :=
  linearCoeff (colorIndicator (label qy.1) qy.2) S
end LinearMaps
section DependentLinearMaps
open MatrixCharacters MatrixFourier
variable {J : Type 0} [Fintype J] {E : J → Type 0} {F : Type 0}
    [∀ j, AddCommGroup (E j)] [∀ j, Module F2 (E j)]
    [AddCommGroup F] [Module F2 F]
    [∀ j, FiniteDimensional F2 (E j)] [FiniteDimensional F2 F]
    [∀ j, Fintype (E j →ₗ[F2] F)] [∀ j, Fintype (F →ₗ[F2] E j)]
end DependentLinearMaps
section QuestionProbabilities
variable {Ω : Q → Type 0} [∀ q, Fintype (Ω q)]
variable {Y A : Type 0} [Fintype Y] [Fintype A]
end QuestionProbabilities
section ActualBadRows
open MatrixCharacters
variable {C : Type 0} [AddCommGroup C] [Module F2 C]
    [FiniteDimensional F2 C] [Fintype C]
    {E : Q → Type 0} [∀ q, AddCommGroup (E q)] [∀ q, Module F2 (E q)]
    [∀ q, Finite (E q)] [∀ q, Fintype (E q →ₗ[F2] C)]
end ActualBadRows
end UniqueGamesTheorem.Fourier.MatrixEnergy
end
end OAI
end
-- [MOD 087] OAI.Computability.UniqueGames.Analysis.DerivativeInduction
section
namespace OAI
section
namespace UniqueGamesTheorem.Appendix.DerivativeInduction
open UniqueGamesTheorem.Integration.BinaryLinear
open LinearMap
variable {B U A C : Type 0}
variable [AddCommGroup B] [Module F2 B] [AddCommGroup U] [Module F2 U]
variable [AddCommGroup A] [Module F2 A] [AddCommGroup C] [Module F2 C]
public def IsAntecedent (Z : B →ₗ[F2] C) (X : (B × U) →ₗ[F2] (A × C)) : Prop :=
  (∀ b, (X (b, 0)).2 = Z b) ∧
  Disjoint X.range (LinearMap.inl F2 A C).range ∧
  (LinearMap.inl F2 B U).range ⊔ X.ker = ⊤
public abbrev Antecedent (Z : B →ₗ[F2] C) :=
  { X : (B × U) →ₗ[F2] (A × C) // IsAntecedent Z X }
theorem antecedent_image_from_left (Z : B →ₗ[F2] C)
    (X : (B × U) →ₗ[F2] (A × C)) (hX : IsAntecedent Z X) (p : B × U) :
    ∃ b : B, X p = X (b, 0) := by
  have hp : p ∈ (LinearMap.inl F2 B U).range ⊔ X.ker := by
    rw [hX.2.2]
    trivial
  obtain ⟨q, hq, r, hr, he⟩ := Submodule.mem_sup.mp hp
  obtain ⟨b, rfl⟩ := hq
  refine ⟨b, ?_⟩
  rw [← he, map_add]
  have hz : X r = 0 := hr
  simp only [hz, add_zero, LinearMap.inl_apply]
theorem antecedent_bottom_mem_range (Z : B →ₗ[F2] C)
    (X : (B × U) →ₗ[F2] (A × C)) (hX : IsAntecedent Z X) (p : B × U) :
    (X p).2 ∈ Z.range := by
  obtain ⟨b, hb⟩ := antecedent_image_from_left Z X hX p
  exact ⟨b, (hX.1 b).symm.trans (congrArg Prod.snd hb).symm⟩
theorem antecedent_vertical_zero (Z : B →ₗ[F2] C)
    (X : (B × U) →ₗ[F2] (A × C)) (hX : IsAntecedent Z X)
    (p : B × U) (hp : (X p).2 = 0) : X p = 0 := by
  apply Submodule.disjoint_def.mp hX.2.1 (X p) (LinearMap.mem_range_self X p)
  exact ⟨(X p).1, Prod.ext rfl hp.symm⟩
theorem antecedent_kernel_le (Z : B →ₗ[F2] C)
    (X : (B × U) →ₗ[F2] (A × C)) (hX : IsAntecedent Z X) :
    Z.ker ≤ ((LinearMap.fst F2 A C).comp (X.comp (LinearMap.inl F2 B U))).ker := by
  intro b hb
  have hz : Z b = 0 := hb
  have hx := antecedent_vertical_zero Z X hX (b, 0) ((hX.1 b).trans hz)
  exact congrArg Prod.fst hx
public noncomputable def graphParameter (Z : B →ₗ[F2] C)
    (X : Antecedent (U := U) (A := A) Z) : Z.range →ₗ[F2] A :=
  (Z.ker.liftQ ((LinearMap.fst F2 A C).comp
    (X.val.comp (LinearMap.inl F2 B U))) (antecedent_kernel_le Z X.val X.property)).comp
    Z.quotKerEquivRange.symm.toLinearMap
theorem graphParameter_apply (Z : B →ₗ[F2] C)
    (X : Antecedent (U := U) (A := A) Z) (b : B) :
    graphParameter Z X (Z.rangeRestrict b) = (X.val (b, 0)).1 := by
  rw [show Z.rangeRestrict b = ⟨Z b, LinearMap.mem_range_self Z b⟩ from rfl]
  simp [graphParameter, LinearMap.quotKerEquivRange_symm_apply_image]
public noncomputable def complementParameter (Z : B →ₗ[F2] C)
    (X : Antecedent (U := U) (A := A) Z) : U →ₗ[F2] Z.range :=
  ((LinearMap.snd F2 A C).comp (X.val.comp (LinearMap.inr F2 B U))).codRestrict
    Z.range (fun u => antecedent_bottom_mem_range Z X.val X.property (0, u))
@[simp] theorem complementParameter_val (Z : B →ₗ[F2] C)
    (X : Antecedent (U := U) (A := A) Z) (u : U) :
    (complementParameter Z X u : C) = (X.val (0, u)).2 := rfl
public def lift (Z : B →ₗ[F2] C) (F : Z.range →ₗ[F2] A) (H : U →ₗ[F2] Z.range) :
    (B × U) →ₗ[F2] (A × C) :=
  (F.comp (Z.rangeRestrict.coprod H)).prod
    (Z.range.subtype.comp (Z.rangeRestrict.coprod H))
@[simp] theorem lift_apply (Z : B →ₗ[F2] C)
    (F : Z.range →ₗ[F2] A) (H : U →ₗ[F2] Z.range) (p : B × U) :
    lift Z F H p = (F (Z.rangeRestrict p.1 + H p.2),
      ((Z.rangeRestrict p.1 + H p.2 : Z.range) : C)) := rfl
theorem lift_isAntecedent (Z : B →ₗ[F2] C)
    (F : Z.range →ₗ[F2] A) (H : U →ₗ[F2] Z.range) :
    IsAntecedent Z (lift Z F H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    simp
  · apply Submodule.disjoint_def.mpr
    intro v hv hw
    obtain ⟨p, rfl⟩ := hv
    obtain ⟨a, ha⟩ := hw
    have hz : Z.rangeRestrict p.1 + H p.2 = 0 := by
      apply Subtype.ext
      exact (congrArg Prod.snd ha).symm
    simp [hz]
  · apply top_unique
    intro p _
    obtain ⟨b, hb⟩ := Z.surjective_rangeRestrict (Z.rangeRestrict p.1 + H p.2)
    have he : lift Z F H p = lift Z F H (b, 0) := by
      simp [hb]
    apply Submodule.mem_sup.mpr
    refine ⟨(b, 0), ⟨b, rfl⟩, p - (b, 0), ?_, ?_⟩
    · change lift Z F H (p - (b, 0)) = 0
      rw [map_sub, he, sub_self]
    · simpa only [← add_sub_assoc] using add_sub_cancel_left (b, 0) p
public def intoAntecedent (Z : B →ₗ[F2] C)
    (p : (Z.range →ₗ[F2] A) × (U →ₗ[F2] Z.range)) :
    Antecedent (U := U) (A := A) Z :=
  ⟨lift Z p.1 p.2, lift_isAntecedent Z p.1 p.2⟩
theorem graphParameter_lift (Z : B →ₗ[F2] C)
    (F : Z.range →ₗ[F2] A) (H : U →ₗ[F2] Z.range) :
    graphParameter Z (intoAntecedent Z (F, H)) = F := by
  ext c
  obtain ⟨b, rfl⟩ := Z.surjective_rangeRestrict c
  rw [graphParameter_apply]
  simp [intoAntecedent]
theorem complementParameter_lift (Z : B →ₗ[F2] C)
    (F : Z.range →ₗ[F2] A) (H : U →ₗ[F2] Z.range) :
    complementParameter Z (intoAntecedent Z (F, H)) = H := by
  ext u
  simp [intoAntecedent]
theorem lift_parameters (Z : B →ₗ[F2] C)
    (X : Antecedent (U := U) (A := A) Z) :
    lift Z (graphParameter Z X) (complementParameter Z X) = X.val := by
  apply LinearMap.ext
  intro p
  have hb : (Z.rangeRestrict p.1 + complementParameter Z X p.2 : C) = (X.val p).2 := by
    have hp : p = (p.1, 0) + (0, p.2) := by simp
    conv_rhs => rw [hp, map_add]
    simp [X.property.1]
  obtain ⟨b, he⟩ := antecedent_image_from_left Z X.val X.property p
  have hr : Z.rangeRestrict p.1 + complementParameter Z X p.2 = Z.rangeRestrict b := by
    apply Subtype.ext
    exact hb.trans ((congrArg Prod.snd he).trans (X.property.1 b))
  apply Prod.ext
  · change graphParameter Z X (Z.rangeRestrict p.1 + complementParameter Z X p.2) = _
    rw [hr, graphParameter_apply]
    exact (congrArg Prod.fst he).symm
  · exact hb
public noncomputable def antecedentEquiv (Z : B →ₗ[F2] C) :
    Antecedent (U := U) (A := A) Z ≃
      (Z.range →ₗ[F2] A) × (U →ₗ[F2] Z.range) where
  toFun X := (graphParameter Z X, complementParameter Z X)
  invFun := intoAntecedent Z
  left_inv X := Subtype.ext (lift_parameters Z X)
  right_inv p := Prod.ext (graphParameter_lift Z p.1 p.2)
    (complementParameter_lift Z p.1 p.2)
public def graphEmbedding (Z : B →ₗ[F2] C) (F : Z.range →ₗ[F2] A) :
    Z.range →ₗ[F2] (A × C) := F.prod Z.range.subtype
theorem range_lift (Z : B →ₗ[F2] C)
    (F : Z.range →ₗ[F2] A) (H : U →ₗ[F2] Z.range) :
    (lift Z F H).range = (graphEmbedding Z F).range := by
  ext v
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨Z.rangeRestrict p.1 + H p.2, rfl⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨b, hb⟩ := Z.surjective_rangeRestrict c
    refine ⟨(b, 0), ?_⟩
    simp [graphEmbedding, hb]
section Subspaces
variable {W V : Type 0} [AddCommGroup W] [Module F2 W]
  [AddCommGroup V] [Module F2 V]
public def IsSubspaceAntecedent (P : Submodule F2 W) (Q D : Submodule F2 V)
    (hQ : IsCompl Q D) (Z : P →ₗ[F2] D) (X : W →ₗ[F2] V) : Prop :=
  (∀ p : P, D.projectionOnto Q hQ.symm (X p) = Z p) ∧
  Disjoint X.range Q ∧ P ⊔ X.ker = ⊤
public abbrev SubspaceAntecedent (P : Submodule F2 W) (Q D : Submodule F2 V)
    (hQ : IsCompl Q D) (Z : P →ₗ[F2] D) :=
  { X : W →ₗ[F2] V // IsSubspaceAntecedent P Q D hQ Z X }
public noncomputable def coordinateEquiv (P E : Submodule F2 W) (Q D : Submodule F2 V)
    (hP : IsCompl P E) (hQ : IsCompl Q D) :
    (W →ₗ[F2] V) ≃ₗ[F2] ((P × E) →ₗ[F2] (Q × D)) :=
  LinearEquiv.arrowCongr (P.prodEquivOfIsCompl E hP).symm
    (Q.prodEquivOfIsCompl D hQ).symm
@[simp] theorem coordinateEquiv_apply (P E : Submodule F2 W)
    (Q D : Submodule F2 V) (hP : IsCompl P E) (hQ : IsCompl Q D)
    (X : W →ₗ[F2] V) (p : P × E) :
    coordinateEquiv P E Q D hP hQ X p =
      (Q.prodEquivOfIsCompl D hQ).symm (X ((p.1 : W) + p.2)) := rfl
end Subspaces
end UniqueGamesTheorem.Appendix.DerivativeInduction
end
end OAI
end
-- [MOD 088] OAI.Computability.UniqueGames.Analysis.AntecedentCountLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Appendix.AntecedentCount
open UniqueGamesTheorem.Integration.BinaryLinear
open LinearIdentities
open scoped BigOperators
noncomputable section
open scoped Classical
variable {W V : Type 0} [AddCommGroup W] [Module F2 W]
  [AddCommGroup V] [Module F2 V]
public def IsAntecedent (P : Submodule F2 W) (Q : Submodule F2 V)
    (Y : P →ₗ[F2] (V ⧸ Q)) (X : W →ₗ[F2] V) : Prop :=
  compress X Q P = Y ∧ Disjoint X.range Q ∧ P ⊔ X.ker = ⊤
public abbrev Antecedent (P : Submodule F2 W) (Q : Submodule F2 V)
    (Y : P →ₗ[F2] (V ⧸ Q)) :=
  {X : W →ₗ[F2] V // IsAntecedent P Q Y X}
public abbrev Admissible (P : Submodule F2 W) (Q : Submodule F2 V) :=
  {X : W →ₗ[F2] V // Disjoint X.range Q ∧ P ⊔ X.ker = ⊤}
variable [FiniteDimensional F2 W] [FiniteDimensional F2 V]
end
end UniqueGamesTheorem.Appendix.AntecedentCount
end
section
namespace UniqueGamesTheorem.Appendix.FullCompression
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Appendix.CoordinateTransport
open Module
noncomputable section
variable {E F : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
public def compression (X Y : E →ₗ[F2] F) : X.ker →ₗ[F2] (F ⧸ X.range) :=
  X.range.mkQ.comp (Y.comp X.ker.subtype)
public def Fiber (X : E →ₗ[F2] F) (Z : X.ker →ₗ[F2] (F ⧸ X.range)) :=
  {Y : E →ₗ[F2] F // finrank F2 Y.range =
      finrank F2 X.range + finrank F2 (Y - X).range ∧ compression X Y = Z}
end
end UniqueGamesTheorem.Appendix.FullCompression
end
section
namespace UniqueGamesTheorem.Appendix.DerivativeEnergy
open scoped Classical
open scoped BigOperators
open Module
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Appendix.RankAdditivity (RankBelow)
variable {E F : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype (E →ₗ[F2] F)]
end UniqueGamesTheorem.Appendix.DerivativeEnergy
end
section
namespace UniqueGamesTheorem.Appendix.TotalPredecessorCount
open Module
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Appendix.RankAdditivity
variable {E F : Type 0} [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
end UniqueGamesTheorem.Appendix.TotalPredecessorCount
end
section
noncomputable section
namespace UniqueGamesTheorem.Appendix.UpperMobius
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear
open scoped Classical
variable {W : Type 0} [AddCommGroup W] [Module F2 W]
  [FiniteDimensional F2 W] [Finite W]
local instance submoduleFinite {V : Type 0} [AddCommGroup V] [Module F2 V] [Finite V] :
    Finite (Submodule F2 V) :=
  Finite.of_injective (fun S : Submodule F2 V => (S : Set V)) SetLike.coe_injective
public noncomputable def upperQuotientEquiv (K : Submodule F2 W) :
    {B : Submodule F2 W // K ≤ B} ≃ Submodule F2 (W ⧸ K) :=
  (Submodule.comapMkQRelIso K).symm.toEquiv
public noncomputable def dualSubspaceEquiv (V : Type 0) [AddCommGroup V]
    [Module F2 V] [FiniteDimensional F2 V] :
    Submodule F2 V ≃ Submodule F2 (Module.Dual F2 V) :=
  (Subspace.orderIsoFiniteDimensional (K := F2) (V := V)).toEquiv
public noncomputable def upperDualSubspaceEquiv (K : Submodule F2 W) :
    {B : Submodule F2 W // K ≤ B} ≃
      Submodule F2 (Module.Dual F2 (W ⧸ K)) :=
  (upperQuotientEquiv K).trans (dualSubspaceEquiv (W ⧸ K))
public noncomputable def upperWeightedTotal (K : Submodule F2 W) (w : ℕ → ℤ) : ℤ := by
  classical
  letI := Fintype.ofFinite {B : Submodule F2 W // K ≤ B}
  exact ∑ B : {B : Submodule F2 W // K ≤ B}, w (Module.finrank F2 (W ⧸ B.val))
end UniqueGamesTheorem.Appendix.UpperMobius
end
end
end OAI
end
-- [MOD 089] OAI.Computability.UniqueGames.Analysis.MatrixNoiseLemmas
section
namespace OAI
section
noncomputable section
open scoped Classical
namespace UniqueGamesTheorem.Fourier.MatrixNoise
open scoped BigOperators Matrix
open UniqueGamesTheorem.Integration.BinaryLinear (Vector)
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
section Additive
variable {G H : Type 0} [AddCommGroup G] [AddCommGroup H] [Fintype H]
end Additive
section LinearMaps
variable {E F : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F]
public def evaluationCharacter (w : E) : AddChar (E →ₗ[F2] F2) ℂ where
  toFun ℓ := binarySign (ℓ w)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp only [LinearMap.add_apply, binarySign_add]
@[simp] theorem evaluationCharacter_apply (w : E) (ℓ : E →ₗ[F2] F2) :
    evaluationCharacter w ℓ = binarySign (ℓ w) := rfl
theorem evaluationCharacter_eq_zero_iff (w : E) :
    evaluationCharacter w = 0 ↔ w = 0 := by
  constructor
  · intro h
    apply (Module.forall_dual_apply_eq_zero_iff F2 w).mp
    intro ℓ
    apply binarySign_injective
    have hx := congrArg (fun ψ : AddChar (E →ₗ[F2] F2) ℂ => ψ ℓ) h
    simpa using hx
  · rintro rfl
    ext ℓ
    simp
theorem average_evaluationCharacter [Fintype (E →ₗ[F2] F2)] (w : E) :
    (𝔼 ℓ : E →ₗ[F2] F2, binarySign (ℓ w)) =
      if w = 0 then (1 : ℂ) else 0 := by
  classical
  change (𝔼 ℓ, evaluationCharacter w ℓ) = _
  rw [Fintype.expect_eq_sum_div_card, AddChar.sum_eq_ite]
  simp only [evaluationCharacter_eq_zero_iff]
  split_ifs <;> simp
public def linearNoiseEigenvalue [Fintype F] (weight : F → ℝ) (S : F →ₗ[F2] E) : ℝ :=
  ∑ v, weight v * if S v = 0 then 1 else 0
public def linearRealNoiseOperator [Fintype F] [Fintype (E →ₗ[F2] F2)]
    (weight : F → ℝ) (f : (E →ₗ[F2] F) → ℝ) (X : E →ₗ[F2] F) : ℝ :=
  ∑ v, weight v * (𝔼 ℓ : E →ₗ[F2] F2, f (X + ℓ.smulRight v))
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
  [Fintype F] [Fintype (E →ₗ[F2] F2)]
  [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
end LinearMaps
end UniqueGamesTheorem.Fourier.MatrixNoise
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Fourier.MatrixProducts
open scoped BigOperators
open MatrixCharacters MatrixFourier
variable {E F : Type 0}
variable [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
variable [Fintype (E →ₗ[F2] F)]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
variable [Fintype (F →ₗ[F2] E)]
public def coefficientConvolution (f g : (E →ₗ[F2] F) → ℝ) (S : F →ₗ[F2] E) : ℝ :=
  ∑ T : F →ₗ[F2] E, linearCoeff f T * linearCoeff g (S + T)
end UniqueGamesTheorem.Fourier.MatrixProducts
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Appendix.F1Energy
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Appendix.RankAdditivity
variable {E F : Type 0} [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]

open scoped Classical
public def rank (Y : (E →ₗ[F2] F)) : ℕ := Module.finrank F2 Y.range
public def Good (X Y : (E →ₗ[F2] F)) : Prop :=
  ∃ R : (E →ₗ[F2] F), RankBelow R X ∧ RankBelow R Y ∧ RankBelow (X + R) (X + Y)
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
variable [Finite E] [Finite F] [Fintype (E →ₗ[F2] F)]
public def predecessorCoefficient (a : (E →ₗ[F2] F) → ℝ) (R C : (E →ₗ[F2] F)) : ℝ :=
  if RankBelow R (R+C) then |a (R+C)| else 0
variable [Fintype (F →ₗ[F2] E)]
open UniqueGamesTheorem.Fourier.MatrixFourier UniqueGamesTheorem.Fourier.MatrixProducts
end UniqueGamesTheorem.Appendix.F1Energy
end
end
end OAI
end
-- [MOD 090] OAI.Computability.UniqueGames.Analysis.MatrixParityRow
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Fourier.MatrixParityRow
open MatrixCharacters MatrixFourier MatrixParity
open scoped BigOperators Classical
variable {E C V : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup C] [Module F2 C] [AddCommGroup V] [Module F2 V]
theorem traceCharacter_comp (Q : E →ₗ[F2] V) (A : V →ₗ[F2] C)
    (T : C →ₗ[F2] E) :
    linearTraceCharacter T (A.comp Q) = linearTraceCharacter (Q.comp T) A := by
  simp only [linearTraceCharacter_apply, linearTracePair, LinearMap.comp_assoc]
theorem traceCharacter_re_add (T : C →ₗ[F2] E) (X Y : E →ₗ[F2] C) :
    (linearTraceCharacter T (X + Y)).re =
      (linearTraceCharacter T X).re * (linearTraceCharacter T Y).re := by
  rw [AddChar.map_add_eq_mul, Complex.mul_re]
  simp [linearTraceCharacter_apply, binarySign_im]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 C] [FiniteDimensional F2 V]
  [Fintype (E →ₗ[F2] C)] [Fintype (C →ₗ[F2] E)] [Fintype (V →ₗ[F2] C)]
omit [FiniteDimensional F2 E] [Fintype (E →ₗ[F2] C)] [Fintype (C →ₗ[F2] E)] in
theorem row_character_average (Q : E →ₗ[F2] V) (T : C →ₗ[F2] E) :
    (𝔼 A : V →ₗ[F2] C, (linearTraceCharacter T (A.comp Q)).re) =
      if Q.comp T = 0 then 1 else 0 := by
  have hcomplex : (𝔼 A : V →ₗ[F2] C,
      linearTraceCharacter T (A.comp Q)) = if Q.comp T = 0 then 1 else 0 := by
    simp only [traceCharacter_comp, Fintype.expect_eq_sum_div_card,
      sum_linearTraceCharacter]
    split <;> simp [Fintype.card_ne_zero]
  have h := congrArg Complex.re hcomplex
  simpa only [Complex.re_expect, apply_ite, Complex.one_re, Complex.zero_re] using h
end UniqueGamesTheorem.Fourier.MatrixParityRow
end
end
end OAI
end
-- [MOD 091] OAI.Computability.UniqueGames.Decoding.AdviceFibersLemmas
section
namespace OAI
section
noncomputable section
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear
namespace UniqueGamesTheorem.Decoder.AdviceFibers
variable {E K R : Type 0}
  [AddCommGroup E] [Module F2 E]
  [AddCommGroup K] [Module F2 K]
  [AddCommGroup R] [Module F2 R]
public abbrev RowFiber (A : K →ₗ[F2] R) (S : E →ₗ[F2] R) :=
  {M : E →ₗ[F2] K // A.comp M = S}
public def kernelDifference (A : K →ₗ[F2] R) (S : E →ₗ[F2] R)
    (M₀ : E →ₗ[F2] K) (h₀ : A.comp M₀ = S) (M : RowFiber A S) :
    E →ₗ[F2] A.ker :=
  (M.val - M₀).codRestrict A.ker (by
    intro x
    change A (M.val x - M₀ x) = 0
    rw [map_sub]
    have hM := LinearMap.congr_fun M.property x
    have hbase := LinearMap.congr_fun h₀ x
    change A (M.val x) = S x at hM
    change A (M₀ x) = S x at hbase
    rw [hM, hbase, sub_self])
@[simp] theorem kernelDifference_apply (A : K →ₗ[F2] R) (S : E →ₗ[F2] R)
    (M₀ : E →ₗ[F2] K) (h₀ : A.comp M₀ = S) (M : RowFiber A S) (x : E) :
    (kernelDifference A S M₀ h₀ M x : K) = M.val x - M₀ x := rfl
public def assemble (A : K →ₗ[F2] R) (M₀ : E →ₗ[F2] K)
    (N : E →ₗ[F2] A.ker) : E →ₗ[F2] K :=
  M₀ + A.ker.subtype.comp N
@[simp] theorem assemble_apply (A : K →ₗ[F2] R) (M₀ : E →ₗ[F2] K)
    (N : E →ₗ[F2] A.ker) (x : E) :
    assemble A M₀ N x = M₀ x + (N x : K) := rfl
theorem observed_assemble (A : K →ₗ[F2] R) (M₀ : E →ₗ[F2] K)
    (N : E →ₗ[F2] A.ker) : A.comp (assemble A M₀ N) = A.comp M₀ := by
  ext x
  have hN : A (N x : K) = 0 := (N x).property
  simp only [LinearMap.comp_apply, assemble_apply, map_add, hN, add_zero]
public def rowFiberEquiv (A : K →ₗ[F2] R) (S : E →ₗ[F2] R)
    (M₀ : E →ₗ[F2] K) (h₀ : A.comp M₀ = S) :
    (E →ₗ[F2] A.ker) ≃ RowFiber A S where
  toFun N := ⟨assemble A M₀ N, (observed_assemble A M₀ N).trans h₀⟩
  invFun := kernelDifference A S M₀ h₀
  left_inv N := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change M₀ x + (N x : K) - M₀ x = (N x : K)
    exact add_sub_cancel_left _ _
  right_inv M := by
    apply Subtype.ext
    ext x
    change M₀ x + (M.val x - M₀ x) = M.val x
    simpa only [← add_sub_assoc] using add_sub_cancel_left (M₀ x) (M.val x)
@[simp] theorem rowFiberEquiv_symm (A : K →ₗ[F2] R) (S : E →ₗ[F2] R)
    (M₀ : E →ₗ[F2] K) (h₀ : A.comp M₀ = S) (M : RowFiber A S) :
    (rowFiberEquiv A S M₀ h₀).symm M = kernelDifference A S M₀ h₀ M := rfl
theorem assemble_affine_target (A : K →ₗ[F2] R) (M₀ : E →ₗ[F2] K)
    (N : E →ₗ[F2] A.ker) (z : E) (u : K) :
    assemble A M₀ N z + u = (N z : K) + (M₀ z + u) := by
  rw [assemble_apply]
  ac_rfl
section UniformFiber
variable (A : K →ₗ[F2] R) (S : E →ₗ[F2] R)
  [Fintype (E →ₗ[F2] A.ker)]
end UniformFiber
public abbrev ObservedRow (A : K →ₗ[F2] R) :=
  {S : E →ₗ[F2] R // ∃ M : E →ₗ[F2] K, A.comp M = S}
public def observe (A : K →ₗ[F2] R) (M : E →ₗ[F2] K) : ObservedRow (E := E) A :=
  ⟨A.comp M, M, rfl⟩
public def observedBase (A : K →ₗ[F2] R) (S : ObservedRow (E := E) A) : E →ₗ[F2] K :=
  Classical.choose S.property
theorem observedBase_property (A : K →ₗ[F2] R) (S : ObservedRow (E := E) A) :
    A.comp (observedBase A S) = S.val := Classical.choose_spec S.property
public def hiddenCoordinate (A : K →ₗ[F2] R) (M : E →ₗ[F2] K) :
    E →ₗ[F2] A.ker :=
  (rowFiberEquiv A (observe A M).val (observedBase A (observe A M))
    (observedBase_property A (observe A M))).symm ⟨M, rfl⟩
theorem observe_assemble_base (A : K →ₗ[F2] R) (S : ObservedRow (E := E) A)
    (N : E →ₗ[F2] A.ker) : observe A (assemble A (observedBase A S) N) = S := by
  apply Subtype.ext
  exact (observed_assemble A (observedBase A S) N).trans (observedBase_property A S)
public def observationEquiv (A : K →ₗ[F2] R) :
    (E →ₗ[F2] K) ≃ ObservedRow (E := E) A × (E →ₗ[F2] A.ker) where
  toFun M := (observe A M, hiddenCoordinate A M)
  invFun p := assemble A (observedBase A p.1) p.2
  left_inv M := by
    exact congrArg Subtype.val
      ((rowFiberEquiv A (observe A M).val (observedBase A (observe A M))
        (observedBase_property A (observe A M))).apply_symm_apply ⟨M, rfl⟩)
  right_inv p := by
    apply Prod.ext
    · exact observe_assemble_base A p.1 p.2
    · apply LinearMap.ext
      intro x
      apply Subtype.ext
      change assemble A (observedBase A p.1) p.2 x -
        observedBase A (observe A (assemble A (observedBase A p.1) p.2)) x =
          (p.2 x : K)
      rw [observe_assemble_base, assemble_apply]
      exact add_sub_cancel_left _ _
@[simp] theorem observationEquiv_apply (A : K →ₗ[F2] R) (M : E →ₗ[F2] K) :
    observationEquiv A M = (observe A M, hiddenCoordinate A M) := rfl
section UniformObservation
variable (A : K →ₗ[F2] R)
  [Fintype (E →ₗ[F2] K)] [Fintype (E →ₗ[F2] A.ker)] [Fintype (ObservedRow (E := E) A)]
end UniformObservation
end UniqueGamesTheorem.Decoder.AdviceFibers
end
end
section
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixNoise
namespace UniqueGamesTheorem.Decoder.NoiseSampler
section FiniteLaw
variable {Noise V : Type 0} [Fintype Noise] [Fintype V]
public def samplerLaw (noise : Noise → V) (v : V) : ℝ := by
  classical
  exact ∑ n, if noise n = v then (Fintype.card Noise : ℝ)⁻¹ else 0
theorem rat_expect_cast (f : Noise → ℚ) :
    ((𝔼 n, f n : ℚ) : ℝ) = 𝔼 n, (f n : ℝ) := by
  simp only [Finset.expect_eq_sum_div_card, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
end FiniteLaw
section ActualMultiplier
variable {Noise V E : Type 0} [Fintype Noise] [Fintype V]
  [AddCommGroup V] [Module F2 V]
  [AddCommGroup E] [Module F2 E]
end ActualMultiplier
end UniqueGamesTheorem.Decoder.NoiseSampler
end
end
section
noncomputable section
open scoped BigOperators Classical
open UniqueGamesTheorem.Fourier
open MatrixCharacters MatrixFourier MatrixNoise MatrixEnergy
namespace UniqueGamesTheorem.Decoder.PositiveMultiplier
section FiniteSpectra
variable {J : Type 0} [Fintype J] {I : J → Type 0} [∀ j, Fintype (I j)]
end FiniteSpectra
section ActualMatrixTest
variable {Q C E V : Type 0} [Fintype Q] [Fintype C]
  [AddCommGroup E] [Module F2 E] [FiniteDimensional F2 E]
  [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
  [Fintype V] [Fintype (E →ₗ[F2] F2)]
  [Fintype (E →ₗ[F2] V)] [Fintype (V →ₗ[F2] E)]
public def equalityAcceptance (ν : V → ℝ) (label : (E →ₗ[F2] V) → C) : ℝ := by
  classical
  exact 𝔼 X, ∑ v, ν v * (𝔼 l : E →ₗ[F2] F2,
    if label X = label (X + l.smulRight v) then (1 : ℝ) else 0)
end ActualMatrixTest
section UniformSubspace
variable {K V E : Type 0}
  [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K] [Fintype K]
  [AddCommGroup V] [Module F2 V] [Fintype V]
  [AddCommGroup E] [Module F2 E]
public def subspaceLaw (ι : K →ₗ[F2] V) (v : V) : ℝ := by
  classical
  exact ∑ k, if ι k = v then (Fintype.card K : ℝ)⁻¹ else 0
end UniformSubspace
section ManuscriptComparison
variable {Q C K E V : Type 0} [Fintype Q] [Fintype C]
  [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K] [Fintype K]
  [AddCommGroup E] [Module F2 E] [FiniteDimensional F2 E]
  [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
  [Fintype V] [Fintype (E →ₗ[F2] F2)]
  [Fintype (E →ₗ[F2] V)] [Fintype (V →ₗ[F2] E)]
end ManuscriptComparison
end UniqueGamesTheorem.Decoder.PositiveMultiplier
end
end
section
noncomputable section
namespace UniqueGamesTheorem.Decoder.PrivateFourier
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Fourier.MatrixFourier
open UniqueGamesTheorem.Fourier.MatrixParity
open UniqueGamesTheorem.Fourier.MatrixParityRow
open scoped BigOperators Classical
section Signs
public def sign (a : F2) : ℝ := (binarySign a).re
@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]
theorem sign_sq (a : F2) : sign a ^ 2 = 1 := by
  rcases Integration.BinaryLinear.scalar_cases a with rfl | rfl <;> simp
@[simp] theorem sign_abs (a : F2) : |sign a| = 1 := by
  rcases Integration.BinaryLinear.scalar_cases a with rfl | rfl <;> simp
theorem sign_add (a b : F2) : sign (a + b) = sign a * sign b := by
  simp [sign, binarySign_add, Complex.mul_re]
theorem sign_add_one (a : F2) : sign (a + 1) = -sign a := by
  rw [sign_add, sign_one]
  ring
end Signs
section CharacterAverages
variable {H K : Type 0} [AddCommGroup H] [Module F2 H]
    [AddCommGroup K] [Module F2 K]
theorem binary_neg_eq_self (x : K) : -x = x := by
  have htwo : (1 + 1 : F2) = 0 := by decide
  have hh := congrArg (fun a : F2 => a • x) htwo
  exact neg_eq_iff_add_eq_zero.mpr
    (by simpa only [add_smul, one_smul, zero_smul] using hh)
theorem binary_add_eq_zero_iff (x y : K) : x + y = 0 ↔ x = y := by
  rw [add_eq_zero_iff_eq_neg, binary_neg_eq_self]
theorem average_sign_dual [Fintype (K →ₗ[F2] F2)] (x : K) :
    (𝔼 σ : K →ₗ[F2] F2, sign (σ x)) = if x = 0 then 1 else 0 := by
  have h := congrArg Complex.re
    (UniqueGamesTheorem.Fourier.MatrixNoise.average_evaluationCharacter x)
  simpa only [Complex.re_expect, apply_ite, Complex.one_re, Complex.zero_re, sign] using h
theorem average_sign_primal [Fintype H] (σ : H →ₗ[F2] F2) :
    (𝔼 h : H, sign (σ h)) = if σ = 0 then 1 else 0 := by
  have h := congrArg Complex.re (expect_linearFunctionalCharacter σ)
  simpa only [Complex.re_expect, apply_ite, Complex.one_re, Complex.zero_re,
    linearFunctionalCharacter_apply, sign] using h
theorem average_sign_equality [Fintype (K →ₗ[F2] F2)] (x y : K) :
    (𝔼 σ : K →ₗ[F2] F2, sign (σ x) * sign (σ y)) =
      if x = y then 1 else 0 := by
  simp_rw [← sign_add, ← map_add]
  rw [average_sign_dual, binary_add_eq_zero_iff]
theorem trivial_restriction_probability [Fintype H] [Fintype (K →ₗ[F2] F2)]
    (ι : H →ₗ[F2] K) (hι : Function.Injective ι) :
    (𝔼 σ : K →ₗ[F2] F2, if σ.comp ι = 0 then (1 : ℝ) else 0) =
      1 / (Fintype.card H : ℝ) := by
  calc
    _ = 𝔼 σ : K →ₗ[F2] F2, 𝔼 h : H, sign (σ (ι h)) := by
      apply Finset.expect_congr rfl
      intro σ _
      exact (average_sign_primal (σ.comp ι)).symm
    _ = 𝔼 h : H, 𝔼 σ : K →ₗ[F2] F2, sign (σ (ι h)) :=
      Finset.expect_comm _ _ _
    _ = 𝔼 h : H, if h = 0 then (1 : ℝ) else 0 := by
      apply Finset.expect_congr rfl
      intro h _
      rw [average_sign_dual]
      have heq : ι h = 0 ↔ h = 0 := by
        rw [← map_zero ι]
        exact hι.eq_iff
      rw [heq]
    _ = _ := by simp
end CharacterAverages
section ActualFourier
variable {E H K : Type 0}
variable [AddCommGroup E] [Module F2 E] [AddCommGroup H] [Module F2 H]
variable [AddCommGroup K] [Module F2 K]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 H]
variable [Fintype (E →ₗ[F2] H)] [Fintype (H →ₗ[F2] E)]
public def tableSign (F : (E →ₗ[F2] H) → K) (σ : K →ₗ[F2] F2)
    (N : E →ₗ[F2] H) : ℝ := sign (σ (F N))
public def frequencyWeight (f : (E →ₗ[F2] H) → ℝ) (Φ : H →ₗ[F2] E) : ℝ :=
  linearCoeff f Φ ^ 2
omit [FiniteDimensional F2 E] [FiniteDimensional F2 H] [Fintype (H →ₗ[F2] E)] in
theorem frequencyWeight_nonneg (f : (E →ₗ[F2] H) → ℝ) (Φ : H →ₗ[F2] E) :
    0 ≤ frequencyWeight f Φ := sq_nonneg _
theorem tableSign_frequencyWeight_sum (F : (E →ₗ[F2] H) → K)
    (σ : K →ₗ[F2] F2) :
    ∑ Φ : H →ₗ[F2] E, frequencyWeight (tableSign F σ) Φ = 1 := by
  simp only [frequencyWeight, linear_parseval, tableSign, sign_sq]
  exact Fintype.expect_const 1
omit [FiniteDimensional F2 E] [FiniteDimensional F2 H]
  [Fintype (E →ₗ[F2] H)] [Fintype (H →ₗ[F2] E)] in
theorem tableSign_antifold (F : (E →ₗ[F2] H) → K)
    (ι : H →ₗ[F2] K) (τ : E →ₗ[F2] F2) (σ : K →ₗ[F2] F2) (h : H)
    (folded : ∀ N, F (N + τ.smulRight h) = F N + ι h)
    (hσ : σ (ι h) = 1) :
    ∀ N, tableSign F σ (N + τ.smulRight h) = -tableSign F σ N := by
  intro N
  simp only [tableSign, folded, map_add, hσ, sign_add_one]
omit [FiniteDimensional F2 E] [FiniteDimensional F2 H] [Fintype (H →ₗ[F2] E)] in
theorem linearCoeff_translate (f : (E →ₗ[F2] H) → ℝ)
    (D : E →ₗ[F2] H) (Φ : H →ₗ[F2] E) :
    linearCoeff (fun N => f (N + D)) Φ =
      linearCoeff f Φ * (linearTraceCharacter Φ D).re := by
  have hself : D + D = 0 :=
    (linearMap_add_eq_zero_iff D D).2 rfl
  have hchange := Fintype.expect_equiv (Equiv.addRight D)
    (fun N => f (N + D) * (linearTraceCharacter Φ N).re)
    (fun N => f N * (linearTraceCharacter Φ (N + D)).re)
    (fun N => by simp only [Equiv.coe_addRight, add_assoc, hself, add_zero])
  unfold linearCoeff
  rw [hchange]
  simp only [traceCharacter_re_add, ← mul_assoc]
  exact (Finset.expect_mul _ _ _).symm
omit [FiniteDimensional F2 E] [Fintype (H →ₗ[F2] E)] in
theorem positive_frequency_first_bit (f : (E →ₗ[F2] H) → ℝ)
    (τ : E →ₗ[F2] F2) (h : H) (Φ : H →ₗ[F2] E)
    (folded : ∀ N, f (N + τ.smulRight h) = -f N)
    (positive : 0 < frequencyWeight f Φ) : τ (Φ h) = 1 := by
  have hcoeff : linearCoeff f Φ ≠ 0 := by
    intro hz
    simp [frequencyWeight, hz] at positive
  have heq := linearCoeff_translate f (τ.smulRight h) Φ
  have hneg : linearCoeff (fun N => f (N + τ.smulRight h)) Φ =
      -linearCoeff f Φ := by
    simp only [linearCoeff, folded, neg_mul]
    simp [Fintype.expect_eq_sum_div_card]
  rw [hneg] at heq
  have hchar : (linearTraceCharacter Φ (τ.smulRight h)).re = sign (τ (Φ h)) := by
    simp only [linearTraceCharacter_apply, linearTracePair, trace_smulRight_comp, sign]
  rw [hchar] at heq
  rcases Integration.BinaryLinear.scalar_cases (τ (Φ h)) with hz | hone
  · rw [hz, sign_zero, mul_one] at heq
    exact False.elim (hcoeff (by linarith))
  · exact hone
end ActualFourier
section AffineSlice
variable {E H V : Type 0}
variable [AddCommGroup E] [Module F2 E] [AddCommGroup H] [Module F2 H]
variable [AddCommGroup V] [Module F2 V]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 H] [FiniteDimensional F2 V]
variable [Fintype (E →ₗ[F2] H)] [Fintype (H →ₗ[F2] E)]
variable [Fintype (V →ₗ[F2] H)]
public def frequencyCoset (q : E →ₗ[F2] V) (θ : H →ₗ[F2] E) :
    Finset (H →ₗ[F2] E) := Finset.univ.filter fun Φ => q.comp (Φ + θ) = 0
public def sliceCorrelation (q : E →ₗ[F2] V) (N₀ : E →ₗ[F2] H)
    (f : (E →ₗ[F2] H) → ℝ) (θ : H →ₗ[F2] E) : ℝ :=
  𝔼 A : V →ₗ[F2] H,
    f (N₀ + A.comp q) * (linearTraceCharacter θ (N₀ + A.comp q)).re
omit [FiniteDimensional F2 E] [FiniteDimensional F2 H]
  [Fintype (E →ₗ[F2] H)] [Fintype (H →ₗ[F2] E)] in
theorem traceCharacter_re_mul (Φ θ : H →ₗ[F2] E) (N : E →ₗ[F2] H) :
    (linearTraceCharacter Φ N).re * (linearTraceCharacter θ N).re =
      (linearTraceCharacter (Φ + θ) N).re := by
  rw [linearTraceCharacter_add, AddChar.add_apply, Complex.mul_re]
  simp [linearTraceCharacter_apply]
theorem sliceCorrelation_eq_coset (q : E →ₗ[F2] V) (N₀ : E →ₗ[F2] H)
    (f : (E →ₗ[F2] H) → ℝ) (θ : H →ₗ[F2] E) :
    sliceCorrelation q N₀ f θ =
      ∑ Φ ∈ frequencyCoset q θ,
        linearCoeff f Φ * (linearTraceCharacter (Φ + θ) N₀).re := by
  unfold sliceCorrelation
  calc
    _ = 𝔼 A : V →ₗ[F2] H, ∑ Φ : H →ₗ[F2] E,
        linearCoeff f Φ * (linearTraceCharacter (Φ + θ) (N₀ + A.comp q)).re := by
      apply Finset.expect_congr rfl
      intro A _
      rw [← linear_fourier_inversion f (N₀ + A.comp q), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro Φ _
      rw [mul_assoc, traceCharacter_re_mul]
    _ = ∑ Φ : H →ₗ[F2] E, if q.comp (Φ + θ) = 0 then
        linearCoeff f Φ * (linearTraceCharacter (Φ + θ) N₀).re else 0 := by
      rw [Finset.expect_sum_comm]
      apply Finset.sum_congr rfl
      intro Φ _
      simp only [traceCharacter_re_add, ← mul_assoc]
      rw [← Finset.mul_expect, row_character_average]
      split <;> simp
    _ = _ := by simp [frequencyCoset, Finset.sum_filter]
theorem sliceCorrelation_sq_le_coset_mass (q : E →ₗ[F2] V)
    (N₀ : E →ₗ[F2] H) (f : (E →ₗ[F2] H) → ℝ) (θ : H →ₗ[F2] E) :
    sliceCorrelation q N₀ f θ ^ 2 ≤
      (frequencyCoset q θ).card *
        ∑ Φ ∈ frequencyCoset q θ, frequencyWeight f Φ := by
  rw [sliceCorrelation_eq_coset]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (frequencyCoset q θ)
    (linearCoeff f) (fun Φ => (linearTraceCharacter (Φ + θ) N₀).re)
  have hs : ∀ Φ : H →ₗ[F2] E,
      (linearTraceCharacter (Φ + θ) N₀).re ^ 2 = 1 := by
    intro Φ
    exact sign_sq _
  simpa only [hs, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul,
    frequencyWeight, mul_comm] using hcs
end AffineSlice
section AffineEquality
variable {E H K V : Type 0}
variable [AddCommGroup E] [Module F2 E] [AddCommGroup H] [Module F2 H]
variable [AddCommGroup K] [Module F2 K] [AddCommGroup V] [Module F2 V]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 H] [FiniteDimensional F2 V]
variable [Fintype (E →ₗ[F2] H)] [Fintype (H →ₗ[F2] E)]
variable [Fintype (V →ₗ[F2] H)] [Fintype (K →ₗ[F2] F2)]
omit [Fintype (E →ₗ[F2] H)] [Fintype (H →ₗ[F2] E)] in
theorem target_character (σ : H →ₗ[F2] F2) (z : E) (N : E →ₗ[F2] H) :
    (linearTraceCharacter (σ.smulRight z) N).re = sign (σ (N z)) := by
  simp only [linearTraceCharacter_apply, sign]
  congr 2
  rw [linearTracePair_swap]
  exact trace_smulRight_comp σ z N
omit [FiniteDimensional F2 V] [Fintype (E →ₗ[F2] H)] [Fintype (H →ₗ[F2] E)] in
theorem affine_equality_character_expansion (q : E →ₗ[F2] V)
    (N₀ : E →ₗ[F2] H) (F : (E →ₗ[F2] H) → K)
    (ι : H →ₗ[F2] K) (z : E) (b : K) :
    (𝔼 A : V →ₗ[F2] H,
      if F (N₀ + A.comp q) = b + ι ((N₀ + A.comp q) z) then (1 : ℝ) else 0) =
      𝔼 σ : K →ₗ[F2] F2, sign (σ b) *
        sliceCorrelation q N₀ (tableSign F σ) ((σ.comp ι).smulRight z) := by
  calc
    _ = 𝔼 A : V →ₗ[F2] H, 𝔼 σ : K →ₗ[F2] F2,
        sign (σ (F (N₀ + A.comp q))) *
          sign (σ (b + ι ((N₀ + A.comp q) z))) := by
      apply Finset.expect_congr rfl
      intro A _
      exact (average_sign_equality _ _).symm
    _ = 𝔼 σ : K →ₗ[F2] F2, 𝔼 A : V →ₗ[F2] H,
        sign (σ (F (N₀ + A.comp q))) *
          sign (σ (b + ι ((N₀ + A.comp q) z))) := Finset.expect_comm _ _ _
    _ = _ := by
      apply Finset.expect_congr rfl
      intro σ _
      unfold sliceCorrelation
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro A _
      simp only [map_add, sign_add, target_character, tableSign, LinearMap.comp_apply]
      ring
omit [FiniteDimensional F2 E] [FiniteDimensional F2 H] [FiniteDimensional F2 V]
  [Fintype (E →ₗ[F2] H)] [Fintype (H →ₗ[F2] E)] [Fintype (K →ₗ[F2] F2)] in
theorem sliceCorrelation_tableSign_abs_le_one (q : E →ₗ[F2] V)
    (N₀ : E →ₗ[F2] H) (F : (E →ₗ[F2] H) → K)
    (σ : K →ₗ[F2] F2) (θ : H →ₗ[F2] E) :
    |sliceCorrelation q N₀ (tableSign F σ) θ| ≤ 1 := by
  unfold sliceCorrelation
  calc
    _ ≤ 𝔼 A : V →ₗ[F2] H,
        |tableSign F σ (N₀ + A.comp q) *
          (linearTraceCharacter θ (N₀ + A.comp q)).re| := Finset.abs_expect_le _ _
    _ = 1 := by
      have hp (N : E →ₗ[F2] H) : |(linearTraceCharacter θ N).re| = 1 := sign_abs _
      simp only [abs_mul, tableSign, sign_abs, hp, mul_one]
      exact Fintype.expect_const 1
omit [FiniteDimensional F2 V] [Fintype (E →ₗ[F2] H)] [Fintype (H →ₗ[F2] E)] in
theorem agreement_le_average_abs_correlation (q : E →ₗ[F2] V)
    (N₀ : E →ₗ[F2] H) (F : (E →ₗ[F2] H) → K)
    (ι : H →ₗ[F2] K) (z : E) (b : K) :
    (𝔼 A : V →ₗ[F2] H,
      if F (N₀ + A.comp q) = b + ι ((N₀ + A.comp q) z) then (1 : ℝ) else 0) ≤
      𝔼 σ : K →ₗ[F2] F2,
        |sliceCorrelation q N₀ (tableSign F σ) ((σ.comp ι).smulRight z)| := by
  rw [affine_equality_character_expansion]
  apply Finset.expect_le_expect
  intro σ _
  calc
    _ ≤ |sign (σ b) *
        sliceCorrelation q N₀ (tableSign F σ) ((σ.comp ι).smulRight z)| := le_abs_self _
    _ = _ := by rw [abs_mul, sign_abs, one_mul]
end AffineEquality
section CosetCardinality
variable {E H : Type 0}
variable [AddCommGroup E] [Module F2 E] [AddCommGroup H] [Module F2 H]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 H]
variable [Fintype (H →ₗ[F2] E)]
theorem frequencyCoset_card (Q : Submodule F2 E) [Fintype (H →ₗ[F2] Q)]
    (θ : H →ₗ[F2] E) :
    (frequencyCoset Q.mkQ θ).card =
      2 ^ (Module.finrank F2 H * Module.finrank F2 Q) := by
  classical
  rw [frequencyCoset, ← Fintype.card_subtype]
  calc
    Fintype.card {Φ : H →ₗ[F2] E // Q.mkQ.comp (Φ + θ) = 0} =
        Fintype.card {Φ : H →ₗ[F2] E // Q.mkQ.comp Φ = 0} :=
      Fintype.card_congr (Equiv.subtypeEquiv (Equiv.addRight θ) (fun _ => Iff.rfl))
    _ = Fintype.card (H →ₗ[F2] Q) :=
      UniqueGamesTheorem.Fourier.MatrixRestrictions.quotientKernel_card Q
    _ = _ := card_linearMaps
theorem frequencyCoset_card_le (Q : Submodule F2 E) [Fintype (H →ₗ[F2] Q)]
    (θ : H →ₗ[F2] E) (ℓ r : ℕ)
    (hH : Module.finrank F2 H ≤ ℓ) (hQ : Module.finrank F2 Q ≤ r) :
    (frequencyCoset Q.mkQ θ).card ≤ 2 ^ (ℓ * r) := by
  rw [frequencyCoset_card]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul hH hQ)
end CosetCardinality
section Averaging
variable {SigmaChar : Type 0} [Fintype SigmaChar] [Nonempty SigmaChar]
omit [Nonempty SigmaChar] in
theorem remove_bad_characters (C : SigmaChar → ℝ) (good : SigmaChar → Prop)
    (a b : ℝ) (hC : ∀ σ, |C σ| ≤ 1)
    (hcorrelation : a ≤ 𝔼 σ, |C σ|)
    (hbad : (𝔼 σ, if good σ then (0 : ℝ) else 1) ≤ b) :
    a - b ≤ 𝔼 σ, if good σ then |C σ| else 0 := by
  classical
  have hp : (𝔼 σ, |C σ|) ≤
      (𝔼 σ, if good σ then |C σ| else 0) +
      (𝔼 σ, if good σ then (0 : ℝ) else 1) := by
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_le_expect
    intro σ _
    by_cases hg : good σ
    · simp [hg]
    · simpa [hg] using hC σ
  linarith
theorem average_coset_mass_lower (C mass : SigmaChar → ℝ) (good : SigmaChar → Prop)
    (N c : ℝ) (hN : 0 < N) (hc : 0 ≤ c)
    (hcorrelation : c ≤ 𝔼 σ, if good σ then |C σ| else 0)
    (hpoint : ∀ σ, good σ → C σ ^ 2 ≤ N * mass σ) :
    c ^ 2 / N ≤ 𝔼 σ, if good σ then mass σ else 0 := by
  classical
  let d : SigmaChar → ℝ := fun σ => if good σ then |C σ| else 0
  have hj := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ d (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Fintype.expect_const] at hj
  have hp : (𝔼 σ, d σ ^ 2) ≤ N * (𝔼 σ, if good σ then mass σ else 0) := by
    rw [Finset.mul_expect]
    apply Finset.expect_le_expect
    intro σ _
    by_cases hg : good σ
    · simpa [d, hg, sq_abs] using hpoint σ hg
    · simp [d, hg]
  have hs : c ^ 2 ≤ (𝔼 σ, d σ) ^ 2 := by
    have hd : c ≤ 𝔼 σ, d σ := hcorrelation
    nlinarith
  apply (div_le_iff₀ hN).2
  nlinarith
end Averaging
section Contraction
variable {E H : Type 0} [AddCommGroup E] [Module F2 E]
    [AddCommGroup H] [Module F2 H]
theorem contraction_mem_target_coset (Q : Submodule F2 E)
    (σ : H →ₗ[F2] F2) (z : E) (Φ : H →ₗ[F2] E) (h : H)
    (hσ : σ h = 1) (hcoset : Q.mkQ.comp (Φ + σ.smulRight z) = 0) :
    Φ h - z ∈ Q := by
  have hq := LinearMap.congr_fun hcoset h
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
    hσ, one_smul, LinearMap.zero_apply] at hq
  have hmem : Φ h + z ∈ Q := by
    change Q.mkQ (Φ h + z) = 0 at hq
    exact (Submodule.Quotient.mk_eq_zero Q).mp hq
  have hz : -z = z := by
    have htwo : (1 + 1 : F2) = 0 := by decide
    have hzz : z + z = 0 := by
      have hh := congrArg (fun a : F2 => a • z) htwo
      simpa only [add_smul, one_smul, zero_smul] using hh
    exact neg_eq_iff_add_eq_zero.mpr hzz
  simpa only [sub_eq_add_neg, hz] using hmem
end Contraction
section IndependentSampling
variable {U O Ω : Type 0} [Fintype Ω]
theorem uniform_preimage_probability (s : Finset U) (π : U → O) (b : O)
    (preimage : ∃ u ∈ s, π u = b) :
    1 / (s.card : ℝ) ≤ 𝔼 u ∈ s, if π u = b then (1 : ℝ) else 0 := by
  classical
  obtain ⟨u, hu, hπ⟩ := preimage
  have hsum : (1 : ℝ) ≤ ∑ v ∈ s, if π v = b then (1 : ℝ) else 0 := by
    have hnonneg : ∀ v ∈ s, (0 : ℝ) ≤ if π v = b then 1 else 0 := by
      intro v _
      split <;> norm_num
    have h := Finset.single_le_sum hnonneg hu
    simpa only [hπ, ite_true] using h
  rw [Finset.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
theorem independent_agreement_lower (s : Finset U) (π : U → O)
    (answer : Ω → O) (weight : Ω → ℝ) (good : Ω → Prop)
    (hweight : ∀ ω, 0 ≤ weight ω)
    (preimage : ∀ ω, good ω → 0 < weight ω → ∃ u ∈ s, π u = answer ω) :
    (∑ ω, if good ω then weight ω else 0) / (s.card : ℝ) ≤
      ∑ ω, weight ω * (𝔼 u ∈ s, if π u = answer ω then (1 : ℝ) else 0) := by
  classical
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro ω _
  have havg : 0 ≤ 𝔼 u ∈ s, if π u = answer ω then (1 : ℝ) else 0 :=
    Finset.expect_nonneg fun _ _ => by positivity
  by_cases hg : good ω
  · simp only [hg, ite_true]
    by_cases hw : 0 < weight ω
    · have hb := uniform_preimage_probability s π (answer ω) (preimage ω hg hw)
      have := mul_le_mul_of_nonneg_left hb (hweight ω)
      simpa only [div_eq_mul_inv, one_mul] using this
    · have hz : weight ω = 0 := le_antisymm (le_of_not_gt hw) (hweight ω)
      simp [hz]
  · simp only [hg, ite_false, zero_div]
    exact mul_nonneg (hweight ω) havg
end IndependentSampling
end UniqueGamesTheorem.Decoder.PrivateFourier
end
end
end OAI
end
-- [MOD 092] OAI.Computability.UniqueGames.Decoding.PrivateStrategyLemmas
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Decoder.PrivateStrategy
open scoped Classical
open PrivateFourier
open UniqueGamesTheorem.Fourier.MatrixCharacters
open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators Classical
section Candidates
variable {E E' : Type 0} [AddCommGroup E] [Module F2 E]
    [AddCommGroup E'] [Module F2 E'] [Fintype E]
public def candidates (Z : Submodule F2 E) (z : E) (τ : E →ₗ[F2] F2) : Finset E :=
  Finset.univ.filter fun v => v - z ∈ Z ∧ τ v = 1
theorem mem_candidates (Z : Submodule F2 E) (z v : E) (τ : E →ₗ[F2] F2) :
    v ∈ candidates Z z τ ↔ v - z ∈ Z ∧ τ v = 1 := by simp [candidates]
theorem candidates_nonempty (Z : Submodule F2 E) (z : E)
    (τ : E →ₗ[F2] F2) (hz : τ z = 1) : (candidates Z z τ).Nonempty := by
  exact ⟨z, (mem_candidates Z z z τ).2 ⟨by simp, hz⟩⟩
theorem candidates_card_le (Z : Submodule F2 E) [Fintype Z] (z : E)
    (τ : E →ₗ[F2] F2) : (candidates Z z τ).card ≤ Fintype.card Z := by
  let f : {v // v ∈ candidates Z z τ} → Z := fun v =>
    ⟨v.1 - z, ((mem_candidates Z z v.1 τ).1 v.2).1⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have he := congrArg Subtype.val h
    change x.val - z = y.val - z at he
    exact sub_left_injective he
  simpa using Fintype.card_le_of_injective f hf
theorem candidates_card_le_pow (Z : Submodule F2 E) [Fintype Z]
    [FiniteDimensional F2 Z] (z : E) (τ : E →ₗ[F2] F2)
    (r : ℕ) (hr : Module.finrank F2 Z ≤ r) :
    (candidates Z z τ).card ≤ 2 ^ r := by
  have hc : Fintype.card Z = 2 ^ Module.finrank F2 Z := by
    simpa [F2, UniqueGamesTheorem.Integration.BinaryLinear.F2, ZMod.card] using
      Module.card_fintype (Module.finBasis F2 Z)
  calc
    _ ≤ Fintype.card Z := candidates_card_le Z z τ
    _ = 2 ^ Module.finrank F2 Z := hc
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
theorem candidate_preimage (Z : Submodule F2 E) (z : E)
    (π : E →ₗ[F2] E') (τ : E →ₗ[F2] F2) (τ' : E' →ₗ[F2] F2)
    (hτ : τ'.comp π = τ) (y : E') (hy : y - π z ∈ Z.map π)
    (hybit : τ' y = 1) : ∃ v ∈ candidates Z z τ, π v = y := by
  obtain ⟨w, hw, hwπ⟩ := Submodule.mem_map.mp hy
  have heq : π (z + w) = y := by
    rw [map_add, hwπ]
    rw [add_comm, sub_add_cancel]
  refine ⟨z + w, (mem_candidates Z z (z + w) τ).2 ⟨?_, ?_⟩, heq⟩
  · simpa only [add_sub_cancel_left] using hw
  · rw [← hτ, LinearMap.comp_apply, heq, hybit]
end Candidates
section RightRule
variable {E H K : Type 0}
variable [AddCommGroup E] [Module F2 E] [AddCommGroup H] [Module F2 H]
variable [AddCommGroup K] [Module F2 K]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 H]
variable [Fintype (E →ₗ[F2] H)] [Fintype (H →ₗ[F2] E)]
variable [Fintype (K →ₗ[F2] F2)]
omit [FiniteDimensional F2 H] in
theorem exists_unit (σ : H →ₗ[F2] F2) (hne : σ ≠ 0) : ∃ h, σ h = 1 := by
  have hn : ∃ h, σ h ≠ 0 := by
    by_contra hh
    apply hne
    ext h
    by_contra hh'
    exact hh ⟨h, hh'⟩
  obtain ⟨h, hh⟩ := hn
  exact ⟨h, (UniqueGamesTheorem.Integration.BinaryLinear.scalar_cases _).resolve_left hh⟩
public def chooseUnit (σ : H →ₗ[F2] F2) (hne : σ ≠ 0) : H :=
  Classical.choose (exists_unit σ hne)
omit [FiniteDimensional F2 H] in
theorem chooseUnit_spec (σ : H →ₗ[F2] F2) (hne : σ ≠ 0) :
    σ (chooseUnit σ hne) = 1 := Classical.choose_spec (exists_unit σ hne)
public abbrev ActualAnswer (τ : E →ₗ[F2] F2) := {v : E // τ v = 1}
public def privateSeedLaw (F : (E →ₗ[F2] H) → K) :
    FiniteDistribution ((K →ₗ[F2] F2) × (H →ₗ[F2] E)) where
  weight p := frequencyWeight (tableSign F p.1) p.2 /
    (Fintype.card (K →ₗ[F2] F2) : ℝ)
  nonnegative p := div_nonneg (frequencyWeight_nonneg _ _) (Nat.cast_nonneg _)
  normalized := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_div, tableSign_frequencyWeight_sum]
    simp [Fintype.card_ne_zero]
theorem privateSeedLaw_expectation (F : (E →ₗ[F2] H) → K)
    (g : ((K →ₗ[F2] F2) × (H →ₗ[F2] E)) → ℝ) :
    (privateSeedLaw F).expectation g =
      𝔼 σ : K →ₗ[F2] F2, ∑ Φ : H →ₗ[F2] E,
        frequencyWeight (tableSign F σ) Φ * g (σ, Φ) := by
  simp only [FiniteDistribution.expectation, privateSeedLaw, Fintype.sum_prod_type,
    Fintype.expect_eq_sum_div_card]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
public def privateOutput (ι : H →ₗ[F2] K) (τ : E →ₗ[F2] F2)
    (fallback : ActualAnswer τ) (p : (K →ₗ[F2] F2) × (H →ₗ[F2] E)) :
    ActualAnswer τ :=
  if hn : p.1.comp ι = 0 then fallback else
    let v := p.2 (chooseUnit (p.1.comp ι) hn)
    if hv : τ v = 1 then ⟨v, hv⟩ else fallback
omit [FiniteDimensional F2 E] [Fintype (H →ₗ[F2] E)] [Fintype (K →ₗ[F2] F2)] in
theorem privateOutput_eq_contraction (F : (E →ₗ[F2] H) → K)
    (ι : H →ₗ[F2] K) (τ : E →ₗ[F2] F2) (fallback : ActualAnswer τ)
    (folded : ∀ N h, F (N + τ.smulRight h) = F N + ι h)
    (σ : K →ₗ[F2] F2) (Φ : H →ₗ[F2] E)
    (hn : σ.comp ι ≠ 0) (hp : 0 < frequencyWeight (tableSign F σ) Φ) :
    (privateOutput ι τ fallback (σ, Φ)).1 = Φ (chooseUnit (σ.comp ι) hn) := by
  have hunit : σ (ι (chooseUnit (σ.comp ι) hn)) = 1 := chooseUnit_spec (σ.comp ι) hn
  have hfold := tableSign_antifold F ι τ σ (chooseUnit (σ.comp ι) hn)
    (fun N => folded N _) hunit
  have hbit := positive_frequency_first_bit (tableSign F σ) τ
    (chooseUnit (σ.comp ι) hn) Φ hfold hp
  simp [privateOutput, hn, hbit]
public def privateLaw [Fintype E] (F : (E →ₗ[F2] H) → K)
    (ι : H →ₗ[F2] K) (τ : E →ₗ[F2] F2) (fallback : ActualAnswer τ) :
    FiniteDistribution (ActualAnswer τ) :=
  (privateSeedLaw F).pushforward (privateOutput ι τ fallback)
theorem privateLaw_expectation [Fintype E] (F : (E →ₗ[F2] H) → K)
    (ι : H →ₗ[F2] K) (τ : E →ₗ[F2] F2) (fallback : ActualAnswer τ)
    (g : ActualAnswer τ → ℝ) :
    (privateLaw F ι τ fallback).expectation g =
      𝔼 σ : K →ₗ[F2] F2, ∑ Φ : H →ₗ[F2] E,
        frequencyWeight (tableSign F σ) Φ * g (privateOutput ι τ fallback (σ, Φ)) := by
  rw [privateLaw, FiniteDistribution.expectation_pushforward, privateSeedLaw_expectation]
end RightRule
section LeftRule
variable {E : Type 0} [AddCommGroup E] [Module F2 E] [Fintype E]
public def candidateLaw (Z : Submodule F2 E) (z : E) (τ : E →ₗ[F2] F2)
    (hz : τ z = 1) : FiniteDistribution (ActualAnswer τ) := by
  letI : Nonempty {v // v ∈ candidates Z z τ} :=
    ⟨⟨z, (mem_candidates Z z z τ).2 ⟨by simp, hz⟩⟩⟩
  exact (FiniteDistribution.uniform {v // v ∈ candidates Z z τ}).pushforward
    (fun v => ⟨v.1, ((mem_candidates Z z v.1 τ).1 v.2).2⟩)
theorem candidateLaw_expectation (Z : Submodule F2 E) (z : E)
    (τ : E →ₗ[F2] F2) (hz : τ z = 1) (g : E → ℝ) :
    (candidateLaw Z z τ hz).expectation (fun v => g v.1) =
      𝔼 v ∈ candidates Z z τ, g v := by
  let : Nonempty {v // v ∈ candidates Z z τ} :=
    ⟨⟨z, (mem_candidates Z z z τ).2 ⟨by simp, hz⟩⟩⟩
  unfold candidateLaw
  rw [FiniteDistribution.expectation_pushforward, FiniteDistribution.expectation_uniform,
    Finset.expect_eq_sum_div_card]
  simp only [Fintype.card_coe, Finset.sum_coe_sort]
end LeftRule
section ConditionalAgreement
variable {U E H K : Type 0}
variable [AddCommGroup U] [Module F2 U] [Fintype U]
variable [AddCommGroup E] [Module F2 E] [Fintype E]
variable [AddCommGroup H] [Module F2 H]
variable [AddCommGroup K] [Module F2 K]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 H]
variable [Fintype (E →ₗ[F2] H)] [Fintype (H →ₗ[F2] E)]
variable [Fintype (K →ₗ[F2] F2)]
public def conditionalAgreement (Z : Submodule F2 U) (z : U)
    (τU : U →ₗ[F2] F2) (hz : τU z = 1) (π : U →ₗ[F2] E)
    (F : (E →ₗ[F2] H) → K) (ι : H →ₗ[F2] K)
    (τ : E →ₗ[F2] F2) (fallback : ActualAnswer τ) : ℝ :=
  ((candidateLaw Z z τU hz).product (privateLaw F ι τ fallback)).probability
    (fun a => decide (π a.1.1 = a.2.1))
theorem conditionalAgreement_eq_sum (Z : Submodule F2 U) (z : U)
    (τU : U →ₗ[F2] F2) (hz : τU z = 1) (π : U →ₗ[F2] E)
    (F : (E →ₗ[F2] H) → K) (ι : H →ₗ[F2] K)
    (τ : E →ₗ[F2] F2) (fallback : ActualAnswer τ) :
    conditionalAgreement Z z τU hz π F ι τ fallback =
      𝔼 σ : K →ₗ[F2] F2, ∑ Φ : H →ₗ[F2] E,
        frequencyWeight (tableSign F σ) Φ *
          (𝔼 v ∈ candidates Z z τU,
            if π v = (privateOutput ι τ fallback (σ, Φ)).1 then (1 : ℝ) else 0) := by
  unfold conditionalAgreement
  have hp (μ : FiniteDistribution (ActualAnswer τU × ActualAnswer τ)) :
      μ.probability (fun a => decide (π a.1.1 = a.2.1)) =
      μ.expectation (fun a => if π a.1.1 = a.2.1 then (1 : ℝ) else 0) := by
    simp [FiniteDistribution.probability, FiniteDistribution.expectation, mul_ite]
  rw [hp, FiniteDistribution.expectation_product]
  simp_rw [privateLaw_expectation]
  rw [candidateLaw_expectation Z z τU hz (fun v =>
    𝔼 σ : K →ₗ[F2] F2, ∑ Φ : H →ₗ[F2] E,
      frequencyWeight (tableSign F σ) Φ *
        (if π v = (privateOutput ι τ fallback (σ, Φ)).1 then (1 : ℝ) else 0)),
    Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro σ _
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro Φ _
  exact (Finset.mul_expect _ _ _).symm
public def goodCosetMass (Q : Submodule F2 E) (z' : E)
    (F : (E →ₗ[F2] H) → K) (ι : H →ₗ[F2] K) : ℝ :=
  𝔼 σ : K →ₗ[F2] F2, if σ.comp ι ≠ 0 then
    ∑ Φ ∈ frequencyCoset Q.mkQ ((σ.comp ι).smulRight z'),
      frequencyWeight (tableSign F σ) Φ else 0
omit [Fintype E] [FiniteDimensional F2 E] [FiniteDimensional F2 H] in
theorem goodCosetMass_nonneg (Q : Submodule F2 E) (z' : E)
    (F : (E →ₗ[F2] H) → K) (ι : H →ₗ[F2] K) :
    0 ≤ goodCosetMass Q z' F ι := by
  apply Finset.expect_nonneg
  intro σ _
  split
  · exact Finset.sum_nonneg fun _ _ => frequencyWeight_nonneg _ _
  · exact le_rfl
omit [Fintype E] [FiniteDimensional F2 E] [Fintype (K →ₗ[F2] F2)] in
theorem good_frequency_preimage (Z : Submodule F2 U) (z : U)
    (τU : U →ₗ[F2] F2) (π : U →ₗ[F2] E)
    (F : (E →ₗ[F2] H) → K) (ι : H →ₗ[F2] K)
    (τ : E →ₗ[F2] F2) (fallback : ActualAnswer τ)
    (hτ : τ.comp π = τU)
    (folded : ∀ N h, F (N + τ.smulRight h) = F N + ι h)
    (σ : K →ₗ[F2] F2) (Φ : H →ₗ[F2] E)
    (hn : σ.comp ι ≠ 0)
    (hc : Φ ∈ frequencyCoset (Z.map π).mkQ ((σ.comp ι).smulRight (π z)))
    (hp : 0 < frequencyWeight (tableSign F σ) Φ) :
    ∃ v ∈ candidates Z z τU, π v = (privateOutput ι τ fallback (σ, Φ)).1 := by
  have hout := privateOutput_eq_contraction F ι τ fallback folded σ Φ hn hp
  apply candidate_preimage Z z π τU τ hτ
  · rw [hout]
    apply contraction_mem_target_coset (Z.map π) (σ.comp ι) (π z) Φ
      (chooseUnit (σ.comp ι) hn) (chooseUnit_spec _ _)
    simpa [frequencyCoset] using hc
  · exact (privateOutput ι τ fallback (σ, Φ)).2
theorem conditionalAgreement_ge_mass_div_card (Z : Submodule F2 U) (z : U)
    (τU : U →ₗ[F2] F2) (hz : τU z = 1) (π : U →ₗ[F2] E)
    (F : (E →ₗ[F2] H) → K) (ι : H →ₗ[F2] K)
    (τ : E →ₗ[F2] F2) (fallback : ActualAnswer τ)
    (hτ : τ.comp π = τU)
    (folded : ∀ N h, F (N + τ.smulRight h) = F N + ι h) :
    goodCosetMass (Z.map π) (π z) F ι / (candidates Z z τU).card ≤
      conditionalAgreement Z z τU hz π F ι τ fallback := by
  rw [goodCosetMass, Finset.expect_div, conditionalAgreement_eq_sum]
  apply Finset.expect_le_expect
  intro σ _
  have hi := independent_agreement_lower (candidates Z z τU) π
    (fun Φ => (privateOutput ι τ fallback (σ, Φ)).1)
    (frequencyWeight (tableSign F σ))
    (fun Φ => σ.comp ι ≠ 0 ∧
      Φ ∈ frequencyCoset (Z.map π).mkQ ((σ.comp ι).smulRight (π z)))
    (frequencyWeight_nonneg _)
    (fun Φ hΦ hp => good_frequency_preimage Z z τU π F ι τ fallback
      hτ folded σ Φ hΦ.1 hΦ.2 hp)
  by_cases hn : σ.comp ι ≠ 0
  · simpa [hn, Finset.sum_filter] using hi
  · simpa [hn] using hi
end ConditionalAgreement
section SliceBound
variable {E H K : Type 0}
variable [AddCommGroup E] [Module F2 E] [Fintype E]
variable [AddCommGroup H] [Module F2 H] [Fintype H]
variable [AddCommGroup K] [Module F2 K]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 H]
variable [Fintype (E →ₗ[F2] H)] [Fintype (H →ₗ[F2] E)]
variable [Fintype (K →ₗ[F2] F2)]
omit [Fintype E] in
theorem goodCosetMass_lower_from_slice (Q : Submodule F2 E)
    [Fintype (H →ₗ[F2] Q)] [Fintype ((E ⧸ Q) →ₗ[F2] H)]
    (N₀ : E →ₗ[F2] H) (F : (E →ₗ[F2] H) → K)
    (ι : H →ₗ[F2] K) (hι : Function.Injective ι) (z' : E) (b : K)
    (α : ℝ) (hα : 0 ≤ α) (ℓ r : ℕ)
    (hH : Module.finrank F2 H ≤ ℓ) (hQ : Module.finrank F2 Q ≤ r)
    (hsmall : 1 / (Fintype.card H : ℝ) ≤ α / 8)
    (hagreement : α / 4 ≤ 𝔼 A : (E ⧸ Q) →ₗ[F2] H,
      if F (N₀ + A.comp Q.mkQ) = b + ι ((N₀ + A.comp Q.mkQ) z')
      then (1 : ℝ) else 0) :
    (α / 8) ^ 2 / (2 : ℝ) ^ (ℓ * r) ≤ goodCosetMass Q z' F ι := by
  let good : (K →ₗ[F2] F2) → Prop := fun σ => σ.comp ι ≠ 0
  let : DecidablePred good := fun _ => Classical.propDecidable _
  let C : (K →ₗ[F2] F2) → ℝ := fun σ =>
    sliceCorrelation Q.mkQ N₀ (tableSign F σ) ((σ.comp ι).smulRight z')
  let mass : (K →ₗ[F2] F2) → ℝ := fun σ =>
    ∑ Φ ∈ frequencyCoset Q.mkQ ((σ.comp ι).smulRight z'),
      frequencyWeight (tableSign F σ) Φ
  have habs : α / 4 ≤ 𝔼 σ : K →ₗ[F2] F2, |C σ| :=
    hagreement.trans (agreement_le_average_abs_correlation Q.mkQ N₀ F ι z' b)
  have hbad : (𝔼 σ : K →ₗ[F2] F2,
      if good σ then (0 : ℝ) else 1) ≤ α / 8 := by
    have ht := trivial_restriction_probability ι hι
    have heq : (𝔼 σ : K →ₗ[F2] F2,
        if good σ then (0 : ℝ) else 1) = 1 / (Fintype.card H : ℝ) := by
      calc
        _ = 𝔼 σ : K →ₗ[F2] F2, if σ.comp ι = 0 then (1 : ℝ) else 0 := by
          apply Finset.expect_congr rfl
          intro σ _
          by_cases hn : σ.comp ι = 0 <;> simp [good, hn]
        _ = _ := ht
    exact heq.le.trans hsmall
  have hselected : α / 8 ≤ 𝔼 σ : K →ₗ[F2] F2,
      if good σ then |C σ| else 0 := by
    have hh := remove_bad_characters C good (α / 4) (α / 8)
      (fun σ => sliceCorrelation_tableSign_abs_le_one Q.mkQ N₀ F σ
        ((σ.comp ι).smulRight z')) habs hbad
    linarith
  have hbound := average_coset_mass_lower C mass good
    ((2 : ℝ) ^ (ℓ * r)) (α / 8) (by positivity) (by positivity) hselected
    (by
      intro σ _
      have hcs := sliceCorrelation_sq_le_coset_mass Q.mkQ N₀ (tableSign F σ)
        ((σ.comp ι).smulRight z')
      have hc : ((frequencyCoset Q.mkQ ((σ.comp ι).smulRight z')).card : ℝ) ≤
          (2 : ℝ) ^ (ℓ * r) := by
        exact_mod_cast frequencyCoset_card_le Q ((σ.comp ι).smulRight z') ℓ r hH hQ
      exact hcs.trans (mul_le_mul_of_nonneg_right hc
        (Finset.sum_nonneg fun _ _ => frequencyWeight_nonneg _ _)))
  calc
    _ ≤ 𝔼 σ : K →ₗ[F2] F2, if good σ then mass σ else 0 := hbound
    _ = goodCosetMass Q z' F ι := by
      unfold goodCosetMass
      apply Finset.expect_congr rfl
      intro σ _
      by_cases hn : σ.comp ι = 0 <;> simp [good, mass, hn]
end SliceBound
section FinalConditionalBound
variable {U E H K : Type 0}
variable [AddCommGroup U] [Module F2 U] [Fintype U]
variable [AddCommGroup E] [Module F2 E] [Fintype E]
variable [AddCommGroup H] [Module F2 H] [Fintype H]
variable [AddCommGroup K] [Module F2 K]
variable [FiniteDimensional F2 U] [FiniteDimensional F2 E] [FiniteDimensional F2 H]
variable [Fintype (E →ₗ[F2] H)] [Fintype (H →ₗ[F2] E)]
variable [Fintype (K →ₗ[F2] F2)]
theorem conditionalAgreement_from_slice (Z : Submodule F2 U) [Fintype Z]
    (z : U) (τU : U →ₗ[F2] F2) (hz : τU z = 1) (π : U →ₗ[F2] E)
    [Fintype (H →ₗ[F2] Z.map π)] [Fintype ((E ⧸ Z.map π) →ₗ[F2] H)]
    (N₀ : E →ₗ[F2] H) (F : (E →ₗ[F2] H) → K)
    (ι : H →ₗ[F2] K) (hι : Function.Injective ι)
    (τ : E →ₗ[F2] F2) (fallback : ActualAnswer τ) (hτ : τ.comp π = τU)
    (folded : ∀ N h, F (N + τ.smulRight h) = F N + ι h)
    (b : K) (α : ℝ) (hα : 0 ≤ α) (ℓ r : ℕ)
    (hH : Module.finrank F2 H ≤ ℓ) (hZ : Module.finrank F2 Z ≤ r)
    (hsmall : 1 / (Fintype.card H : ℝ) ≤ α / 8)
    (hagreement : α / 4 ≤ 𝔼 A : (E ⧸ Z.map π) →ₗ[F2] H,
      if F (N₀ + A.comp (Z.map π).mkQ) =
        b + ι ((N₀ + A.comp (Z.map π).mkQ) (π z)) then (1 : ℝ) else 0) :
    (α / 8) ^ 2 / (2 : ℝ) ^ (ℓ * r) / (2 : ℝ) ^ r ≤
      conditionalAgreement Z z τU hz π F ι τ fallback := by
  have hQ : Module.finrank F2 (Z.map π) ≤ r :=
    (Submodule.finrank_map_le π Z).trans hZ
  have hmass := goodCosetMass_lower_from_slice (Z.map π) N₀ F ι hι (π z) b
    α hα ℓ r hH hQ hsmall hagreement
  have hcard : ((candidates Z z τU).card : ℝ) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast candidates_card_le_pow Z z τU r hZ
  have hcardpos : (0 : ℝ) < (candidates Z z τU).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (candidates_nonempty Z z τU hz))
  calc
    _ ≤ goodCosetMass (Z.map π) (π z) F ι / (2 : ℝ) ^ r :=
      div_le_div_of_nonneg_right hmass (by positivity)
    _ ≤ goodCosetMass (Z.map π) (π z) F ι / (candidates Z z τU).card :=
      div_le_div_of_nonneg_left (goodCosetMass_nonneg _ _ _ _) hcardpos hcard
    _ ≤ _ := conditionalAgreement_ge_mass_div_card Z z τU hz π F ι τ fallback hτ folded
end FinalConditionalBound
end UniqueGamesTheorem.Decoder.PrivateStrategy
end
end
section
namespace UniqueGamesTheorem.Decoder.SurrogateFibers
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Fourier
open PositiveMultiplier
open scoped BigOperators
noncomputable section
variable {E K W C : Type 0}
variable [AddCommGroup E] [Module F2 E]
variable [AddCommGroup K] [Module F2 K] [Fintype K]
variable [AddCommGroup W] [Module F2 W] [Fintype W]
variable [Fintype (E →ₗ[F2] F2)]
variable [Fintype (E →ₗ[F2] K)] [Fintype (E →ₗ[F2] W)]
variable [Fintype (E →ₗ[F2] K × W)]
public def shortcodeAcceptance (f : (E →ₗ[F2] K) → C) : ℝ := by
  classical
  exact 𝔼 M, 𝔼 a : K, 𝔼 l : E →ₗ[F2] F2,
    if f M = f (M + l.smulRight a) then (1 : ℝ) else 0
end
end UniqueGamesTheorem.Decoder.SurrogateFibers
end
end OAI
end
-- [MOD 093] OAI.Computability.UniqueGames.Reduction.NoiseEnumerationLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Reduction.ActualSource
open scoped BigOperators
public structure NoiseEnumeration {s d : Nat} (g : SplitGadget s d) where
  indices : List g.NoiseIndex
  nodup : indices.Nodup
  complete : ∀ i, i ∈ indices
namespace NoiseEnumeration
variable {s d : Nat} {g : SplitGadget s d}
public noncomputable def ofFintype (g : SplitGadget s d) : NoiseEnumeration g where
  indices := Finset.univ.toList
  nodup := Finset.nodup_toList _
  complete i := by simp
theorem nonempty (e : NoiseEnumeration g) : e.indices ≠ [] := by
  intro h
  obtain ⟨i⟩ := g.noiseNonempty
  have hi := e.complete i
  simp only [h, List.not_mem_nil] at hi
end NoiseEnumeration
end UniqueGamesTheorem.Reduction.ActualSource
end
section
namespace UniqueGamesTheorem.Integration.NoiseTables
open BinaryLinear UniqueGamesTheorem.Reduction.ActualSource
variable {s d : Nat}
public structure Table (s d : Nat) where
  vectors : List (Ambient s d)
  nonempty : vectors ≠ []
namespace Table
public def gadget (T : Table s d) (f : Ambient s d → Alphabet s)
    (hf : ∀ x c, f (x + (c, 0)) = f x + c) : SplitGadget s d where
  f := f
  equivariant := hf
  NoiseIndex := Fin T.vectors.length
  noiseFintype := inferInstance
  noiseNonempty := ⟨⟨0, List.length_pos_iff.mpr T.nonempty⟩⟩
  noise := T.vectors.get
public def ofEnumeration (g : SplitGadget s d) (en : NoiseEnumeration g) : Table s d where
  vectors := en.indices.map g.noise
  nonempty := by simpa using en.nonempty
@[simp] theorem ofEnumeration_length (g : SplitGadget s d) (en : NoiseEnumeration g) :
    (ofEnumeration g en).vectors.length = en.indices.length := by
  simp [ofEnumeration]
public noncomputable def positionEquiv (g : SplitGadget s d) (en : NoiseEnumeration g) :
    Fin (ofEnumeration g en).vectors.length ≃ g.NoiseIndex := by
  classical
  exact (finCongr (ofEnumeration_length g en)).trans
    (en.nodup.getEquivOfForallMemList en.indices en.complete)
theorem noise_positionEquiv (g : SplitGadget s d) (en : NoiseEnumeration g)
    (i : Fin (ofEnumeration g en).vectors.length) :
    ((ofEnumeration g en).gadget g.f g.equivariant).noise i =
      g.noise (positionEquiv g en i) := by
  change (en.indices.map g.noise)[i.val] = g.noise en.indices[i.val]
  exact List.getElem_map _
theorem stabilityError_ofEnumeration (g : SplitGadget s d) (en : NoiseEnumeration g) :
    ((ofEnumeration g en).gadget g.f g.equivariant).stabilityError =
      g.stabilityError := by
  apply Fintype.expect_equiv
    ((Equiv.refl (Ambient s d)).prodCongr (positionEquiv g en))
  intro x
  change (if g.f (x.1 + _) = g.f x.1 then (0 : ℚ) else 1) = _
  rw [noise_positionEquiv]
  rfl
theorem kernelProbability_ofEnumeration (g : SplitGadget s d)
    (en : NoiseEnumeration g) {P : Type} [AddCommGroup P] [Module F2 P]
    (S : Ambient s d →ₗ[F2] P) :
    SplitGadget.kernelProbability ((ofEnumeration g en).gadget g.f g.equivariant) S =
      SplitGadget.kernelProbability g S := by
  classical
  apply Fintype.expect_equiv (positionEquiv g en)
  intro i
  rw [noise_positionEquiv]
end Table
end UniqueGamesTheorem.Integration.NoiseTables
end
end OAI
end
-- [MOD 094] OAI.Computability.UniqueGames.Reduction.ActualGame
section
namespace OAI
section
namespace UniqueGamesTheorem.Reduction.ActualGame
open UniqueGamesTheorem.Integration.BinaryLinear
open ActualSource
open Foundations.Target
open scoped BigOperators
public def names (S : Source) (i : Fin S.occurrences) (j : Fin 3) : Fin S.variables :=
  if j = 0 then (S.equation i).first
  else if j = 1 then (S.equation i).second else (S.equation i).third
public def rhs (S : Source) (i : Fin S.occurrences) : F2 := ofBit (S.equation i).rhs
public abbrev Question (S : Source) (k : Nat) := Fin k → Fin S.occurrences
public abbrev Map (k s d : Nat) := ActualHomogeneous.E k →ₗ[F2] ActualSource.Ambient s d
public abbrev Dual (k : Nat) := ActualHomogeneous.E k →ₗ[F2] F2
public abbrev Query (S : Source) (k s d : Nat) := Question S k × Map k s d
public noncomputable instance mapFintype (k s d : Nat) : Fintype (Map k s d) :=
  Fintype.ofInjective (fun X : Map k s d => (X : ActualHomogeneous.E k →
    ActualSource.Ambient s d)) DFunLike.coe_injective
public noncomputable instance dualFintype (k : Nat) : Fintype (Dual k) :=
  Fintype.ofInjective (fun X : Dual k => (X : ActualHomogeneous.E k → F2))
    DFunLike.coe_injective
public def canonical (S : Source) (k s d : Nat) (q : Query S k s d) :=
  ActualCanonical.canonical q.1 (names S) (rhs S) q.2
public abbrev Vertex (S : Source) (k s d : Nat) := ActualOrbit.Vertex (canonical S k s d)
public abbrev TwoSidedVertex (S : Source) (k s d : Nat) := Bool × Vertex S k s d
public def vertex (S : Source) (k s d : Nat) (q : Query S k s d) : Vertex S k s d :=
  ActualOrbit.vertex (canonical S k s d) q
public def offset (S : Source) (k s d : Nat) (q : Query S k s d) : Alphabet s :=
  ActualOrbit.offset (canonical S k s d) q
public def shiftQuery (S : Source) (k s d : Nat) (c : Alphabet s)
    (q : Query S k s d) : Query S k s d :=
  (q.1, q.2 + ActualHomogeneous.tau.smulRight (c, (0 : Vector d)))
theorem canonical_shiftQuery (S : Source) (k s d : Nat) (c : Alphabet s)
    (q : Query S k s d) :
    canonical S k s d (shiftQuery S k s d c q) =
      ((canonical S k s d q).1 + (c, 0), (canonical S k s d q).2) :=
  ActualCanonical.canonical_shift _ _ _ _ _
@[simp] theorem vertex_shiftQuery (S : Source) (k s d : Nat) (c : Alphabet s)
    (q : Query S k s d) :
    vertex S k s d (shiftQuery S k s d c q) = vertex S k s d q := by
  apply (ActualOrbit.vertex_eq_iff _ _ _).2
  simp only [ActualOrbit.body, canonical_shiftQuery, Prod.snd_add, add_zero]
@[simp] theorem offset_shiftQuery (S : Source) (k s d : Nat) (c : Alphabet s)
    (q : Query S k s d) :
    offset S k s d (shiftQuery S k s d c q) = offset S k s d q + c := by
  simp only [offset, ActualOrbit.offset, canonical_shiftQuery, Prod.fst_add]
public noncomputable def vertexCount (S : Source) (k s d : Nat) : Nat :=
  Fintype.card (TwoSidedVertex S k s d)
public noncomputable def vertexEncoding (S : Source) (k s d : Nat) :
    TwoSidedVertex S k s d ≃ Fin (vertexCount S k s d) :=
  ActualOrbit.vertexEquiv (canonical S k s d)
public abbrev Outcome (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d) :=
  Query S k s d × g.NoiseIndex × Dual k
public def leftQuery (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (ω : Outcome S k g) : Query S k s d := ω.1
public def rightQuery (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (ω : Outcome S k g) : Query S k s d :=
  (ω.1.1, ω.1.2 + ω.2.2.smulRight (g.noise ω.2.1))
public noncomputable def edge (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (ω : Outcome S k g) : Constraint (vertexCount S k s d) (2^s) where
  source := vertexEncoding S k s d (false, vertex S k s d (leftQuery S k g ω))
  target := vertexEncoding S k s d (true, vertex S k s d (rightQuery S k g ω))
  permutation := Encoding.translationTable
    (offset S k s d (leftQuery S k g ω)) (offset S k s d (rightQuery S k g ω))
public noncomputable def outcomes (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d) :
    List (Outcome S k g) := Finset.univ.toList
@[simp] theorem mem_outcomes (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (ω : Outcome S k g) : ω ∈ outcomes S k g := by
  simp [outcomes]
theorem outcomes_nodup (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d) :
    (outcomes S k g).Nodup := Finset.nodup_toList _
@[simp] theorem outcomes_length (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) : (outcomes S k g).length = Fintype.card (Outcome S k g) := by
  simp [outcomes]
public noncomputable def outputInstance (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d) :
    Foundations.Target.Instance (2^s) where
  vertices := vertexCount S k s d
  constraints := (outcomes S k g).map (edge S k g)
  nonempty := by
    intro h
    let ω : Outcome S k g := Classical.choice inferInstance
    have hm : edge S k g ω ∈ (outcomes S k g).map (edge S k g) :=
      List.mem_map.mpr ⟨ω, mem_outcomes S k g ω, rfl⟩
    rw [h] at hm
    exact List.not_mem_nil hm
@[simp] theorem outputInstance_constraints_length (S : Source) (k : Nat)
    {s d : Nat} (g : SplitGadget s d) :
    (outputInstance S k g).constraints.length = Fintype.card (Outcome S k g) := by
  simp [outputInstance]
public noncomputable def sideLabel (S : Source) (k s d : Nat)
    (labeling : Fin (vertexCount S k s d) → Fin (2^s)) (side : Bool) :
    Vertex S k s d → Alphabet s := fun v =>
  (Encoding.alphabetEquiv s).symm (labeling (vertexEncoding S k s d (side, v)))
public noncomputable def labelingOf (S : Source) (k s d : Nat)
    (labels : Bool → Vertex S k s d → Alphabet s) :
    Fin (vertexCount S k s d) → Fin (2^s) := fun i =>
  let v := (vertexEncoding S k s d).symm i
  Encoding.alphabetEquiv s (labels v.1 v.2)
@[simp] theorem sideLabel_labelingOf (S : Source) (k s d : Nat)
    (labels : Bool → Vertex S k s d → Alphabet s) (side : Bool) :
    sideLabel S k s d (labelingOf S k s d labels) side = labels side := by
  funext v
  simp [sideLabel, labelingOf]
public noncomputable def unfolded (S : Source) (k s d : Nat)
    (labeling : Fin (vertexCount S k s d) → Fin (2^s)) (side : Bool)
    (q : Query S k s d) : Alphabet s :=
  ActualOrbit.unfold (canonical S k s d) (sideLabel S k s d labeling side) q
theorem unfolded_equivariant (S : Source) (k s d : Nat)
    (labeling : Fin (vertexCount S k s d) → Fin (2^s)) (side : Bool)
    (q : Query S k s d) (c : Alphabet s) :
    unfolded S k s d labeling side (shiftQuery S k s d c q) =
      unfolded S k s d labeling side q + c := by
  change sideLabel S k s d labeling side (vertex S k s d (shiftQuery S k s d c q)) +
    offset S k s d (shiftQuery S k s d c q) = _
  rw [vertex_shiftQuery, offset_shiftQuery]
  exact (add_assoc _ _ _).symm
theorem edge_satisfied_iff (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (labeling : Fin (vertexCount S k s d) → Fin (2^s)) (ω : Outcome S k g) :
    (edge S k g ω).satisfied labeling = true ↔
      unfolded S k s d labeling false (leftQuery S k g ω) =
      unfolded S k s d labeling true (rightQuery S k g ω) := by
  rw [Constraint.satisfied, decide_eq_true_eq]
  have h := Encoding.translationTable_satisfied_iff
    (offset S k s d (leftQuery S k g ω)) (offset S k s d (rightQuery S k g ω))
    (sideLabel S k s d labeling false (vertex S k s d (leftQuery S k g ω)))
    (sideLabel S k s d labeling true (vertex S k s d (rightQuery S k g ω)))
  simp only [sideLabel, Encoding.alphabetEquiv_apply_symm_apply] at h
  exact h.trans (ActualOrbit.constraint_iff_unfolded (canonical S k s d)
    (sideLabel S k s d labeling false) (sideLabel S k s d labeling true) _ _)
public noncomputable def acceptanceProbability (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (labeling : Fin (vertexCount S k s d) → Fin (2^s)) : ℚ :=
  Finset.univ.expect (fun ω : Outcome S k g =>
    if (edge S k g ω).satisfied labeling then (1 : ℚ) else 0)
theorem acceptanceProbability_eq_test (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (labeling : Fin (vertexCount S k s d) → Fin (2^s)) :
    acceptanceProbability S k g labeling =
      Finset.univ.expect (fun ω : Outcome S k g =>
        if unfolded S k s d labeling false (leftQuery S k g ω) =
            unfolded S k s d labeling true (rightQuery S k g ω)
        then (1 : ℚ) else 0) := by
  unfold acceptanceProbability
  apply Finset.expect_congr rfl
  intro ω _
  simp only [edge_satisfied_iff]
theorem countSatisfied_map {n q : Nat} {I : Type 0}
    (labeling : Fin n → Fin q) (edges : I → Constraint n q) (xs : List I) :
    countSatisfied labeling (xs.map edges) =
      (xs.map (fun x => if (edges x).satisfied labeling then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, countSatisfied, List.sum_cons, ih]
theorem countSatisfied_eq_sum (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (labeling : Fin (vertexCount S k s d) → Fin (2^s)) :
    countSatisfied labeling (outputInstance S k g).constraints =
      ∑ ω : Outcome S k g, if (edge S k g ω).satisfied labeling then 1 else 0 := by
  change countSatisfied labeling ((outcomes S k g).map (edge S k g)) = _
  rw [countSatisfied_map]
  exact Finset.sum_map_toList _ _
theorem acceptanceProbability_eq_count (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (labeling : Fin (vertexCount S k s d) → Fin (2^s)) :
    acceptanceProbability S k g labeling =
      (countSatisfied labeling (outputInstance S k g).constraints : ℚ) /
        (outputInstance S k g).constraints.length := by
  rw [acceptanceProbability, Fintype.expect_eq_sum_div_card,
    outputInstance_constraints_length, countSatisfied_eq_sum]
  congr 1
  simp
public def orbitBodyDecidableEq (S : Source) (k s d : Nat) :
    DecidableEq (Vector d × (Fin k → ActualCanonical.Record
      (Fin S.variables) (Fin S.occurrences) (ActualSource.Ambient s d))) :=
  @instDecidableEqProd _ _ inferInstance inferInstance
public def explicitBodies (S : Source) (k s d : Nat) := by
  letI := orbitBodyDecidableEq S k s d
  exact Encoding.imageVertices (ActualEnumeration.queries S.occurrences k s d)
    (ActualOrbit.body (canonical S k s d))
public def explicitVertexCount (S : Source) (k s d : Nat) : Nat :=
  2 * (explicitBodies S k s d).length
public def explicitVertexEncoding (S : Source) (k s d : Nat) :
    TwoSidedVertex S k s d ≃ Fin (explicitVertexCount S k s d) := by
  letI := orbitBodyDecidableEq S k s d
  exact (Equiv.prodCongr (Equiv.refl Bool)
    (ActualOrbit.explicitVertexEquiv (canonical S k s d)
      (ActualEnumeration.queries S.occurrences k s d) ActualEnumeration.mem_queries)).trans
    (Encoding.sideEquiv _)
public noncomputable def semanticToExplicitVertices (S : Source) (k s d : Nat) :
    Fin (vertexCount S k s d) ≃ Fin (explicitVertexCount S k s d) :=
  (vertexEncoding S k s d).symm.trans (explicitVertexEncoding S k s d)
@[simp] theorem semanticToExplicitVertices_apply (S : Source) (k s d : Nat)
    (v : TwoSidedVertex S k s d) :
    semanticToExplicitVertices S k s d (vertexEncoding S k s d v) =
      explicitVertexEncoding S k s d v := by
  simp [semanticToExplicitVertices]
public def explicitEdge (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (ω : Outcome S k g) : Constraint (explicitVertexCount S k s d) (2^s) where
  source := explicitVertexEncoding S k s d (false, vertex S k s d (leftQuery S k g ω))
  target := explicitVertexEncoding S k s d (true, vertex S k s d (rightQuery S k g ω))
  permutation := Encoding.translationTable
    (offset S k s d (leftQuery S k g ω)) (offset S k s d (rightQuery S k g ω))
theorem explicitEdge_eq_rename (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (ω : Outcome S k g) :
    explicitEdge S k g ω = Integration.InstanceEquivalences.renameConstraint
      (semanticToExplicitVertices S k s d) (edge S k g ω) := by
  simp only [explicitEdge, Integration.InstanceEquivalences.renameConstraint, edge,
    semanticToExplicitVertices_apply]
public def explicitOutcomes (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (en : NoiseEnumeration g) : List (Outcome S k g) :=
  ActualEnumeration.indexedOutcomes S.occurrences k s d en.indices
theorem explicitOutcomes_nodup (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g) :
    (explicitOutcomes S k g en).Nodup :=
  ActualEnumeration.nodup_indexedOutcomes en.nodup _ _ _ _
@[simp] theorem mem_explicitOutcomes (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g) (ω : Outcome S k g) :
    ω ∈ explicitOutcomes S k g en :=
  ActualEnumeration.mem_indexedOutcomes en.complete ω
theorem explicitOutcomes_perm_outcomes (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g) :
    (explicitOutcomes S k g en).Perm (outcomes S k g) := by
  apply (List.perm_ext_iff_of_nodup (explicitOutcomes_nodup S k g en)
    (outcomes_nodup S k g)).2
  intro ω
  simp
public def outputInstanceWithEnumeration (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g) : Foundations.Target.Instance (2^s) where
  vertices := explicitVertexCount S k s d
  constraints := (explicitOutcomes S k g en).map (explicitEdge S k g)
  nonempty := by
    intro h
    let ω : Outcome S k g := Classical.choice inferInstance
    have hm : explicitEdge S k g ω ∈
        (explicitOutcomes S k g en).map (explicitEdge S k g) :=
      List.mem_map.mpr ⟨ω, mem_explicitOutcomes S k g en ω, rfl⟩
    rw [h] at hm
    exact List.not_mem_nil hm
theorem explicitConstraints_perm_renamed (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g) :
    (outputInstanceWithEnumeration S k g en).constraints.Perm
      ((outputInstance S k g).constraints.map
        (Integration.InstanceEquivalences.renameConstraint (semanticToExplicitVertices S k s d))) := by
  simpa only [outputInstanceWithEnumeration, outputInstance, List.map_map,
    Function.comp_def, ← explicitEdge_eq_rename] using
    (explicitOutcomes_perm_outcomes S k g en).map (explicitEdge S k g)
end UniqueGamesTheorem.Reduction.ActualGame
end
end OAI
end
-- [MOD 095] OAI.Computability.UniqueGames.Decoding.TableKeysGame
section
namespace OAI
section
namespace UniqueGamesTheorem.Decoder.TableKeysGame
open UniqueGamesTheorem.Integration.BinaryLinear UniqueGamesTheorem.Reduction
open ActualSource Foundations.Target
open scoped BigOperators
public abbrev Question (S : Source) (k : Nat) := ActualGame.Question S k
public abbrev Map (k s d : Nat) := ActualGame.Map k s d
public abbrev Dual (k : Nat) := ActualGame.Dual k
public abbrev Query (S : Source) (k s d : Nat) := ActualGame.Query S k s d
public abbrev canonical (S : Source) (k s d : Nat) := ActualGame.canonical S k s d
public abbrev Vertex (S : Source) (k s d : Nat) := ActualGame.Vertex S k s d
public abbrev vertex (S : Source) (k s d : Nat) := ActualGame.vertex S k s d
public abbrev offset (S : Source) (k s d : Nat) := ActualGame.offset S k s d
public abbrev shiftQuery (S : Source) (k s d : Nat) := ActualGame.shiftQuery S k s d
public noncomputable def vertexCount (S : Source) (k s d : Nat) : Nat :=
  Fintype.card (Vertex S k s d)
public noncomputable def vertexEncoding (S : Source) (k s d : Nat) :
    Vertex S k s d ≃ Fin (vertexCount S k s d) := Fintype.equivFin _
public abbrev Outcome (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d) :=
  Query S k s d × g.NoiseIndex × Dual k
public abbrev leftQuery (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d) :=
  ActualGame.leftQuery S k g
public abbrev rightQuery (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d) :=
  ActualGame.rightQuery S k g
public noncomputable def edge (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (ω : Outcome S k g) : Constraint (vertexCount S k s d) (2^s) where
  source := vertexEncoding S k s d (vertex S k s d (leftQuery S k g ω))
  target := vertexEncoding S k s d (vertex S k s d (rightQuery S k g ω))
  permutation := Encoding.translationTable
    (offset S k s d (leftQuery S k g ω)) (offset S k s d (rightQuery S k g ω))
public noncomputable def outcomes (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d) :=
  ActualGame.outcomes S k g
public noncomputable def outputInstance (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d) :
    Instance (2^s) where
  vertices := vertexCount S k s d
  constraints := (outcomes S k g).map (edge S k g)
  nonempty := by
    intro h
    let ω : Outcome S k g := Classical.choice inferInstance
    have hm : edge S k g ω ∈ (outcomes S k g).map (edge S k g) :=
      List.mem_map.mpr ⟨ω, ActualGame.mem_outcomes S k g ω, rfl⟩
    rw [h] at hm
    exact List.not_mem_nil hm
@[simp] theorem outputInstance_constraints_length (S : Source) (k : Nat)
    {s d : Nat} (g : SplitGadget s d) :
    (outputInstance S k g).constraints.length = Fintype.card (Outcome S k g) := by
  simp [outputInstance, outcomes]
public noncomputable def vertexLabel (S : Source) (k s d : Nat)
    (labeling : Fin (vertexCount S k s d) → Fin (2^s)) :
    Vertex S k s d → Alphabet s := fun v =>
  (Encoding.alphabetEquiv s).symm (labeling (vertexEncoding S k s d v))
public noncomputable def labelingOf (S : Source) (k s d : Nat)
    (labels : Vertex S k s d → Alphabet s) :
    Fin (vertexCount S k s d) → Fin (2^s) := fun i =>
  Encoding.alphabetEquiv s (labels ((vertexEncoding S k s d).symm i))
@[simp] theorem vertexLabel_labelingOf (S : Source) (k s d : Nat)
    (labels : Vertex S k s d → Alphabet s) :
    vertexLabel S k s d (labelingOf S k s d labels) = labels := by
  funext v
  simp [vertexLabel, labelingOf]
public noncomputable def unfolded (S : Source) (k s d : Nat)
    (labeling : Fin (vertexCount S k s d) → Fin (2^s))
    (q : Query S k s d) : Alphabet s :=
  ActualOrbit.unfold (canonical S k s d) (vertexLabel S k s d labeling) q
theorem unfolded_equivariant (S : Source) (k s d : Nat)
    (labeling : Fin (vertexCount S k s d) → Fin (2^s))
    (q : Query S k s d) (c : Alphabet s) :
    unfolded S k s d labeling (shiftQuery S k s d c q) =
      unfolded S k s d labeling q + c := by
  change vertexLabel S k s d labeling
      (ActualGame.vertex S k s d (ActualGame.shiftQuery S k s d c q)) +
    ActualGame.offset S k s d (ActualGame.shiftQuery S k s d c q) = _
  rw [ActualGame.vertex_shiftQuery, ActualGame.offset_shiftQuery]
  exact (add_assoc _ _ _).symm
theorem edge_satisfied_iff (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (labeling : Fin (vertexCount S k s d) → Fin (2^s)) (ω : Outcome S k g) :
    (edge S k g ω).satisfied labeling = true ↔
      unfolded S k s d labeling (leftQuery S k g ω) =
        unfolded S k s d labeling (rightQuery S k g ω) := by
  rw [Constraint.satisfied, decide_eq_true_eq]
  have h := Encoding.translationTable_satisfied_iff
    (offset S k s d (leftQuery S k g ω)) (offset S k s d (rightQuery S k g ω))
    (vertexLabel S k s d labeling (vertex S k s d (leftQuery S k g ω)))
    (vertexLabel S k s d labeling (vertex S k s d (rightQuery S k g ω)))
  simp only [vertexLabel, Encoding.alphabetEquiv_apply_symm_apply] at h
  exact h.trans (ActualOrbit.constraint_iff_unfolded (canonical S k s d)
    (vertexLabel S k s d labeling) (vertexLabel S k s d labeling) _ _)
public noncomputable def acceptanceProbability (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (labeling : Fin (vertexCount S k s d) → Fin (2^s)) : ℚ :=
  𝔼 ω : Outcome S k g, if (edge S k g ω).satisfied labeling then (1 : ℚ) else 0
theorem acceptanceProbability_eq_test (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (labeling : Fin (vertexCount S k s d) → Fin (2^s)) :
    acceptanceProbability S k g labeling =
      𝔼 ω : Outcome S k g,
        if unfolded S k s d labeling (leftQuery S k g ω) =
            unfolded S k s d labeling (rightQuery S k g ω)
        then (1 : ℚ) else 0 := by
  unfold acceptanceProbability
  apply Finset.expect_congr rfl
  intro ω _
  simp only [edge_satisfied_iff]
theorem countSatisfied_map {n q : Nat} {I : Type 0}
    (labeling : Fin n → Fin q) (edges : I → Constraint n q) (xs : List I) :
    countSatisfied labeling (xs.map edges) =
      (xs.map (fun x => if (edges x).satisfied labeling then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, countSatisfied, List.sum_cons, ih]
theorem countSatisfied_eq_sum (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (labeling : Fin (vertexCount S k s d) → Fin (2^s)) :
    countSatisfied labeling (outputInstance S k g).constraints =
      ∑ ω : Outcome S k g, if (edge S k g ω).satisfied labeling then 1 else 0 := by
  change countSatisfied labeling ((outcomes S k g).map (edge S k g)) = _
  rw [countSatisfied_map]
  exact Finset.sum_map_toList _ _
theorem acceptanceProbability_eq_count (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (labeling : Fin (vertexCount S k s d) → Fin (2^s)) :
    acceptanceProbability S k g labeling =
      (countSatisfied labeling (outputInstance S k g).constraints : ℚ) /
        (outputInstance S k g).constraints.length := by
  rw [acceptanceProbability, Fintype.expect_eq_sum_div_card,
    outputInstance_constraints_length, countSatisfied_eq_sum]
  congr 1
  simp
public def explicitVertexCount (S : Source) (k s d : Nat) : Nat :=
  (ActualGame.explicitBodies S k s d).length
public def explicitVertexEncoding (S : Source) (k s d : Nat) :
    Vertex S k s d ≃ Fin (explicitVertexCount S k s d) := by
  letI := ActualGame.orbitBodyDecidableEq S k s d
  exact ActualOrbit.explicitVertexEquiv (canonical S k s d)
    (ActualEnumeration.queries S.occurrences k s d) ActualEnumeration.mem_queries
public noncomputable def semanticToExplicitVertices (S : Source) (k s d : Nat) :
    Fin (vertexCount S k s d) ≃ Fin (explicitVertexCount S k s d) :=
  (vertexEncoding S k s d).symm.trans (explicitVertexEncoding S k s d)
@[simp] theorem semanticToExplicitVertices_apply (S : Source) (k s d : Nat)
    (v : Vertex S k s d) :
    semanticToExplicitVertices S k s d (vertexEncoding S k s d v) =
      explicitVertexEncoding S k s d v := by
  simp [semanticToExplicitVertices]
public def explicitEdge (S : Source) (k : Nat) {s d : Nat} (g : SplitGadget s d)
    (ω : Outcome S k g) : Constraint (explicitVertexCount S k s d) (2^s) where
  source := explicitVertexEncoding S k s d (vertex S k s d (leftQuery S k g ω))
  target := explicitVertexEncoding S k s d (vertex S k s d (rightQuery S k g ω))
  permutation := Encoding.translationTable
    (offset S k s d (leftQuery S k g ω)) (offset S k s d (rightQuery S k g ω))
theorem explicitEdge_eq_rename (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (ω : Outcome S k g) :
    explicitEdge S k g ω = Integration.InstanceEquivalences.renameConstraint
      (semanticToExplicitVertices S k s d) (edge S k g ω) := by
  simp only [explicitEdge, Integration.InstanceEquivalences.renameConstraint, edge,
    semanticToExplicitVertices_apply]
public def outputInstanceWithEnumeration (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g) : Instance (2^s) where
  vertices := explicitVertexCount S k s d
  constraints := (ActualGame.explicitOutcomes S k g en).map (explicitEdge S k g)
  nonempty := by
    intro h
    let ω : Outcome S k g := Classical.choice inferInstance
    have hm : explicitEdge S k g ω ∈
        (ActualGame.explicitOutcomes S k g en).map (explicitEdge S k g) :=
      List.mem_map.mpr ⟨ω, ActualGame.mem_explicitOutcomes S k g en ω, rfl⟩
    rw [h] at hm
    exact List.not_mem_nil hm
theorem explicitConstraints_perm_renamed (S : Source) (k : Nat) {s d : Nat}
    (g : SplitGadget s d) (en : NoiseEnumeration g) :
    (outputInstanceWithEnumeration S k g en).constraints.Perm
      ((outputInstance S k g).constraints.map
        (Integration.InstanceEquivalences.renameConstraint (semanticToExplicitVertices S k s d))) := by
  simpa only [outputInstanceWithEnumeration, outputInstance, List.map_map,
    Function.comp_def, ← explicitEdge_eq_rename, outcomes] using
    (ActualGame.explicitOutcomes_perm_outcomes S k g en).map (explicitEdge S k g)
end UniqueGamesTheorem.Decoder.TableKeysGame
end
end OAI
end
-- [MOD 096] OAI.Computability.UniqueGames.Inverse.RowErasureLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.RowErasure
open scoped BigOperators
noncomputable section
public def indicator (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0
@[simp] theorem indicator_true : indicator True = 1 := by simp [indicator]
@[simp] theorem indicator_false : indicator False = 0 := by simp [indicator]
public def uniformMass {X : Type 0} [Fintype X] (p : X → Prop) : ℝ :=
  Finset.univ.expect fun x => indicator (p x)
public def equalityAcceptance {X Y E : Type 0} [Fintype E]
    (left right : E → X) (f : X → Y) : ℝ :=
  uniformMass fun e => f (left e) = f (right e)
public def goodUnion {A X : Type 0} (good : A → X → Prop) (x : X) : Prop :=
  ∃ a, good a x
public def adviceMass {A X : Type 0} [Fintype A] [Fintype X]
    (good : A → X → Prop) : ℝ :=
  Finset.univ.expect fun x => uniformMass fun a => good a x
end
end UniqueGamesTheorem.Inverse.RowErasure
end
section
namespace UniqueGamesTheorem.Inverse.RowErasure
open Filter
open scoped Topology
end UniqueGamesTheorem.Inverse.RowErasure
end
section
namespace UniqueGamesTheorem.Inverse.RowErasureSliceQuotient
noncomputable section
variable {R E K L : Type 0} [Field R]
  [AddCommGroup E] [AddCommGroup K] [AddCommGroup L]
  [Module R E] [Module R K] [Module R L]
public def direction (A : K →ₗ[R] L) (Q : Submodule R E)
    (N : (E ⧸ Q) →ₗ[R] A.ker) : E →ₗ[R] K :=
  A.ker.subtype.comp (N.comp Q.mkQ)
@[simp] theorem direction_apply (A : K →ₗ[R] L) (Q : Submodule R E)
    (N : (E ⧸ Q) →ₗ[R] A.ker) (x : E) :
    direction A Q N x = (N (Q.mkQ x) : K) := rfl
theorem exists_direction_of_row_and_column (A : K →ₗ[R] L)
    (Q : Submodule R E) (B : E →ₗ[R] K)
    (hQ : Q ≤ B.ker) (hA : LinearMap.range B ≤ A.ker) :
    ∃ N : (E ⧸ Q) →ₗ[R] A.ker, direction A Q N = B := by
  let B' : E →ₗ[R] A.ker := B.codRestrict A.ker
    (fun x => hA ⟨x, rfl⟩)
  have hQ' : Q ≤ B'.ker := by
    intro q hq
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change B q = 0
    exact hQ hq
  refine ⟨Q.liftQ B' hQ', ?_⟩
  ext x
  rfl
theorem direction_injective (A : K →ₗ[R] L) (Q : Submodule R E) :
    Function.Injective (direction A Q) := by
  intro N P h
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := Q.mkQ_surjective x
  apply Subtype.ext
  exact congrArg (fun f : E →ₗ[R] K => f v) h
public def AffineSlice (A : K →ₗ[R] L) (Q : Submodule R E) (M₀ : E →ₗ[R] K) :=
  {M : E →ₗ[R] K // A.comp M = A.comp M₀ ∧ ∀ q ∈ Q, M q = M₀ q}
public def ofQuotient (A : K →ₗ[R] L) (Q : Submodule R E) (M₀ : E →ₗ[R] K)
    (N : (E ⧸ Q) →ₗ[R] A.ker) : AffineSlice A Q M₀ := by
  refine ⟨M₀ + direction A Q N, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    change A (M₀ x + (N (Q.mkQ x) : K)) = A (M₀ x)
    rw [map_add, show A (N (Q.mkQ x) : K) = 0 from (N (Q.mkQ x)).property,
      add_zero]
  · intro q hq
    have hz : Q.mkQ q = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr hq
    simp [direction, hz]
@[simp] theorem ofQuotient_val (A : K →ₗ[R] L) (Q : Submodule R E)
    (M₀ : E →ₗ[R] K) (N : (E ⧸ Q) →ₗ[R] A.ker) :
    (ofQuotient A Q M₀ N).val = M₀ + direction A Q N := rfl
theorem ofQuotient_bijective (A : K →ₗ[R] L) (Q : Submodule R E)
    (M₀ : E →ₗ[R] K) : Function.Bijective (ofQuotient A Q M₀) := by
  constructor
  · intro N P h
    apply direction_injective A Q
    exact add_left_cancel (congrArg Subtype.val h)
  · intro M
    have hQ : Q ≤ (M.val - M₀).ker := by
      intro q hq
      change M.val q - M₀ q = 0
      exact sub_eq_zero.mpr (M.property.2 q hq)
    have hA : LinearMap.range (M.val - M₀) ≤ A.ker := by
      rintro y ⟨x, rfl⟩
      change A (M.val x - M₀ x) = 0
      rw [map_sub]
      apply sub_eq_zero.mpr
      exact congrArg (fun f : E →ₗ[R] L => f x) M.property.1
    obtain ⟨N, hN⟩ := exists_direction_of_row_and_column A Q (M.val - M₀) hQ hA
    refine ⟨N, ?_⟩
    apply Subtype.ext
    rw [ofQuotient_val, hN]
    simpa only [← add_sub_assoc] using add_sub_cancel_left M₀ M.val
public def equiv (A : K →ₗ[R] L) (Q : Submodule R E) (M₀ : E →ₗ[R] K) :
    ((E ⧸ Q) →ₗ[R] A.ker) ≃ AffineSlice A Q M₀ :=
  Equiv.ofBijective (ofQuotient A Q M₀) (ofQuotient_bijective A Q M₀)
@[simp] theorem equiv_apply (A : K →ₗ[R] L) (Q : Submodule R E)
    (M₀ : E →ₗ[R] K) (N : (E ⧸ Q) →ₗ[R] A.ker) :
    equiv A Q M₀ N = ofQuotient A Q M₀ N := rfl
theorem expect_equiv (A : K →ₗ[R] L) (Q : Submodule R E) (M₀ : E →ₗ[R] K)
    [Fintype ((E ⧸ Q) →ₗ[R] A.ker)] [Fintype (AffineSlice A Q M₀)]
    (f : AffineSlice A Q M₀ → ℝ) :
    Finset.univ.expect (fun N => f (equiv A Q M₀ N)) = Finset.univ.expect f := by
  exact Fintype.expect_equiv (equiv A Q M₀) _ _ (fun _ => rfl)
end
end UniqueGamesTheorem.Inverse.RowErasureSliceQuotient
end
section
namespace UniqueGamesTheorem.Inverse.RowErasure
open scoped BigOperators
noncomputable section
variable {X Y A S D : Type 0}
public structure SliceFamily (X Y A S D : Type 0) where
  advice : A → X → S
  rowMap : D → A
  rowValue : D → S
  points : D → Finset X
  target : D → X → Y
  points_row : ∀ d x, x ∈ points d → advice (rowMap d) x = rowValue d
public def SliceFamily.agreement (F : SliceFamily X Y A S D) (f : X → Y) (d : D) : ℝ :=
  (F.points d).expect fun x => indicator (f x = F.target d x)
public def SliceFamily.GoodAdvice (F : SliceFamily X Y A S D)
    (f : X → Y) (α : ℝ) (a : A) (s : S) : Prop :=
  ∃ d, F.rowMap d = a ∧ F.rowValue d = s ∧ (F.points d).Nonempty ∧
    α / 2 ≤ F.agreement f d
public def SliceFamily.goodAt (F : SliceFamily X Y A S D)
    (f : X → Y) (α : ℝ) (a : A) (x : X) : Prop :=
  F.GoodAdvice f α a (F.advice a x)
public def SliceFamily.erasedUnion (F : SliceFamily X Y A S D)
    (f : X → Y) (α : ℝ) : X → Prop :=
  goodUnion (F.goodAt f α)
public def SliceFamily.randomizedAgreement (F : SliceFamily X Y A S D)
    (B : X → Prop) (replacement : X → Y) (d : D) : ℝ :=
  (F.points d).expect fun x => indicator (B x ∧ replacement x = F.target d x)
end
end UniqueGamesTheorem.Inverse.RowErasure
end
section
namespace UniqueGamesTheorem.Inverse.RowErasure
open scoped BigOperators Classical
noncomputable section
end
end UniqueGamesTheorem.Inverse.RowErasure
end
end OAI
end
-- [MOD 097] OAI.Computability.UniqueGames.Decoding.TableKeysLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Decoder.TableKeys
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction
open UniqueGamesTheorem.Soundness
open scoped BigOperators
section BlockReduction
variable {Name : Type 0} {Id : Type 0} {R : Type 0}
variable [AddCommGroup R] [Module F2 R] [DecidableEq R]
public def freeTriple (a d : R) : Fin 3 → R := ![a, d, 0]
end BlockReduction
section ExactKeys
variable {Name Id R : Type} [AddCommGroup R] [Module F2 R] [DecidableEq R]
variable {k : Nat}
public abbrev Key (k : Nat) (Name Id R : Type) := ActualCanonical.Data k Name Id R
public def key (occ : Fin k → Id) (names : Id → Fin 3 → Name) (rhs : Id → F2)
    (P : ActualHomogeneous.E k →ₗ[F2] R) : Key k Name Id R :=
  ActualCanonical.canonical occ names rhs P
theorem key_shift (occ : Fin k → Id) (names : Id → Fin 3 → Name) (rhs : Id → F2)
    (P : ActualHomogeneous.E k →ₗ[F2] R) (c : R) :
    key occ names rhs (P + ActualHomogeneous.tau.smulRight c) =
      ((key occ names rhs P).1 + c, (key occ names rhs P).2) :=
  ActualCanonical.canonical_shift occ names rhs P c
variable [DecidableEq Name] [DecidableEq Id]
public noncomputable def projectedKey (J : Finset (Fin k)) (names : Id → Fin 3 → Name) (rhs : Id → F2)
    (Q : RawPrivateTable.SupportedV J names) (Y : RawPartnerTarget.RawPoint J →ₗ[F2] R) :
    Key k Name Id R :=
  key (RawPrivateTable.representative Q).1 names rhs
    (Y.comp (RawPrivateTable.projection J rhs (RawPrivateTable.representative Q).1
      (RawPrivateTable.representative Q).2))
end ExactKeys
end UniqueGamesTheorem.Decoder.TableKeys
end
section
namespace UniqueGamesTheorem.Decoder.TableKeys
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction
open UniqueGamesTheorem.Soundness
variable {Name Id R : Type} [AddCommGroup R] [Module F2 R]
variable {k : Nat}
public def visibleTau (J : Finset (Fin k)) : RawPartnerTarget.RawPoint J →ₗ[F2] F2 :=
  LinearMap.proj none
theorem projection_preserves_homogeneous (J : Finset (Fin k)) (rhs : Id → F2)
    (occ : Fin k → Id) (slot : Fin k → PartnerProjection.Slot)
    (x : ActualHomogeneous.E k) :
    visibleTau J (RawPrivateTable.projection J rhs occ slot x) = ActualHomogeneous.tau x := by
  change ofBit (toBit x.1) = x.1
  exact ofBit_toBit _
theorem pullback_shift (J : Finset (Fin k)) (rhs : Id → F2)
    (occ : Fin k → Id) (slot : Fin k → PartnerProjection.Slot)
    (Y : RawPartnerTarget.RawPoint J →ₗ[F2] R) (c : R) :
    (Y + (visibleTau J).smulRight c).comp (RawPrivateTable.projection J rhs occ slot) =
      Y.comp (RawPrivateTable.projection J rhs occ slot) +
        ActualHomogeneous.tau.smulRight c := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
    projection_preserves_homogeneous]
variable [DecidableEq Name] [DecidableEq Id] [DecidableEq R]
omit [DecidableEq Name] [DecidableEq Id] in
theorem projectedKey_shift (J : Finset (Fin k)) (names : Id → Fin 3 → Name)
    (rhs : Id → F2) (Q : RawPrivateTable.SupportedV J names)
    (Y : RawPartnerTarget.RawPoint J →ₗ[F2] R) (c : R) :
    projectedKey J names rhs Q (Y + (visibleTau J).smulRight c) =
      ((projectedKey J names rhs Q Y).1 + c, (projectedKey J names rhs Q Y).2) := by
  unfold projectedKey
  rw [pullback_shift, key_shift]
end UniqueGamesTheorem.Decoder.TableKeys
end
section
namespace UniqueGamesTheorem.Decoder.AdviceExperiment
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction
open UniqueGamesTheorem.Soundness
noncomputable section
variable (k : Nat) (Id K W R : Type)
variable [AddCommGroup K] [Module F2 K]
variable [AddCommGroup W] [Module F2 W]
variable [AddCommGroup R] [Module F2 R]
public structure FullAdvice where
  occurrences : Fin k → Id
  rowMap : K →ₗ[F2] R
  complement : ActualHomogeneous.E k →ₗ[F2] W
  rows : ActualHomogeneous.E k →ₗ[F2] R
public structure Draw where
  singletons : Finset (Fin k)
  occurrences : Fin k → Id
  positions : Fin k → PartnerProjection.Slot
  rowMap : K →ₗ[F2] R
  hiddenMatrix : RawPartnerTarget.RawPoint singletons →ₗ[F2] K
  complement : RawPartnerTarget.RawPoint singletons →ₗ[F2] W
variable {k Id K W R}
variable {Name : Type} (names : Id → Fin 3 → Name)
public structure ProjectedAdvice (J : Finset (Fin k)) where
  question : RawPrivateTable.SupportedV J names
  rowMap : K →ₗ[F2] R
  complement : RawPartnerTarget.RawPoint J →ₗ[F2] W
  rows : RawPartnerTarget.RawPoint J →ₗ[F2] R
variable (rhs : Id → F2)
public def projection (d : Draw k Id K W R) :
    ActualHomogeneous.E k →ₗ[F2] RawPartnerTarget.RawPoint d.singletons :=
  RawPrivateTable.projection d.singletons rhs d.occurrences d.positions
public def leftObservation (d : Draw k Id K W R) : FullAdvice k Id K W R where
  occurrences := d.occurrences
  rowMap := d.rowMap
  complement := d.complement.comp (projection rhs d)
  rows := (d.rowMap.comp d.hiddenMatrix).comp (projection rhs d)
public def rightObservation (d : Draw k Id K W R) :
    (J : Finset (Fin k)) × ProjectedAdvice (K := K) (W := W) (R := R) names J :=
  ⟨d.singletons, {
    question := RawPrivateTable.supported d.singletons names d.occurrences d.positions
    rowMap := d.rowMap
    complement := d.complement
    rows := d.rowMap.comp d.hiddenMatrix }⟩
public def paddedMatrix (d : Draw k Id K W R) : ActualHomogeneous.E k →ₗ[F2] K :=
  d.hiddenMatrix.comp (projection rhs d)
public def paddedComplement (d : Draw k Id K W R) : ActualHomogeneous.E k →ₗ[F2] W :=
  d.complement.comp (projection rhs d)
public def changeHidden (d : Draw k Id K W R)
    (N : RawPartnerTarget.RawPoint d.singletons →ₗ[F2] d.rowMap.ker) : Draw k Id K W R :=
  { d with hiddenMatrix := AdviceFibers.assemble d.rowMap d.hiddenMatrix N }
end
end UniqueGamesTheorem.Decoder.AdviceExperiment
end
section
namespace UniqueGamesTheorem.Decoder.TableKeys
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction
variable {R : Type 0} [AddCommGroup R] [Module F2 R] [DecidableEq R]
end UniqueGamesTheorem.Decoder.TableKeys
end
section
namespace UniqueGamesTheorem.Decoder.TableKeysRestoration
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction
open UniqueGamesTheorem.Soundness
open ActualSource
noncomputable section
open scoped Classical
section OrbitExtension
variable {Q T : Type} {s d : Nat}
public def extendedLabel (can : Q → Ambient s d × T)
    (label : ActualOrbit.Vertex can → Alphabet s) (body : Vector d × T) : Alphabet s :=
  if h : ∃ q, ActualOrbit.body can q = body then label ⟨body, h⟩ else 0
public def restoredData (can : Q → Ambient s d × T)
    (label : ActualOrbit.Vertex can → Alphabet s) (D : Ambient s d × T) : Alphabet s :=
  extendedLabel can label (D.1.2, D.2) + D.1.1
theorem restoredData_shift (can : Q → Ambient s d × T)
    (label : ActualOrbit.Vertex can → Alphabet s) (D : Ambient s d × T) (c : Alphabet s) :
    restoredData can label (D.1 + (c, 0), D.2) = restoredData can label D + c := by
  simp only [restoredData, Prod.fst_add, Prod.snd_add, add_zero]
  exact (add_assoc _ _ _).symm
end OrbitExtension
public def keyAnswer (S : Source) (k s d : Nat)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2^s))
    (D : TableKeys.Key k (Fin S.variables) (Fin S.occurrences) (Ambient s d)) : Alphabet s :=
  restoredData (TableKeysGame.canonical S k s d)
    (TableKeysGame.vertexLabel S k s d labeling) D
theorem keyAnswer_shift (S : Source) (k s d : Nat)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2^s))
    (D : TableKeys.Key k (Fin S.variables) (Fin S.occurrences) (Ambient s d))
    (c : Alphabet s) :
    keyAnswer S k s d labeling (D.1 + (c, 0), D.2) = keyAnswer S k s d labeling D + c :=
  restoredData_shift _ _ D c
public def projectedAnswer (S : Source) (k s d : Nat)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2^s))
    (J : Finset (Fin k))
    (O : RawPrivateTable.SupportedV J (ActualGame.names S))
    (Y : RawPartnerTarget.RawPoint J →ₗ[F2] Ambient s d) : Alphabet s :=
  keyAnswer S k s d labeling
    (TableKeys.projectedKey J (ActualGame.names S) (ActualGame.rhs S) O Y)
theorem projectedAnswer_fold (S : Source) (k s d : Nat)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2^s))
    (J : Finset (Fin k)) (O : RawPrivateTable.SupportedV J (ActualGame.names S))
    (Y : RawPartnerTarget.RawPoint J →ₗ[F2] Ambient s d) (c : Alphabet s) :
    projectedAnswer S k s d labeling J O
        (Y + (TableKeys.visibleTau J).smulRight (c, (0 : Vector d))) =
      projectedAnswer S k s d labeling J O Y + c := by
  unfold projectedAnswer
  rw [TableKeys.projectedKey_shift, keyAnswer_shift]
end
end UniqueGamesTheorem.Decoder.TableKeysRestoration
end
section
namespace UniqueGamesTheorem.Decoder.TableKeysPrivateRow
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction
open UniqueGamesTheorem.Soundness
open ActualSource
noncomputable section
variable {R : Type} [AddCommGroup R] [Module F2 R]
variable {k s d : Nat}
theorem assemble_prod_shift (J : Finset (Fin k)) (A : Alphabet s →ₗ[F2] R)
    (M₀ : RawPartnerTarget.RawPoint J →ₗ[F2] Alphabet s)
    (N : RawPartnerTarget.RawPoint J →ₗ[F2] A.ker)
    (T : RawPartnerTarget.RawPoint J →ₗ[F2] Vector d) (h : A.ker) :
    (AdviceFibers.assemble A M₀ (N + (TableKeys.visibleTau J).smulRight h)).prod T =
      (AdviceFibers.assemble A M₀ N).prod T +
        (TableKeys.visibleTau J).smulRight ((h : Alphabet s), (0 : Vector d)) := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change M₀ x + ((N x : Alphabet s) + TableKeys.visibleTau J x • (h : Alphabet s)) =
      (M₀ x + (N x : Alphabet s)) + TableKeys.visibleTau J x • (h : Alphabet s)
    exact (add_assoc _ _ _).symm
  · change T x = T x + TableKeys.visibleTau J x • (0 : Vector d)
    simp
public def rowAnswer (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2^s))
    (J : Finset (Fin k))
    (Q : RawPrivateTable.SupportedV J (ActualGame.names S))
    (A : Alphabet s →ₗ[F2] R)
    (rows : AdviceFibers.ObservedRow (E := RawPartnerTarget.RawPoint J) A)
    (T : RawPartnerTarget.RawPoint J →ₗ[F2] Vector d)
    (N : RawPartnerTarget.RawPoint J →ₗ[F2] A.ker) : Alphabet s :=
  TableKeysRestoration.projectedAnswer S k s d labeling J Q
    ((AdviceFibers.assemble A (AdviceFibers.observedBase A rows) N).prod T)
theorem rowAnswer_fold (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2^s))
    (J : Finset (Fin k)) (Q : RawPrivateTable.SupportedV J (ActualGame.names S))
    (A : Alphabet s →ₗ[F2] R)
    (rows : AdviceFibers.ObservedRow (E := RawPartnerTarget.RawPoint J) A)
    (T : RawPartnerTarget.RawPoint J →ₗ[F2] Vector d)
    (N : RawPartnerTarget.RawPoint J →ₗ[F2] A.ker) (h : A.ker) :
    rowAnswer S labeling J Q A rows T (N + (TableKeys.visibleTau J).smulRight h) =
      rowAnswer S labeling J Q A rows T N + (h : Alphabet s) := by
  unfold rowAnswer
  rw [assemble_prod_shift, TableKeysRestoration.projectedAnswer_fold]
public def targetIntercept (J : Finset (Fin k)) (A : Alphabet s →ₗ[F2] R)
    (rows : AdviceFibers.ObservedRow (E := RawPartnerTarget.RawPoint J) A)
    (z : RawPartnerTarget.RawPoint J) (u : Alphabet s) : Alphabet s :=
  AdviceFibers.observedBase A rows z + u
theorem affine_target_on_row (J : Finset (Fin k)) (A : Alphabet s →ₗ[F2] R)
    (rows : AdviceFibers.ObservedRow (E := RawPartnerTarget.RawPoint J) A)
    (N : RawPartnerTarget.RawPoint J →ₗ[F2] A.ker)
    (z : RawPartnerTarget.RawPoint J) (u : Alphabet s) :
    AdviceFibers.assemble A (AdviceFibers.observedBase A rows) N z + u =
      (N z : Alphabet s) + targetIntercept J A rows z u :=
  AdviceFibers.assemble_affine_target A (AdviceFibers.observedBase A rows) N z u
end
end UniqueGamesTheorem.Decoder.TableKeysPrivateRow
end
section
noncomputable section
namespace UniqueGamesTheorem.Decoder.TransferredDecoding
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction
open UniqueGamesTheorem.Soundness
open ActualSource
open PrivateFourier PrivateStrategy
open scoped BigOperators Classical
open UniqueGamesTheorem.Inverse
noncomputable local instance _ugc_li_1 {α : Type 0} [Finite α] : Fintype α := Fintype.ofFinite α
local instance homFintype {D F : Type 0}
    [AddCommGroup D] [Module F2 D] [AddCommGroup F] [Module F2 F]
    [Fintype D] [Fintype F] : Fintype (D →ₗ[F2] F) :=
  Fintype.ofInjective (fun M : D →ₗ[F2] F => (M : D → F)) DFunLike.coe_injective
theorem indicator_congr (P Q : Prop) (dP : Decidable P) (dQ : Decidable Q)
    (h : P ↔ Q) : @ite ℝ P dP 1 0 = @ite ℝ Q dQ 1 0 := by
  cases propext h
  cases Subsingleton.elim dP dQ
  rfl
section Rebase
variable {E K R : Type 0} [AddCommGroup E] [Module F2 E]
    [AddCommGroup K] [Module F2 K] [AddCommGroup R] [Module F2 R]
public def privateOrigin (A : K →ₗ[F2] R) (rows : AdviceFibers.ObservedRow (E := E) A)
    (Mstar : E →ₗ[F2] K) (hstar : A.comp Mstar = rows.val) : E →ₗ[F2] A.ker :=
  AdviceFibers.kernelDifference A rows.val (AdviceFibers.observedBase A rows)
    (AdviceFibers.observedBase_property A rows) ⟨Mstar, hstar⟩
theorem assemble_privateOrigin (A : K →ₗ[F2] R)
    (rows : AdviceFibers.ObservedRow (E := E) A)
    (Mstar : E →ₗ[F2] K) (hstar : A.comp Mstar = rows.val)
    (Q : Submodule F2 E) (L : (E ⧸ Q) →ₗ[F2] A.ker) :
    AdviceFibers.assemble A (AdviceFibers.observedBase A rows)
      (privateOrigin A rows Mstar hstar + L.comp Q.mkQ) =
        (RowErasureSliceQuotient.equiv A Q Mstar L).val := by
  ext x
  change AdviceFibers.observedBase A rows x +
      ((Mstar x - AdviceFibers.observedBase A rows x) + (L (Q.mkQ x) : K)) =
    Mstar x + (L (Q.mkQ x) : K)
  rw [← add_assoc]
  congr 1
  rw [add_comm, sub_add_cancel]
end Rebase
section ActualSlice
variable {R : Type} [AddCommGroup R] [Module F2 R]
variable {k s d : Nat}
public def visibleFallback (J : Finset (Fin k)) : ActualAnswer (TableKeys.visibleTau J) :=
  ⟨Pi.single none 1, by simp [TableKeys.visibleTau]⟩
theorem actual_slice_agreement_eq_private (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (J : Finset (Fin k)) (O : RawPrivateTable.SupportedV J (ActualGame.names S))
    (A : Alphabet s →ₗ[F2] R)
    (rows : AdviceFibers.ObservedRow (E := RawPartnerTarget.RawPoint J) A)
    (T : RawPartnerTarget.RawPoint J →ₗ[F2] Vector d)
    (Mstar : RawPartnerTarget.RawPoint J →ₗ[F2] Alphabet s)
    (hstar : A.comp Mstar = rows.val) (Q : Submodule F2 (RawPartnerTarget.RawPoint J))
    [Fintype ((RawPartnerTarget.RawPoint J ⧸ Q) →ₗ[F2] A.ker)]
    [Fintype (RowErasureSliceQuotient.AffineSlice A Q Mstar)]
    (z' : RawPartnerTarget.RawPoint J) (u : Alphabet s) :
    (𝔼 M : RowErasureSliceQuotient.AffineSlice A Q Mstar,
      if TableKeysRestoration.projectedAnswer S k s d labeling J O (M.val.prod T) =
        M.val z' + u then (1 : ℝ) else 0) =
    𝔼 L : (RawPartnerTarget.RawPoint J ⧸ Q) →ₗ[F2] A.ker,
      if TableKeysPrivateRow.rowAnswer S labeling J O A rows T
          (privateOrigin A rows Mstar hstar + L.comp Q.mkQ) =
        TableKeysPrivateRow.targetIntercept J A rows z' u +
          ((privateOrigin A rows Mstar hstar + L.comp Q.mkQ) z' : Alphabet s)
      then (1 : ℝ) else 0 := by
  rw [← RowErasureSliceQuotient.expect_equiv A Q Mstar]
  apply Finset.expect_congr rfl
  intro L _
  rw [← assemble_privateOrigin A rows Mstar hstar Q L]
  change (if TableKeysPrivateRow.rowAnswer S labeling J O A rows T
      (privateOrigin A rows Mstar hstar + L.comp Q.mkQ) =
    AdviceFibers.assemble A (AdviceFibers.observedBase A rows)
      (privateOrigin A rows Mstar hstar + L.comp Q.mkQ) z' + u
    then (1 : ℝ) else 0) = _
  rw [TableKeysPrivateRow.affine_target_on_row J A rows
    (privateOrigin A rows Mstar hstar + L.comp Q.mkQ) z' u]
  rw [add_comm (((privateOrigin A rows Mstar hstar + L.comp Q.mkQ) z') : Alphabet s)
    (TableKeysPrivateRow.targetIntercept J A rows z' u)]
theorem actual_transferred_decoding (S : Source)
    (labeling : Fin (TableKeysGame.vertexCount S k s d) → Fin (2 ^ s))
    (J : Finset (Fin k)) (occ : Fin k → Fin S.occurrences)
    (slot : Fin k → PartnerProjection.Slot)
    (A : Alphabet s →ₗ[F2] R)
    (rows : AdviceFibers.ObservedRow (E := RawPartnerTarget.RawPoint J) A)
    (T : RawPartnerTarget.RawPoint J →ₗ[F2] Vector d)
    (Mstar : RawPartnerTarget.RawPoint J →ₗ[F2] Alphabet s)
    (hstar : A.comp Mstar = rows.val)
    (Z : Submodule F2 (ActualHomogeneous.E k)) [Fintype Z]
    (z : ActualHomogeneous.E k) (hz : ActualHomogeneous.tau z = 1)
    (u : Alphabet s) (α : ℝ) (hα : 0 ≤ α) (ℓ r : ℕ)
    (hH : Module.finrank F2 A.ker ≤ ℓ) (hZ : Module.finrank F2 Z ≤ r)
    [Fintype A.ker]
    [Fintype (RawPartnerTarget.RawPoint J →ₗ[F2] A.ker)]
    [Fintype (A.ker →ₗ[F2] RawPartnerTarget.RawPoint J)]
    [Fintype (A.ker →ₗ[F2] Z.map (RawPrivateTable.projection J (ActualGame.rhs S) occ slot))]
    [Fintype ((RawPartnerTarget.RawPoint J ⧸
      Z.map (RawPrivateTable.projection J (ActualGame.rhs S) occ slot)) →ₗ[F2] A.ker)]
    [Fintype (RowErasureSliceQuotient.AffineSlice A
      (Z.map (RawPrivateTable.projection J (ActualGame.rhs S) occ slot)) Mstar)]
    (hsmall : 1 / (Fintype.card A.ker : ℝ) ≤ α / 8)
    (hagreement : α / 4 ≤
      𝔼 M : RowErasureSliceQuotient.AffineSlice A
          (Z.map (RawPrivateTable.projection J (ActualGame.rhs S) occ slot)) Mstar,
        if TableKeysRestoration.projectedAnswer S k s d labeling J
            (RawPrivateTable.supported J (ActualGame.names S) occ slot) (M.val.prod T) =
          M.val (RawPrivateTable.projection J (ActualGame.rhs S) occ slot z) + u
        then (1 : ℝ) else 0) :
    (α / 8) ^ 2 / (2 : ℝ) ^ (ℓ * r) / (2 : ℝ) ^ r ≤
      PrivateStrategy.conditionalAgreement Z z ActualHomogeneous.tau hz
        (RawPrivateTable.projection J (ActualGame.rhs S) occ slot)
        (TableKeysPrivateRow.rowAnswer S labeling J
          (RawPrivateTable.supported J (ActualGame.names S) occ slot) A rows T)
        A.ker.subtype (TableKeys.visibleTau J) (visibleFallback J) := by
  let π := RawPrivateTable.projection J (ActualGame.rhs S) occ slot
  let O := RawPrivateTable.supported J (ActualGame.names S) occ slot
  have hτ : (TableKeys.visibleTau J).comp π = ActualHomogeneous.tau := by
    apply LinearMap.ext
    intro x
    exact TableKeys.projection_preserves_homogeneous J (ActualGame.rhs S) occ slot x
  apply conditionalAgreement_from_slice Z z ActualHomogeneous.tau hz π
    (privateOrigin A rows Mstar hstar)
    (TableKeysPrivateRow.rowAnswer S labeling J O A rows T)
    A.ker.subtype Subtype.val_injective (TableKeys.visibleTau J) (visibleFallback J) hτ
    (TableKeysPrivateRow.rowAnswer_fold S labeling J O A rows T)
    (TableKeysPrivateRow.targetIntercept J A rows (π z) u)
    α hα ℓ r hH hZ hsmall
  apply hagreement.trans_eq
  calc
    _ = _ := actual_slice_agreement_eq_private S labeling J O A rows T Mstar hstar
      (Z.map π) (π z) u
    _ = _ := by
      apply Finset.expect_congr rfl
      intro L _
      exact indicator_congr _ _ _ _ Iff.rfl
end ActualSlice
end UniqueGamesTheorem.Decoder.TransferredDecoding
end
end
end OAI
end
-- [MOD 098] OAI.Computability.UniqueGames.Decoding.ActualAdviceStochasticBridgeLemmas
section
namespace OAI
noncomputable section
namespace UniqueGamesTheorem
namespace Clean.ActualAdviceStochasticBridge
open Foundations.Games Integration.BinaryLinear Reduction
open Soundness Soundness.ConditionalIncidences Soundness.RawPartnerTarget
open Soundness.RepeatedGameBounds
open AnswerBridge ActualAdviceBridge
open scoped Classical
variable {k : ℕ} {D Q O N : Type} [AddCommGroup D] [Module F2 D]
  [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O]
  [Fintype N] [DecidableEq N] [Fintype D]
public instance targetAnswerNonempty (J : Finset (Fin k)) : Nonempty (TargetAnswer J) :=
  ⟨defaultTargetAnswer J⟩
public structure Policies (k : ℕ) (g : IncidenceExtraction.Incidence O N) (D : Type)
    [AddCommGroup D] [Module F2 D] where
  first : (J : Finset (Fin k)) → (Fin k → O) →
    (ActualHomogeneous.E k →ₗ[F2] D) → FiniteDistribution (SourceAnswer k)
  second : (J : Finset (Fin k)) → RawPrivateTable.SupportedV J g.name →
    (RawPoint J →ₗ[F2] D) → FiniteDistribution (TargetAnswer J)
public def extendTargetKernel (J : Finset (Fin k)) (names : O → Fin 3 → N)
    (kernel : RawPrivateTable.SupportedV J names → (RawPoint J →ₗ[F2] D) →
      FiniteDistribution (TargetAnswer J))
    (question : Fin k → Sum O N) (Y : RawPoint J →ₗ[F2] D) :
    FiniteDistribution (TargetAnswer J) :=
  if h : question ∈ Set.range
      (fun e : RawPrivateTable.Extension k O => RawPrivateTable.displayed J names e.1 e.2)
  then kernel ⟨question, h⟩ Y else FiniteDistribution.uniform (TargetAnswer J)
public def firstResponse (coordinates : D ≃ₗ[F2] (Q → F2))
    (g : IncidenceExtraction.Incidence O N) (policy : Policies k g D)
    (J : Finset (Fin k)) (qa : ZeroInformation.FirstInput (Fin k) Q O) :
    FiniteDistribution (ActualProjection.FirstAnswer (Fin k)) :=
  (policy.first J qa.question
    (coordinates.symm.toLinearMap.comp (ActualInputRows.firstMap g.rhs qa))).pushforward
      (fun x => ActualPointAnswers.firstAnswer (fun j => g.rhs (qa.question j)) x.val)
public def secondResponse (coordinates : D ≃ₗ[F2] (Q → F2))
    (g : IncidenceExtraction.Incidence O N) (policy : Policies k g D)
    (J : Finset (Fin k)) (qb : ZeroInformation.SecondInput (Fin k) Q O N) :
    FiniteDistribution (ActualProjection.SecondAnswer (Fin k)) :=
  (extendTargetKernel J g.name (policy.second J) qb.question
    (coordinates.symm.toLinearMap.comp (ActualInputRows.secondMap J qb))).pushforward
      (fun v => ActualPointAnswers.secondAnswer
        (ActualPointAnswers.displayedRhs g.rhs qb.question) J v.val)
public def fixedMapSuccess (μ : FiniteDistribution (O × Fin 3))
    (g : IncidenceExtraction.Incidence O N) (policy : Policies k g D)
    (J : Finset (Fin k)) (Y : RawPoint J →ₗ[F2] D) : ℝ :=
  (FiniteDistribution.table (fun _ : Fin k => μ)).expectation fun draw =>
    (policy.first J (fun j => (draw j).1) (Y.comp (projection g J draw))).expectation fun x =>
      (policy.second J (displayedQuestion g J draw) Y).expectation fun v =>
        if projection g J draw x.val = v.val then 1 else 0
public def success (μ : FiniteDistribution (O × Fin 3))
    (g : IncidenceExtraction.Incidence O N) (policy : Policies k g D)
    (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) : ℝ :=
  ((bernoulli β hβ₀ hβ₁).iid k).expectation fun mask =>
    (FiniteDistribution.uniform (RawPoint (NativeExperiment.maskSet mask) →ₗ[F2] D)).expectation
      (fun Y => fixedMapSuccess μ g policy (NativeExperiment.maskSet mask) Y)
end Clean.ActualAdviceStochasticBridge
namespace Clean.ActualAdviceBound
open Foundations.Games Integration.BinaryLinear
open Soundness
open AnswerBridge
variable {k : ℕ} {D Q O N : Type} [AddCommGroup D] [Module F2 D] [Fintype D]
  [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O] [Fintype N] [DecidableEq N]
end Clean.ActualAdviceBound
namespace Decoder.AdviceLaw
open scoped BigOperators
open UniqueGamesTheorem.Integration.BinaryLinear
open UniqueGamesTheorem.Reduction UniqueGamesTheorem.Soundness
open ConditionalIncidences RawPartnerTarget RawMapLaw
open UniqueGamesTheorem.Foundations.Games
open UniqueGamesTheorem.Clean
open scoped Classical
section VisibleMap
variable {k : ℕ} {K W R : Type}
  [AddCommGroup K] [Module F2 K] [Fintype K]
  [AddCommGroup W] [Module F2 W] [Fintype W]
  [AddCommGroup R] [Module F2 R] [Fintype R]
public def visibleMap (A : K →ₗ[F2] R) {J : Finset (Fin k)}
    (T : RawPoint J →ₗ[F2] W) (M : RawPoint J →ₗ[F2] K) :
    RawPoint J →ₗ[F2] (W × A.range) :=
  T.prod (A.rangeRestrict.comp M)
variable {O N : Type} [Fintype O] [DecidableEq O] [Fintype N] [DecidableEq N]
public def actualSuccess (μ : FiniteDistribution (O × Fin 3))
    (g : IncidenceExtraction.Incidence O N) (A : K →ₗ[F2] R)
    (policy : ActualAdviceStochasticBridge.Policies k g (W × A.range))
    (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) : ℝ :=
  ((bernoulli β hβ₀ hβ₁).iid k).expectation fun mask =>
    (FiniteDistribution.uniform
      ((RawPoint (NativeExperiment.maskSet mask) →ₗ[F2] W) ×
        (RawPoint (NativeExperiment.maskSet mask) →ₗ[F2] K))).expectation fun TM =>
      ActualAdviceStochasticBridge.fixedMapSuccess μ g policy
        (NativeExperiment.maskSet mask) (visibleMap A TM.1 TM.2)
end VisibleMap
section WholeTable
variable {k : ℕ} {V : Type} [AddCommGroup V] [Module F2 V] [Fintype V]
  [Fintype (ActualHomogeneous.E k →ₗ[F2] V)]
public def drawDistribution (β : ℝ) (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    FiniteDistribution ((Fin k → PaddedLaw.BlockDraw V) × V) where
  weight := PaddedLaw.drawWeights β k
  nonnegative dz := mul_nonneg
    ((SparseLaw.independentWeights_isProbability _
      (PaddedLaw.blockWeights_isProbability β hβ hβ') k).1 dz.1)
    (SparseLaw.uniformWeights_pos dz.2).le
  normalized := by
    rw [Fintype.sum_prod_type]
    simp only [PaddedLaw.drawWeights, ← Finset.mul_sum,
      (SparseLaw.uniformWeights_isProbability (α := V)).2, mul_one]
    exact (SparseLaw.independentWeights_isProbability _
      (PaddedLaw.blockWeights_isProbability β hβ hβ') k).2
end WholeTable
section CommonLaw
variable {Ω Y : Type 0} [Fintype Ω] [Fintype Y]
public def withKernel (μ : FiniteDistribution Ω) (p : Ω → FiniteDistribution Y) :
    FiniteDistribution (Ω × Y) where
  weight xy := μ.weight xy.1 * (p xy.1).weight xy.2
  nonnegative xy := mul_nonneg (μ.nonnegative _) ((p _).nonnegative _)
  normalized := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, FiniteDistribution.normalized, mul_one]
    exact μ.normalized
end CommonLaw
section HiddenRows
variable {k : ℕ} {K R : Type}
  [AddCommGroup K] [Module F2 K] [Fintype K]
  [AddCommGroup R] [Module F2 R] [Fintype R]
public instance observedRowsFintype (J : Finset (Fin k)) (A : K →ₗ[F2] R) :
    Fintype (AdviceFibers.ObservedRow (E := RawPoint J) A) := Fintype.ofFinite _
end HiddenRows
section ProjectionSeeds
variable {k : ℕ} {V : Type} [AddCommGroup V] [Module F2 V] [Fintype V]
public abbrev ProjectionSeed (k : ℕ) (V : Type) [AddCommGroup V] [Module F2 V] :=
  Σ c : Fin k → PaddedLaw.ProjectionChoice,
    RawPoint (PaddedLaw.choiceMask c) →ₗ[F2] V
public def projectionSeedDistribution (β : ℝ) (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    FiniteDistribution (ProjectionSeed k V) where
  weight s := PaddedLaw.choiceTupleWeight β s.1 * SparseLaw.uniformWeights _ s.2
  nonnegative s := mul_nonneg
    ((PaddedLaw.choiceTupleWeight_isProbability β hβ hβ').1 s.1)
    (SparseLaw.uniformWeights_pos s.2).le
  normalized := by
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, (SparseLaw.uniformWeights_isProbability).2, mul_one]
    exact (PaddedLaw.choiceTupleWeight_isProbability β hβ hβ').2
public def projectSeedMap (rhs : Fin k → Bool) (s : ProjectionSeed k V) :
    ActualHomogeneous.E k →ₗ[F2] V :=
  s.2.comp (rawProjection rhs (PaddedLaw.choiceMask s.1) (PaddedLaw.choiceSlots s.1))
variable [Fintype (ActualHomogeneous.E k →ₗ[F2] V)]
end ProjectionSeeds
section ActualDraw
variable {k : ℕ} {Id K W R : Type}
  [AddCommGroup K] [Module F2 K] [AddCommGroup W] [Module F2 W]
  [AddCommGroup R] [Module F2 R]
public def seedToActualDraw (occ : Fin k → Id) (A : K →ₗ[F2] R)
    (s : ProjectionSeed k (K × W)) : AdviceExperiment.Draw k Id K W R where
  singletons := PaddedLaw.choiceMask s.1
  occurrences := occ
  positions := PaddedLaw.choiceSlots s.1
  rowMap := A
  hiddenMatrix := (LinearMap.fst F2 K W).comp s.2
  complement := (LinearMap.snd F2 K W).comp s.2
end ActualDraw
section MaskSlots
public def maskSlotChoice (p : Bool × Fin 3) : PaddedLaw.ProjectionChoice :=
  if p.1 then some p.2 else none
public def choicesOfMaskSlots {k : ℕ} (mask : Fin k → Bool) (slots : Fin k → Fin 3) :
    Fin k → PaddedLaw.ProjectionChoice :=
  fun j => maskSlotChoice (mask j, slots j)
end MaskSlots
section FullSeedLaw
variable {Ω Z Y : Type 0} [Fintype Ω] [Fintype Z] [Fintype Y]
end FullSeedLaw
public def fullSeedLaw {k : ℕ} {Id A V : Type} [Fintype Id] [Fintype A]
    [AddCommGroup V] [Module F2 V] [Fintype V]
    (occurrences : FiniteDistribution (Fin k → Id)) (publicLaw : FiniteDistribution A)
    (β : ℝ) (hβ : 0 ≤ β) (hβ' : β ≤ 1) :=
  (occurrences.product publicLaw).product (projectionSeedDistribution (k := k) (V := V) β hβ hβ')
public def fullSeedPad {k : ℕ} {Id A V : Type} [AddCommGroup V] [Module F2 V]
    (rhs : Id → Bool) (s : ((Fin k → Id) × A) × ProjectionSeed k V) :
    ((Fin k → Id) × A) × (ActualHomogeneous.E k →ₗ[F2] V) :=
  (s.1, projectSeedMap (fun j => rhs (s.1.1 j)) s.2)
variable {k : ℕ} {Id K W R : Type}
  [AddCommGroup K] [Module F2 K] [AddCommGroup W] [Module F2 W]
  [AddCommGroup R] [Module F2 R]
public abbrev FullSeed (k : ℕ) (Id K W R : Type)
    [AddCommGroup K] [Module F2 K] [AddCommGroup W] [Module F2 W]
    [AddCommGroup R] [Module F2 R] :=
  ((Fin k → Id) × (K →ₗ[F2] R)) × ProjectionSeed k (K × W)
public abbrev CompleteData (k : ℕ) (Id K W R : Type)
    [AddCommGroup K] [Module F2 K] [AddCommGroup W] [Module F2 W]
    [AddCommGroup R] [Module F2 R] :=
  Σ ua : (Fin k → Id) × (K →ₗ[F2] R),
    Σ c : Fin k → PaddedLaw.ProjectionChoice,
      (RawPoint (PaddedLaw.choiceMask c) →ₗ[F2] W) ×
        AdviceFibers.ObservedRow (E := RawPoint (PaddedLaw.choiceMask c)) ua.2
public abbrev PrivateMap (d : CompleteData k Id K W R) :=
  RawPoint (PaddedLaw.choiceMask d.2.1) →ₗ[F2] d.1.2.ker
public def targetObservationEquiv (J : Finset (Fin k)) (A : K →ₗ[F2] R) :
    (RawPoint J →ₗ[F2] (K × W)) ≃
      ((RawPoint J →ₗ[F2] W) × AdviceFibers.ObservedRow (E := RawPoint J) A) ×
        (RawPoint J →ₗ[F2] A.ker) :=
  (LinearMap.prodEquiv F2).toEquiv.symm |>.trans
    (Equiv.prodComm _ _) |>.trans
    (Equiv.prodCongr (Equiv.refl _) (AdviceFibers.observationEquiv A)) |>.trans
    (Equiv.prodAssoc _ _ _).symm
public def fullSeedCoordinatesEquiv :
    FullSeed k Id K W R ≃ Σ d : CompleteData k Id K W R, PrivateMap d :=
  ((Equiv.sigmaEquivProd ((Fin k → Id) × (K →ₗ[F2] R))
      (ProjectionSeed k (K × W))).symm.trans
    (Equiv.sigmaCongrRight fun (ua : (Fin k → Id) × (K →ₗ[F2] R)) =>
      Equiv.sigmaCongrRight fun c => targetObservationEquiv (PaddedLaw.choiceMask c) ua.2)).trans
    { toFun := fun p => ⟨⟨p.1, p.2.1, p.2.2.1⟩, p.2.2.2⟩
      invFun := fun p => ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
      left_inv := fun p => by rcases p with ⟨ua, c, ⟨T, S⟩, N⟩; rfl
      right_inv := fun p => by rcases p with ⟨⟨ua, c, T, S⟩, N⟩; rfl }
public def completeObserve (s : FullSeed k Id K W R) : CompleteData k Id K W R :=
  (fullSeedCoordinatesEquiv s).1
public def completeAssemble (d : CompleteData k Id K W R) (N : PrivateMap d) :
    FullSeed k Id K W R :=
  fullSeedCoordinatesEquiv.symm ⟨d, N⟩
public def completeFiberEquiv (d : CompleteData k Id K W R) :
    PrivateMap d ≃ {s : FullSeed k Id K W R // completeObserve s = d} :=
  ((Equiv.subtypeEquiv fullSeedCoordinatesEquiv (fun _ => Iff.rfl)).trans
    (Equiv.sigmaSubtype d)).symm
@[simp] theorem completeFiberEquiv_val (d : CompleteData k Id K W R) (N : PrivateMap d) :
    (completeFiberEquiv d N).val = completeAssemble d N := rfl
public def completeDraw (d : CompleteData k Id K W R) (N : PrivateMap d) :
    AdviceExperiment.Draw k Id K W R where
  singletons := PaddedLaw.choiceMask d.2.1
  occurrences := d.1.1
  positions := PaddedLaw.choiceSlots d.2.1
  rowMap := d.1.2
  hiddenMatrix := AdviceFibers.assemble d.1.2 (AdviceFibers.observedBase d.1.2 d.2.2.2) N
  complement := d.2.2.1
variable [Fintype Id] [Fintype K] [Fintype W] [Fintype R] [Fintype (K →ₗ[F2] R)]
public def completeWeight (occurrences : FiniteDistribution (Fin k → Id))
    (publicLaw : FiniteDistribution (K →ₗ[F2] R)) (β : ℝ)
    (d : CompleteData k Id K W R) : ℝ :=
  (occurrences.weight d.1.1 * publicLaw.weight d.1.2) *
    (PaddedLaw.choiceTupleWeight β d.2.1 *
      (1 / (Fintype.card (RawPoint (PaddedLaw.choiceMask d.2.1) →ₗ[F2] (K × W)) : ℝ)))
end Decoder.AdviceLaw
end UniqueGamesTheorem
end
end OAI
end
-- [MOD 099] OAI.Computability.UniqueGames.Inverse.AffineWitnessLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.AffineWitness
public abbrev F2 := ZMod 2
variable {D C R : Type 0}
  [AddCommGroup D] [Module F2 D]
  [AddCommGroup C] [Module F2 C]
  [AddCommGroup R] [Module F2 R]
theorem add_self_binary (c : C) : c + c = 0 := by
  have h : (1 : F2) + 1 = 0 := by decide
  calc
    c + c = (1 : F2) • c + (1 : F2) • c := by simp
    _ = ((1 : F2) + 1) • c := (add_smul _ _ _).symm
    _ = 0 := by rw [h, zero_smul]
public def InSlice (A : C →ₗ[F2] R) (Z : Submodule F2 D)
    (M₀ M : D →ₗ[F2] C) : Prop :=
  A.comp M = A.comp M₀ ∧ ∀ w ∈ Z, M w = M₀ w
theorem translate_target (A : C →ₗ[F2] R) (Z : Submodule F2 D)
    (M₀ M : D →ₗ[F2] C) (hM : InSlice A Z M₀ M)
    (z w : D) (hw : w ∈ Z) (u : C) :
    M (z + w) + (u + M₀ w) = M z + u := by
  rw [map_add, hM.2 w hw]
  calc
    (M z + M₀ w) + (u + M₀ w) = (M z + u) + (M₀ w + M₀ w) := by
      ac_rfl
    _ = M z + u := by rw [add_self_binary, add_zero]
theorem no_affine_representative (e : D →ₗ[F2] F2) (Z : Submodule F2 D)
    (z : D) (h : ¬ ∃ w ∈ Z, e (z + w) = 1) :
    e z = 0 ∧ ∀ w ∈ Z, e w = 0 := by
  have scalar_cases : ∀ a : F2, a = 0 ∨ a = 1 := by decide
  have hz : e z = 0 := by
    rcases scalar_cases (e z) with hz | hz
    · exact hz
    · exact False.elim (h ⟨0, Z.zero_mem, by simpa using hz⟩)
  refine ⟨hz, ?_⟩
  intro w hw
  rcases scalar_cases (e w) with hw0 | hw1
  · exact hw0
  · exact False.elim (h ⟨w, hw, by rw [map_add, hz, zero_add, hw1]⟩)
public def shift (e : D →ₗ[F2] F2) (h : C) (M : D →ₗ[F2] C) : D →ₗ[F2] C :=
  M + e.smulRight h
@[simp] theorem shift_apply (e : D →ₗ[F2] F2) (h : C)
    (M : D →ₗ[F2] C) (x : D) : shift e h M x = M x + e x • h := rfl
@[simp] theorem shift_zero (e : D →ₗ[F2] F2) (M : D →ₗ[F2] C) :
    shift e 0 M = M := by
  ext x
  simp
theorem shift_add (e : D →ₗ[F2] F2) (h k : C) (M : D →ₗ[F2] C) :
    shift e (h + k) M = shift e h (shift e k M) := by
  ext x
  simp only [shift_apply, smul_add]
  ac_rfl
theorem shift_preserves_slice (e : D →ₗ[F2] F2) (A : C →ₗ[F2] R)
    (Z : Submodule F2 D) (M₀ M : D →ₗ[F2] C)
    (heZ : ∀ w ∈ Z, e w = 0) (h : A.ker) (hM : InSlice A Z M₀ M) :
    InSlice A Z M₀ (shift e h M) := by
  constructor
  · ext x
    have hx := LinearMap.congr_fun hM.1 x
    have hh : A (h : C) = 0 := h.property
    simpa only [LinearMap.comp_apply, shift_apply, map_add, map_smul,
      hh, smul_zero, add_zero] using hx
  · intro w hw
    simp only [shift_apply, heZ w hw, zero_smul, add_zero]
    exact hM.2 w hw
theorem shift_preserves_target (e : D →ₗ[F2] F2) (z : D) (hz : e z = 0)
    (u h : C) (M : D →ₗ[F2] C) :
    shift e h M z + u = M z + u := by
  simp only [shift_apply, hz, zero_smul, add_zero]
theorem normalize (e : D →ₗ[F2] F2) (A : C →ₗ[F2] R)
    (Z : Submodule F2 D) (M₀ : D →ₗ[F2] C) (z : D) (u : C)
    (h : ∃ w ∈ Z, e (z + w) = 1) :
    ∃ z' : D, ∃ u' : C, e z' = 1 ∧
      ∀ M, InSlice A Z M₀ M → M z' + u' = M z + u := by
  obtain ⟨w, hw, he⟩ := h
  exact ⟨z + w, u + M₀ w, he, fun M hM => translate_target A Z M₀ M hM z w hw u⟩
end UniqueGamesTheorem.Inverse.AffineWitness
end
section
namespace UniqueGamesTheorem.Inverse.AffineWitness
variable {D C R ι : Type 0}
  [AddCommGroup D] [Module F2 D]
  [AddCommGroup C] [Module F2 C]
  [AddCommGroup R] [Module F2 R]
theorem columns_iff_span (q : ι → D) (t : ι → C)
    (M₀ M : D →ₗ[F2] C) (hM₀ : ∀ i, M₀ (q i) = t i) :
    (∀ i, M (q i) = t i) ↔
      ∀ w ∈ Submodule.span F2 (Set.range q), M w = M₀ w := by
  constructor
  · intro hM w hw
    apply LinearMap.eqOn_span (s := Set.range q) (x := w) ?_ hw
    rintro _ ⟨i, rfl⟩
    exact (hM i).trans (hM₀ i).symm
  · intro hM i
    exact (hM (q i) (Submodule.subset_span ⟨i, rfl⟩)).trans (hM₀ i)
theorem explicit_slice_iff (A : C →ₗ[F2] R) (S₀ : D →ₗ[F2] R)
    (q : ι → D) (t : ι → C) (M₀ M : D →ₗ[F2] C)
    (hrow : A.comp M₀ = S₀) (hcol : ∀ i, M₀ (q i) = t i) :
    (A.comp M = S₀ ∧ ∀ i, M (q i) = t i) ↔
      InSlice A (Submodule.span F2 (Set.range q)) M₀ M := by
  unfold InSlice
  rw [hrow, columns_iff_span q t M₀ M hcol]
end UniqueGamesTheorem.Inverse.AffineWitness
end
section
namespace UniqueGamesTheorem.Inverse
variable {H X Y : Type 0} [AddGroup H] [AddGroup Y]
theorem folded_action_injective
    (shift : H → X → X)
    (shift_zero : ∀ x, shift 0 x = x)
    (shift_add : ∀ h k x, shift (h + k) x = shift h (shift k x))
    (embed : H → Y) (embed_injective : Function.Injective embed)
    (F target : X → Y)
    (folded : ∀ h x, F (shift h x) = F x + embed h)
    (target_invariant : ∀ h x, target (shift h x) = target x) :
    Function.Injective
      (fun a : H × {x : X // F x = target x} => shift a.1 a.2.val) := by
  intro a b hab
  have htarget : target a.2.val = target b.2.val := by
    calc
      target a.2.val = target (shift a.1 a.2.val) :=
        (target_invariant a.1 a.2.val).symm
      _ = target (shift b.1 b.2.val) := congrArg target hab
      _ = target b.2.val := target_invariant b.1 b.2.val
  have hfold : F a.2.val + embed a.1 = F b.2.val + embed b.1 := by
    calc
      F a.2.val + embed a.1 = F (shift a.1 a.2.val) :=
        (folded a.1 a.2.val).symm
      _ = F (shift b.1 b.2.val) := congrArg F hab
      _ = F b.2.val + embed b.1 := folded b.1 b.2.val
  rw [a.2.property, b.2.property, htarget] at hfold
  have hh : a.1 = b.1 := embed_injective (add_left_cancel hfold)
  have hx : a.2.val = b.2.val := by
    have hshift : shift a.1 a.2.val = shift a.1 b.2.val := by
      simpa only [hh] using hab
    have hinverse := congrArg (shift (-a.1)) hshift
    simpa only [← shift_add, neg_add_cancel, shift_zero] using hinverse
  exact Prod.ext hh (Subtype.ext hx)
theorem folded_action_card_mul_agreement_le
    [Fintype H] [Fintype X] [DecidableEq Y]
    (shift : H → X → X)
    (shift_zero : ∀ x, shift 0 x = x)
    (shift_add : ∀ h k x, shift (h + k) x = shift h (shift k x))
    (embed : H → Y) (embed_injective : Function.Injective embed)
    (F target : X → Y)
    (folded : ∀ h x, F (shift h x) = F x + embed h)
    (target_invariant : ∀ h x, target (shift h x) = target x) :
    Fintype.card H * Fintype.card {x : X // F x = target x} ≤
      Fintype.card X := by
  simpa only [Fintype.card_prod] using
    Fintype.card_le_of_injective
      (fun a : H × {x : X // F x = target x} => shift a.1 a.2.val)
      (folded_action_injective shift shift_zero shift_add embed embed_injective
        F target folded target_invariant)
end UniqueGamesTheorem.Inverse
end
section
namespace UniqueGamesTheorem.Inverse
open scoped BigOperators
variable {X Y : Type 0}
theorem card_finset_subtype_eq_filter_card (s : Finset X)
    (p : X → Prop) [DecidablePred p] :
    Nat.card {x : s // p x.val} = (s.filter p).card := by
  classical
  let e : {x : s // p x.val} ≃ ↥(s.filter p) :=
    { toFun := fun x =>
        ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.property, x.property⟩⟩
      invFun := fun x =>
        ⟨⟨x.val, (Finset.mem_filter.mp x.property).1⟩,
          (Finset.mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_eq_finsetCard _)
theorem finset_expect_indicator_eq_card_ratio (s : Finset X)
    (p : X → Prop) [DecidablePred p] :
    s.expect (fun x => if p x then (1 : ℝ) else 0) =
      (Nat.card {x : s // p x.val} : ℝ) / (Nat.card s : ℝ) := by
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole,
    card_finset_subtype_eq_filter_card, Nat.card_eq_finsetCard]
theorem nat_card_subtype_equiv (e : X ≃ Y) (p : X → Prop) (q : Y → Prop)
    (h : ∀ x, p x ↔ q (e x)) :
    Nat.card {x : X // p x} = Nat.card {y : Y // q y} :=
  Nat.card_congr (e.subtypeEquiv h)
theorem finset_expect_indicator_eq_card_ratio_of_equiv (s : Finset X)
    (p : X → Prop) [DecidablePred p] (e : ↥s ≃ Y) (q : Y → Prop)
    (h : ∀ x : s, p x.val ↔ q (e x)) :
    s.expect (fun x => if p x then (1 : ℝ) else 0) =
      (Nat.card {y : Y // q y} : ℝ) / (Nat.card Y : ℝ) := by
  rw [finset_expect_indicator_eq_card_ratio,
    nat_card_subtype_equiv e (fun x => p x.val) q h, Nat.card_congr e]
end UniqueGamesTheorem.Inverse
end
section
namespace UniqueGamesTheorem.Inverse
theorem binary_kernel_finrank_lower {ℓ r : ℕ}
    (A : (Fin ℓ → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) :
    ℓ - r ≤ Module.finrank (ZMod 2) A.ker := by
  have hnull : Module.finrank (ZMod 2) A.range +
      Module.finrank (ZMod 2) A.ker = ℓ := by
    simpa only [Module.finrank_fin_fun] using A.finrank_range_add_finrank_ker
  have hrange : Module.finrank (ZMod 2) A.range ≤ r := by
    simpa only [Module.finrank_fin_fun] using A.range.finrank_le
  apply Nat.sub_le_iff_le_add.mpr
  calc
    ℓ = Module.finrank (ZMod 2) A.ker +
        Module.finrank (ZMod 2) A.range := hnull.symm.trans (Nat.add_comm _ _)
    _ ≤ Module.finrank (ZMod 2) A.ker + r :=
      Nat.add_le_add_left hrange _
theorem binary_kernel_card_lower {ℓ r : ℕ}
    (A : (Fin ℓ → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) :
    2 ^ (ℓ - r) ≤ Nat.card A.ker := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  exact Nat.pow_le_pow_right (by decide) (binary_kernel_finrank_lower A)
end UniqueGamesTheorem.Inverse
end
end OAI
end
-- [MOD 100] OAI.Computability.UniqueGames.Decoding.DimensionSelection
section
namespace OAI
section
namespace UniqueGamesTheorem.Decoder.DimensionSelection
noncomputable section
end
end UniqueGamesTheorem.Decoder.DimensionSelection
end
end OAI
end
-- [MOD 101] OAI.Computability.UniqueGames.Inverse.RowErasureConcentration
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.RowErasure
open scoped BigOperators Classical
noncomputable section
end
end UniqueGamesTheorem.Inverse.RowErasure
end
end OAI
end
-- [MOD 102] OAI.Computability.UniqueGames.Inverse.RowErasureTail
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.RowErasure
open scoped BigOperators Classical
noncomputable section
end
end UniqueGamesTheorem.Inverse.RowErasure
end
end OAI
end
-- [MOD 103] OAI.Computability.UniqueGames.Inverse.AffineWitnessNormalizationLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.AffineWitness
variable {D C R : Type 0}
  [AddCommGroup D] [Module F2 D]
  [AddCommGroup C] [Module F2 C]
  [AddCommGroup R] [Module F2 R]
public abbrev Slice (A : C →ₗ[F2] R) (Z : Submodule F2 D) (M₀ : D →ₗ[F2] C) :=
  {M : D →ₗ[F2] C // InSlice A Z M₀ M}
public def sliceShift (e : D →ₗ[F2] F2) (A : C →ₗ[F2] R)
    (Z : Submodule F2 D) (M₀ : D →ₗ[F2] C)
    (heZ : ∀ w ∈ Z, e w = 0) (h : A.ker) (M : Slice A Z M₀) :
    Slice A Z M₀ :=
  ⟨shift e h M, shift_preserves_slice e A Z M₀ M heZ h M.property⟩
theorem sliceShift_zero (e : D →ₗ[F2] F2) (A : C →ₗ[F2] R)
    (Z : Submodule F2 D) (M₀ : D →ₗ[F2] C)
    (heZ : ∀ w ∈ Z, e w = 0) (M : Slice A Z M₀) :
    sliceShift e A Z M₀ heZ 0 M = M := by
  apply Subtype.ext
  exact shift_zero e M.val
theorem sliceShift_add (e : D →ₗ[F2] F2) (A : C →ₗ[F2] R)
    (Z : Submodule F2 D) (M₀ : D →ₗ[F2] C)
    (heZ : ∀ w ∈ Z, e w = 0) (h k : A.ker) (M : Slice A Z M₀) :
    sliceShift e A Z M₀ heZ (h + k) M =
      sliceShift e A Z M₀ heZ h (sliceShift e A Z M₀ heZ k M) := by
  apply Subtype.ext
  exact shift_add e (h : C) (k : C) M.val
theorem agreement_count_le [Finite D] [Finite C]
    (e : D →ₗ[F2] F2) (A : C →ₗ[F2] R)
    (Z : Submodule F2 D) (M₀ : D →ₗ[F2] C) (z : D) (u : C)
    (F : (D →ₗ[F2] C) → C)
    (hfold : ∀ (h : A.ker) M, F (shift e h M) = F M + h)
    (hno : ¬ ∃ w ∈ Z, e (z + w) = 1) :
    Nat.card A.ker * Nat.card {M : Slice A Z M₀ // F M = M.val z + u} ≤
      Nat.card (Slice A Z M₀) := by
  classical
  let : Fintype D := Fintype.ofFinite D
  let : Fintype C := Fintype.ofFinite C
  let : Fintype (D →ₗ[F2] C) := Fintype.ofInjective DFunLike.coe DFunLike.coe_injective
  obtain ⟨hz, heZ⟩ := no_affine_representative e Z z hno
  have hcount := folded_action_card_mul_agreement_le
    (sliceShift e A Z M₀ heZ)
    (sliceShift_zero e A Z M₀ heZ)
    (sliceShift_add e A Z M₀ heZ)
    (fun h : A.ker => (h : C)) Subtype.val_injective
    (fun M : Slice A Z M₀ => F M)
    (fun M : Slice A Z M₀ => M.val z + u)
    (fun h M => hfold h M)
    (fun h M => shift_preserves_target e z hz u h M)
  simpa only [Nat.card_eq_fintype_card] using hcount
theorem normalize_of_good_count [Finite D] [Finite C]
    (e : D →ₗ[F2] F2) (A : C →ₗ[F2] R)
    (Z : Submodule F2 D) (M₀ : D →ₗ[F2] C) (z : D) (u : C)
    (F : (D →ₗ[F2] C) → C)
    (hfold : ∀ (h : A.ker) M, F (shift e h M) = F M + h)
    (hgood : Nat.card (Slice A Z M₀) <
      Nat.card A.ker * Nat.card {M : Slice A Z M₀ // F M = M.val z + u}) :
    ∃ z' : D, ∃ u' : C, e z' = 1 ∧
      ∀ M, InSlice A Z M₀ M → M z' + u' = M z + u := by
  apply normalize e A Z M₀ z u
  by_contra hno
  exact (not_lt_of_ge (agreement_count_le e A Z M₀ z u F hfold hno)) hgood
end UniqueGamesTheorem.Inverse.AffineWitness
end
section
namespace UniqueGamesTheorem.Inverse.AffineWitness
variable {D C R : Type 0}
  [AddCommGroup D] [Module F2 D]
  [AddCommGroup C] [Module F2 C]
  [AddCommGroup R] [Module F2 R]
theorem normalize_of_density [Finite D] [Finite C]
    (e : D →ₗ[F2] F2) (A : C →ₗ[F2] R)
    (Z : Submodule F2 D) (M₀ : D →ₗ[F2] C) (z : D) (u : C)
    (F : (D →ₗ[F2] C) → C)
    (hfold : ∀ (h : A.ker) M, F (shift e h M) = F M + h)
    (η : ℝ)
    (hgood : η ≤
      (Nat.card {M : Slice A Z M₀ // F M = M.val z + u} : ℝ) /
        (Nat.card (Slice A Z M₀) : ℝ))
    (hsize : 1 < η * (Nat.card A.ker : ℝ)) :
    ∃ z' : D, ∃ u' : C, e z' = 1 ∧
      ∀ M, InSlice A Z M₀ M → M z' + u' = M z + u := by
  classical
  let : Fintype D := Fintype.ofFinite D
  let : Fintype C := Fintype.ofFinite C
  let : Fintype (D →ₗ[F2] C) := Fintype.ofInjective DFunLike.coe DFunLike.coe_injective
  let : Nonempty (Slice A Z M₀) := ⟨⟨M₀, rfl, fun _ _ => rfl⟩⟩
  have hpos : (0 : ℝ) < (Nat.card (Slice A Z M₀) : ℝ) := by
    exact_mod_cast Nat.card_pos (α := Slice A Z M₀)
  have hmass := (le_div_iff₀ hpos).mp hgood
  have hmul := mul_le_mul_of_nonneg_right hmass
    (Nat.cast_nonneg (α := ℝ) (Nat.card A.ker))
  have hstrict := mul_lt_mul_of_pos_right hsize hpos
  apply normalize_of_good_count e A Z M₀ z u F hfold
  have hreal : (Nat.card (Slice A Z M₀) : ℝ) <
      (Nat.card A.ker : ℝ) *
        (Nat.card {M : Slice A Z M₀ // F M = M.val z + u} : ℝ) := by
    nlinarith only [hmul, hstrict]
  exact_mod_cast hreal
end UniqueGamesTheorem.Inverse.AffineWitness
end
section
namespace UniqueGamesTheorem.Inverse.AffineWitness
theorem first_bit_witness {m ℓ r : ℕ}
    (e : (Fin m → F2) →ₗ[F2] F2)
    (A : (Fin ℓ → F2) →ₗ[F2] (Fin r → F2))
    (Z : Submodule F2 (Fin m → F2))
    (M₀ : (Fin m → F2) →ₗ[F2] (Fin ℓ → F2))
    (z : Fin m → F2) (u : Fin ℓ → F2)
    (F : ((Fin m → F2) →ₗ[F2] (Fin ℓ → F2)) → (Fin ℓ → F2))
    (hfold : ∀ (h : A.ker) M, F (shift e h M) = F M + h)
    (α : ℝ) (hα : 0 < α)
    (hgood : α / 2 ≤
      (Nat.card {M : Slice A Z M₀ // F M = M.val z + u} : ℝ) /
        (Nat.card (Slice A Z M₀) : ℝ))
    (hsmall : 1 / (2 : ℝ) ^ (ℓ - r) < α / 8) :
    ∃ z' : Fin m → F2, ∃ u' : Fin ℓ → F2, e z' = 1 ∧
      ∀ M, InSlice A Z M₀ M → M z' + u' = M z + u := by
  have hpow : (0 : ℝ) < 2 ^ (ℓ - r) := pow_pos (by norm_num) _
  have hsep := (div_lt_iff₀ hpow).mp hsmall
  have hk : (2 : ℝ) ^ (ℓ - r) ≤ (Nat.card A.ker : ℝ) := by
    exact_mod_cast binary_kernel_card_lower A
  have hscale := mul_le_mul_of_nonneg_left hk hα.le
  have hsize : 1 < (α / 2) * (Nat.card A.ker : ℝ) := by
    nlinarith only [hsep, hscale]
  exact normalize_of_density e A Z M₀ z u F hfold (α / 2) hgood hsize
end UniqueGamesTheorem.Inverse.AffineWitness
end
end OAI
end
-- [MOD 104] OAI.Computability.UniqueGames.Inverse.KMSAffineRestrictionComplementLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.KMSAffineRestrictionComplement
variable {K E F : Type 0} [DivisionRing K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup F] [Module K F]
end UniqueGamesTheorem.Inverse.KMSAffineRestrictionComplement
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticFunctionalSplit
variable {K F : Type 0} [Field K] [AddCommGroup F] [Module K F]
public def splitEquiv (a : F →ₗ[K] K) (t : F) (ht : a t = 1) :
    F ≃ₗ[K] (a.ker × K) where
  toFun x := (⟨x - a x • t, by simp [LinearMap.mem_ker, ht]⟩, a x)
  invFun p := (p.1 : F) + p.2 • t
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change x + y - a (x + y) • t = (x - a x • t) + (y - a y • t)
      rw [map_add, add_smul]
      abel
    · exact a.map_add x y
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      change c • x - a (c • x) • t = c • (x - a x • t)
      simp [smul_sub, smul_smul]
    · exact a.map_smul c x
  left_inv x := by
    change x - a x • t + a x • t = x
    exact sub_add_cancel _ _
  right_inv p := by
    have hp : a (p.1 : F) = 0 := p.1.property
    apply Prod.ext
    · apply Subtype.ext
      change (p.1 : F) + p.2 • t - a ((p.1 : F) + p.2 • t) • t = p.1
      simp [hp, ht]
    · change a ((p.1 : F) + p.2 • t) = p.2
      simp [hp, ht]
end UniqueGamesTheorem.Inverse.KMSAnalyticFunctionalSplit
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting
noncomputable section
public abbrev F2 := ZMod 2
variable {I F K : Type 0}
  [AddCommGroup I] [Module F2 I]
  [AddCommGroup F] [Module F2 F]
  [AddCommGroup K] [Module F2 K]
public structure CompatibleSplitting (π : I →ₗ[F2] K) (A : F →ₗ[F2] K) where
  functional : K →ₗ[F2] F2
  targetVector : K
  functional_targetVector : functional targetVector = 1
  leftVector : I
  leftVector_image : π leftVector = targetVector
  rightVector : F
  rightVector_image : A rightVector = targetVector
  left_surjective : Function.Surjective π
  right_surjective : Function.Surjective A
namespace CompatibleSplitting
variable {π : I →ₗ[F2] K} {A : F →ₗ[F2] K}
public abbrev K0 (s : CompatibleSplitting π A) := s.functional.ker
public abbrev J (s : CompatibleSplitting π A) := (s.functional.comp π).ker
public abbrev B (s : CompatibleSplitting π A) := (s.functional.comp A).ker
public def targetEquiv (s : CompatibleSplitting π A) : K ≃ₗ[F2] (s.K0 × F2) :=
  KMSAnalyticFunctionalSplit.splitEquiv s.functional s.targetVector
    s.functional_targetVector
public def leftEquiv (s : CompatibleSplitting π A) : I ≃ₗ[F2] (s.J × F2) :=
  KMSAnalyticFunctionalSplit.splitEquiv (s.functional.comp π) s.leftVector
    (by change s.functional (π s.leftVector) = 1
        rw [s.leftVector_image, s.functional_targetVector])
public def rightEquiv (s : CompatibleSplitting π A) : F ≃ₗ[F2] (s.B × F2) :=
  KMSAnalyticFunctionalSplit.splitEquiv (s.functional.comp A) s.rightVector
    (by change s.functional (A s.rightVector) = 1
        rw [s.rightVector_image, s.functional_targetVector])
public def leftMap (s : CompatibleSplitting π A) : s.J →ₗ[F2] s.K0 :=
  (π.comp (s.functional.comp π).ker.subtype).codRestrict s.functional.ker
    (fun x => x.property)
public def rightMap (s : CompatibleSplitting π A) : s.B →ₗ[F2] s.K0 :=
  (A.comp (s.functional.comp A).ker.subtype).codRestrict s.functional.ker
    (fun x => x.property)
@[simp] theorem leftMap_apply_val (s : CompatibleSplitting π A) (x : s.J) :
    (s.leftMap x : K) = π x := rfl
@[simp] theorem rightMap_apply_val (s : CompatibleSplitting π A) (x : s.B) :
    (s.rightMap x : K) = A x := rfl
@[simp] theorem leftEquiv_symm_apply (s : CompatibleSplitting π A) (x : s.J × F2) :
    s.leftEquiv.symm x = (x.1 : I) + x.2 • s.leftVector := rfl
@[simp] theorem rightEquiv_symm_apply (s : CompatibleSplitting π A) (x : s.B × F2) :
    s.rightEquiv.symm x = (x.1 : F) + x.2 • s.rightVector := rfl
@[simp] theorem targetEquiv_symm_apply (s : CompatibleSplitting π A) (x : s.K0 × F2) :
    s.targetEquiv.symm x = (x.1 : K) + x.2 • s.targetVector := rfl
end CompatibleSplitting
theorem exists_compatibleSplitting [FiniteDimensional F2 K]
    (π : I →ₗ[F2] K) (A : F →ₗ[F2] K)
    (hπ : Function.Surjective π) (hA : Function.Surjective A)
    (hdim : 0 < Module.finrank F2 K) : Nonempty (CompatibleSplitting π A) := by
  classical
  let b := Module.finBasis F2 K
  let j : Fin (Module.finrank F2 K) := ⟨0, hdim⟩
  obtain ⟨i, hi⟩ := hπ (b j)
  obtain ⟨f, hf⟩ := hA (b j)
  refine ⟨⟨b.coord j, b j, ?_, i, hi, f, hf, hπ, hA⟩⟩
  simp
public def chooseSplit [FiniteDimensional F2 K]
    (π : I →ₗ[F2] K) (A : F →ₗ[F2] K)
    (hπ : Function.Surjective π) (hA : Function.Surjective A)
    (hdim : 0 < Module.finrank F2 K) : CompatibleSplitting π A :=
  Classical.choice (exists_compatibleSplitting π A hπ hA hdim)
end
end UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridCoordinates
variable {R A W D B C : Type 0} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]
  [AddCommGroup D] [Module R D] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
public def compressBlock (S : (B × C) →ₗ[R] (A × (W × D))) : B →ₗ[R] (W × D) :=
  (LinearMap.snd R A (W × D)).comp (S.comp (LinearMap.inl R B C))
@[simp] theorem compressBlock_apply
    (S : (B × C) →ₗ[R] (A × (W × D))) (b : B) :
    compressBlock S b = (S (b, 0)).2 := rfl
public structure Coordinates (z : B →ₗ[R] W) where
  alpha : (B × C) →ₗ[R] A
  psi : (B × C) →ₗ[R] W
  psi_left : psi.comp (LinearMap.inl R B C) = z
  v : C →ₗ[R] D
theorem Coordinates.ext {z : B →ₗ[R] W} {p q : Coordinates (A := A) (D := D)
    (C := C) z} (ha : p.alpha = q.alpha) (hp : p.psi = q.psi) (hv : p.v = q.v) : p = q := by
  cases p
  cases q
  cases ha
  cases hp
  cases hv
  rfl
public def assemble {z : B →ₗ[R] W} (p : Coordinates (A := A) (D := D) (C := C) z) :
    (B × C) →ₗ[R] (A × (W × D)) :=
  p.alpha.prod (p.psi.prod (p.v.comp (LinearMap.snd R B C)))
@[simp] theorem assemble_apply {z : B →ₗ[R] W}
    (p : Coordinates (A := A) (D := D) (C := C) z) (x : B × C) :
    assemble p x = (p.alpha x, p.psi x, p.v x.2) := rfl
@[simp] theorem compressBlock_assemble {z : B →ₗ[R] W}
    (p : Coordinates (A := A) (D := D) (C := C) z) :
    compressBlock (assemble p) = z.prod (0 : B →ₗ[R] D) := by
  apply LinearMap.ext
  intro b
  have hp : p.psi (b, 0) = z b :=
    congrArg (fun L : (B →ₗ[R] W) => L b) p.psi_left
  simp [compressBlock, assemble, hp]
public def extract (z : B →ₗ[R] W)
    (S : {S : (B × C) →ₗ[R] (A × (W × D)) //
      compressBlock S = z.prod (0 : B →ₗ[R] D)}) :
    Coordinates (A := A) (D := D) (C := C) z where
  alpha := (LinearMap.fst R A (W × D)).comp S.val
  psi := (LinearMap.fst R W D).comp ((LinearMap.snd R A (W × D)).comp S.val)
  psi_left := by
    apply LinearMap.ext
    intro b
    exact congrArg (fun L : B →ₗ[R] (W × D) => (L b).1) S.property
  v := (LinearMap.snd R W D).comp
    ((LinearMap.snd R A (W × D)).comp (S.val.comp (LinearMap.inr R B C)))
@[simp] theorem assemble_extract (z : B →ₗ[R] W)
    (S : {S : (B × C) →ₗ[R] (A × (W × D)) //
      compressBlock S = z.prod (0 : B →ₗ[R] D)}) :
    assemble (extract z S) = S.val := by
  apply LinearMap.ext
  rintro ⟨b, c⟩
  have hzero : (S.val (b, 0)).2.2 = 0 :=
    congrArg (fun L : B →ₗ[R] (W × D) => (L b).2) S.property
  have hlast : (S.val (b, c)).2.2 = (S.val (0, c)).2.2 := by
    calc
      _ = (S.val ((b, 0) + (0, c))).2.2 := by simp
      _ = (S.val (b, 0)).2.2 + (S.val (0, c)).2.2 := by rw [map_add]; rfl
      _ = _ := by rw [hzero, zero_add]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · exact hlast.symm
@[simp] theorem extract_assemble {z : B →ₗ[R] W}
    (p : Coordinates (A := A) (D := D) (C := C) z) :
    extract z ⟨assemble p, compressBlock_assemble p⟩ = p := by
  apply Coordinates.ext
  · apply LinearMap.ext
    intro x
    rfl
  · apply LinearMap.ext
    intro x
    rfl
  · apply LinearMap.ext
    intro c
    rfl
public def compressedFiberEquiv (z : B →ₗ[R] W) :
    {S : (B × C) →ₗ[R] (A × (W × D)) //
      compressBlock S = z.prod (0 : B →ₗ[R] D)} ≃
      Coordinates (A := A) (D := D) (C := C) z where
  toFun := extract z
  invFun p := ⟨assemble p, compressBlock_assemble p⟩
  left_inv S := Subtype.ext (assemble_extract z S)
  right_inv := extract_assemble
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridCoordinates
end
end OAI
end
-- [MOD 105] OAI.Computability.UniqueGames.Inverse.KMSAnalyticHybridCoordinatesConditions
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridCoordinates
variable {R A W D B C : Type 0} [Field R]
  [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]
  [AddCommGroup D] [Module R D] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
open UniqueGamesTheorem.Appendix
theorem psi_split {z : B →ₗ[R] W}
    (p : Coordinates (A := A) (D := D) (C := C) z) (b : B) (c : C) :
    p.psi (b, c) = z b + p.psi (0, c) := by
  have hleft : p.psi (b, 0) = z b :=
    congrArg (fun L : B →ₗ[R] W => L b) p.psi_left
  calc
    p.psi (b, c) = p.psi ((b, 0) + (0, c)) := by simp
    _ = p.psi (b, 0) + p.psi (0, c) := p.psi.map_add _ _
    _ = z b + p.psi (0, c) := by rw [hleft]
theorem hybrid_assemble_iff {z : B →ₗ[R] W}
    (p : Coordinates (A := A) (D := D) (C := C) z)
    (hz : Function.Surjective z) :
    LinearIdentities.Hybrid (assemble p)
        (LinearMap.range (LinearMap.inl R A (W × D)))
        (LinearMap.range (LinearMap.inl R B C)) ↔
      Function.Injective p.v ∧
        Function.Surjective (p.alpha.prod (p.psi.prod (LinearMap.snd R B C))) := by
  constructor
  · intro h
    have hzero : ∀ c : C, p.v c = 0 → c = 0 := by
      intro c hc
      obtain ⟨b, hb⟩ := hz (-p.psi (0, c))
      have hpsi : p.psi (b, c) = 0 := by
        rw [psi_split, hb, neg_add_cancel]
      have hmem : (b, c) ∈ LinearMap.range (LinearMap.inl R B C) := by
        apply h.2
        change assemble p (b, c) ∈ LinearMap.range (LinearMap.inl R A (W × D))
        refine ⟨p.alpha (b, c), ?_⟩
        change (p.alpha (b, c), (0, 0)) = (p.alpha (b, c), p.psi (b, c), p.v c)
        rw [hpsi, hc]
      obtain ⟨b', hb'⟩ := hmem
      exact (congrArg (fun x : B × C => x.2) hb').symm
    refine ⟨?_, ?_⟩
    · intro c d hcd
      apply sub_eq_zero.mp
      apply hzero
      rw [map_sub, hcd, sub_self]
    · rintro ⟨a, w, c⟩
      obtain ⟨b, hb⟩ := hz (w - p.psi (0, c))
      have hpsi : p.psi (b, c) = w := by
        rw [psi_split, hb, sub_add_cancel]
      have hmem : (a - p.alpha (b, c), (0, 0)) ∈ LinearMap.range (assemble p) := by
        apply h.1
        exact ⟨a - p.alpha (b, c), rfl⟩
      obtain ⟨x, hx⟩ := hmem
      have hxa : p.alpha x = a - p.alpha (b, c) :=
        congrArg (fun y : A × (W × D) => y.1) hx
      have hxw : p.psi x = 0 :=
        congrArg (fun y : A × (W × D) => y.2.1) hx
      have hxd : p.v x.2 = 0 :=
        congrArg (fun y : A × (W × D) => y.2.2) hx
      have hxc : x.2 = 0 := hzero _ hxd
      refine ⟨x + (b, c), ?_⟩
      change (p.alpha (x + (b, c)), p.psi (x + (b, c)), (x + (b, c)).2) =
        (a, w, c)
      apply Prod.ext
      · rw [map_add, hxa, sub_add_cancel]
      · apply Prod.ext
        · change p.psi (x + (b, c)) = w
          rw [map_add, hxw, zero_add, hpsi]
        · change x.2 + c = c
          rw [hxc, zero_add]
  · rintro ⟨hv, htheta⟩
    constructor
    · rintro y ⟨a, rfl⟩
      obtain ⟨x, hx⟩ := htheta (a, 0, 0)
      change (p.alpha x, p.psi x, x.2) = (a, 0, 0) at hx
      have hxa : p.alpha x = a := congrArg (fun y : A × (W × C) => y.1) hx
      have hxw : p.psi x = 0 := congrArg (fun y : A × (W × C) => y.2.1) hx
      have hxc : x.2 = 0 := congrArg (fun y : A × (W × C) => y.2.2) hx
      refine ⟨x, ?_⟩
      change (p.alpha x, p.psi x, p.v x.2) = (a, 0, 0)
      rw [hxa, hxw, hxc, map_zero]
    · intro x hx
      change assemble p x ∈ LinearMap.range (LinearMap.inl R A (W × D)) at hx
      obtain ⟨a, ha⟩ := hx
      have hxd : p.v x.2 = 0 :=
        (congrArg (fun y : A × (W × D) => y.2.2) ha).symm
      have hxc : x.2 = 0 := hv (by simpa only [map_zero] using hxd)
      exact ⟨x.1, Prod.ext rfl hxc.symm⟩
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridCoordinates
end
end OAI
end
-- [MOD 106] OAI.Computability.UniqueGames.Inverse.KMSAnalyticHybridCoordinatesRankLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridCoordinates
variable {R A W D B C : Type 0} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]
  [AddCommGroup D] [Module R D] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
public def fullCoordinates {z : B →ₗ[R] W}
    (p : Coordinates (A := A) (D := D) (C := C) z) :
    (B × C) →ₗ[R] (A × (W × C)) :=
  p.alpha.prod (p.psi.prod (LinearMap.snd R B C))
public def embedLast (v : C →ₗ[R] D) : (A × (W × C)) →ₗ[R] (A × (W × D)) :=
  (LinearMap.id : A →ₗ[R] A).prodMap ((LinearMap.id : W →ₗ[R] W).prodMap v)
@[simp] theorem embedLast_apply (v : C →ₗ[R] D) (x : A × (W × C)) :
    embedLast v x = (x.1, x.2.1, v x.2.2) := rfl
theorem embedLast_injective (v : C →ₗ[R] D) (hv : Function.Injective v) :
    Function.Injective (embedLast (A := A) (W := W) v) := by
  intro x y h
  apply Prod.ext
  · exact congrArg (fun u : A × (W × D) => u.1) h
  · apply Prod.ext
    · exact congrArg (fun u : A × (W × D) => u.2.1) h
    · apply hv
      exact congrArg (fun u : A × (W × D) => u.2.2) h
theorem assemble_eq_embedLast_comp {z : B →ₗ[R] W}
    (p : Coordinates (A := A) (D := D) (C := C) z) :
    assemble p = (embedLast p.v).comp (fullCoordinates p) := by
  apply LinearMap.ext
  intro x
  rfl
theorem range_assemble_of_fullCoordinates_surjective {z : B →ₗ[R] W}
    (p : Coordinates (A := A) (D := D) (C := C) z)
    (hp : Function.Surjective (fullCoordinates p)) :
    (assemble p).range = (embedLast (A := A) (W := W) p.v).range := by
  rw [assemble_eq_embedLast_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr hp, Submodule.map_top]
theorem finrank_assemble {z : B →ₗ[R] W}
    (p : Coordinates (A := A) (D := D) (C := C) z)
    (hv : Function.Injective p.v) (hp : Function.Surjective (fullCoordinates p)) :
    Module.finrank R (assemble p).range = Module.finrank R (A × (W × C)) := by
  rw [range_assemble_of_fullCoordinates_surjective p hp]
  exact LinearMap.finrank_range_of_inj (embedLast_injective p.v hv)
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridCoordinates
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridCoordinates
variable {R A W D B C : Type 0} [Field R]
  [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]
  [AddCommGroup D] [Module R D] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
open UniqueGamesTheorem.Appendix
public def hybridFiberEquiv (z : B →ₗ[R] W) (hz : Function.Surjective z) :
    {S : (B × C) →ₗ[R] (A × (W × D)) //
      compressBlock S = z.prod (0 : B →ₗ[R] D) ∧
        LinearIdentities.Hybrid S
          (LinearMap.range (LinearMap.inl R A (W × D)))
          (LinearMap.range (LinearMap.inl R B C))} ≃
      {p : Coordinates (A := A) (D := D) (C := C) z //
        Function.Injective p.v ∧ Function.Surjective (fullCoordinates p)} where
  toFun S := ⟨extract z ⟨S.val, S.property.1⟩, by
    apply (hybrid_assemble_iff _ hz).mp
    rw [assemble_extract]
    exact S.property.2⟩
  invFun p := ⟨assemble p.val, compressBlock_assemble p.val,
    (hybrid_assemble_iff p.val hz).mpr p.property⟩
  left_inv S := by
    apply Subtype.ext
    exact assemble_extract z ⟨S.val, S.property.1⟩
  right_inv p := by
    apply Subtype.ext
    exact extract_assemble p.val
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridCoordinates
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
noncomputable section
open scoped BigOperators Classical
end
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
section
noncomputable section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
open scoped BigOperators Classical
variable {R B U : Type 0} [Ring R]
  [AddCommGroup B] [Module R B] [AddCommGroup U] [Module R U]
theorem range_subtype_comp_of_surjective (W : Submodule R U)
    (z : B →ₗ[R] W) (hz : Function.Surjective z) :
    (W.subtype.comp z).range = W := by
  ext u
  constructor
  · rintro ⟨b, rfl⟩
    exact (z b).property
  · intro hu
    obtain ⟨b, hb⟩ := hz ⟨u, hu⟩
    exact ⟨b, congrArg Subtype.val hb⟩
public def fixedImageEquivSurjection (W : Submodule R U) :
    {z : B →ₗ[R] U // z.range = W} ≃
      {z : B →ₗ[R] W // Function.Surjective z} where
  toFun z := ⟨z.val.codRestrict W (fun b => z.property.le (LinearMap.mem_range_self z.val b)), by
    intro w
    have hw : w.val ∈ z.val.range := z.property.symm ▸ w.property
    obtain ⟨b, hb⟩ := hw
    exact ⟨b, Subtype.ext hb⟩⟩
  invFun z := ⟨W.subtype.comp z.val, range_subtype_comp_of_surjective W z.val z.property⟩
  left_inv z := by
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    rfl
  right_inv z := by
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    rfl
@[simp] theorem fixedImageEquivSurjection_symm_val (W : Submodule R U)
    (z : {z : B →ₗ[R] W // Function.Surjective z}) :
    ((fixedImageEquivSurjection W).symm z).val = W.subtype.comp z.val := rfl
@[simp] theorem fixedImageEquivSurjection_apply_coe (W : Submodule R U)
    (z : {z : B →ₗ[R] U // z.range = W}) (b : B) :
    ((fixedImageEquivSurjection W z).val b : U) = z.val b := rfl
public abbrev ImageRankFrequency (q : ℕ) :=
  {z : B →ₗ[R] U // Module.finrank R z.range = q}
public abbrev RankImage (R U : Type 0) [Ring R] [AddCommGroup U] [Module R U] (q : ℕ) :=
  {W : Submodule R U // Module.finrank R W = q}
public def frequencyImage (q : ℕ) (z : ImageRankFrequency (R := R) (B := B) (U := U) q) :
    RankImage R U q := ⟨z.val.range, z.property⟩
public def frequencyImageFiberEquiv (q : ℕ) (W : RankImage R U q) :
    {z : ImageRankFrequency (R := R) (B := B) (U := U) q // frequencyImage q z = W} ≃
      {z : B →ₗ[R] U // z.range = W.val} where
  toFun z := ⟨z.val.val, congrArg Subtype.val z.property⟩
  invFun z := ⟨⟨z.val, by rw [z.property]; exact W.property⟩, Subtype.ext z.property⟩
  left_inv z := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv z := by apply Subtype.ext; rfl
public def rankFrequencyImageEquiv (q : ℕ) :
    ImageRankFrequency (R := R) (B := B) (U := U) q ≃
      Σ W : RankImage R U q, {z : B →ₗ[R] W.val // Function.Surjective z} :=
  (Equiv.sigmaFiberEquiv (frequencyImage (R := R) (B := B) (U := U) q)).symm.trans
    (Equiv.sigmaCongrRight fun W =>
      (frequencyImageFiberEquiv q W).trans (fixedImageEquivSurjection W.val))
@[simp] theorem rankFrequencyImageEquiv_symm_val (q : ℕ)
    (p : Σ W : RankImage R U q, {z : B →ₗ[R] W.val // Function.Surjective z}) :
    ((rankFrequencyImageEquiv q).symm p).val = p.1.val.subtype.comp p.2.val := rfl
section Sums
variable [Fintype (B →ₗ[R] U)] [Fintype (Submodule R U)]
  [∀ W : Submodule R U, Fintype (B →ₗ[R] W)]
end Sums
section ImageCoordinates
variable {K V : Type 0} [Field K] [AddCommGroup V] [Module K V]
public def imageCoordinates (W D : Submodule K V) (h : IsCompl W D) : V ≃ₗ[K] (W × D) :=
  (Submodule.prodEquivOfIsCompl W D h).symm
end ImageCoordinates
end UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy
end
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalyticKernelCount
noncomputable section
variable {R E F : Type 0} [Ring R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
theorem ker_comp_mkQ (K : Submodule R F) (J : (F ⧸ K) →ₗ[R] E)
    (hJ : Function.Injective J) : (J.comp K.mkQ).ker = K := by
  rw [LinearMap.ker_comp_of_ker_eq_bot K.mkQ (LinearMap.ker_eq_bot.mpr hJ),
    Submodule.ker_mkQ]
public def fixedKernelEquivQuotientInjection (K : Submodule R F) :
    {S : F →ₗ[R] E // S.ker = K} ≃
      {J : (F ⧸ K) →ₗ[R] E // Function.Injective J} where
  toFun S := ⟨K.liftQ S.val S.property.symm.le,
    LinearMap.ker_eq_bot.mp (K.ker_liftQ_eq_bot S.val _ S.property.le)⟩
  invFun J := ⟨J.val.comp K.mkQ, ker_comp_mkQ K J.val J.property⟩
  left_inv S := by
    apply Subtype.ext
    exact K.liftQ_mkQ S.val _
  right_inv J := by
    apply Subtype.ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := K.mkQ_surjective q
    rfl
@[simp]
theorem fixedKernelEquiv_apply_mkQ (K : Submodule R F)
    (S : {S : F →ₗ[R] E // S.ker = K}) (x : F) :
    (fixedKernelEquivQuotientInjection K S).val (K.mkQ x) = S.val x := rfl
@[simp]
theorem fixedKernelEquiv_symm_apply (K : Submodule R F)
    (J : {J : (F ⧸ K) →ₗ[R] E // Function.Injective J}) :
    ((fixedKernelEquivQuotientInjection K).symm J).val = J.val.comp K.mkQ := rfl
theorem range_forward (K : Submodule R F)
    (S : {S : F →ₗ[R] E // S.ker = K}) :
    (fixedKernelEquivQuotientInjection K S).val.range = S.val.range :=
  K.range_liftQ S.val _
theorem fixedKernel_finrank_eq_quotient (K : Submodule R F)
    (S : {S : F →ₗ[R] E // S.ker = K}) :
    Module.finrank R S.val.range = Module.finrank R (F ⧸ K) := by
  rw [← range_forward K S]
  exact LinearMap.finrank_range_of_inj (fixedKernelEquivQuotientInjection K S).property
theorem range_comp_mkQ (K : Submodule R F) (J : (F ⧸ K) →ₗ[R] E) :
    (J.comp K.mkQ).range = J.range := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨K.mkQ x, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := K.mkQ_surjective q
    exact ⟨x, rfl⟩
theorem quotientInjection_comp_finrank (K : Submodule R F)
    (J : (F ⧸ K) →ₗ[R] E) (hJ : Function.Injective J) :
    Module.finrank R (J.comp K.mkQ).range = Module.finrank R (F ⧸ K) := by
  rw [range_comp_mkQ]
  exact LinearMap.finrank_range_of_inj hJ
end
end UniqueGamesTheorem.Inverse.KMSAnalyticKernelCount
end
section
namespace UniqueGamesTheorem.Inverse.KMSAnalytic
end UniqueGamesTheorem.Inverse.KMSAnalytic
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparison
noncomputable section
open scoped BigOperators Classical
variable {Ω : Type 0} [Fintype Ω]
end
end UniqueGamesTheorem.Inverse.KMSBasisComparison
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparison
variable {E F : Type 0}
  [AddCommGroup E] [Module (ZMod 2) E]
  [AddCommGroup F] [Module (ZMod 2) F]
theorem binary_functional_eq_of_ker_eq
    {a b : E →ₗ[ZMod 2] ZMod 2} (h : a.ker = b.ker) : a = b := by
  have scalar_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  apply LinearMap.ext
  intro x
  have hzero : a x = 0 ↔ b x = 0 := by
    change x ∈ a.ker ↔ x ∈ b.ker
    rw [h]
  rcases scalar_cases (a x) with ha | ha
  · exact ha.trans (hzero.mp ha).symm
  · rcases scalar_cases (b x) with hb | hb
    · exact False.elim (zero_ne_one ((hzero.mpr hb).symm.trans ha))
    · exact ha.trans hb.symm
theorem binary_functional_eq_of_map_ker_eq
    (X : E →ₗ[ZMod 2] F) (hX : Function.Injective X)
    {a b : E →ₗ[ZMod 2] ZMod 2}
    (h : a.ker.map X = b.ker.map X) : a = b := by
  exact binary_functional_eq_of_ker_eq (Submodule.map_injective_of_injective hX h)
end UniqueGamesTheorem.Inverse.KMSBasisComparison
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom
noncomputable section
open scoped Classical
variable {K V : Type 0} [Field K] [AddCommGroup V] [Module K V]
variable {q t : ℕ}
public def RestrictedCompletion (Q : Fin q → V) (W L : Submodule K V) :=
  {z : Fin t → W //
    LinearIndependent K (Sum.elim Q (fun i => (z i : V))) ∧
      Submodule.span K (Set.range (Sum.elim Q (fun i => (z i : V)))) = L}
variable {Q : Fin q → V} {W L M N : Submodule K V}
public def completionBasis (z : RestrictedCompletion (t := t) Q W L) :
    Module.Basis (Fin q ⊕ Fin t) K L :=
  (Module.Basis.span z.property.1).map (LinearEquiv.ofEq _ _ z.property.2)
@[simp] theorem completionBasis_coe
    (z : RestrictedCompletion (t := t) Q W L) (i : Fin q ⊕ Fin t) :
    (completionBasis z i : V) = Sum.elim Q (fun j => (z.val j : V)) i := by
  simp [completionBasis]
public def completionOfBasis (b : Module.Basis (Fin q ⊕ Fin t) K L)
    (hQ : ∀ i, (b (Sum.inl i) : V) = Q i)
    (hW : ∀ i, (b (Sum.inr i) : V) ∈ W) :
    RestrictedCompletion (t := t) Q W L := by
  have hb : Sum.elim Q (fun i => ((⟨b (Sum.inr i), hW i⟩ : W) : V)) =
      fun i => (b i : V) := by
    funext i
    cases i with
    | inl i => exact (hQ i).symm
    | inr i => rfl
  refine ⟨fun i => ⟨b (Sum.inr i), hW i⟩, ?_, ?_⟩
  · rw [hb]
    exact b.linearIndependent.map' L.subtype (by simp)
  · rw [hb]
    calc
      Submodule.span K (Set.range fun i => (b i : V)) =
          (Submodule.span K (Set.range b)).map L.subtype := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      _ = L := by rw [b.span_eq]; simp
public def completionSpanEquiv
    (x : RestrictedCompletion (t := t) Q W L)
    (y : RestrictedCompletion (t := t) Q W M) : L ≃ₗ[K] M :=
  (completionBasis x).equiv (completionBasis y) (Equiv.refl _)
@[simp] theorem completionSpanEquiv_basis
    (x : RestrictedCompletion (t := t) Q W L)
    (y : RestrictedCompletion (t := t) Q W M) (i : Fin q ⊕ Fin t) :
    completionSpanEquiv x y (completionBasis x i) = completionBasis y i := by
  simp [completionSpanEquiv]
theorem completionSpanEquiv_sub_mem
    (x : RestrictedCompletion (t := t) Q W L)
    (y : RestrictedCompletion (t := t) Q W M) (v : L) :
    (completionSpanEquiv x y v : V) - (v : V) ∈ W := by
  let d : L →ₗ[K] V := M.subtype.comp (completionSpanEquiv x y).toLinearMap - L.subtype
  have hd : (⊤ : Submodule K L) ≤ W.comap d := by
    rw [← (completionBasis x).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change d (completionBasis x i) ∈ W
    change (completionSpanEquiv x y (completionBasis x i) : V) -
      (completionBasis x i : V) ∈ W
    rw [completionSpanEquiv_basis]
    cases i with
    | inl i => simp
    | inr i =>
      simpa only [completionBasis_coe, Sum.elim_inr] using
        W.sub_mem (y.val i).property (x.val i).property
  exact hd (Submodule.mem_top : v ∈ (⊤ : Submodule K L))
theorem completionSpanEquiv_mem_iff
    (x : RestrictedCompletion (t := t) Q W L)
    (y : RestrictedCompletion (t := t) Q W M) (v : L) :
    (completionSpanEquiv x y v : V) ∈ W ↔ (v : V) ∈ W := by
  have hd := completionSpanEquiv_sub_mem x y v
  constructor
  · intro hv
    exact (W.sub_mem_iff_right hv).mp hd
  · intro hv
    exact (W.sub_mem_iff_left hv).mp hd
public def transportCompletion
    (x : RestrictedCompletion (t := t) Q W L)
    (y : RestrictedCompletion (t := t) Q W M)
    (z : RestrictedCompletion (t := t) Q W L) :
    RestrictedCompletion (t := t) Q W M :=
  completionOfBasis ((completionBasis z).map (completionSpanEquiv x y))
    (by
      intro i
      have h : completionBasis z (Sum.inl i) = completionBasis x (Sum.inl i) := by
        apply Subtype.ext
        simp
      simp [Module.Basis.map_apply, h])
    (by
      intro i
      change (completionSpanEquiv x y (completionBasis z (Sum.inr i)) : V) ∈ W
      apply (completionSpanEquiv_mem_iff x y _).mpr
      simp)
@[simp] theorem transportCompletion_coe
    (x : RestrictedCompletion (t := t) Q W L)
    (y : RestrictedCompletion (t := t) Q W M)
    (z : RestrictedCompletion (t := t) Q W L) (i : Fin t) :
    ((transportCompletion x y z).val i : V) =
      (completionSpanEquiv x y (completionBasis z (Sum.inr i)) : V) := rfl
end
end UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom
end
end OAI
end
-- [MOD 107] OAI.Computability.UniqueGames.Inverse.KMSFoundationLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.KMS
noncomputable section
open scoped BigOperators Classical
section FiniteDensity
variable {Ω : Type 0} [DecidableEq Ω]
public def relativeDensity (S I : Finset Ω) : ℝ :=
  ((S ∩ I).card : ℝ) / I.card
end FiniteDensity
public abbrev F2 := ZMod 2
public abbrev Ambient (n : ℕ) := Fin n → F2
public def Vertex (n ell : ℕ) :=
  {L : Submodule F2 (Ambient n) // Module.finrank F2 L = ell}
public instance vertexFinite (n ell : ℕ) : Finite (Vertex n ell) := by
  let : Finite (Submodule F2 (Ambient n)) :=
    Finite.of_injective (fun L : Submodule F2 (Ambient n) => (L : Set (Ambient n)))
      SetLike.coe_injective
  exact inferInstanceAs (Finite {L : Submodule F2 (Ambient n) //
    Module.finrank F2 L = ell})
public instance vertexFintype (n ell : ℕ) : Fintype (Vertex n ell) := Fintype.ofFinite _
public def Adjacent {n ell : ℕ} (L M : Vertex n ell) : Prop :=
  L ≠ M ∧ Module.finrank F2 ↥(L.val ⊓ M.val : Submodule F2 (Ambient n)) + 1 = ell
public def neighbors {n ell : ℕ} (L : Vertex n ell) : Finset (Vertex n ell) :=
  Finset.univ.filter (Adjacent L)
public def retention {n ell : ℕ} (S : Finset (Vertex n ell)) : ℝ :=
  (∑ L ∈ S, relativeDensity S (neighbors L)) / S.card
public def interval {n ell : ℕ} (A B : Submodule F2 (Ambient n)) :
    Finset (Vertex n ell) :=
  Finset.univ.filter fun L => A ≤ L.val ∧ L.val ≤ B
public def ExpansionPrinciple : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      ∃ r : ℕ, 1 ≤ r ∧ ∃ ell₀ : ℕ, ∀ ell : ℕ, ell₀ ≤ ell →
        ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          ∀ S : Finset (Vertex n ell), S.Nonempty → ζ ≤ retention S →
            ∃ A B : Submodule F2 (Ambient n),
              A ≤ B ∧ Module.finrank F2 A + (n - Module.finrank F2 B) ≤ r ∧
                (S ∩ interval A B).Nonempty ∧ α ≤ relativeDensity S (interval A B)
end
end UniqueGamesTheorem.Inverse.KMS
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom
noncomputable section
open scoped Classical
open UniqueGamesTheorem.Inverse.KMS
end
end UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom
noncomputable section
open scoped BigOperators Classical
variable {X Y : Type 0} [Fintype X] [Fintype Y]
end
end UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom
noncomputable section
open scoped BigOperators Classical
open KMS
variable {n q t : ℕ}
public def prefixSpan (Q : Fin q → Ambient n) : Submodule F2 (Ambient n) :=
  Submodule.span F2 (Set.range Q)
public def joinedTuple (Q : Fin q → Ambient n) (W : Submodule F2 (Ambient n))
    (z : Fin t → W) : (Fin q ⊕ Fin t) → Ambient n :=
  Sum.elim Q (fun i => (z i : Ambient n))
public abbrev IndependentCompletion (Q : Fin q → Ambient n) (W : Submodule F2 (Ambient n)) :=
  {z : Fin t → W // LinearIndependent F2 (joinedTuple Q W z)}
public def completionVertex (Q : Fin q → Ambient n) (W : Submodule F2 (Ambient n))
    (z : IndependentCompletion (t := t) Q W) : Vertex n (q + t) :=
  ⟨Submodule.span F2 (Set.range (joinedTuple Q W z.val)), by
    simpa using finrank_span_eq_card z.property⟩
theorem prefix_le_completion (Q : Fin q → Ambient n) (W : Submodule F2 (Ambient n))
    (z : IndependentCompletion (t := t) Q W) :
    prefixSpan Q ≤ (completionVertex Q W z).val := by
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨Sum.inl i, rfl⟩
theorem completion_le_sup (Q : Fin q → Ambient n) (W : Submodule F2 (Ambient n))
    (z : IndependentCompletion (t := t) Q W) :
    (completionVertex Q W z).val ≤ prefixSpan Q ⊔ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  cases i with
  | inl i =>
      exact (le_sup_left : prefixSpan Q ≤ prefixSpan Q ⊔ W)
        (Submodule.subset_span ⟨i, rfl⟩)
  | inr i =>
      exact (le_sup_right : W ≤ prefixSpan Q ⊔ W) (z.val i).property
theorem completion_mem_interval (Q : Fin q → Ambient n)
    (W : Submodule F2 (Ambient n)) (z : IndependentCompletion (t := t) Q W) :
    completionVertex Q W z ∈ interval (prefixSpan Q) (prefixSpan Q ⊔ W) := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    prefix_le_completion Q W z, completion_le_sup Q W z⟩
public def GrassmannPseudorandom {ell : ℕ} (S : Finset (Vertex n ell))
    (r : ℕ) (ε : ℝ) : Prop :=
  ∀ A B : Submodule F2 (Ambient n), A ≤ B →
    Module.finrank F2 A + (n - Module.finrank F2 B) ≤ r →
      relativeDensity S (interval A B) ≤ ε
public def completionEvent (S : Finset (Vertex n (q + t)))
    (Q : Fin q → Ambient n) (W : Submodule F2 (Ambient n)) (z : Fin t → W) : Prop :=
  ∃ h : LinearIndependent F2 (joinedTuple Q W z), completionVertex Q W ⟨z, h⟩ ∈ S
public def restrictedLiftDensity (S : Finset (Vertex n (q + t)))
    (Q : Fin q → Ambient n) (W : Submodule F2 (Ambient n)) : ℝ :=
  (Nat.card {z : Fin t → W // completionEvent S Q W z} : ℝ) /
    Nat.card (Fin t → W)
public def TuplePseudorandom {ell : ℕ} (S : Finset (Vertex n ell))
    (r : ℕ) (ε : ℝ) : Prop :=
  ∀ q t : ℕ, ∀ h : q + t = ell, ∀ Q : Fin q → Ambient n,
    ∀ W : Submodule F2 (Ambient n), q + (n - Module.finrank F2 W) ≤ r →
      restrictedLiftDensity (h.symm ▸ S) Q W ≤ ε
public abbrev IntervalVertex (Q : Fin q → Ambient n) (W : Submodule F2 (Ambient n)) :=
  ↥(interval (ell := q + t) (prefixSpan Q) (prefixSpan Q ⊔ W))
public def completionIntervalVertex (Q : Fin q → Ambient n) (W : Submodule F2 (Ambient n))
    (z : IndependentCompletion (t := t) Q W) : IntervalVertex (t := t) Q W :=
  ⟨completionVertex Q W z, completion_mem_interval Q W z⟩
end
end UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom
end
section
namespace UniqueGamesTheorem.Inverse.KMS
noncomputable section
open scoped Classical
variable {Ω Γ : Type 0} [DecidableEq Ω] [DecidableEq Γ]
variable [Fintype Ω]
end
end UniqueGamesTheorem.Inverse.KMS
end
end OAI
end
-- [MOD 108] OAI.Computability.UniqueGames.Inverse.MatrixChartLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.MatrixChart
variable {K X Y : Type 0} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
public def graphEquiv (T : X →ₗ[K] Y) : X ≃ₗ[K] T.graph where
  toFun x := ⟨(x, T x), rfl⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    exact Prod.ext rfl x.property.symm
  map_add' _ _ := by
    apply Subtype.ext
    exact Prod.ext rfl (map_add T _ _)
  map_smul' _ _ := by
    apply Subtype.ext
    exact Prod.ext rfl (map_smul T _ _)
theorem graph_injective : Function.Injective (LinearMap.graph (R := K) (M := X) (M₂ := Y)) := by
  intro T U h
  apply LinearMap.ext
  intro x
  have hx : (x, T x) ∈ U.graph := h ▸ (show (x, T x) ∈ T.graph from rfl)
  exact hx
public def intersectionEquiv (T U : X →ₗ[K] Y) :
    LinearMap.ker (T - U) ≃ₗ[K] (T.graph ⊓ U.graph : Submodule K (X × Y)) where
  toFun x := ⟨(x.val, T x.val), by
    refine ⟨rfl, ?_⟩
    have hx : T x.val - U x.val = 0 := x.property
    exact sub_eq_zero.mp hx⟩
  invFun x := ⟨x.val.1, by
    change T x.val.1 - U x.val.1 = 0
    exact sub_eq_zero.mpr (x.property.1.symm.trans x.property.2)⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    exact Prod.ext rfl x.property.1.symm
  map_add' _ _ := by
    apply Subtype.ext
    exact Prod.ext rfl (map_add T _ _)
  map_smul' _ _ := by
    apply Subtype.ext
    exact Prod.ext rfl (map_smul T _ _)
theorem finrank_graph [FiniteDimensional K X] (T : X →ₗ[K] Y) :
    Module.finrank K T.graph = Module.finrank K X :=
  (graphEquiv T).finrank_eq.symm
theorem finrank_intersection_add_rank [FiniteDimensional K X] (T U : X →ₗ[K] Y) :
    Module.finrank K (T.graph ⊓ U.graph : Submodule K (X × Y)) +
      Module.finrank K (LinearMap.range (T - U)) = Module.finrank K X := by
  rw [← (intersectionEquiv T U).finrank_eq, Nat.add_comm]
  exact LinearMap.finrank_range_add_finrank_ker (T - U)
theorem adjacent_iff_rank_one [FiniteDimensional K X] (T U : X →ₗ[K] Y) :
    Module.finrank K (T.graph ⊓ U.graph : Submodule K (X × Y)) + 1 =
        Module.finrank K X ↔
      Module.finrank K (LinearMap.range (T - U)) = 1 := by
  have h := finrank_intersection_add_rank T U
  omega
theorem adjacent_rank_one_step [FiniteDimensional K X]
    (T : X →ₗ[K] Y) (a : X →ₗ[K] K) (l : Y) (ha : a ≠ 0) (hl : l ≠ 0) :
    Module.finrank K (T.graph ⊓ (T + a.smulRight l).graph :
      Submodule K (X × Y)) + 1 = Module.finrank K X := by
  apply (adjacent_iff_rank_one T (T + a.smulRight l)).mpr
  have heq : T - (T + a.smulRight l) = (-a).smulRight l := by
    apply LinearMap.ext
    intro x
    simp
  rw [heq, LinearMap.range_smulRight_apply (neg_ne_zero.mpr ha)]
  exact finrank_span_singleton hl
public def lowerRows {ι : Type 0} (d : ι → X) (s : ι → Y) : Submodule K (X × Y) :=
  Submodule.span K (Set.range fun i => (d i, s i))
public def upperColumns {ι : Type 0} (t : ι → X →ₗ[K] K) (q : ι → Y →ₗ[K] K) :
    Submodule K (X × Y) :=
  ⨅ i, LinearMap.ker ((q i).comp (LinearMap.snd K X Y) -
    (t i).comp (LinearMap.fst K X Y))
end UniqueGamesTheorem.Inverse.MatrixChart
end
section
namespace UniqueGamesTheorem.Inverse.MatrixChart
open Matrix
variable {K ι κ : Type 0} [Field K] [Fintype ι] [Fintype κ]
public abbrev matrixGraph (M : Matrix ι κ K) : Submodule K ((ι → K) × (κ → K)) :=
  M.vecMulLinear.graph
omit [Fintype κ] in
theorem matrixGraph_injective : Function.Injective (matrixGraph (K := K) (ι := ι) (κ := κ)) := by
  classical
  intro M N h
  have hh : M.vecMulLinear = N.vecMulLinear := graph_injective h
  exact (LinearMap.toMatrixRight' (R := K)).symm.injective hh
public abbrev dotFunctional (x : ι → K) : (ι → K) →ₗ[K] K := dotProductBilin K K x
theorem dotFunctional_injective : Function.Injective (dotFunctional (K := K) (ι := ι)) := by
  intro x y h
  apply dotProduct_eq x y
  intro z
  exact congrArg (fun f : (ι → K) →ₗ[K] K => f z) h
omit [Fintype κ] in
theorem finrank_matrixGraph (M : Matrix ι κ K) :
    Module.finrank K (matrixGraph M) = Fintype.card ι := by
  rw [finrank_graph]
  simp
end UniqueGamesTheorem.Inverse.MatrixChart
end
section
namespace UniqueGamesTheorem.Inverse.MatrixChart
open Module
variable {K E : Type 0} [Field K] [AddCommGroup E] [Module K E]
public abbrev Lines (K E : Type 0) [Field K] [AddCommGroup E] [Module K E] :=
  {L : Submodule K E // finrank K L = 1}
public abbrev Hyperplanes (K E : Type 0) [Field K] [AddCommGroup E] [Module K E] :=
  {H : Submodule K E // finrank K H + 1 = finrank K E}
public abbrev Extensions (H : Submodule K E) :=
  {W : Submodule K E // H ≤ W ∧ finrank K W = finrank K H + 1}
end UniqueGamesTheorem.Inverse.MatrixChart
end
section
namespace UniqueGamesTheorem.Inverse.MatrixChart
open Module
variable {K E : Type 0} [Field K] [AddCommGroup E] [Module K E]
public abbrev HyperplanesBelow (L : Submodule K E) :=
  {H : Submodule K E // H ≤ L ∧ finrank K H + 1 = finrank K L}
public abbrev GrassmannNeighbors (L : Submodule K E) :=
  {W : Submodule K E // finrank K W = finrank K L ∧
    finrank K (L ⊓ W : Submodule K E) + 1 = finrank K L}
public abbrev NeighborExtensionData (L : Submodule K E) :=
  (H : HyperplanesBelow L) × {W : Extensions H.val // W.val ≠ L}
end UniqueGamesTheorem.Inverse.MatrixChart
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparison
open Module
variable {K E F : Type 0} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
public def rankOneUpdate (X : E →ₗ[K] F) (a : E →ₗ[K] K) (y : F) : E →ₗ[K] F :=
  X + a.smulRight y
@[simp] theorem rankOneUpdate_apply (X : E →ₗ[K] F) (a : E →ₗ[K] K)
    (y : F) (x : E) : rankOneUpdate X a y x = X x + a x • y := rfl
theorem rankOneUpdate_mem_range_iff (X : E →ₗ[K] F) (a : E →ₗ[K] K)
    {y : F} (hy : y ∉ LinearMap.range X) (x : E) :
    rankOneUpdate X a y x ∈ LinearMap.range X ↔ a x = 0 := by
  constructor
  · intro h
    have hs : a x • y ∈ LinearMap.range X := by
      have hh := (LinearMap.range X).sub_mem h (LinearMap.mem_range_self X x)
      simpa only [rankOneUpdate_apply, add_sub_cancel_left] using hh
    by_contra ha
    exact hy (((LinearMap.range X).smul_mem_iff ha).mp hs)
  · intro ha
    simpa only [rankOneUpdate_apply, ha, zero_smul, add_zero] using
      LinearMap.mem_range_self X x
theorem injective_rankOneUpdate (X : E →ₗ[K] F) (hX : Function.Injective X)
    (a : E →ₗ[K] K) {y : F} (hy : y ∉ LinearMap.range X) :
    Function.Injective (rankOneUpdate X a y) := by
  apply (injective_iff_map_eq_zero (rankOneUpdate X a y)).mpr
  intro x hx
  have ha : a x = 0 := (rankOneUpdate_mem_range_iff X a hy x).mp
    (by rw [hx]; exact (LinearMap.range X).zero_mem)
  have hxx : X x = 0 := by simpa only [rankOneUpdate_apply, ha, zero_smul,
    add_zero] using hx
  exact hX (by simpa only [map_zero] using hxx)
theorem range_inf_rankOneUpdate (X : E →ₗ[K] F) (a : E →ₗ[K] K)
    {y : F} (hy : y ∉ LinearMap.range X) :
    LinearMap.range X ⊓ LinearMap.range (rankOneUpdate X a y) =
      (LinearMap.ker a).map X := by
  ext z
  constructor
  · rintro ⟨hz, x, hx⟩
    have ha : a x = 0 := (rankOneUpdate_mem_range_iff X a hy x).mp
      (by rw [hx]; exact hz)
    refine ⟨x, ha, ?_⟩
    simpa only [rankOneUpdate_apply, ha, zero_smul, add_zero] using hx
  · rintro ⟨x, hx, rfl⟩
    refine ⟨LinearMap.mem_range_self X x, x, ?_⟩
    have ha : a x = 0 := hx
    simp only [rankOneUpdate_apply, ha, zero_smul, add_zero]
public noncomputable def rankOneUpdateNeighbor [FiniteDimensional K E]
    (X : E →ₗ[K] F) (hX : Function.Injective X)
    (a : E →ₗ[K] K) (ha : a ≠ 0)
    (y : F) (hy : y ∉ LinearMap.range X) :
    MatrixChart.GrassmannNeighbors (LinearMap.range X) :=
  ⟨LinearMap.range (rankOneUpdate X a y), by
    constructor
    · rw [LinearMap.finrank_range_of_inj (injective_rankOneUpdate X hX a hy),
        LinearMap.finrank_range_of_inj hX]
    · rw [range_inf_rankOneUpdate X a hy,
        ← (Submodule.equivMapOfInjective X hX (LinearMap.ker a)).finrank_eq,
        LinearMap.finrank_range_of_inj hX]
      exact Module.Dual.finrank_ker_add_one_of_ne_zero ha⟩
@[simp] theorem rankOneUpdateNeighbor_val [FiniteDimensional K E]
    (X : E →ₗ[K] F) (hX : Function.Injective X)
    (a : E →ₗ[K] K) (ha : a ≠ 0) (y : F) (hy : y ∉ LinearMap.range X) :
    (rankOneUpdateNeighbor X hX a ha y hy).val =
      LinearMap.range (rankOneUpdate X a y) := rfl
end UniqueGamesTheorem.Inverse.KMSBasisComparison
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparison
open Module
variable {K E F : Type 0} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
  [FiniteDimensional K E] [FiniteDimensional K F]
end UniqueGamesTheorem.Inverse.KMSBasisComparison
end
section
namespace UniqueGamesTheorem.Inverse.MatrixChart
open Matrix
public def coordinateJoin (K : Type 0) [Field K] (ell m : Nat) :
    ((Fin ell → K) × (Fin m → K)) ≃ₗ[K] (Fin (ell + m) → K) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin ell) (Fin m) K K).symm.trans
    (LinearEquiv.funCongrLeft K K finSumFinEquiv.symm)
public def matrixVertex {ell m : Nat} (M : Matrix (Fin ell) (Fin m) (ZMod 2)) :
    KMS.Vertex (ell + m) ell :=
  ⟨(matrixGraph M).map (coordinateJoin (ZMod 2) ell m).toLinearMap, by
    rw [LinearEquiv.finrank_map_eq, finrank_matrixGraph, Fintype.card_fin]⟩
theorem matrixVertex_injective {ell m : Nat} :
    Function.Injective (matrixVertex (ell := ell) (m := m)) := by
  intro M N h
  apply matrixGraph_injective
  apply Submodule.map_injective_of_injective (coordinateJoin (ZMod 2) ell m).injective
  exact congrArg Subtype.val h
theorem finrank_matrixVertex_intersection {ell m : Nat}
    (M N : Matrix (Fin ell) (Fin m) (ZMod 2)) :
    Module.finrank (ZMod 2) ((matrixVertex M).val ⊓ (matrixVertex N).val :
      Submodule (ZMod 2) (KMS.Ambient (ell + m))) =
      Module.finrank (ZMod 2) (matrixGraph M ⊓ matrixGraph N :
        Submodule (ZMod 2) ((Fin ell → ZMod 2) × (Fin m → ZMod 2))) := by
  change Module.finrank (ZMod 2)
    ((matrixGraph M).map (coordinateJoin (ZMod 2) ell m).toLinearMap ⊓
      (matrixGraph N).map (coordinateJoin (ZMod 2) ell m).toLinearMap :
        Submodule (ZMod 2) (KMS.Ambient (ell + m))) = _
  rw [← Submodule.map_inf _ (coordinateJoin (ZMod 2) ell m).injective,
    LinearEquiv.finrank_map_eq]
theorem adjacent_matrixVertex_iff {ell m : Nat}
    (M N : Matrix (Fin ell) (Fin m) (ZMod 2)) :
    KMS.Adjacent (matrixVertex M) (matrixVertex N) ↔
      Module.finrank (ZMod 2) (LinearMap.range (M.vecMulLinear - N.vecMulLinear)) = 1 := by
  have hdim : Module.finrank (ZMod 2) (Fin ell → ZMod 2) = ell := by simp
  constructor
  · intro h
    apply (adjacent_iff_rank_one M.vecMulLinear N.vecMulLinear).mp
    rw [hdim]
    rw [← finrank_matrixVertex_intersection M N]
    exact h.2
  · intro h
    refine ⟨?_, ?_⟩
    · intro heq
      have hMN : M = N := matrixVertex_injective heq
      subst N
      have hh := (adjacent_iff_rank_one M.vecMulLinear M.vecMulLinear).mpr h
      rw [inf_idem, finrank_graph] at hh
      omega
    · rw [finrank_matrixVertex_intersection]
      simpa only [hdim] using
        (adjacent_iff_rank_one M.vecMulLinear N.vecMulLinear).mpr h
noncomputable section
public def matrixChart (ell m : Nat) : Finset (KMS.Vertex (ell + m) ell) := by
  classical
  exact Finset.univ.image (matrixVertex (ell := ell) (m := m))
@[simp] theorem mem_matrixChart {ell m : Nat} (L : KMS.Vertex (ell + m) ell) :
    L ∈ matrixChart ell m ↔
      ∃ M : Matrix (Fin ell) (Fin m) (ZMod 2), matrixVertex M = L := by
  classical
  simp [matrixChart]
end
end UniqueGamesTheorem.Inverse.MatrixChart
end
end OAI
end
-- [MOD 109] OAI.Computability.UniqueGames.Inverse.MatrixChartIntervalsLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.MatrixChart
variable {K X Y : Type 0} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
end UniqueGamesTheorem.Inverse.MatrixChart
end
section
namespace UniqueGamesTheorem.Inverse.MatrixChart
section ArbitraryField
variable {K X Y : Type 0} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
theorem exists_smulRight_of_rank_one (T : X →ₗ[K] Y)
    (hT : Module.finrank K T.range = 1) :
    ∃ (a : X →ₗ[K] K) (l : Y), a ≠ 0 ∧ l ≠ 0 ∧ T = a.smulRight l := by
  classical
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hT
  let a : X →ₗ[K] K := e.symm.toLinearMap.comp T.rangeRestrict
  have ha : a ≠ 0 := LinearMap.surjective_iff_ne_zero.mp
    (e.symm.surjective.comp T.surjective_rangeRestrict)
  have hl : (e 1 : Y) ≠ 0 := by
    intro h
    have he : e 1 = e 0 := by
      apply Subtype.ext
      simp at h
    exact one_ne_zero (e.injective he)
  refine ⟨a, (e 1 : Y), ha, hl, ?_⟩
  apply LinearMap.ext
  intro x
  have h : a x • e 1 = T.rangeRestrict x := by
    calc
      a x • e 1 = e (a x • (1 : K)) := (e.map_smul _ _).symm
      _ = e (a x) := by rw [smul_eq_mul, mul_one]
      _ = T.rangeRestrict x := e.apply_symm_apply _
  exact (congrArg Subtype.val h).symm
theorem rank_one_iff_exists_smulRight (T : X →ₗ[K] Y) :
    Module.finrank K T.range = 1 ↔
      ∃ (a : X →ₗ[K] K) (l : Y), a ≠ 0 ∧ l ≠ 0 ∧ T = a.smulRight l := by
  constructor
  · exact exists_smulRight_of_rank_one T
  · rintro ⟨a, l, ha, hl, rfl⟩
    rw [LinearMap.range_smulRight_apply ha]
    exact finrank_span_singleton hl
end ArbitraryField
section Binary
variable {X Y : Type 0}
  [AddCommGroup X] [Module (ZMod 2) X]
  [AddCommGroup Y] [Module (ZMod 2) Y]
theorem binary_smulRight_unique
    {a b : X →ₗ[ZMod 2] ZMod 2} {l k : Y}
    (ha : a ≠ 0) (hl : l ≠ 0)
    (h : a.smulRight l = b.smulRight k) : a = b ∧ l = k := by
  obtain ⟨x, hx⟩ := a.surjective ha 1
  have hx' : l = b x • k := by
    simpa only [LinearMap.smulRight_apply, hx, one_smul] using
      LinearMap.congr_fun h x
  have scalar_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hlk : l = k := by
    rcases scalar_cases (b x) with hb | hb
    · exact False.elim (hl (by simpa only [hb, zero_smul] using hx'))
    · simpa only [hb, one_smul] using hx'
  refine ⟨?_, hlk⟩
  apply LinearMap.ext
  intro y
  apply smul_left_injective (ZMod 2) hl
  have hy := LinearMap.congr_fun h y
  simpa only [LinearMap.smulRight_apply, ← hlk] using hy
public abbrev BinaryRankOneFactors (X Y : Type 0)
    [AddCommGroup X] [Module (ZMod 2) X]
    [AddCommGroup Y] [Module (ZMod 2) Y] :=
  {a : X →ₗ[ZMod 2] ZMod 2 // a ≠ 0} × {l : Y // l ≠ 0}
public abbrev BinaryRankOneMaps (X Y : Type 0)
    [AddCommGroup X] [Module (ZMod 2) X]
    [AddCommGroup Y] [Module (ZMod 2) Y] :=
  {T : X →ₗ[ZMod 2] Y // Module.finrank (ZMod 2) T.range = 1}
public def binaryRankOneMap (p : BinaryRankOneFactors X Y) : BinaryRankOneMaps X Y :=
  ⟨p.1.val.smulRight p.2.val,
    (rank_one_iff_exists_smulRight _).mpr
      ⟨p.1.val, p.2.val, p.1.property, p.2.property, rfl⟩⟩
theorem binary_smulRight_injective :
    Function.Injective (binaryRankOneMap (X := X) (Y := Y)) := by
  intro p q h
  obtain ⟨ha, hl⟩ := binary_smulRight_unique p.1.property p.2.property
    (congrArg Subtype.val h)
  exact Prod.ext (Subtype.ext ha) (Subtype.ext hl)
theorem binary_smulRight_surjective :
    Function.Surjective (binaryRankOneMap (X := X) (Y := Y)) := by
  intro T
  obtain ⟨a, l, ha, hl, h⟩ := exists_smulRight_of_rank_one T.val T.property
  exact ⟨(⟨a, ha⟩, ⟨l, hl⟩), Subtype.ext h.symm⟩
public noncomputable def binaryRankOneEquiv :
    BinaryRankOneFactors X Y ≃ BinaryRankOneMaps X Y :=
  Equiv.ofBijective binaryRankOneMap
    ⟨binary_smulRight_injective, binary_smulRight_surjective⟩
@[simp] theorem binaryRankOneEquiv_apply (p : BinaryRankOneFactors X Y) :
    (binaryRankOneEquiv p).val = p.1.val.smulRight p.2.val := rfl
end Binary
end UniqueGamesTheorem.Inverse.MatrixChart
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparison
noncomputable section
variable {E F : Type 0} [AddCommGroup E] [Module (ZMod 2) E]
  [AddCommGroup F] [Module (ZMod 2) F]
public abbrev FixedFunctionalNeighborFiber (X : E →ₗ[ZMod 2] F)
    (a : E →ₗ[ZMod 2] ZMod 2) (y₀ : F) :=
  {y : F // y ∉ X.range ∧
    (X + a.smulRight y).range = (X + a.smulRight y₀).range}
theorem add_image_not_mem_range (X : E →ₗ[ZMod 2] F)
    {y : F} (hy : y ∉ X.range) (z : E) : y + X z ∉ X.range := by
  intro h
  exact hy (by simpa using X.range.sub_mem h (X.mem_range_self z))
theorem range_update_add_kernel (X : E →ₗ[ZMod 2] F)
    (a : E →ₗ[ZMod 2] ZMod 2) (y : F) (z : a.ker) :
    (X + a.smulRight (y + X z)).range = (X + a.smulRight y).range := by
  have hz : a z = 0 := z.property
  have hforward (x : E) :
      (X + a.smulRight (y + X z)) x =
        (X + a.smulRight y) (x + a x • z) := by
    simp [hz, smul_add]
    abel
  have hbackward (x : E) :
      (X + a.smulRight y) x =
        (X + a.smulRight (y + X z)) (x - a x • z) := by
    simp [hz, smul_add]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨x + a x • z, (hforward x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x - a x • z, (hbackward x).symm⟩
public def fixedFunctionalFiberMap (X : E →ₗ[ZMod 2] F)
    (a : E →ₗ[ZMod 2] ZMod 2) {y₀ : F} (hy₀ : y₀ ∉ X.range) :
    a.ker → FixedFunctionalNeighborFiber X a y₀ :=
  fun z => ⟨y₀ + X z, add_image_not_mem_range X hy₀ z,
    range_update_add_kernel X a y₀ z⟩
theorem fixedFunctionalFiberMap_injective (X : E →ₗ[ZMod 2] F)
    (hX : Function.Injective X) (a : E →ₗ[ZMod 2] ZMod 2)
    {y₀ : F} (hy₀ : y₀ ∉ X.range) :
    Function.Injective (fixedFunctionalFiberMap X a hy₀) := by
  intro z w h
  apply Subtype.ext
  apply hX
  exact add_left_cancel (congrArg Subtype.val h)
theorem fixedFunctionalFiberMap_surjective (X : E →ₗ[ZMod 2] F)
    (a : E →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0)
    {y₀ : F} (hy₀ : y₀ ∉ X.range) :
    Function.Surjective (fixedFunctionalFiberMap X a hy₀) := by
  intro y
  obtain ⟨x, hx⟩ := a.surjective ha 1
  have hmem : X x + y.val ∈ (X + a.smulRight y₀).range := by
    exact y.property.2.le ⟨x, by simp [hx]⟩
  obtain ⟨t, ht⟩ := hmem
  have hbinary : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hat : a t = 1 := by
    rcases hbinary (a t) with hat | hat
    · have he : X t = X x + y.val := by simpa [hat] using ht
      have hy : y.val = X (t - x) := by
        rw [map_sub, he]
        abel
      exact False.elim (y.property.1 ⟨t - x, hy.symm⟩)
    · exact hat
  have hz : t - x ∈ a.ker := by
    change a (t - x) = 0
    simp [hat, hx]
  refine ⟨⟨t - x, hz⟩, ?_⟩
  apply Subtype.ext
  change y₀ + X (t - x) = y.val
  have he : X t + y₀ = X x + y.val := by simpa [hat] using ht
  calc
    y₀ + X (t - x) = (X t + y₀) - X x := by rw [map_sub]; abel
    _ = y.val := by rw [he]; abel
public def fixedFunctionalNeighborFiberEquiv (X : E →ₗ[ZMod 2] F)
    (hX : Function.Injective X) (a : E →ₗ[ZMod 2] ZMod 2)
    (ha : a ≠ 0) {y₀ : F} (hy₀ : y₀ ∉ X.range) :
    a.ker ≃ FixedFunctionalNeighborFiber X a y₀ :=
  Equiv.ofBijective (fixedFunctionalFiberMap X a hy₀)
    ⟨fixedFunctionalFiberMap_injective X hX a hy₀,
      fixedFunctionalFiberMap_surjective X a ha hy₀⟩
end
end UniqueGamesTheorem.Inverse.KMSBasisComparison
end
section
namespace UniqueGamesTheorem.Inverse.KMSBasisComparison
noncomputable section
variable {E F : Type 0} [AddCommGroup E] [Module (ZMod 2) E]
  [AddCommGroup F] [Module (ZMod 2) F]
public abbrev OutsideNeighborFactors (X : E →ₗ[ZMod 2] F) :=
  {a : E →ₗ[ZMod 2] ZMod 2 // a ≠ 0} × {y : F // y ∉ X.range}
public abbrev OutsideNeighborPairFiber (X : E →ₗ[ZMod 2] F)
    (a : E →ₗ[ZMod 2] ZMod 2) (y : F) :=
  {p : OutsideNeighborFactors X //
    (rankOneUpdate X p.1.val p.2.val).range = (rankOneUpdate X a y).range}
theorem functional_eq_of_update_range_eq (X : E →ₗ[ZMod 2] F)
    (hX : Function.Injective X) {a b : E →ₗ[ZMod 2] ZMod 2}
    {y z : F} (hy : y ∉ X.range) (hz : z ∉ X.range)
    (h : (rankOneUpdate X a y).range = (rankOneUpdate X b z).range) :
    a = b := by
  apply binary_functional_eq_of_map_ker_eq X hX
  rw [← range_inf_rankOneUpdate X a hy, ← range_inf_rankOneUpdate X b hz, h]
public def fixedToPairFiber (X : E →ₗ[ZMod 2] F)
    (a : E →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0) (y₀ : F) :
    FixedFunctionalNeighborFiber X a y₀ → OutsideNeighborPairFiber X a y₀ :=
  fun y => ⟨(⟨a, ha⟩, ⟨y.val, y.property.1⟩), y.property.2⟩
theorem fixedToPairFiber_injective (X : E →ₗ[ZMod 2] F)
    (a : E →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0) (y₀ : F) :
    Function.Injective (fixedToPairFiber X a ha y₀) := by
  intro y z h
  apply Subtype.ext
  exact congrArg (fun p => p.val.2.val) h
theorem fixedToPairFiber_surjective (X : E →ₗ[ZMod 2] F)
    (hX : Function.Injective X) (a : E →ₗ[ZMod 2] ZMod 2)
    (ha : a ≠ 0) {y₀ : F} (hy₀ : y₀ ∉ X.range) :
    Function.Surjective (fixedToPairFiber X a ha y₀) := by
  intro p
  have haeq : p.val.1.val = a :=
    functional_eq_of_update_range_eq X hX p.val.2.property hy₀ p.property
  have he : (X + a.smulRight p.val.2.val).range =
      (X + a.smulRight y₀).range := by
    simpa only [rankOneUpdate, haeq] using p.property
  refine ⟨⟨p.val.2.val, p.val.2.property, he⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext haeq.symm
  · rfl
public def fixedFunctionalEquivPairFiber (X : E →ₗ[ZMod 2] F)
    (hX : Function.Injective X) (a : E →ₗ[ZMod 2] ZMod 2)
    (ha : a ≠ 0) {y₀ : F} (hy₀ : y₀ ∉ X.range) :
    FixedFunctionalNeighborFiber X a y₀ ≃ OutsideNeighborPairFiber X a y₀ :=
  Equiv.ofBijective (fixedToPairFiber X a ha y₀)
    ⟨fixedToPairFiber_injective X a ha y₀,
      fixedToPairFiber_surjective X hX a ha hy₀⟩
public def outsideNeighborPairFiberEquiv (X : E →ₗ[ZMod 2] F)
    (hX : Function.Injective X) (a : E →ₗ[ZMod 2] ZMod 2)
    (ha : a ≠ 0) {y₀ : F} (hy₀ : y₀ ∉ X.range) :
    a.ker ≃ OutsideNeighborPairFiber X a y₀ :=
  (fixedFunctionalNeighborFiberEquiv X hX a ha hy₀).trans
    (fixedFunctionalEquivPairFiber X hX a ha hy₀)
end
end UniqueGamesTheorem.Inverse.KMSBasisComparison
end
section
namespace UniqueGamesTheorem.Inverse.MatrixChart
variable {X Y : Type 0}
  [AddCommGroup X] [Module (ZMod 2) X]
  [AddCommGroup Y] [Module (ZMod 2) Y]
  [FiniteDimensional (ZMod 2) X]
public abbrev BinaryChartNeighbors (T : X →ₗ[ZMod 2] Y) :=
  {U : X →ₗ[ZMod 2] Y //
    Module.finrank (ZMod 2) (T.graph ⊓ U.graph : Submodule (ZMod 2) (X × Y)) + 1 =
      Module.finrank (ZMod 2) X}
public abbrev BinaryGraphChartNeighbors (T : X →ₗ[ZMod 2] Y) :=
  {L : Submodule (ZMod 2) (X × Y) //
    (∃ U : X →ₗ[ZMod 2] Y, L = U.graph) ∧
      Module.finrank (ZMod 2) (T.graph ⊓ L : Submodule (ZMod 2) (X × Y)) + 1 =
        Module.finrank (ZMod 2) X}
public def rankOneEquivChartNeighbors (T : X →ₗ[ZMod 2] Y) :
    BinaryRankOneMaps X Y ≃ BinaryChartNeighbors T where
  toFun D := ⟨T - D.val, (adjacent_iff_rank_one T (T - D.val)).mpr (by
    have he : T - (T - D.val) = D.val := sub_sub_cancel T D.val
    rw [he]
    exact D.property)⟩
  invFun U := ⟨T - U.val, (adjacent_iff_rank_one T U.val).mp U.property⟩
  left_inv D := by
    apply Subtype.ext
    change T - (T - D.val) = D.val
    exact sub_sub_cancel T D.val
  right_inv U := by
    apply Subtype.ext
    change T - (T - U.val) = U.val
    exact sub_sub_cancel T U.val
public def graphChartNeighbor (T : X →ₗ[ZMod 2] Y)
    (U : BinaryChartNeighbors T) : BinaryGraphChartNeighbors T :=
  ⟨U.val.graph, ⟨U.val, rfl⟩, U.property⟩
omit [FiniteDimensional (ZMod 2) X] in
theorem graphChartNeighbor_injective (T : X →ₗ[ZMod 2] Y) :
    Function.Injective (graphChartNeighbor T) := by
  intro U V h
  apply Subtype.ext
  exact graph_injective (congrArg Subtype.val h)
omit [FiniteDimensional (ZMod 2) X] in
theorem graphChartNeighbor_surjective (T : X →ₗ[ZMod 2] Y) :
    Function.Surjective (graphChartNeighbor T) := by
  intro L
  obtain ⟨U, hU⟩ := L.property.1
  have h :
      Module.finrank (ZMod 2) (T.graph ⊓ U.graph : Submodule (ZMod 2) (X × Y)) + 1 =
        Module.finrank (ZMod 2) X := by
    rw [← hU]
    exact L.property.2
  exact ⟨⟨U, h⟩, Subtype.ext hU.symm⟩
public noncomputable def chartNeighborsEquivGraphNeighbors (T : X →ₗ[ZMod 2] Y) :
    BinaryChartNeighbors T ≃ BinaryGraphChartNeighbors T :=
  Equiv.ofBijective (graphChartNeighbor T)
    ⟨graphChartNeighbor_injective T, graphChartNeighbor_surjective T⟩
theorem graphChartNeighbor_finrank (T : X →ₗ[ZMod 2] Y)
    (L : BinaryGraphChartNeighbors T) :
    Module.finrank (ZMod 2) L.val = Module.finrank (ZMod 2) X := by
  obtain ⟨U, hU⟩ := L.property.1
  rw [hU]
  exact finrank_graph U
end UniqueGamesTheorem.Inverse.MatrixChart
end
section
namespace UniqueGamesTheorem.Inverse.MatrixChart
open Module
variable {ell m : ℕ}
public abbrev CoordinateMatrix (ell m : ℕ) :=
  (Fin ell → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)
public def graphChartNeighborsEmbedding (T : CoordinateMatrix ell m) :
    BinaryGraphChartNeighbors T ↪ GrassmannNeighbors T.graph where
  toFun L := ⟨L.val, by
    rw [finrank_graph]
    exact ⟨graphChartNeighbor_finrank T L, L.property.2⟩⟩
  inj' := by
    intro L W h
    exact Subtype.ext (congrArg (fun N : GrassmannNeighbors T.graph => N.val) h)
end UniqueGamesTheorem.Inverse.MatrixChart
end
section
namespace UniqueGamesTheorem.Inverse.MatrixChart
open Module
public def kmsNeighborsEquiv {n ell : Nat} (L : KMS.Vertex n ell) :
    GrassmannNeighbors L.val ≃ {W : KMS.Vertex n ell // KMS.Adjacent L W} where
  toFun W := ⟨⟨W.val, W.property.1.trans L.property⟩, by
    refine ⟨?_, ?_⟩
    · intro h
      have hv := congrArg Subtype.val h
      have hd := W.property.2
      rw [← hv, inf_idem] at hd
      omega
    · exact W.property.2.trans L.property⟩
  invFun W := ⟨W.val.val, W.val.property.trans L.property.symm,
    W.property.2.trans L.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
end UniqueGamesTheorem.Inverse.MatrixChart
end
section
namespace UniqueGamesTheorem.Inverse.MatrixChart
open Matrix
variable {K ι κ : Type 0} [Field K] [Fintype ι] [Fintype κ]
theorem dotFunctional_surjective :
    Function.Surjective (dotFunctional (K := K) (ι := ι)) := by
  classical
  intro f
  refine ⟨fun i => f (Pi.single i 1), ?_⟩
  apply (Pi.basisFun K ι).ext
  intro i
  change (fun j => f (Pi.single j 1)) ⬝ᵥ (Pi.basisFun K ι i) =
    f (Pi.basisFun K ι i)
  simp
end UniqueGamesTheorem.Inverse.MatrixChart
end
end OAI
end
-- [MOD 110] OAI.Computability.UniqueGames.Inverse.ShortcodeInterfaceLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.Shortcode
noncomputable section
open scoped BigOperators Classical
public abbrev F2 := ZMod 2
public abbrev Vector (n : ℕ) := Fin n → F2
public abbrev Mat (ell m : ℕ) := Matrix (Fin ell) (Fin m) F2
public def rankOne {ell m : ℕ} (a : Vector ell) (l : Vector m) : Mat ell m :=
  fun i j => a i * l j
public def evaluate {ell m : ℕ} (M : Mat ell m) (z : Vector m) : Vector ell :=
  fun i => ∑ j, M i j * z j
public def equalityAcceptance {ell m : ℕ} (f : Mat ell m → Vector ell) : ℝ :=
  𝔼 M, 𝔼 a, 𝔼 l, if f M = f (M + rankOne a l) then 1 else 0
public structure Slice (ell m : ℕ) where
  rows : ℕ
  columns : ℕ
  rowCoefficient : Fin rows → Vector ell
  rowValue : Fin rows → Vector m
  columnCoefficient : Fin columns → Vector m
  columnValue : Fin columns → Vector ell
public def Slice.Contains {ell m : ℕ} (S : Slice ell m) (M : Mat ell m) : Prop :=
  (∀ i j, (∑ a, S.rowCoefficient i a * M a j) = S.rowValue i j) ∧
    ∀ i, evaluate M (S.columnCoefficient i) = S.columnValue i
public def Slice.points {ell m : ℕ} (S : Slice ell m) : Finset (Mat ell m) :=
  Finset.univ.filter S.Contains
public def Slice.affineAgreement {ell m : ℕ} (S : Slice ell m)
    (f : Mat ell m → Vector ell) (z : Vector m) (u : Vector ell) : ℝ :=
  S.points.expect fun M => if f M = evaluate M z + u then 1 else 0
public def Slice.constantAgreement {ell m : ℕ} (S : Slice ell m)
    (f : Mat ell m → Vector ell) (u : Vector ell) : ℝ :=
  S.points.expect fun M => if f M = u then 1 else 0
public def HasAffineSlice {ell m : ℕ} (f : Mat ell m → Vector ell) (α : ℝ) (r : ℕ) : Prop :=
  ∃ S : Slice ell m, S.rows ≤ r ∧ S.columns ≤ r ∧ S.points.Nonempty ∧
    ∃ z : Vector m, ∃ u : Vector ell, α ≤ S.affineAgreement f z u
public def InversePrinciple : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 →
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ r : ℕ, 1 ≤ r ∧
      ∃ ell₀ : ℕ, ∀ ell : ℕ, ell₀ ≤ ell →
        ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
          ∀ f : Mat ell m → Vector ell,
            η ≤ equalityAcceptance f → HasAffineSlice f α r
end
end UniqueGamesTheorem.Inverse.Shortcode
end
section
namespace UniqueGamesTheorem.Inverse.MatrixChart
open Matrix
open Shortcode (Vector Mat rankOne)
variable {ell m : ℕ}
@[simp] theorem dotFunctional_zero_binary :
    dotFunctional (0 : Vector ell) = 0 := by
  apply LinearMap.ext
  intro x
  change (0 : Vector ell) ⬝ᵥ x = 0
  simp
theorem dotFunctional_ne_zero {a : Vector ell} (ha : a ≠ 0) :
    dotFunctional a ≠ 0 := by
  intro h
  exact ha (dotFunctional_injective (h.trans dotFunctional_zero_binary.symm))
theorem vecMulLinear_rankOne (a : Vector ell) (l : Vector m) :
    (rankOne a l).vecMulLinear = (dotFunctional a).smulRight l := by
  apply LinearMap.ext
  intro x
  change x ᵥ* Matrix.vecMulVec a l = (a ⬝ᵥ x) • l
  rw [Matrix.vecMul_vecMulVec, dotProduct_comm x a]
theorem vecMulLinear_add_rankOne (M : Mat ell m) (a : Vector ell) (l : Vector m) :
    (M + rankOne a l).vecMulLinear = M.vecMulLinear + (dotFunctional a).smulRight l := by
  apply LinearMap.ext
  intro x
  change x ᵥ* (M + rankOne a l) = M.vecMulLinear x +
    ((dotFunctional a).smulRight l) x
  rw [Matrix.vecMul_add]
  exact congrArg (fun y => M.vecMulLinear x + y)
    (LinearMap.congr_fun (vecMulLinear_rankOne a l) x)
theorem adjacent_matrixVertex_add_rankOne (M : Mat ell m)
    (a : Vector ell) (l : Vector m) (ha : a ≠ 0) (hl : l ≠ 0) :
    KMS.Adjacent (matrixVertex M) (matrixVertex (M + rankOne a l)) := by
  apply (adjacent_matrixVertex_iff M (M + rankOne a l)).mpr
  apply (adjacent_iff_rank_one M.vecMulLinear (M + rankOne a l).vecMulLinear).mp
  rw [vecMulLinear_add_rankOne]
  exact adjacent_rank_one_step M.vecMulLinear (dotFunctional a) l
    (dotFunctional_ne_zero ha) hl
public abbrev NonzeroVectorFactors (ell m : ℕ) :=
  {a : Vector ell // a ≠ 0} × {l : Vector m // l ≠ 0}
public abbrev MatrixVertexChartNeighbors (M : Mat ell m) :=
  {L : KMS.Vertex (ell + m) ell //
    KMS.Adjacent (matrixVertex M) L ∧ L ∈ matrixChart ell m}
public def vectorFactorMatrixNeighbor (M : Mat ell m) (p : NonzeroVectorFactors ell m) :
    MatrixVertexChartNeighbors M :=
  ⟨matrixVertex (M + rankOne p.1.val p.2.val),
    adjacent_matrixVertex_add_rankOne M p.1.val p.2.val p.1.property p.2.property,
    (mem_matrixChart _).mpr ⟨M + rankOne p.1.val p.2.val, rfl⟩⟩
theorem vectorFactorMatrixNeighbor_injective (M : Mat ell m) :
    Function.Injective (vectorFactorMatrixNeighbor M) := by
  intro p q h
  have hM : M + rankOne p.1.val p.2.val = M + rankOne q.1.val q.2.val :=
    matrixVertex_injective (congrArg Subtype.val h)
  have hrank := congrArg Matrix.vecMulLinear (add_left_cancel hM)
  rw [vecMulLinear_rankOne, vecMulLinear_rankOne] at hrank
  obtain ⟨ha, hl⟩ := binary_smulRight_unique (dotFunctional_ne_zero p.1.property)
    p.2.property hrank
  exact Prod.ext (Subtype.ext (dotFunctional_injective ha)) (Subtype.ext hl)
theorem vectorFactorMatrixNeighbor_surjective (M : Mat ell m) :
    Function.Surjective (vectorFactorMatrixNeighbor M) := by
  intro L
  obtain ⟨N, hN⟩ := (mem_matrixChart L.val).mp L.property.2
  have hMN : KMS.Adjacent (matrixVertex M) (matrixVertex N) := by
    rw [hN]
    exact L.property.1
  have hNM : KMS.Adjacent (matrixVertex N) (matrixVertex M) :=
    ⟨hMN.1.symm, by rw [inf_comm]; exact hMN.2⟩
  obtain ⟨a, l, ha, hl, hfactor⟩ := exists_smulRight_of_rank_one
    (N.vecMulLinear - M.vecMulLinear) ((adjacent_matrixVertex_iff N M).mp hNM)
  obtain ⟨v, hv⟩ := dotFunctional_surjective a
  have hv0 : v ≠ 0 := by
    intro h
    apply ha
    rw [← hv, h, dotFunctional_zero_binary]
  have hmatrix : M + rankOne v l = N := by
    apply (LinearMap.toMatrixRight' (R := ZMod 2)).symm.injective
    change (M + rankOne v l).vecMulLinear = N.vecMulLinear
    rw [vecMulLinear_add_rankOne, hv]
    simpa only [add_comm] using (sub_eq_iff_eq_add.mp hfactor).symm
  refine ⟨(⟨v, hv0⟩, ⟨l, hl⟩), ?_⟩
  apply Subtype.ext
  change matrixVertex (M + rankOne v l) = L.val
  rw [hmatrix]
  exact hN
public noncomputable def vectorFactorsEquivMatrixVertexChartNeighbors (M : Mat ell m) :
    NonzeroVectorFactors ell m ≃ MatrixVertexChartNeighbors M :=
  Equiv.ofBijective (vectorFactorMatrixNeighbor M)
    ⟨vectorFactorMatrixNeighbor_injective M, vectorFactorMatrixNeighbor_surjective M⟩
@[simp] theorem vectorFactorsEquivMatrixVertexChartNeighbors_apply (M : Mat ell m)
    (p : NonzeroVectorFactors ell m) :
    (vectorFactorsEquivMatrixVertexChartNeighbors M p).val =
      matrixVertex (M + rankOne p.1.val p.2.val) := rfl
end UniqueGamesTheorem.Inverse.MatrixChart
end
section
namespace UniqueGamesTheorem.Inverse.MatrixChart
open Matrix
end UniqueGamesTheorem.Inverse.MatrixChart
end
section
namespace UniqueGamesTheorem.Inverse.Shortcode
noncomputable section
open scoped BigOperators Matrix
namespace Slice
variable {ell m : ℕ}
public def rowMap (S : Slice ell m) : Vector ell →ₗ[F2] Vector S.rows :=
  Matrix.mulVecLin S.rowCoefficient
public def columnSpan (S : Slice ell m) : Submodule F2 (Vector m) :=
  Submodule.span F2 (Set.range S.columnCoefficient)
public abbrev Directions (S : Slice ell m) :=
  (Vector m ⧸ S.columnSpan) →ₗ[F2] S.rowMap.ker
public def directionMap (S : Slice ell m) (N : S.Directions) :
    Vector m →ₗ[F2] Vector ell :=
  S.rowMap.ker.subtype.comp (N.comp S.columnSpan.mkQ)
public def directionMatrix (S : Slice ell m) (N : S.Directions) : Mat ell m :=
  LinearMap.toMatrix' (S.directionMap N)
theorem directionMatrix_injective (S : Slice ell m) :
    Function.Injective S.directionMatrix := by
  intro N P h
  have hmap : S.directionMap N = S.directionMap P :=
    LinearMap.toMatrix'.injective h
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := S.columnSpan.mkQ_surjective x
  apply Subtype.ext
  exact congrArg (fun f : Vector m →ₗ[F2] Vector ell => f v) hmap
theorem directionMatrix_row (S : Slice ell m) (N : S.Directions)
    (i : Fin S.rows) (j : Fin m) :
    (∑ a, S.rowCoefficient i a * S.directionMatrix N a j) = 0 := by
  have h := (N (S.columnSpan.mkQ (Pi.single j 1))).property
  have hi := congrFun h i
  change (∑ a, S.rowCoefficient i a *
    (N (S.columnSpan.mkQ (Pi.single j 1)) : Vector ell) a) = 0 at hi
  exact hi
theorem directionMatrix_column (S : Slice ell m) (N : S.Directions)
    (i : Fin S.columns) :
    evaluate (S.directionMatrix N) (S.columnCoefficient i) = 0 := by
  have hq : S.columnSpan.mkQ (S.columnCoefficient i) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero S.columnSpan).mpr
    exact Submodule.subset_span ⟨i, rfl⟩
  change (S.directionMatrix N) *ᵥ (S.columnCoefficient i) = 0
  rw [directionMatrix, LinearMap.toMatrix'_mulVec]
  simp [directionMap, hq]
theorem contains_add_direction (S : Slice ell m) (M : Mat ell m)
    (hM : S.Contains M) (N : S.Directions) :
    S.Contains (M + S.directionMatrix N) := by
  constructor
  · intro i j
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hM.1 i j, S.directionMatrix_row N i j, add_zero]
  · intro i
    have hd := S.directionMatrix_column N i
    change evaluate (M + S.directionMatrix N) (S.columnCoefficient i) = _
    have he : evaluate (M + S.directionMatrix N) (S.columnCoefficient i) =
        evaluate M (S.columnCoefficient i) +
          evaluate (S.directionMatrix N) (S.columnCoefficient i) := by
      ext a
      simp [evaluate, add_mul, Finset.sum_add_distrib]
    rw [he, hM.2 i, hd, add_zero]
public def directionEmbedding (S : Slice ell m) (M : Mat ell m) (hM : S.Contains M) :
    S.Directions ↪ S.points where
  toFun N := ⟨M + S.directionMatrix N, by
    simp only [points, Finset.mem_filter, Finset.mem_univ, true_and]
    exact S.contains_add_direction M hM N⟩
  inj' := by
    intro N P h
    apply S.directionMatrix_injective
    exact add_left_cancel (congrArg Subtype.val h)
end Slice
end
end UniqueGamesTheorem.Inverse.Shortcode
end
section
namespace UniqueGamesTheorem.Inverse.Shortcode
noncomputable section
open scoped BigOperators Classical Matrix
namespace Slice
variable {ell m : ℕ}
theorem row_equations_iff (S : Slice ell m) (M : Mat ell m) :
    (∀ i j, (∑ a, S.rowCoefficient i a * M a j) = S.rowValue i j) ↔
      S.rowMap.comp (Matrix.toLin' M) = Matrix.toLin' S.rowValue := by
  let A : Matrix (Fin S.rows) (Fin ell) F2 := S.rowCoefficient
  let B : Matrix (Fin S.rows) (Fin m) F2 := S.rowValue
  change (∀ i j, (∑ a, A i a * M a j) = B i j) ↔
    (Matrix.toLin' A).comp (Matrix.toLin' M) = Matrix.toLin' B
  constructor
  · intro h
    have hm : A * M = B := by
      ext i j
      exact h i j
    rw [← Matrix.toLin'_mul, hm]
  · intro h
    have hm : A * M = B := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul]
      exact h
    intro i j
    exact congrFun (congrFun hm i) j
theorem contains_iff_inSlice (S : Slice ell m) (M₀ : Mat ell m)
    (hM₀ : S.Contains M₀) (M : Mat ell m) :
    S.Contains M ↔
      AffineWitness.InSlice S.rowMap S.columnSpan
        (Matrix.toLin' M₀) (Matrix.toLin' M) := by
  have hrow₀ := (S.row_equations_iff M₀).mp hM₀.1
  have hcol₀ : ∀ i, Matrix.toLin' M₀ (S.columnCoefficient i) =
      S.columnValue i := hM₀.2
  have heq := AffineWitness.explicit_slice_iff S.rowMap
    (Matrix.toLin' S.rowValue) S.columnCoefficient S.columnValue
    (Matrix.toLin' M₀) (Matrix.toLin' M) hrow₀ hcol₀
  constructor
  · intro hM
    exact heq.mp ⟨(S.row_equations_iff M).mp hM.1, hM.2⟩
  · intro hM
    have h := heq.mpr hM
    exact ⟨(S.row_equations_iff M).mpr h.1, h.2⟩
public def linearSliceEquiv (S : Slice ell m) (M₀ : Mat ell m)
    (hM₀ : S.Contains M₀) :
    S.points ≃ AffineWitness.Slice S.rowMap S.columnSpan (Matrix.toLin' M₀) where
  toFun M := ⟨Matrix.toLin' M.val,
    (S.contains_iff_inSlice M₀ hM₀ M.val).mp (by
      simpa only [points, Finset.mem_filter, Finset.mem_univ, true_and] using M.property)⟩
  invFun N := ⟨LinearMap.toMatrix' N.val, by
    simp only [points, Finset.mem_filter, Finset.mem_univ, true_and]
    apply (S.contains_iff_inSlice M₀ hM₀ _).mpr
    simpa only [Matrix.toLin'_toMatrix'] using N.property⟩
  left_inv M := by
    apply Subtype.ext
    exact LinearMap.toMatrix'_toLin' M.val
  right_inv N := by
    apply Subtype.ext
    exact Matrix.toLin'_toMatrix' N.val
theorem affineAgreement_eq_of_target_eq (S : Slice ell m)
    (f : Mat ell m → Vector ell) (z z' : Vector m) (u u' : Vector ell)
    (htarget : ∀ M, S.Contains M → evaluate M z' + u' = evaluate M z + u) :
    S.affineAgreement f z' u' = S.affineAgreement f z u := by
  unfold affineAgreement
  apply Finset.expect_congr rfl
  intro M hM
  have hcontains : S.Contains M := by
    simpa only [points, Finset.mem_filter, Finset.mem_univ, true_and] using hM
  rw [htarget M hcontains]
theorem affineAgreement_eq_of_linear_target_eq (S : Slice ell m)
    (M₀ : Mat ell m) (hM₀ : S.Contains M₀)
    (f : Mat ell m → Vector ell) (z z' : Vector m) (u u' : Vector ell)
    (htarget : ∀ M, AffineWitness.InSlice S.rowMap S.columnSpan
      (Matrix.toLin' M₀) M → M z' + u' = M z + u) :
    S.affineAgreement f z' u' = S.affineAgreement f z u := by
  apply S.affineAgreement_eq_of_target_eq f z z' u u'
  intro M hM
  exact htarget (Matrix.toLin' M) ((S.contains_iff_inSlice M₀ hM₀ M).mp hM)
end Slice
end
end UniqueGamesTheorem.Inverse.Shortcode
end
section
namespace UniqueGamesTheorem.Inverse.Shortcode
noncomputable section
open scoped BigOperators Classical
variable {ell m : ℕ}
public def functionalRow (e : Vector m →ₗ[F2] F2) : Vector m :=
  fun j => e (Pi.single j 1)
theorem toMatrix_shift (e : Vector m →ₗ[F2] F2) (h : Vector ell)
    (M : Mat ell m) :
    LinearMap.toMatrix' (AffineWitness.shift e h (Matrix.toLin' M)) =
      M + rankOne h (functionalRow e) := by
  rw [AffineWitness.shift, map_add, LinearMap.toMatrix'_toLin']
  congr 1
  ext i j
  simp only [LinearMap.toMatrix'_apply, LinearMap.smulRight_apply,
    Pi.smul_apply, smul_eq_mul, rankOne, functionalRow, mul_comm]
namespace Slice
theorem affineAgreement_eq_linear_ratio (S : Slice ell m)
    (M₀ : Mat ell m) (hM₀ : S.Contains M₀)
    (f : Mat ell m → Vector ell) (z : Vector m) (u : Vector ell) :
    S.affineAgreement f z u =
      (Nat.card {N : AffineWitness.Slice S.rowMap S.columnSpan (Matrix.toLin' M₀) //
        f (LinearMap.toMatrix' N.val) = N.val z + u} : ℝ) /
      (Nat.card (AffineWitness.Slice S.rowMap S.columnSpan (Matrix.toLin' M₀)) : ℝ) := by
  unfold affineAgreement
  apply finset_expect_indicator_eq_card_ratio_of_equiv S.points
    (fun M => f M = evaluate M z + u) (S.linearSliceEquiv M₀ hM₀)
    (fun N => f (LinearMap.toMatrix' N.val) = N.val z + u)
  intro M
  change (f M.val = evaluate M.val z + u) ↔
    (f (LinearMap.toMatrix' (Matrix.toLin' M.val)) = Matrix.toLin' M.val z + u)
  rw [LinearMap.toMatrix'_toLin']
  rfl
theorem first_bit_normalization (S : Slice ell m)
    (M₀ : Mat ell m) (hM₀ : S.Contains M₀)
    (e : Vector m →ₗ[F2] F2)
    (f : Mat ell m → Vector ell) (z : Vector m) (u : Vector ell)
    (hfold : ∀ (h : S.rowMap.ker) M,
      f (M + rankOne h (functionalRow e)) = f M + h)
    (α : ℝ) (hα : 0 < α) (hgood : α / 2 ≤ S.affineAgreement f z u)
    (hsmall : 1 / (2 : ℝ) ^ (ell - S.rows) < α / 8) :
    ∃ z' : Vector m, ∃ u' : Vector ell, e z' = 1 ∧
      S.affineAgreement f z' u' = S.affineAgreement f z u ∧
      ∀ M, S.Contains M → evaluate M z' + u' = evaluate M z + u := by
  let F : (Vector m →ₗ[F2] Vector ell) → Vector ell :=
    fun N => f (LinearMap.toMatrix' N)
  have hfold' : ∀ (h : S.rowMap.ker) N,
      F (AffineWitness.shift e h N) = F N + h := by
    intro h N
    have hs : LinearMap.toMatrix' (AffineWitness.shift e h N) =
        LinearMap.toMatrix' N + rankOne h (functionalRow e) := by
      simpa only [Matrix.toLin'_toMatrix'] using toMatrix_shift e h (LinearMap.toMatrix' N)
    exact (congrArg f hs).trans (hfold h (LinearMap.toMatrix' N))
  have hgood' := hgood
  rw [S.affineAgreement_eq_linear_ratio M₀ hM₀ f z u] at hgood'
  obtain ⟨z', u', he, ht⟩ := AffineWitness.first_bit_witness e S.rowMap S.columnSpan
    (Matrix.toLin' M₀) z u F hfold' α hα hgood' hsmall
  refine ⟨z', u', he, S.affineAgreement_eq_of_linear_target_eq M₀ hM₀ f z z' u u' ht, ?_⟩
  intro M hM
  exact ht (Matrix.toLin' M) ((S.contains_iff_inSlice M₀ hM₀ M).mp hM)
end Slice
end
end UniqueGamesTheorem.Inverse.Shortcode
end
section
namespace UniqueGamesTheorem.Inverse.RowErasureDescriptions
open UniqueGamesTheorem.Inverse.Shortcode
open scoped BigOperators
noncomputable section
public abbrev RowMap (ell r : ℕ) := Fin r → Vector ell
public abbrev Description (ell m r : ℕ) :=
  (Fin r → Vector ell) × (Fin r → Vector m) ×
    (Fin r → Vector m) × (Fin r → Vector ell) × Vector m × Vector ell
public def Description.toSlice {ell m r : ℕ} (d : Description ell m r) : Slice ell m where
  rows := r
  columns := r
  rowCoefficient := d.1
  rowValue := d.2.1
  columnCoefficient := d.2.2.1
  columnValue := d.2.2.2.1
public def Description.coefficient {ell m r : ℕ} (d : Description ell m r) : Vector m :=
  d.2.2.2.2.1
public def Description.intercept {ell m r : ℕ} (d : Description ell m r) : Vector ell :=
  d.2.2.2.2.2
public def padZero {n r : ℕ} {V : Type 0} [Zero V] (f : Fin n → V) : Fin r → V :=
  fun i => if h : i.val < n then f ⟨i.val, h⟩ else 0
public def padSlice {ell m : ℕ} (S : Slice ell m) (r : ℕ) : Slice ell m where
  rows := r
  columns := r
  rowCoefficient := padZero S.rowCoefficient
  rowValue := padZero S.rowValue
  columnCoefficient := padZero S.columnCoefficient
  columnValue := padZero S.columnValue
public def describe {ell m r : ℕ} (S : Slice ell m)
    (z : Vector m) (u : Vector ell) : Description ell m r :=
  (padZero S.rowCoefficient, padZero S.rowValue,
    padZero S.columnCoefficient, padZero S.columnValue, z, u)
@[simp] theorem describe_toSlice {ell m r : ℕ} (S : Slice ell m)
    (z : Vector m) (u : Vector ell) :
    (describe (r := r) S z u).toSlice = padSlice S r := rfl
@[simp] theorem describe_coefficient {ell m r : ℕ} (S : Slice ell m)
    (z : Vector m) (u : Vector ell) : (describe (r := r) S z u).coefficient = z := rfl
@[simp] theorem describe_intercept {ell m r : ℕ} (S : Slice ell m)
    (z : Vector m) (u : Vector ell) : (describe (r := r) S z u).intercept = u := rfl
end
end UniqueGamesTheorem.Inverse.RowErasureDescriptions
end
end OAI
end
-- [MOD 111] OAI.Computability.UniqueGames.Inverse.RowErasureMatrixLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Inverse.RowErasureMatrix
open UniqueGamesTheorem.Inverse.Shortcode
open UniqueGamesTheorem.Inverse.RowErasure
open UniqueGamesTheorem.Inverse.RowErasureDescriptions
open scoped BigOperators Classical
noncomputable section
public def rowAdvice {ell m r : ℕ} (A : RowMap ell r) (M : Mat ell m) : Mat r m :=
  fun i j => ∑ a, A i a * M a j
public def family (ell m r : ℕ) :
    SliceFamily (Mat ell m) (Vector ell) (RowMap ell r) (Mat r m)
      (Description ell m r) where
  advice := rowAdvice
  rowMap := fun d => d.1
  rowValue := fun d => d.2.1
  points := fun d => d.toSlice.points
  target := fun d M => evaluate M d.coefficient + d.intercept
  points_row := by
    intro d M hM
    have h : d.toSlice.Contains M := (Finset.mem_filter.mp hM).2
    funext i j
    exact h.1 i j
theorem family_agreement {ell m r : ℕ} (d : Description ell m r)
    (f : Mat ell m → Vector ell) :
    (family ell m r).agreement f d =
      d.toSlice.affineAgreement f d.coefficient d.intercept := by
  unfold SliceFamily.agreement Slice.affineAgreement
  apply Finset.expect_congr rfl
  intro M _
  change indicator (f M = evaluate M d.coefficient + d.intercept) = _
  by_cases h : f M = evaluate M d.coefficient + d.intercept
  · simp [indicator, h]
  · simp [indicator, h]
public abbrev Samples (ell m : ℕ) := Mat ell m × Vector ell × Vector m
public def right {ell m : ℕ} (e : Samples ell m) : Mat ell m :=
  e.1 + rankOne e.2.1 e.2.2
end
end UniqueGamesTheorem.Inverse.RowErasureMatrix
end
section
namespace UniqueGamesTheorem.Inverse.RowErasureMatrix
open UniqueGamesTheorem.Inverse.Shortcode
open UniqueGamesTheorem.Inverse.RowErasure
open UniqueGamesTheorem.Inverse.RowErasureDescriptions
open scoped BigOperators
noncomputable section
end
end UniqueGamesTheorem.Inverse.RowErasureMatrix
end
section
namespace UniqueGamesTheorem.Inverse.RowErasureMatrix
open UniqueGamesTheorem.Inverse.Shortcode
open UniqueGamesTheorem.Inverse.RowErasure
open UniqueGamesTheorem.Inverse.RowErasureDescriptions
open scoped BigOperators
noncomputable section
end
end UniqueGamesTheorem.Inverse.RowErasureMatrix
end
section
namespace UniqueGamesTheorem.Inverse.RowErasure
noncomputable section
variable {X Y A S D : Type 0}
public def SliceFamily.chosenDescription (F : SliceFamily X Y A S D)
    (f : X → Y) (α : ℝ) (a : A) (s : S)
    (hgood : F.GoodAdvice f α a s) : D :=
  Classical.choose hgood
theorem SliceFamily.chosenDescription_spec (F : SliceFamily X Y A S D)
    (f : X → Y) (α : ℝ) (a : A) (s : S)
    (hgood : F.GoodAdvice f α a s) :
    F.rowMap (F.chosenDescription f α a s hgood) = a ∧
      F.rowValue (F.chosenDescription f α a s hgood) = s ∧
      (F.points (F.chosenDescription f α a s hgood)).Nonempty ∧
      α / 2 ≤ F.agreement f (F.chosenDescription f α a s hgood) :=
  Classical.choose_spec hgood
public def SliceFamily.selectedDescription (F : SliceFamily X Y A S D)
    (f : X → Y) (α : ℝ) (a : A) (s : S) : Option D := by
  classical
  exact if hgood : F.GoodAdvice f α a s then
    some (F.chosenDescription f α a s hgood) else none
public def SliceFamily.selectedEvent (F : SliceFamily X Y A S D)
    (f : X → Y) (α : ℝ) (a : A) (x : X) : Prop :=
  ∃ d, F.selectedDescription f α a (F.advice a x) = some d ∧ x ∈ F.points d
public def SliceFamily.selectedMatch (F : SliceFamily X Y A S D)
    (f : X → Y) (α : ℝ) (a : A) (x : X) : Prop :=
  ∃ d, F.selectedDescription f α a (F.advice a x) = some d ∧
    x ∈ F.points d ∧ f x = F.target d x
end
end UniqueGamesTheorem.Inverse.RowErasure
end
section
namespace UniqueGamesTheorem.Inverse.RowErasureDescriptions
open UniqueGamesTheorem.Inverse.Shortcode
public def Description.withTarget {ell m r : ℕ} (d : Description ell m r)
    (z : Vector m) (u : Vector ell) : Description ell m r :=
  (d.1, d.2.1, d.2.2.1, d.2.2.2.1, z, u)
@[simp] theorem Description.withTarget_toSlice {ell m r : ℕ}
    (d : Description ell m r) (z : Vector m) (u : Vector ell) :
    (d.withTarget z u).toSlice = d.toSlice := rfl
@[simp] theorem Description.withTarget_coefficient {ell m r : ℕ}
    (d : Description ell m r) (z : Vector m) (u : Vector ell) :
    (d.withTarget z u).coefficient = z := rfl
@[simp] theorem Description.withTarget_intercept {ell m r : ℕ}
    (d : Description ell m r) (z : Vector m) (u : Vector ell) :
    (d.withTarget z u).intercept = u := rfl
end UniqueGamesTheorem.Inverse.RowErasureDescriptions
namespace UniqueGamesTheorem.Inverse.RowErasureMatrix
open UniqueGamesTheorem.Inverse.Shortcode
open UniqueGamesTheorem.Inverse.RowErasure
open UniqueGamesTheorem.Inverse.RowErasureDescriptions
noncomputable section
variable {ell m r : ℕ}
theorem exists_normalizedChosenDescription
    (f : Mat ell m → Vector ell) (α : ℝ) (A : RowMap ell r) (S : Mat r m)
    (hgood : (family ell m r).GoodAdvice f α A S)
    (e : Vector m →ₗ[F2] F2)
    (hfold : ∀ (h : Vector ell) M,
      f (M + rankOne h (functionalRow e)) = f M + h)
    (hα : 0 < α) (hsmall : 1 / (2 : ℝ) ^ (ell - r) < α / 8) :
    let d₀ := (family ell m r).chosenDescription f α A S hgood
    ∃ d : Description ell m r,
      (family ell m r).rowMap d = A ∧
      (family ell m r).rowValue d = S ∧
      ((family ell m r).points d).Nonempty ∧
      α / 2 ≤ (family ell m r).agreement f d ∧
      e d.coefficient = 1 ∧
      d.toSlice = d₀.toSlice ∧
      (family ell m r).agreement f d = (family ell m r).agreement f d₀ ∧
      ∀ M, M ∈ (family ell m r).points d₀ →
        (family ell m r).target d M = (family ell m r).target d₀ M := by
  classical
  let d₀ := (family ell m r).chosenDescription f α A S hgood
  obtain ⟨hrow, hvalue, hnonempty, hagree⟩ :=
    (family ell m r).chosenDescription_spec f α A S hgood
  obtain ⟨M₀, hM₀⟩ := hnonempty
  have hcontains : d₀.toSlice.Contains M₀ := by
    exact (Finset.mem_filter.mp hM₀).2
  have hagree' : α / 2 ≤ d₀.toSlice.affineAgreement f d₀.coefficient d₀.intercept := by
    exact (family_agreement d₀ f) ▸ hagree
  obtain ⟨z, u, hfirst, heq, htarget⟩ :=
    d₀.toSlice.first_bit_normalization M₀ hcontains e f d₀.coefficient d₀.intercept
      (fun h M => hfold h M) α hα hagree' hsmall
  have heq' : (family ell m r).agreement f (d₀.withTarget z u) =
      (family ell m r).agreement f d₀ := by
    rw [family_agreement, family_agreement]
    exact heq
  refine ⟨d₀.withTarget z u, hrow, hvalue, ⟨M₀, hM₀⟩, ?_, hfirst, rfl, heq', ?_⟩
  · exact heq'.symm ▸ hagree
  · intro M hM
    exact htarget M (Finset.mem_filter.mp hM).2
public def normalizedChosenDescription
    (f : Mat ell m → Vector ell) (α : ℝ) (A : RowMap ell r) (S : Mat r m)
    (hgood : (family ell m r).GoodAdvice f α A S)
    (e : Vector m →ₗ[F2] F2)
    (hfold : ∀ (h : Vector ell) M,
      f (M + rankOne h (functionalRow e)) = f M + h)
    (hα : 0 < α) (hsmall : 1 / (2 : ℝ) ^ (ell - r) < α / 8) :
    Description ell m r :=
  Classical.choose (exists_normalizedChosenDescription f α A S hgood e hfold hα hsmall)
theorem normalizedChosenDescription_spec
    (f : Mat ell m → Vector ell) (α : ℝ) (A : RowMap ell r) (S : Mat r m)
    (hgood : (family ell m r).GoodAdvice f α A S)
    (e : Vector m →ₗ[F2] F2)
    (hfold : ∀ (h : Vector ell) M,
      f (M + rankOne h (functionalRow e)) = f M + h)
    (hα : 0 < α) (hsmall : 1 / (2 : ℝ) ^ (ell - r) < α / 8) :
    let d₀ := (family ell m r).chosenDescription f α A S hgood
    let d := normalizedChosenDescription f α A S hgood e hfold hα hsmall
    (family ell m r).rowMap d = A ∧
      (family ell m r).rowValue d = S ∧
      ((family ell m r).points d).Nonempty ∧
      α / 2 ≤ (family ell m r).agreement f d ∧
      e d.coefficient = 1 ∧
      d.toSlice = d₀.toSlice ∧
      (family ell m r).agreement f d = (family ell m r).agreement f d₀ ∧
      ∀ M, M ∈ (family ell m r).points d₀ →
        (family ell m r).target d M = (family ell m r).target d₀ M :=
  Classical.choose_spec
    (exists_normalizedChosenDescription f α A S hgood e hfold hα hsmall)
end
end UniqueGamesTheorem.Inverse.RowErasureMatrix
end
section
namespace UniqueGamesTheorem.Inverse.RowErasure.SelectionPartition
open scoped BigOperators Classical
noncomputable section
variable {X S : Type 0} [Fintype X] [Fintype S]
public def fiber (observe : X → S) (s : S) : Finset X :=
  Finset.univ.filter fun x => observe x = s
public def event (observe : X → S) (good : S → Prop) (chosen : S → Finset X)
    (x : X) : Prop :=
  good (observe x) ∧ x ∈ chosen (observe x)
public def matchEvent (observe : X → S) (good : S → Prop) (chosen : S → Finset X)
    (hit : S → X → Prop) (x : X) : Prop :=
  event observe good chosen x ∧ hit (observe x) x
end
end UniqueGamesTheorem.Inverse.RowErasure.SelectionPartition
end
section
namespace UniqueGamesTheorem.Inverse.Shortcode.Slice
noncomputable section
open scoped BigOperators Matrix
variable {ell m : ℕ}
end
end UniqueGamesTheorem.Inverse.Shortcode.Slice
end
end OAI
end
-- [MOD 112] OAI.Computability.UniqueGames.Decoding.MatrixCoordinates
section
namespace OAI
section
namespace UniqueGamesTheorem.Decoder.MatrixCoordinates
open Integration.BinaryLinear Reduction
open scoped BigOperators Classical
noncomputable section
open scoped Classical
local instance homFintype {D F : Type 0}
    [AddCommGroup D] [Module F2 D] [AddCommGroup F] [Module F2 F]
    [Fintype D] [Fintype F] : Fintype (D →ₗ[F2] F) :=
  Fintype.ofInjective (fun M : D →ₗ[F2] F => (M : D → F)) DFunLike.coe_injective
public def domainCoordinates (k : ℕ) :
    ActualHomogeneous.E k ≃ₗ[F2] (Fin (1 + 2 * k) → F2) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [ActualHomogeneous.finrank_E, Module.finrank_fin_fun])
public def changeDomain {D E K : Type 0} [AddCommGroup D] [Module F2 D]
    [AddCommGroup E] [Module F2 E] [AddCommGroup K] [Module F2 K]
    (e : D ≃ₗ[F2] E) : (D →ₗ[F2] K) ≃ₗ[F2] (E →ₗ[F2] K) where
  toFun M := M.comp e.symm.toLinearMap
  invFun M := M.comp e.toLinearMap
  left_inv M := by ext x; simp
  right_inv M := by ext x; simp
  map_add' M N := by ext x; rfl
  map_smul' c M := by ext x; rfl
public def mapEquiv (k ell : ℕ) :
    (ActualHomogeneous.E k →ₗ[F2] (Fin ell → F2)) ≃ₗ[F2]
      Inverse.Shortcode.Mat ell (1 + 2 * k) :=
  (changeDomain (domainCoordinates k)).trans LinearMap.toMatrix'
@[simp] theorem mapEquiv_apply (k ell : ℕ)
    (M : ActualHomogeneous.E k →ₗ[F2] (Fin ell → F2)) :
    mapEquiv k ell M = LinearMap.toMatrix' (M.comp (domainCoordinates k).symm.toLinearMap) :=
  rfl
public def functionalEquiv (k : ℕ) :
    (ActualHomogeneous.E k →ₗ[F2] F2) ≃ₗ[F2] (Fin (1 + 2 * k) → F2) :=
  (changeDomain (domainCoordinates k)).trans ((Pi.basisFun F2 (Fin (1 + 2 * k))).constr F2).symm
@[simp] theorem functionalEquiv_apply (k : ℕ)
    (l : ActualHomogeneous.E k →ₗ[F2] F2) (j : Fin (1 + 2 * k)) :
    functionalEquiv k l j = l ((domainCoordinates k).symm (Pi.single j 1)) := by
  simp [functionalEquiv, changeDomain, Module.Basis.constr_symm_apply, Pi.basisFun_apply]
theorem mapEquiv_rankOne (k ell : ℕ) (l : ActualHomogeneous.E k →ₗ[F2] F2)
    (a : Fin ell → F2) :
    mapEquiv k ell (l.smulRight a) = Inverse.Shortcode.rankOne a (functionalEquiv k l) := by
  ext i j
  simp [Inverse.Shortcode.rankOne, mul_comm]
theorem mapEquiv_symm_add_rankOne (k ell : ℕ)
    (M : Inverse.Shortcode.Mat ell (1 + 2 * k))
    (l : ActualHomogeneous.E k →ₗ[F2] F2) (a : Fin ell → F2) :
    (mapEquiv k ell).symm (M + Inverse.Shortcode.rankOne a (functionalEquiv k l)) =
      (mapEquiv k ell).symm M + l.smulRight a := by
  apply (mapEquiv k ell).injective
  rw [LinearEquiv.apply_symm_apply, map_add, LinearEquiv.apply_symm_apply, mapEquiv_rankOne]
public def coordinateTau (k : ℕ) : (Fin (1 + 2 * k) → F2) →ₗ[F2] F2 :=
  ActualHomogeneous.tau.comp (domainCoordinates k).symm.toLinearMap
theorem functionalEquiv_tau (k : ℕ) :
    functionalEquiv k ActualHomogeneous.tau =
      Inverse.Shortcode.functionalRow (coordinateTau k) := by
  ext j
  rw [functionalEquiv_apply]
  rfl
theorem mapEquiv_symm_firstBit_shift (k ell : ℕ)
    (M : Inverse.Shortcode.Mat ell (1 + 2 * k)) (a : Fin ell → F2) :
    (mapEquiv k ell).symm
        (M + Inverse.Shortcode.rankOne a (Inverse.Shortcode.functionalRow (coordinateTau k))) =
      (mapEquiv k ell).symm M + ActualHomogeneous.tau.smulRight a := by
  rw [← functionalEquiv_tau]
  exact mapEquiv_symm_add_rankOne k ell M ActualHomogeneous.tau a
theorem indicator_congr (P Q : Prop) (dP : Decidable P) (dQ : Decidable Q)
    (h : P ↔ Q) : @ite ℝ P dP 1 0 = @ite ℝ Q dQ 1 0 := by
  cases propext h
  cases Subsingleton.elim dP dQ
  rfl
theorem shortcodeAcceptance_eq (k ell : ℕ)
    (f : (ActualHomogeneous.E k →ₗ[F2] (Fin ell → F2)) → (Fin ell → F2)) :
    SurrogateFibers.shortcodeAcceptance f =
      Inverse.Shortcode.equalityAcceptance (fun M => f ((mapEquiv k ell).symm M)) := by
  unfold SurrogateFibers.shortcodeAcceptance Inverse.Shortcode.equalityAcceptance
  apply Fintype.expect_equiv (mapEquiv k ell).toEquiv
  intro M
  apply Finset.expect_congr rfl
  intro a _
  apply Fintype.expect_equiv (functionalEquiv k).toEquiv
  intro l
  simp only [LinearEquiv.coe_toEquiv, mapEquiv_symm_add_rankOne,
    LinearEquiv.symm_apply_apply]
  exact indicator_congr _ _ _ _ Iff.rfl
end
end UniqueGamesTheorem.Decoder.MatrixCoordinates
end
end OAI
end
-- [MOD 113] OAI.Computability.UniqueGames.Analysis.A13IndexLemmas
section
namespace OAI
section
noncomputable section
namespace UniqueGamesTheorem.Appendix.A13Index
open Module
open UniqueGamesTheorem.Integration.BinaryLinear (F2)
open UniqueGamesTheorem.Fourier.MatrixRestrictions (order)
variable {E F : Type 0} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F]
public abbrev Triple := LinearIdentities.A4Index (K := F2) (W := F) (V := E)
public def weakA (q : Triple (E := E) (F := F)) : Submodule F2 E :=
  q.2.2.range.comap q.1.mkQ
public def weakB (q : Triple (E := E) (F := F)) : Submodule F2 F :=
  q.2.2.ker.map q.2.1.subtype
theorem recover_weakA {A : Submodule F2 E} {B : Submodule F2 F}
    (p : A4IndexCount.Index A B) : weakA p.val = A := by
  rcases p with ⟨⟨A0, B0, X⟩, hA, hB, hK, hR⟩
  change X.range.comap A0.mkQ = A
  rw [hR]
  ext a
  change A0.mkQ a ∈ A.map A0.mkQ ↔ a ∈ A
  constructor
  · intro ha
    rcases Submodule.mem_map.mp ha with ⟨v, hv, he⟩
    have hm : a - v ∈ A0 := by
      apply (Submodule.Quotient.mk_eq_zero A0).mp
      change A0.mkQ (a - v) = 0
      rw [map_sub, he, sub_self]
    simpa only [sub_add_cancel] using A.add_mem (hA hm) hv
  · intro ha
    exact Submodule.mem_map.mpr ⟨a, ha, rfl⟩
theorem recover_weakB {A : Submodule F2 E} {B : Submodule F2 F}
    (p : A4IndexCount.Index A B) : weakB p.val = B := by
  rcases p with ⟨⟨A0, B0, X⟩, hA, hB, hK, hR⟩
  change X.ker.map B0.subtype = B
  rw [hK]
  ext b
  constructor
  · intro hb
    rcases Submodule.mem_map.mp hb with ⟨v, hv, rfl⟩
    exact hv
  · intro hb
    exact Submodule.mem_map.mpr ⟨⟨b, hB hb⟩, hb, rfl⟩
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
omit [FiniteDimensional F2 F] in
theorem dim_weakA {A : Submodule F2 E} {B : Submodule F2 F}
    (p : A4IndexCount.Index A B) :
    finrank F2 A = finrank F2 p.val.1 + finrank F2 p.val.2.2.range := by
  rcases p with ⟨⟨A0, B0, X⟩, hA, hB, hK, hR⟩
  change finrank F2 A = finrank F2 A0 + finrank F2 X.range
  let Q := A4IndexCount.quotientRestriction A0 A
  have hQR : Q.range = X.range := by
    rw [hR]
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact Submodule.mem_map.mpr ⟨a.val, a.property, rfl⟩
    · intro hz
      rcases Submodule.mem_map.mp hz with ⟨a, ha, he⟩
      exact ⟨⟨a, ha⟩, he⟩
  have hQK : finrank F2 Q.ker = finrank F2 A0 := by
    rw [A4IndexCount.ker_quotientRestriction]
    exact (SubmoduleInterval.lowerIntervalSpaceEquiv A ⟨A0, hA⟩).finrank_eq.symm
  have h := Q.finrank_range_add_finrank_ker
  rw [hQR, hQK] at h
  omega
omit [FiniteDimensional F2 E] in
theorem codim_weakB {A : Submodule F2 E} {B : Submodule F2 F}
    (p : A4IndexCount.Index A B) :
    finrank F2 (F ⧸ B) =
      finrank F2 (F ⧸ p.val.2.1) + finrank F2 p.val.2.2.range := by
  rcases p with ⟨⟨A0, B0, X⟩, hA, hB, hK, hR⟩
  change finrank F2 (F ⧸ B) = finrank F2 (F ⧸ B0) + finrank F2 X.range
  have hKB : finrank F2 X.ker = finrank F2 B := by
    rw [hK]
    exact (SubmoduleInterval.lowerIntervalSpaceEquiv B0 ⟨B, hB⟩).finrank_eq.symm
  have h := X.finrank_range_add_finrank_ker
  rw [hKB] at h
  have hBdim := B.finrank_quotient_add_finrank
  have hB0dim := B0.finrank_quotient_add_finrank
  omega
public def size (q : Triple (E := E) (F := F)) : Nat :=
  order q.1 q.2.1 + finrank F2 q.2.2.range
theorem weak_order {A : Submodule F2 E} {B : Submodule F2 F}
    (p : A4IndexCount.Index A B) :
    order A B = order p.val.1 p.val.2.1 + 2 * finrank F2 p.val.2.2.range := by
  have ha := dim_weakA p
  have hb := codim_weakB p
  dsimp only [order]
  omega
theorem order_eq_zero_iff (A : Submodule F2 E) (B : Submodule F2 F) :
    order A B = 0 ↔ A = ⊥ ∧ B = ⊤ := by
  constructor
  · intro h
    change finrank F2 A + finrank F2 (F ⧸ B) = 0 at h
    have ha : finrank F2 A = 0 := by omega
    have hb : finrank F2 (F ⧸ B) = 0 := by omega
    refine ⟨Submodule.finrank_eq_zero.mp ha, ?_⟩
    apply Submodule.eq_top_iff_finrank_eq.mpr
    have hq := B.finrank_quotient_add_finrank
    omega
  · rintro ⟨rfl, rfl⟩
    simpa [order] using
      (Module.finrank_eq_zero_of_subsingleton F2 (F ⧸ (⊤ : Submodule F2 F)))
theorem valid_positive_iff {A : Submodule F2 E} {B : Submodule F2 F}
    (p : A4IndexCount.Index A B) :
    (A, B) ≠ (⊥, ⊤) ↔ 0 < size p.val := by
  have h := weak_order p
  constructor
  · intro hp
    by_contra ht
    have hz : order A B = 0 := by
      dsimp only [size] at ht
      omega
    rcases (order_eq_zero_iff A B).mp hz with ⟨hA, hB⟩
    exact hp (Prod.ext hA hB)
  · intro ht hp
    have hAB : A = ⊥ ∧ B = ⊤ := Prod.mk.inj hp
    have hz := (order_eq_zero_iff A B).mpr hAB
    dsimp only [size] at ht
    omega
public abbrev WeakPositive :=
  {p : Submodule F2 E × Submodule F2 F // p ≠ (⊥, ⊤)}
public abbrev PositiveWitness :=
  Σ p : WeakPositive (E := E) (F := F), A4IndexCount.Index p.val.1 p.val.2
public abbrev PositiveTriple := {q : Triple (E := E) (F := F) // 0 < size q}
public abbrev BoundedPositiveTriple (d : Nat) :=
  {q : Triple (E := E) (F := F) // 0 < size q ∧ size q ≤ d}
public def positiveMap (p : PositiveWitness (E := E) (F := F)) :
    PositiveTriple (E := E) (F := F) :=
  ⟨p.2.val, (valid_positive_iff p.2).mp p.1.property⟩
theorem positiveMap_injective :
    Function.Injective (positiveMap (E := E) (F := F)) := by
  rintro ⟨⟨⟨A, B⟩, hp⟩, p⟩ ⟨⟨⟨A', B'⟩, hp'⟩, p'⟩ he
  have hraw : p.val = p'.val := congrArg Subtype.val he
  have hA : A = A' := by
    calc
      A = weakA p.val := (recover_weakA p).symm
      _ = weakA p'.val := congrArg weakA hraw
      _ = A' := recover_weakA p'
  have hB : B = B' := by
    calc
      B = weakB p.val := (recover_weakB p).symm
      _ = weakB p'.val := congrArg weakB hraw
      _ = B' := recover_weakB p'
  cases hA
  cases hB
  have hpp : p = p' := Subtype.ext hraw
  cases hpp
  rfl
@[simp] theorem positiveMap_val (p : PositiveWitness (E := E) (F := F)) :
    (positiveMap p).val = p.2.val := rfl
public def tripleFintype [Finite E] [Finite F] :
    Fintype (Triple (E := E) (F := F)) := by
  classical
  letI : Fintype (Submodule F2 E) := SubspaceExtensions.subspaceFintype
  letI : Fintype (Submodule F2 F) := SubspaceExtensions.subspaceFintype
  letI (A : Submodule F2 E) : Finite (E ⧸ A) :=
    Finite.of_surjective A.mkQ A.mkQ_surjective
  letI (A : Submodule F2 E) (B : Submodule F2 F) :
      Fintype (B →ₗ[F2] (E ⧸ A)) := by
    letI : Fintype B := Fintype.ofFinite _
    letI : Fintype (E ⧸ A) := Fintype.ofFinite _
    exact Fintype.ofInjective (fun L : B →ₗ[F2] (E ⧸ A) =>
      (L : B → E ⧸ A)) DFunLike.coe_injective
  exact inferInstance
public def weakPositiveFintype [Finite E] [Finite F] :
    Fintype (WeakPositive (E := E) (F := F)) := by
  classical
  letI : Fintype (Submodule F2 E) := SubspaceExtensions.subspaceFintype
  letI : Fintype (Submodule F2 F) := SubspaceExtensions.subspaceFintype
  exact inferInstance
public def geometricIndexFintype [Finite E] [Finite F]
    (A : Submodule F2 E) (B : Submodule F2 F) :
    Fintype (A4IndexCount.Index A B) := by
  classical
  letI := tripleFintype (E := E) (F := F)
  exact inferInstance
public def positiveWitnessFintype [Finite E] [Finite F] :
    Fintype (PositiveWitness (E := E) (F := F)) := by
  classical
  letI := weakPositiveFintype (E := E) (F := F)
  letI (A : Submodule F2 E) (B : Submodule F2 F) := geometricIndexFintype A B
  exact inferInstance
public def positiveTripleFintype [Finite E] [Finite F] :
    Fintype (PositiveTriple (E := E) (F := F)) := by
  classical
  letI := tripleFintype (E := E) (F := F)
  exact inferInstance
public def boundedPositiveTripleFintype [Finite E] [Finite F] (d : Nat) :
    Fintype (BoundedPositiveTriple (E := E) (F := F) d) := by
  classical
  letI := tripleFintype (E := E) (F := F)
  exact inferInstance
end UniqueGamesTheorem.Appendix.A13Index
end
end
section
namespace UniqueGamesTheorem.Appendix.LevelInequality
open scoped BigOperators
variable {α : Type 0} [Fintype α]
public def IsBoolean (f : α → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1
end UniqueGamesTheorem.Appendix.LevelInequality
noncomputable section
namespace UniqueGamesTheorem.Appendix.LevelInequality
open scoped BigOperators
open UniqueGamesTheorem.Fourier.MatrixCharacters UniqueGamesTheorem.Fourier.MatrixFourier
section ActualLinearMaps
variable {E F : Type 0}
variable [AddCommGroup E] [Module F2 E] [AddCommGroup F] [Module F2 F]
variable [FiniteDimensional F2 E] [FiniteDimensional F2 F]
variable [Fintype (E →ₗ[F2] F)] [Fintype (F →ₗ[F2] E)]
public def frequencyRank (S : F →ₗ[F2] E) : ℕ := Module.finrank F2 (LinearMap.range S)
public def rankLevel (d : ℕ) (f : (E →ₗ[F2] F) → ℝ) : (E →ₗ[F2] F) → ℝ :=
  ∑ S with frequencyRank S = d,
    linearCoeff f S • (fun X => (linearTraceCharacter S X).re)
variable [Finite E] [Finite F]
public def Theorem23 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (ρ : ℝ), 0 < ρ → ρ < 1 →
    ∀ (f : (E →ₗ[F2] F) → ℝ), IsBoolean f →
      (∀ (A : Submodule F2 E) (B : Submodule F2 F) (T : E →ₗ[F2] F),
        UniqueGamesTheorem.Fourier.MatrixRestrictions.order A B ≤ d →
          (𝔼 N, UniqueGamesTheorem.Fourier.MatrixRestrictions.restrict f A B T N) ≤ ρ) →
      (𝔼 X, rankLevel d f X ^ 2) ≤
        (2 : ℝ) ^ (30 * d * d) * ρ ^ ((1 : ℝ) / 4) * (𝔼 X, f X ^ 2)
end ActualLinearMaps
end UniqueGamesTheorem.Appendix.LevelInequality
end
end
section
noncomputable section
open scoped BigOperators
namespace UniqueGamesTheorem.Appendix.A5Scalar
end UniqueGamesTheorem.Appendix.A5Scalar
end
end
section
noncomputable section
open scoped BigOperators
namespace UniqueGamesTheorem.Appendix.A5WeightedReindex
open scoped Classical
variable {α β : Type 0} [Fintype α] [Fintype β]
end UniqueGamesTheorem.Appendix.A5WeightedReindex
end
end
end OAI
end
-- [MOD 114] OAI.Computability.UniqueGames.Analysis.DyadicError
section
namespace OAI
section
noncomputable section
open scoped BigOperators
namespace UniqueGamesTheorem.Appendix.DyadicError
end UniqueGamesTheorem.Appendix.DyadicError
end
end
end OAI
end

public class UgcCut2 : Prop where
  t0 : ∀ {V : Type 0} {W : Type 0} [inst : AddCommGroup V] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] (A : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V) (B : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W), LE.le (Nat.card (OAI.UniqueGamesTheorem.Appendix.A4IndexCount.Index A B)) (HPow.hPow (2 : Nat) (HMul.hMul (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : V) => Membership.mem A x)) (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (HasQuotient.Quotient W B))))
  t1 : ∀ {K : Type 0} [inst : Field K] {U : Type 0} {L : Type 0} {T : Type 0} [inst_1 : AddCommGroup U] [inst_2 : Module K U] [inst_3 : AddCommGroup L] [inst_4 : Module K L] [inst_5 : AddCommGroup T] [inst_6 : Module K T] (X : LinearMap (RingHom.id K) U L) (P : LinearMap (RingHom.id K) U T) (hker : LE.le (LinearMap.ker X) (LinearMap.ker P)), Eq (LinearMap.range (OAI.UniqueGamesTheorem.Appendix.A4IndexCount.factorViaRange X P hker)) (LinearMap.range P)
  t2 : ∀ {d : Nat}, LE.le (1 : Nat) d → LE.le (HMul.hMul (162 : Real) (HAdd.hAdd (Inv.inv (HPow.hPow (2 : Real) (HMul.hMul (HMul.hMul (94 : Nat) d) d))) (Inv.inv (HPow.hPow (2 : Real) (HSub.hSub (HMul.hMul (31 : Nat) d) (1 : Nat)))))) (1 : Real)
  t3 : ∀ {α : Type 0} {β : Type 0} [inst : Fintype α] [inst_1 : Fintype β] (d : Nat), LE.le (1 : Nat) d → ∀ (result : α → β) (i j : α → Nat) (k : β → Nat) (w : β → Real), (∀ (b : β), LE.le (0 : Real) (w b)) → (∀ (a : α), And (LE.le (1 : Nat) (HAdd.hAdd (HAdd.hAdd (i a) (j a)) (k (result a)))) (LE.le (HAdd.hAdd (HAdd.hAdd (i a) (j a)) (k (result a))) d)) → (∀ (b : β) (r s : Nat), LE.le (Nat.card (Subtype fun (a : α) => And (Eq (result a) b) (And (Eq (i a) r) (Eq (j a) s)))) (HPow.hPow (2 : Nat) (HMul.hMul (HMul.hMul (3 : Nat) d) (HAdd.hAdd (HAdd.hAdd r s) (k b))))) → LE.le (Finset.sum Finset.univ fun (a : α) => HMul.hMul (HPow.hPow (2 : Real) (HAdd.hAdd (HAdd.hAdd (HMul.hMul (100 : Nat) (HPow.hPow (HSub.hSub d (HAdd.hAdd (HAdd.hAdd (i a) (j a)) (k (result a)))) (2 : Nat))) (HMul.hMul (HMul.hMul (24 : Nat) d) (HAdd.hAdd (HAdd.hAdd (i a) (j a)) (k (result a))))) (HMul.hMul (HMul.hMul (6 : Nat) d) (k (result a))))) (w (result a))) (HMul.hMul (HPow.hPow (2 : Real) (HMul.hMul (HMul.hMul (100 : Nat) d) d)) (Finset.sum Finset.univ fun (b : β) => HMul.hMul (HPow.hPow (Inv.inv (2 : Real)) (HAdd.hAdd (HMul.hMul (HMul.hMul (31 : Nat) d) (HAdd.hAdd (k b) (1 : Nat))) (HMul.hMul (HMul.hMul (4 : Nat) d) (k b)))) (w b)))
  t4 : ∀ {W : Type 0} {V : Type 0} [inst : AddCommGroup W] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_2 : AddCommGroup V] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V] (P : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W) (Q : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V) (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (Subtype fun (x : W) => Membership.mem P x) (HasQuotient.Quotient V Q)) (d k : Nat), LE.le (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : HasQuotient.Quotient V Q) => Membership.mem (LinearMap.range Y) x)) k → LE.le (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : V) => Membership.mem Q x)) d → LE.le (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (HasQuotient.Quotient W P)) d → LE.le (Nat.card (OAI.UniqueGamesTheorem.Appendix.AntecedentCount.Antecedent P Q Y)) (HPow.hPow (2 : Nat) (HMul.hMul (HMul.hMul (2 : Nat) d) k))
  t5 : ∀ {W : Type 0} {V : Type 0} [inst : AddCommGroup W] [inst_1 : Module OAI.UniqueGamesTheorem.Appendix.BinaryA4.F2 W] [inst_2 : AddCommGroup V] [inst_3 : Module OAI.UniqueGamesTheorem.Appendix.BinaryA4.F2 V] [FiniteDimensional OAI.UniqueGamesTheorem.Appendix.BinaryA4.F2 W] (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Appendix.BinaryA4.F2) W V) (A : Submodule OAI.UniqueGamesTheorem.Appendix.BinaryA4.F2 V) (B : Submodule OAI.UniqueGamesTheorem.Appendix.BinaryA4.F2 W), Iff (And (LE.le A (LinearMap.range Y)) (LE.le (LinearMap.ker Y) B)) (ExistsUnique fun (p : OAI.UniqueGamesTheorem.Appendix.LinearIdentities.A4Index) => OAI.UniqueGamesTheorem.Appendix.LinearIdentities.A4Survives Y A B p)
  t6 : ∀ {U : Type 0} {C : Type 0} [inst : AddCommGroup U] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 U] [inst_2 : AddCommGroup C] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 U] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C], Eq (Nat.card (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) U C)) (HPow.hPow (2 : Nat) (HMul.hMul (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 U) (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C)))
  t7 : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_6 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F)] [Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E)] (f : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F → Real), (∀ (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E), LT.lt (0 : Nat) (Module.finrank OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 (Subtype fun (x : E) => Membership.mem (LinearMap.range Y) x)) → Eq (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff f Y) (0 : Real)) → Eq (Finset.expect Finset.univ fun (M : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F) => HPow.hPow (f M) (4 : Nat)) (HPow.hPow (Finset.expect Finset.univ fun (M : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F) => HPow.hPow (f M) (2 : Nat)) (2 : Nat))
  t8 : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E), Ne Y (0 : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E) → LT.lt (0 : Nat) (Module.finrank OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 (Subtype fun (x : E) => Membership.mem (LinearMap.range Y) x))
  t9 : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_5 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F)] (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F) [inst_6 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (Subtype fun (x : E) => Membership.mem (LinearMap.ker X) x) (HasQuotient.Quotient F (LinearMap.range X)))] (a : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F → Real) (d : Nat), (∀ (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F), LT.lt d (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : F) => Membership.mem (LinearMap.range Y) x)) → Eq (a Y) (0 : Real)) → LE.le (Finset.sum Finset.univ fun (Z : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (Subtype fun (x : E) => Membership.mem (LinearMap.ker X) x) (HasQuotient.Quotient F (LinearMap.range X))) => HPow.hPow (Finset.sum Finset.univ fun (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F) => ite (And (OAI.UniqueGamesTheorem.Appendix.RankAdditivity.RankBelow X Y) (Eq (OAI.UniqueGamesTheorem.Appendix.FullCompression.compression X Y) Z)) (a Y) (0 : Real)) (2 : Nat)) (HMul.hMul (HPow.hPow (2 : Real) (HMul.hMul (HMul.hMul (2 : Nat) (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : F) => Membership.mem (LinearMap.range X) x))) (HSub.hSub d (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : F) => Membership.mem (LinearMap.range X) x))))) (Finset.sum Finset.univ fun (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F) => ite (OAI.UniqueGamesTheorem.Appendix.RankAdditivity.RankBelow X Y) (HPow.hPow (a Y) (2 : Nat)) (0 : Real)))
  t10 : ∀ (d : Nat), LE.le (1 : Nat) d → LE.le (Finset.sum (Finset.range (HAdd.hAdd d (1 : Nat))) fun (i : Nat) => Finset.sum (Finset.range (HAdd.hAdd d (1 : Nat))) fun (j : Nat) => ite (And (Eq i (0 : Nat)) (Eq j (0 : Nat))) (0 : Real) (HPow.hPow (1 / 2 : Real) (HMul.hMul (HMul.hMul (3 : Nat) d) (HAdd.hAdd i j)))) (1 : Real)
  t11 : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 F] [Finite E] [Finite F] [inst_8 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F)] [inst_9 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) F E)] (f : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F → Real) (d : Nat), (∀ (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) F E), LT.lt d (OAI.UniqueGamesTheorem.Appendix.F1Energy.rank Y) → Eq (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff f Y) (0 : Real)) → ∀ (bad : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) F E → LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) F E → Prop), (∀ (X Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) F E), Not (bad X Y) → OAI.UniqueGamesTheorem.Appendix.F1Energy.Good X Y) → LE.le (Finset.expect Finset.univ fun (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F) => HPow.hPow (f X) (4 : Nat)) (HAdd.hAdd (HMul.hMul (2 : Real) (HMul.hMul (HPow.hPow (2 : Real) (HMul.hMul (6 : Nat) (HPow.hPow d (2 : Nat)))) (HPow.hPow (Finset.expect Finset.univ fun (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F) => HPow.hPow (f X) (2 : Nat)) (2 : Nat)))) (HMul.hMul (2 : Real) (Finset.sum Finset.univ fun (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) F E) => HPow.hPow (Finset.sum Finset.univ fun (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) F E) => ite (bad X Y) (HMul.hMul (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff f Y) (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff f (HAdd.hAdd X Y))) (0 : Real)) (2 : Nat))))
  t12 : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 F] (X Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F), Eq (Min.min (Min.min (LinearMap.range X) (LinearMap.range Y)) (LinearMap.range (HAdd.hAdd X Y))) Bot.bot → Eq (Max.max (Max.max (LinearMap.ker X) (LinearMap.ker Y)) (LinearMap.ker (HAdd.hAdd X Y))) Top.top → OAI.UniqueGamesTheorem.Appendix.F1Energy.Good X Y
  t13 : ∀ {A : Type 0} {B : Type 0} [inst : Fintype A] [inst_1 : Fintype B] (e : A → B), Function.Injective e → ∀ (f : B → Real), (∀ (b : B), LE.le (0 : Real) (f b)) → LE.le (Finset.sum Finset.univ fun (a : A) => f (e a)) (Finset.sum Finset.univ fun (b : B) => f b)
  t14 : ∀ {A : Type 0} [inst : Fintype A] (P : A → Prop) [inst_1 : DecidablePred P] (f : A → Real), Eq (Finset.sum Finset.univ fun (x : Subtype fun (x : A) => P x) => f (Subtype.val x)) (Finset.sum Finset.univ fun (x : A) => ite (P x) (f x) (0 : Real))
  t15 : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E F) (Z : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (Subtype fun (x : E) => Membership.mem (LinearMap.ker X) x) (HasQuotient.Quotient F (LinearMap.range X))) (Y : OAI.UniqueGamesTheorem.Appendix.FullCompression.Fiber X Z), Eq (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : F) => Membership.mem (LinearMap.range (Subtype.val Y)) x)) (HAdd.hAdd (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : F) => Membership.mem (LinearMap.range X) x)) (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : HasQuotient.Quotient F (LinearMap.range X)) => Membership.mem (LinearMap.range Z) x)))
  t16 : ∀ (d i j k t : Nat), Eq t (HAdd.hAdd (HAdd.hAdd i j) k) → LE.le t d → LE.le (HAdd.hAdd (HAdd.hAdd (HMul.hMul d (HAdd.hAdd i j)) (HMul.hMul (2 : Nat) (HMul.hMul d k))) (HMul.hMul k k)) (HMul.hMul (3 : Nat) (HMul.hMul d t))
  t17 : ∀ {K : Type 0} {W : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup W] [inst_2 : AddCommGroup V] [inst_3 : Module K W] [inst_4 : Module K V] [FiniteDimensional K W] (A : Submodule K V) (B : Submodule K W) (Y : LinearMap (RingHom.id K) W V), LE.le A (LinearMap.range Y) → LE.le (Submodule.comap Y A) B → Eq (HAdd.hAdd (HAdd.hAdd (Module.finrank K (Subtype fun (x : HasQuotient.Quotient V A) => Membership.mem (LinearMap.range (OAI.UniqueGamesTheorem.Appendix.Level.LinearRank.compress A B Y)) x)) (Module.finrank K (Subtype fun (x : V) => Membership.mem A x))) (Module.finrank K (HasQuotient.Quotient W B))) (Module.finrank K (Subtype fun (x : V) => Membership.mem (LinearMap.range Y) x))
  t18 : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_6 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F)] [inst_7 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E)] (d : Nat) (f : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F → Real) (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E), LT.lt d (OAI.UniqueGamesTheorem.Appendix.LevelInequality.frequencyRank S) → Eq (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff (OAI.UniqueGamesTheorem.Appendix.LevelInequality.rankLevel d f) S) (0 : Real)
  t19 : ∀ {K : Type 0} {W : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup W] [inst_2 : AddCommGroup V] [inst_3 : Module K W] [inst_4 : Module K V] [FiniteDimensional K W] (Y : LinearMap (RingHom.id K) W V) (A₀ A : Submodule K V) (B B₀ : Submodule K W) (X : LinearMap (RingHom.id K) (Subtype fun (x : W) => Membership.mem B₀ x) (HasQuotient.Quotient V A₀)), OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid Y A₀ B₀ → Eq (LinearMap.ker X) (Submodule.comap (Submodule.subtype B₀) B) → Eq (LinearMap.range X) (Submodule.map (Submodule.mkQ A₀) A) → OAI.UniqueGamesTheorem.Appendix.RankAdditivity.RankBelow X (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress Y A₀ B₀) → And (LE.le A (LinearMap.range Y)) (LE.le (LinearMap.ker Y) B)
  t20 : ∀ {K : Type 0} {W : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup W] [inst_2 : AddCommGroup V] [inst_3 : Module K W] [inst_4 : Module K V] [FiniteDimensional K W] (X Y : LinearMap (RingHom.id K) W V) (A : Submodule K V) (B : Submodule K W), LE.le (LinearMap.range X) A → LE.le B (LinearMap.ker X) → Iff (And (OAI.UniqueGamesTheorem.Appendix.RankAdditivity.RankBelow X Y) (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress Y (LinearMap.range X) (LinearMap.ker X)) (Submodule.map (Submodule.mkQ (LinearMap.range X)) A) (Submodule.comap (Submodule.subtype (LinearMap.ker X)) B))) (ExistsUnique fun (p : Prod (Submodule K V) (Submodule K W)) => OAI.UniqueGamesTheorem.Appendix.LinearIdentities.A5PairSurvives X Y A B p)
  t21 : ∀ {K : Type 0} {W : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup W] [inst_2 : AddCommGroup V] [inst_3 : Module K W] [inst_4 : Module K V] [FiniteDimensional K W] (X : LinearMap (RingHom.id K) W V) (A : Submodule K V) (B : Submodule K W), Disjoint A (LinearMap.range X) → Eq (Max.max B (LinearMap.ker X)) Top.top → Eq (Module.finrank K (Subtype fun (x : HasQuotient.Quotient V A) => Membership.mem (LinearMap.range (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress X A B)) x)) (Module.finrank K (Subtype fun (x : V) => Membership.mem (LinearMap.range X) x))
  t22 : ∀ {K : Type 0} {W : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup W] [inst_2 : AddCommGroup V] [inst_3 : Module K W] [inst_4 : Module K V] (Y : LinearMap (RingHom.id K) W V) (A₀ A : Submodule K V) (B B₀ : Submodule K W), LE.le A₀ A → LE.le B B₀ → Iff (And (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid Y A₀ B₀) (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress Y A₀ B₀) (Submodule.map (Submodule.mkQ A₀) A) (Submodule.comap (Submodule.subtype B₀) B))) (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid Y A B)
  t23 : ∀ {K : Type 0} {W : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup W] [inst_2 : AddCommGroup V] [inst_3 : Module K W] [inst_4 : Module K V] [FiniteDimensional K W] (X Y : LinearMap (RingHom.id K) W V) (A₀ : Submodule K V) (B₀ : Submodule K W), OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid Y A₀ B₀ → Disjoint A₀ (LinearMap.range X) → Eq (Max.max B₀ (LinearMap.ker X)) Top.top → OAI.UniqueGamesTheorem.Appendix.RankAdditivity.RankBelow (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress X A₀ B₀) (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress Y A₀ B₀) → OAI.UniqueGamesTheorem.Appendix.RankAdditivity.RankBelow X Y
  t24 : ∀ {K : Type 0} {W : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup W] [inst_2 : AddCommGroup V] [inst_3 : Module K W] [inst_4 : Module K V] [FiniteDimensional K W] (X Y : LinearMap (RingHom.id K) W V) (A₀ A : Submodule K V) (B B₀ : Submodule K W), OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid Y A₀ B₀ → Disjoint A₀ (LinearMap.range X) → Eq (Max.max A₀ (LinearMap.range X)) A → Eq (Max.max B₀ (LinearMap.ker X)) Top.top → Eq (Min.min B₀ (LinearMap.ker X)) B → OAI.UniqueGamesTheorem.Appendix.RankAdditivity.RankBelow (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress X A₀ B₀) (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress Y A₀ B₀) → OAI.UniqueGamesTheorem.Appendix.LinearIdentities.Hybrid (OAI.UniqueGamesTheorem.Appendix.LinearIdentities.compress Y (LinearMap.range X) (LinearMap.ker X)) (Submodule.map (Submodule.mkQ (LinearMap.range X)) A) (Submodule.comap (Submodule.subtype (LinearMap.ker X)) B)
  t25 : ∀ {E : Type 0} [inst : AddCommGroup E] [inst_1 : Module (ZMod (2 : Nat)) E] [inst_2 : Finite E] [FiniteDimensional (ZMod (2 : Nat)) E] (I : Submodule (ZMod (2 : Nat)) E), Eq (OAI.UniqueGamesTheorem.Appendix.SubmoduleInterval.lowerWeightedTotal I fun (r : Nat) => HMul.hMul (HPow.hPow (-1 : Int) r) (HPow.hPow (2 : Int) (Nat.choose r (2 : Nat)))) (ite (Eq I Bot.bot) (1 : Int) (0 : Int))
  t26 : ∀ {𝕜 : Type 0} {V : Type 0} [inst : Field 𝕜] [inst_1 : AddCommGroup V] [inst_2 : Module 𝕜 V] (I : Submodule 𝕜 V) (A : Subtype fun (A : Submodule 𝕜 V) => LE.le A I), Eq (Module.finrank 𝕜 (Subtype fun (x : Subtype fun (x : V) => Membership.mem I x) => Membership.mem (DFunLike.coe (OAI.UniqueGamesTheorem.Appendix.SubmoduleInterval.lowerIntervalEquiv I) A) x)) (Module.finrank 𝕜 (Subtype fun (x : V) => Membership.mem (Subtype.val A) x))
  t27 : ∀ {U : Type 0} {V : Type 0} [inst : AddCommGroup U] [inst_1 : AddCommGroup V] [inst_2 : Module (ZMod (2 : Nat)) U] [inst_3 : Module (ZMod (2 : Nat)) V] [Module.Finite (ZMod (2 : Nat)) U] [Module.Finite (ZMod (2 : Nat)) V] (Y : LinearMap (RingHom.id (ZMod (2 : Nat))) U V) (d k : Nat), LE.le (Module.finrank (ZMod (2 : Nat)) (Subtype fun (x : V) => Membership.mem (LinearMap.range Y) x)) d → LE.le (Nat.card (Subtype fun (X : LinearMap (RingHom.id (ZMod (2 : Nat))) U V) => And (Eq (Module.finrank (ZMod (2 : Nat)) (Subtype fun (x : V) => Membership.mem (LinearMap.range X) x)) k) (Eq (Module.finrank (ZMod (2 : Nat)) (Subtype fun (x : V) => Membership.mem (LinearMap.range Y) x)) (HAdd.hAdd (Module.finrank (ZMod (2 : Nat)) (Subtype fun (x : V) => Membership.mem (LinearMap.range X) x)) (Module.finrank (ZMod (2 : Nat)) (Subtype fun (x : V) => Membership.mem (LinearMap.range (HAdd.hAdd Y X)) x)))))) (HPow.hPow (2 : Nat) (HMul.hMul (HMul.hMul (3 : Nat) d) k))
  t28 : ∀ {V : Type 0} [inst : AddCommGroup V] [inst_1 : Module (ZMod (2 : Nat)) V] [Module.Finite (ZMod (2 : Nat)) V] (d k : Nat), LE.le (Module.finrank (ZMod (2 : Nat)) V) d → LE.le (Nat.card (Subtype fun (S : Submodule (ZMod (2 : Nat)) V) => Eq (Module.finrank (ZMod (2 : Nat)) (Subtype fun (x : V) => Membership.mem S x)) k)) (HPow.hPow (2 : Nat) (HMul.hMul d k))
  t29 : ∀ {W : Type 0} [inst : AddCommGroup W] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_3 : Finite W] (K : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W), Eq (OAI.UniqueGamesTheorem.Appendix.UpperMobius.upperWeightedTotal K fun (r : Nat) => HMul.hMul (HPow.hPow (-1 : Int) r) (HPow.hPow (2 : Int) (Nat.choose r (2 : Nat)))) (ite (Eq K Top.top) (1 : Int) (0 : Int))
  t30 : ∀ {W : Type 0} [inst : AddCommGroup W] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] (K : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W), Iff (Eq (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (HasQuotient.Quotient W K)) (0 : Nat)) (Eq K Top.top)
  t31 : ∀ {W : Type 0} [inst : AddCommGroup W] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_2 : FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] (K : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W) (B : Subtype fun (B : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W) => LE.le K B), Eq (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (HasQuotient.Quotient W (Subtype.val B))) (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (Subtype fun (x : Module.Dual OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 (HasQuotient.Quotient W K)) => Membership.mem (DFunLike.coe (OAI.UniqueGamesTheorem.Appendix.UpperMobius.upperDualSubspaceEquiv K) B) x))
  t32 : ∀ {k : Nat} {D O N : Type} [inst : AddCommGroup D] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 D] [inst_2 : Fintype D] [inst_3 : Fintype O] [DecidableEq O] [inst_5 : Fintype N] [DecidableEq N] [FiniteDimensional OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 D] (g : OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence O N) (ω : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution O) (policy : OAI.UniqueGamesTheorem.Clean.ActualAdviceStochasticBridge.Policies k g D) (β : Real) (hβ₀ : LE.le (0 : Real) β) (hβ₁ : LE.le β (1 : Real)), (∀ (o : O) (i j : Fin (3 : Nat)), Eq (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name g o i) (OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence.name g o j) → Eq i j) → LE.le (OAI.UniqueGamesTheorem.Clean.IncidenceGap.parityValue g ω) (4 / 5 : Real) → ∀ (dimW rs : Nat), LE.le (Fintype.card D) (HPow.hPow (2 : Nat) (HAdd.hAdd dimW rs)) → LE.le (OAI.UniqueGamesTheorem.Clean.ActualAdviceStochasticBridge.success (OAI.UniqueGamesTheorem.Clean.IncidenceGap.slotLaw ω) g policy β hβ₀ hβ₁) (HPow.hPow (HSub.hSub (1 : Real) (HDiv.hDiv (HDiv.hDiv β (HPow.hPow (2 : Real) (HAdd.hAdd dimW rs))) (3600 : Real))) k)
  t33 : ∀ {X : Type} [inst : Fintype X] (μ : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution X) {f g : X → Real}, (∀ (x : X), LE.le (f x) (g x)) → LE.le (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation μ f) (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation μ g)
  t34 : ∀ {K : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [Fintype K] (w r : Nat) (A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) K (Fin r → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2)), LE.le (Fintype.card (Prod (Fin w → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (Subtype fun (x : Fin r → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) => Membership.mem (LinearMap.range A) x))) (HPow.hPow (2 : Nat) (HAdd.hAdd w r))
  t35 : ∀ {k : Nat} {Id K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_4 : AddCommGroup R] [inst_5 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] (rhs : Id → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (d : OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw k Id K W R) (N : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw.singletons d)) (Subtype fun (x : K) => Membership.mem (LinearMap.ker (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw.rowMap d)) x)), Eq (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.leftObservation rhs (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.changeHidden d N)) (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.leftObservation rhs d)
  t36 : ∀ {k : Nat} {Id K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_4 : AddCommGroup R] [inst_5 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] {Name : Type} (names : Id → Fin (3 : Nat) → Name) (d : OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw k Id K W R), Exists fun (M : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw.singletons d)) K) => Eq (LinearMap.comp (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw.rowMap d) M) (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.ProjectedAdvice.rows (Sigma.snd (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.rightObservation names d)))
  t37 : ∀ {k : Nat} {K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : Fintype K] [inst_3 : AddCommGroup W] [inst_4 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_5 : Fintype W] [inst_6 : AddCommGroup R] [inst_7 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] [inst_8 : Fintype R] {O N : Type} [inst_9 : Fintype O] (μ : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution (Prod O (Fin (3 : Nat)))) (g : OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction.Incidence O N) (A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) K R) (policy : OAI.UniqueGamesTheorem.Clean.ActualAdviceStochasticBridge.Policies k g (Prod W (Subtype fun (x : R) => Membership.mem (LinearMap.range A) x))) (β : Real) (hβ₀ : LE.le (0 : Real) β) (hβ₁ : LE.le β (1 : Real)), Eq (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.actualSuccess μ g A policy β hβ₀ hβ₁) (OAI.UniqueGamesTheorem.Clean.ActualAdviceStochasticBridge.success μ g policy β hβ₀ hβ₁)
  t38 : ∀ {k : Nat} (mask : Fin k → Bool) (slots : Fin k → Fin (3 : Nat)) (j : Fin k), Eq (mask j) Bool.true → Eq (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceSlots (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.choicesOfMaskSlots mask slots) j) (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.decodeSlot (slots j))
  t39 : ∀ {k : Nat} (mask : Fin k → Bool) (slots : Fin k → Fin (3 : Nat)), Eq (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceMask (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.choicesOfMaskSlots mask slots)) (OAI.UniqueGamesTheorem.Clean.NativeExperiment.maskSet mask)
  t40 : ∀ {k : Nat} {Id K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_4 : AddCommGroup R] [inst_5 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] (rhs : Id → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (d : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.CompleteData k Id K W R) (N : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.PrivateMap d), Eq (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.leftObservation rhs (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeDraw d N)) { occurrences := Prod.fst (Sigma.fst d), rowMap := Prod.snd (Sigma.fst d), complement := LinearMap.comp (Prod.fst (Sigma.snd (Sigma.snd d))) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.rawProjection (fun (j : Fin k) => OAI.UniqueGamesTheorem.Integration.BinaryLinear.toBit (rhs (Prod.fst (Sigma.fst d) j))) (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceMask (Sigma.fst (Sigma.snd d))) (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceSlots (Sigma.fst (Sigma.snd d)))), rows := LinearMap.comp (Subtype.val (Prod.snd (Sigma.snd (Sigma.snd d)))) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.rawProjection (fun (j : Fin k) => OAI.UniqueGamesTheorem.Integration.BinaryLinear.toBit (rhs (Prod.fst (Sigma.fst d) j))) (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceMask (Sigma.fst (Sigma.snd d))) (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceSlots (Sigma.fst (Sigma.snd d)))) }
  t41 : ∀ {k : Nat} {Id K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_4 : AddCommGroup R] [inst_5 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] (d : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.CompleteData k Id K W R) (N : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.PrivateMap d), Eq (LinearMap.comp (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw.rowMap (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeDraw d N)) (OAI.UniqueGamesTheorem.Decoder.AdviceExperiment.Draw.hiddenMatrix (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeDraw d N))) (Subtype.val (Prod.snd (Sigma.snd (Sigma.snd d))))
  t42 : ∀ {k : Nat} {Id K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_4 : AddCommGroup R] [inst_5 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] (d : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.CompleteData k Id K W R) (N : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.PrivateMap d), Eq (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.seedToActualDraw (Prod.fst (Prod.fst (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeAssemble d N))) (Prod.snd (Prod.fst (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeAssemble d N))) (Prod.snd (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeAssemble d N))) (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeDraw d N)
  t43 : ∀ {k : Nat} {Id K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_4 : AddCommGroup R] [inst_5 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] (d : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.CompleteData k Id K W R) (N : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.PrivateMap d), Eq (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeObserve (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeAssemble d N)) d
  t44 : ∀ {k : Nat} {Id A V : Type} [inst : Fintype Id] [inst_1 : Fintype A] [inst_2 : AddCommGroup V] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V] [inst_4 : Fintype V] [inst_5 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Reduction.ActualHomogeneous.E k) V)] (occurrences : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution (Fin k → Id)) (publicLaw : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution A) (rhs : Id → Bool) (β : Real) (hβ : LE.le (0 : Real) β) (hβ' : LE.le β (1 : Real)), LE.le (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.totalVariation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.pushforward (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.fullSeedLaw occurrences publicLaw β hβ hβ') (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.fullSeedPad rhs)) (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.withKernel (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.product occurrences publicLaw) fun (x : Prod (Fin k → Id) A) => OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.uniform (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Reduction.ActualHomogeneous.E k) V))) (OAI.UniqueGamesTheorem.Foundations.Information.totalVariation (OAI.UniqueGamesTheorem.Decoder.SparseLaw.independentWeights (OAI.UniqueGamesTheorem.Decoder.SparseLaw.mixture β (OAI.UniqueGamesTheorem.Decoder.SparseLaw.singletonPairWeights V)) k) (OAI.UniqueGamesTheorem.Decoder.SparseLaw.uniformWeights (Fin k → Prod V V)))
  t45 : ∀ {k : Nat} {Id K W R : Type} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_2 : AddCommGroup W] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_4 : AddCommGroup R] [inst_5 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 R] [inst_6 : Fintype Id] [inst_7 : Fintype K] [inst_8 : Fintype W] [inst_9 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) K R)] (occurrences : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution (Fin k → Id)) (publicLaw : OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) K R)) (β : Real) (hβ : LE.le (0 : Real) β) (hβ' : LE.le β (1 : Real)) (d : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.CompleteData k Id K W R) (s : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.FullSeed k Id K W R), Eq (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeObserve s) d → Eq (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.weight (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.fullSeedLaw occurrences publicLaw β hβ hβ') s) (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.completeWeight occurrences publicLaw β d)
  t46 : ∀ {k : Nat} {V : Type} [inst : AddCommGroup V] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 V] [inst_2 : Fintype V] (β : Real) (hβ : LE.le (0 : Real) β) (hβ' : LE.le β (1 : Real)) (H : OAI.UniqueGamesTheorem.Decoder.AdviceLaw.ProjectionSeed k V → Real), Eq (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.projectionSeedDistribution β hβ hβ') H) (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.iid (OAI.UniqueGamesTheorem.Clean.bernoulli β hβ hβ') k) fun (mask : Fin k → Bool) => OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.uniform (Fin k → Fin (3 : Nat))) fun (slots : Fin k → Fin (3 : Nat)) => OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.expectation (OAI.UniqueGamesTheorem.Foundations.Games.FiniteDistribution.uniform (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceMask (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.choicesOfMaskSlots mask slots))) V)) fun (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint (OAI.UniqueGamesTheorem.Decoder.PaddedLaw.choiceMask (OAI.UniqueGamesTheorem.Decoder.AdviceLaw.choicesOfMaskSlots mask slots))) V) => H ⟨OAI.UniqueGamesTheorem.Decoder.AdviceLaw.choicesOfMaskSlots mask slots, Y⟩)
  t47 : ∀ {α : Real}, LT.lt (0 : Real) α → ∀ (ell r : Nat), LT.lt (0 : Real) (OAI.UniqueGamesTheorem.Decoder.ConstantSelection.conditionalMass α ell r)
  t48 : ∀ (V : Type 0) [inst : Fintype V] [inst_1 : Zero V] [inst_2 : DecidableEq V] {α g₀ : Real}, LT.lt (0 : Real) α → LT.lt (0 : Real) g₀ → ∀ (ell r dimW lower : Nat), Exists fun (m : Nat) => And (LE.le lower m) (And (LT.lt (0 : Nat) m) (And (LE.le (OAI.UniqueGamesTheorem.Foundations.Information.totalVariation (OAI.UniqueGamesTheorem.Decoder.SparseLaw.independentWeights (OAI.UniqueGamesTheorem.Decoder.SparseLaw.mixture (HDiv.hDiv (1 : Real) (HPow.hPow (Nat.cast m) (2 : Nat))) (OAI.UniqueGamesTheorem.Decoder.SparseLaw.singletonPairWeights V)) (HPow.hPow m (3 : Nat))) (OAI.UniqueGamesTheorem.Decoder.SparseLaw.uniformWeights (Fin (HPow.hPow m (3 : Nat)) → Prod V V))) (OAI.UniqueGamesTheorem.Decoder.ConstantSelection.variationBudget α g₀ ell r)) (LT.lt (HPow.hPow (HSub.hSub (1 : Real) (HDiv.hDiv (HDiv.hDiv (HDiv.hDiv (1 : Real) (HPow.hPow (Nat.cast m) (2 : Nat))) (HPow.hPow (2 : Real) (HAdd.hAdd dimW r))) (3600 : Real))) (HPow.hPow m (3 : Nat))) (OAI.UniqueGamesTheorem.Decoder.ConstantSelection.decodingMass α g₀ ell r))))
  t49 : ∀ {α g₀ ε : Real}, LT.lt (0 : Real) α → ∀ (ell r : Nat), LE.le ε (OAI.UniqueGamesTheorem.Decoder.ConstantSelection.variationBudget α g₀ ell r) → LE.le (HMul.hMul (HAdd.hAdd (1 : Real) (HDiv.hDiv α (4 : Real))) ε) (HDiv.hDiv (HMul.hMul (HMul.hMul α g₀) (HDiv.hDiv (1 : Real) (HPow.hPow (2 : Real) (HMul.hMul ell r)))) (8 : Real))
  t50 : ∀ {α η : Real}, LT.lt (0 : Real) α → LT.lt (0 : Real) η → ∀ (r lower : Nat), Exists fun (ell : Nat) => And (LE.le lower ell) (And (LT.lt r ell) (And (LT.lt (HDiv.hDiv (1 : Real) (HPow.hPow (2 : Real) (HSub.hSub ell r))) (HDiv.hDiv α (8 : Real))) (LT.lt (HDiv.hDiv (1 : Real) (HPow.hPow (2 : Real) ell)) (HDiv.hDiv η (4 : Real)))))
  t51 : ∀ (k ell : Nat) (M : OAI.UniqueGamesTheorem.Inverse.Shortcode.Mat ell (HAdd.hAdd (1 : Nat) (HMul.hMul (2 : Nat) k))) (z : Fin (HAdd.hAdd (1 : Nat) (HMul.hMul (2 : Nat) k)) → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (u : Fin ell → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2), Eq (HAdd.hAdd (OAI.UniqueGamesTheorem.Inverse.Shortcode.evaluate M z) u) (HAdd.hAdd (DFunLike.coe (DFunLike.coe (LinearEquiv.symm (OAI.UniqueGamesTheorem.Decoder.MatrixCoordinates.mapEquiv k ell)) M) (DFunLike.coe (LinearEquiv.symm (OAI.UniqueGamesTheorem.Decoder.MatrixCoordinates.domainCoordinates k)) z)) u)
  t52 : ∀ (k ell r : Nat) (A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (Fin ell → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (Fin r → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2)) (M : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Reduction.ActualHomogeneous.E k) (Fin ell → OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2)), Eq (DFunLike.coe (OAI.UniqueGamesTheorem.Decoder.MatrixCoordinates.mapEquiv k r) (LinearMap.comp A M)) (OAI.UniqueGamesTheorem.Inverse.RowErasureMatrix.rowAdvice (DFunLike.coe LinearMap.toMatrix' A) (DFunLike.coe (OAI.UniqueGamesTheorem.Decoder.MatrixCoordinates.mapEquiv k ell) M))
  t53 : ∀ {Noise : Type 0} {V : Type 0} [inst : Fintype Noise] [inst_1 : Fintype V] (noise : Noise → V) (f : V → Real), Eq (Finset.expect Finset.univ fun (n : Noise) => f (noise n)) (Finset.sum Finset.univ fun (v : V) => HMul.hMul (OAI.UniqueGamesTheorem.Decoder.NoiseSampler.samplerLaw noise v) (f v))
  t54 : ∀ {Noise : Type 0} {V : Type 0} {E : Type 0} [inst : Fintype Noise] [inst_1 : Fintype V] [inst_2 : AddCommGroup V] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 V] [inst_4 : AddCommGroup E] [inst_5 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] (noise : Noise → V) (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) V E), Eq (Finset.expect Finset.univ fun (n : Noise) => ite (Eq (DFunLike.coe S (noise n)) (0 : E)) (1 : Real) (0 : Real)) (OAI.UniqueGamesTheorem.Fourier.MatrixNoise.linearNoiseEigenvalue (OAI.UniqueGamesTheorem.Decoder.NoiseSampler.samplerLaw noise) S)
  t55 : ∀ {Noise : Type 0} {V : Type 0} [inst : Fintype Noise] (noise : Noise → V) (v : V), LE.le (0 : Real) (OAI.UniqueGamesTheorem.Decoder.NoiseSampler.samplerLaw noise v)
  t56 : ∀ {Noise : Type 0} {V : Type 0} [inst : Fintype Noise] [inst_1 : Fintype V] [Nonempty Noise] (noise : Noise → V), Eq (Finset.sum Finset.univ fun (v : V) => OAI.UniqueGamesTheorem.Decoder.NoiseSampler.samplerLaw noise v) (1 : Real)
  t57 : ∀ {Q : Type 0} [inst : Fintype Q] (μ p : Q → Real) (η : Real), (∀ (q : Q), LE.le (0 : Real) (μ q)) → Eq (Finset.sum Finset.univ fun (q : Q) => μ q) (1 : Real) → LE.le (0 : Real) η → (∀ (q : Q), LE.le (p q) (1 : Real)) → LE.le (HMul.hMul (72 / 5 : Real) η) (Finset.sum Finset.univ fun (q : Q) => HMul.hMul (μ q) (p q)) → LE.le (HMul.hMul (10 : Real) η) (Finset.sum Finset.univ fun (q : Q) => HMul.hMul (μ q) (ite (LE.le (HMul.hMul (4 : Real) η) (p q)) (1 : Real) (0 : Real)))
  t58 : ∀ {Q : Type 0} {C : Type 0} {K : Type 0} {E : Type 0} {V : Type 0} [inst : Fintype Q] [Fintype C] [inst_2 : AddCommGroup K] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 K] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 K] [inst_5 : Fintype K] [inst_6 : AddCommGroup E] [inst_7 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_9 : AddCommGroup V] [inst_10 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 V] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 V] [inst_12 : Fintype V] [inst_13 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2)] [inst_14 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E V)] [Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) V E)] (μ : Q → Real) (ν : V → Real) (ι : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) K V) (label : Q → LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E V → C) (r : Nat), (∀ (q : Q), LE.le (0 : Real) (μ q)) → Eq (Finset.sum Finset.univ fun (q : Q) => μ q) (1 : Real) → (∀ (v : V), LE.le (0 : Real) (ν v)) → Eq (Finset.sum Finset.univ fun (v : V) => ν v) (1 : Real) → (∀ (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) V E), LE.le r (Module.finrank OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 (Subtype fun (x : E) => Membership.mem (LinearMap.range (LinearMap.comp S ι)) x)) → LE.le (OAI.UniqueGamesTheorem.Fourier.MatrixNoise.linearNoiseEigenvalue ν S) (7 / 8 : Real)) → LE.le (99 / 100 : Real) (Finset.sum Finset.univ fun (q : Q) => HMul.hMul (μ q) (OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier.equalityAcceptance ν (label q))) → LE.le (HMul.hMul (9 / 10 : Real) (Inv.inv (HPow.hPow (2 : Real) r))) (Finset.sum Finset.univ fun (q : Q) => HMul.hMul (μ q) (OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier.equalityAcceptance (OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier.subspaceLaw ι) (label q)))
  t59 : ∀ {K : Type 0} {V : Type 0} {E : Type 0} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 K] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 K] [inst_3 : Fintype K] [inst_4 : AddCommGroup V] [inst_5 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 V] [inst_6 : Fintype V] [inst_7 : AddCommGroup E] [inst_8 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] (ι : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) K V) (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) V E), Eq (OAI.UniqueGamesTheorem.Fourier.MatrixNoise.linearNoiseEigenvalue (OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier.subspaceLaw ι) S) (Inv.inv (HPow.hPow (2 : Real) (Module.finrank OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 (Subtype fun (x : E) => Membership.mem (LinearMap.range (LinearMap.comp S ι)) x))))
  t60 : ∀ {K : Type 0} {V : Type 0} [inst : AddCommGroup K] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 K] [inst_2 : Fintype K] [inst_3 : AddCommGroup V] [inst_4 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 V] [inst_5 : Fintype V] (ι : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) K V) (f : V → Real), Eq (Finset.sum Finset.univ fun (v : V) => HMul.hMul (OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier.subspaceLaw ι v) (f v)) (HMul.hMul (Inv.inv (Nat.cast (Fintype.card K))) (Finset.sum Finset.univ fun (k : K) => f (DFunLike.coe ι k)))
  t61 : ∀ {E : Type 0} {K : Type 0} {W : Type 0} {C : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup K] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K] [inst_4 : Fintype K] [inst_5 : AddCommGroup W] [inst_6 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 W] [inst_7 : Fintype W] [inst_8 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2)] [inst_9 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E K)] [inst_10 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E W)] [inst_11 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E (Prod K W))] (label : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E (Prod K W) → C), Eq (OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier.equalityAcceptance (OAI.UniqueGamesTheorem.Decoder.PositiveMultiplier.subspaceLaw (LinearMap.inl OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 K W)) label) (Finset.expect Finset.univ fun (T : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E W) => OAI.UniqueGamesTheorem.Decoder.SurrogateFibers.shortcodeAcceptance fun (M : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E K) => label (LinearMap.prod M T))
  t62 : ∀ (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (en : OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration g), Iff (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.outputInstanceWithEnumeration S k g en)) (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.outputInstance S k g))
  t63 : ∀ (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (en : OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration g), Iff (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.outputInstanceWithEnumeration S k g en)) (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.outputInstance S k g))
  t64 : ∀ (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k s d : Nat) (labeling : Fin (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.vertexCount S k s d) → Fin (HPow.hPow (2 : Nat) s)) (J : Finset (Fin k)) (occ : Fin k → Fin (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.occurrences S)) (slot : Fin k → OAI.UniqueGamesTheorem.Soundness.PartnerProjection.Slot) (Y : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) (OAI.UniqueGamesTheorem.Soundness.RawPartnerTarget.RawPoint J) (OAI.UniqueGamesTheorem.Reduction.ActualSource.Ambient s d)), Eq (OAI.UniqueGamesTheorem.Decoder.TableKeysRestoration.projectedAnswer S k s d labeling J (OAI.UniqueGamesTheorem.Soundness.RawPrivateTable.supported J (OAI.UniqueGamesTheorem.Reduction.ActualGame.names S) occ slot) Y) (OAI.UniqueGamesTheorem.Decoder.TableKeysGame.unfolded S k s d labeling { fst := occ, snd := LinearMap.comp Y (OAI.UniqueGamesTheorem.Soundness.RawPrivateTable.projection J (OAI.UniqueGamesTheorem.Reduction.ActualGame.rhs S) occ slot) })
  t65 : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_6 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F)] (S T : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E), Eq (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff (fun (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F) => Complex.re (DFunLike.coe (OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.linearTraceCharacter S) X)) T) (ite (Eq T S) (1 : Real) (0 : Real))
  t66 : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_4 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F)] (c : Real) (f : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F → Real) (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E), Eq (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff (HSMul.hSMul c f) S) (HMul.hMul c (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff f S))
  t67 : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_4 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F)] {J : Type 0} (s : Finset J) (f : J → LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F → Real) (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E), Eq (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff (Finset.sum s fun (j : J) => f j) S) (Finset.sum s fun (j : J) => OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff (f j) S)
  t68 : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_6 : Fintype F] [inst_7 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2)] [inst_8 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F)] [inst_9 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E)] (weight : F → Real) (f : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F → Real), Eq (Finset.expect Finset.univ fun (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F) => HMul.hMul (f X) (OAI.UniqueGamesTheorem.Fourier.MatrixNoise.linearRealNoiseOperator weight f X)) (Finset.sum Finset.univ fun (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E) => HMul.hMul (OAI.UniqueGamesTheorem.Fourier.MatrixNoise.linearNoiseEigenvalue weight S) (HPow.hPow (OAI.UniqueGamesTheorem.Fourier.MatrixFourier.linearCoeff f S) (2 : Nat)))
  t69 : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_4 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F)] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 E] [FiniteDimensional OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2 F] [inst_7 : Fintype (LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E)] (f : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F → Real), Eq (Finset.expect Finset.univ fun (X : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) E F) => HPow.hPow (f X) (4 : Nat)) (Finset.sum Finset.univ fun (S : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Fourier.MatrixCharacters.F2) F E) => HPow.hPow (OAI.UniqueGamesTheorem.Fourier.MatrixProducts.coefficientConvolution f f S) (2 : Nat))
  t70 : ∀ {E : Type 0} {C : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup C] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C] (W : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E) (C' : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C) (A : OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions.Parameter W C') (x : E), Eq (DFunLike.coe (OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions.embed W C' A) x) (Subtype.val (DFunLike.coe A (DFunLike.coe (Submodule.mkQ W) x)))
  t71 : ∀ {E : Type 0} {C : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup C] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C] (W : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E) (C' : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C) (A : OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions.Parameter W C'), LE.le (LinearMap.range (OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions.embed W C' A)) C'
  t72 : ∀ {E : Type 0} {C : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup C] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C] (W : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E) (C' : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C) (A : OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions.Parameter W C'), LE.le W (LinearMap.ker (OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions.embed W C' A))
  t73 : ∀ {E : Type 0} {C : Type 0} [inst : AddCommGroup E] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E] [inst_2 : AddCommGroup C] [inst_3 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C] (W : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 E) (C' : Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C) (B : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2) E C), Iff (Exists fun (A : OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions.Parameter W C') => Eq (OAI.UniqueGamesTheorem.Fourier.MatrixRestrictions.embed W C' A) B) (And (LE.le W (LinearMap.ker B)) (LE.le (LinearMap.range B) C'))
  t74 : ∀ {C : Type 0} [inst : AddCommGroup C] [inst_1 : Module OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C] [Module.Finite OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C] (s : Nat), LE.le (Module.finrank OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C) s → LE.le (Nat.card (Submodule OAI.UniqueGamesTheorem.Integration.BinaryLinear.F2 C)) (HPow.hPow (2 : Nat) (HMul.hMul s s))
  t75 : ∀ {Ω : Type 0} [inst : DecidableEq Ω] (S I C : Finset Ω), LE.le S C → Finset.Nonempty (Inter.inter S I) → ∀ {α : Real}, LE.le α (OAI.UniqueGamesTheorem.Inverse.KMS.relativeDensity S I) → And (Finset.Nonempty (Inter.inter I C)) (LE.le α (OAI.UniqueGamesTheorem.Inverse.KMS.relativeDensity S (Inter.inter I C)))
  t76 : ∀ {Ω : Type 0} [inst : DecidableEq Ω] (S I C : Finset Ω), LE.le S C → Eq (Inter.inter S (Inter.inter I C)) (Inter.inter S I)
  t77 : ∀ {K : Type 0} {E : Type 0} {F : Type 0} [inst : DivisionRing K] [inst_1 : AddCommGroup E] [inst_2 : Module K E] [FiniteDimensional K E] [inst_4 : AddCommGroup F] [inst_5 : Module K F] [FiniteDimensional K F] (V1 : Submodule K E) (W : Submodule K F) (T : LinearMap (RingHom.id K) E F), Exists fun (U : Submodule K E) => Exists fun (E0 : Submodule K E) => And (LE.le V1 U) (And (LE.le E0 (LinearMap.ker (LinearMap.comp (Submodule.mkQ W) T))) (And (IsCompl U E0) (LE.le (Module.finrank K (Subtype fun (x : E) => Membership.mem U x)) (HAdd.hAdd (Module.finrank K (Subtype fun (x : E) => Membership.mem V1 x)) (Module.finrank K (HasQuotient.Quotient F W))))))
  t78 : ∀ (n m ell : Nat), LT.lt n ell → LE.le (HDiv.hDiv (HMul.hMul (HMul.hMul (HPow.hPow (2 : Real) n) (HPow.hPow (HAdd.hAdd (HPow.hPow (2 : Real) n) (1 : Real)) (2 : Nat))) (HPow.hPow (2 : Real) (HMul.hMul (HMul.hMul (4 : Nat) n) n))) (HMul.hMul (HPow.hPow (HSub.hSub (HPow.hPow (2 : Real) ell) (HPow.hPow (2 : Real) n)) (2 : Nat)) (HPow.hPow (2 : Real) (HMul.hMul (HAdd.hAdd n m) ell)))) (HDiv.hDiv (HPow.hPow (2 : Real) (HMul.hMul (HMul.hMul (4 : Nat) (HAdd.hAdd n (1 : Nat))) (HAdd.hAdd n (1 : Nat)))) (HPow.hPow (2 : Real) (HMul.hMul (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (HAdd.hAdd m (1 : Nat))) ell)))
  t79 : ∀ {I : Type 0} {F : Type 0} {K : Type 0} [inst : AddCommGroup I] [inst_1 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 I] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 F] [inst_4 : AddCommGroup K] [inst_5 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 K] {π : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) I K} {A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) F K} (s : OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting π A), Function.Surjective (DFunLike.coe (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.leftMap s))
  t80 : ∀ {I : Type 0} {F : Type 0} {K : Type 0} [inst : AddCommGroup I] [inst_1 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 I] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 F] [inst_4 : AddCommGroup K] [inst_5 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 K] {π : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) I K} {A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) F K} (s : OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting π A), Eq (LinearMap.comp (LinearEquiv.toLinearMap (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.targetEquiv s)) (LinearMap.comp π (LinearEquiv.toLinearMap (LinearEquiv.symm (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.leftEquiv s))))) (LinearMap.prodMap (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.leftMap s) LinearMap.id)
  t81 : ∀ {I : Type 0} {F : Type 0} {K : Type 0} [inst : AddCommGroup I] [inst_1 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 I] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 F] [inst_4 : AddCommGroup K] [inst_5 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 K] {π : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) I K} {A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) F K} [FiniteDimensional OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 I] (s : OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting π A), Eq (Module.finrank OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 I) (HAdd.hAdd (Module.finrank OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 (Subtype fun (x : I) => Membership.mem (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.J s) x)) (1 : Nat))
  t82 : ∀ {I : Type 0} {F : Type 0} {K : Type 0} [inst : AddCommGroup I] [inst_1 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 I] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 F] [inst_4 : AddCommGroup K] [inst_5 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 K] {π : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) I K} {A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) F K} (s : OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting π A), Eq (LinearMap.comp (LinearEquiv.toLinearMap (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.targetEquiv s)) (LinearMap.comp A (LinearEquiv.toLinearMap (LinearEquiv.symm (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.rightEquiv s))))) (LinearMap.prodMap (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.rightMap s) LinearMap.id)
  t83 : ∀ {I : Type 0} {F : Type 0} {K : Type 0} [inst : AddCommGroup I] [inst_1 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 I] [inst_2 : AddCommGroup F] [inst_3 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 F] [inst_4 : AddCommGroup K] [inst_5 : Module OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 K] {π : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) I K} {A : LinearMap (RingHom.id OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2) F K} [FiniteDimensional OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 K] (s : OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting π A), Eq (Module.finrank OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 K) (HAdd.hAdd (Module.finrank OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.F2 (Subtype fun (x : K) => Membership.mem (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticCompatibleSplitting.CompatibleSplitting.K0 s) x)) (1 : Nat))
  t84 : ∀ {K : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : Module K V] [FiniteDimensional K V] (W D : Submodule K V), IsCompl W D → Eq (HAdd.hAdd (Module.finrank K (Subtype fun (x : V) => Membership.mem W x)) (Module.finrank K (Subtype fun (x : V) => Membership.mem D x))) (Module.finrank K V)
  t85 : ∀ {K : Type 0} {V : Type 0} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : Module K V] {X : Type 0} [inst_3 : AddCommGroup X] [inst_4 : Module K X] (W D : Submodule K V) (h : IsCompl W D) (z : LinearMap (RingHom.id K) X (Subtype fun (x : V) => Membership.mem W x)), Eq (LinearMap.comp (LinearEquiv.toLinearMap (OAI.UniqueGamesTheorem.Inverse.KMSAnalyticHybridEnergy.imageCoordinates W D h)) (LinearMap.comp (Submodule.subtype W) z)) (LinearMap.prod z (0 : LinearMap (RingHom.id K) X (Subtype fun (x : V) => Membership.mem D x)))
  t86 : ∀ {V : Type 0} {Ψ : Type 0} {Z : Type 0} [inst : Fintype V] [inst_1 : Fintype Ψ] [inst_2 : Fintype Z] (r : Ψ → Z) (a : V → Real) (b H : Ψ → Real) (maxFiber : Nat), (∀ (v : V), LE.le (HPow.hPow (a v) (2 : Nat)) (1 : Real)) → (∀ (ψ : Ψ), LE.le (HPow.hPow (b ψ) (2 : Nat)) (1 : Real)) → (∀ (z : Z), LE.le (Finset.card (Finset.filter (fun (ψ : Ψ) => Eq (r ψ) z) Finset.univ)) maxFiber) → LE.le (Finset.sum Finset.univ fun (z : Z) => HPow.hPow (HMul.hMul (Finset.sum Finset.univ fun (v : V) => a v) (Finset.sum (Finset.filter (fun (ψ : Ψ) => Eq (r ψ) z) Finset.univ) fun (ψ : Ψ) => HMul.hMul (b ψ) (H ψ))) (2 : Nat)) (HMul.hMul (HMul.hMul (HPow.hPow (Nat.cast (Fintype.card V)) (2 : Nat)) (Nat.cast maxFiber)) (Finset.sum Finset.univ fun (ψ : Ψ) => HPow.hPow (H ψ) (2 : Nat)))
  t87 : ∀ {Ω : Type 0} [inst : Fintype Ω] [Nonempty Ω] (s : Finset Ω) (f : Ω → Real), (∀ (x : Ω), LE.le (0 : Real) (f x)) → (∀ (x : Ω), LE.le (f x) (1 : Real)) → LE.le (abs (HSub.hSub (Finset.expect Finset.univ fun (x : Ω) => f x) (Finset.expect s f))) (HDiv.hDiv (Nat.cast (Finset.card (SDiff.sdiff Finset.univ s))) (Nat.cast (Fintype.card Ω)))
  t88 : ∀ {E : Type 0} {F : Type 0} [inst : AddCommGroup E] [inst_1 : Module (ZMod (2 : Nat)) E] [inst_2 : AddCommGroup F] [inst_3 : Module (ZMod (2 : Nat)) F] [Fintype E] (X : LinearMap (RingHom.id (ZMod (2 : Nat))) E F), Function.Injective (DFunLike.coe X) → ∀ (a : LinearMap (RingHom.id (ZMod (2 : Nat))) E (ZMod (2 : Nat))), Ne a (0 : LinearMap (RingHom.id (ZMod (2 : Nat))) E (ZMod (2 : Nat))) → ∀ {y₀ : F}, Not (Membership.mem (LinearMap.range X) y₀) → Eq (Nat.card (OAI.UniqueGamesTheorem.Inverse.KMSBasisComparison.OutsideNeighborPairFiber X a y₀)) (HPow.hPow (2 : Nat) (HSub.hSub (Module.finrank (ZMod (2 : Nat)) E) (1 : Nat)))
  t89 : ∀ {K : Type 0} {E : Type 0} {F : Type 0} [inst : Field K] [inst_1 : AddCommGroup E] [inst_2 : Module K E] [inst_3 : AddCommGroup F] [inst_4 : Module K F] [FiniteDimensional K E] [FiniteDimensional K F] (X : LinearMap (RingHom.id K) E F), Function.Injective (DFunLike.coe X) → ∀ (W : OAI.UniqueGamesTheorem.Inverse.MatrixChart.GrassmannNeighbors (LinearMap.range X)), Exists fun (a : LinearMap (RingHom.id K) E K) => Exists fun (y : F) => And (Ne a (0 : LinearMap (RingHom.id K) E K)) (And (Not (Membership.mem (LinearMap.range X) y)) (Eq (LinearMap.range (OAI.UniqueGamesTheorem.Inverse.KMSBasisComparison.rankOneUpdate X a y)) (Subtype.val W)))
  t90 : ∀ {Ω : Type 0} (s : Finset Ω) (f : Ω → Real), Eq (Finset.expect Finset.univ fun (x : Subtype fun (x : Ω) => Membership.mem s x) => f (Subtype.val x)) (Finset.expect s f)
  t91 : ∀ {Ω : Type 0} [inst : Fintype Ω] (s : Finset Ω) (f : Ω → Real), Eq (HMul.hMul (HDiv.hDiv (Nat.cast (Finset.card s)) (Nat.cast (Fintype.card Ω))) (Finset.expect s f)) (HDiv.hDiv (Finset.sum s fun (x : Ω) => f x) (Nat.cast (Fintype.card Ω)))
  t92 : ∀ {n ell r : Nat} {ε : Real} (S : Finset (OAI.UniqueGamesTheorem.Inverse.KMS.Vertex n ell)), OAI.UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom.GrassmannPseudorandom S r ε → LE.le (0 : Real) ε → OAI.UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom.TuplePseudorandom S r ε
  t93 : ∀ {n q t r : Nat} {ε : Real} (S : Finset (OAI.UniqueGamesTheorem.Inverse.KMS.Vertex n (HAdd.hAdd q t))), OAI.UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom.GrassmannPseudorandom S r ε → LE.le (0 : Real) ε → ∀ (Q : Fin q → OAI.UniqueGamesTheorem.Inverse.KMS.Ambient n) (W : Submodule OAI.UniqueGamesTheorem.Inverse.KMS.F2 (OAI.UniqueGamesTheorem.Inverse.KMS.Ambient n)), LE.le (HAdd.hAdd q (HSub.hSub n (Module.finrank OAI.UniqueGamesTheorem.Inverse.KMS.F2 (Subtype fun (x : OAI.UniqueGamesTheorem.Inverse.KMS.Ambient n) => Membership.mem W x)))) r → LE.le (OAI.UniqueGamesTheorem.Inverse.KMSBasisComparisonPseudorandom.restrictedLiftDensity S Q W) ε
  t94 : ∀ {ell m : Nat} (M : Matrix (Fin ell) (Fin m) (ZMod (2 : Nat))), Eq (Finset.card (OAI.UniqueGamesTheorem.Inverse.KMS.neighbors (OAI.UniqueGamesTheorem.Inverse.MatrixChart.matrixVertex M))) (HMul.hMul (2 : Nat) (HMul.hMul (HSub.hSub (HPow.hPow (2 : Nat) ell) (1 : Nat)) (HSub.hSub (HPow.hPow (2 : Nat) m) (1 : Nat))))
  t95 : ∀ {ell m : Nat} (M : OAI.UniqueGamesTheorem.Inverse.Shortcode.Mat ell m), Eq (Nat.card (OAI.UniqueGamesTheorem.Inverse.MatrixChart.MatrixVertexChartNeighbors M)) (HMul.hMul (HSub.hSub (HPow.hPow (2 : Nat) ell) (1 : Nat)) (HSub.hSub (HPow.hPow (2 : Nat) m) (1 : Nat)))
  t96 : ∀ {ell m : Nat} (A B : Submodule (ZMod (2 : Nat)) (OAI.UniqueGamesTheorem.Inverse.KMS.Ambient (HAdd.hAdd ell m))), Exists fun (S : OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice ell m) => And (Eq (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.rows S) (Module.finrank (ZMod (2 : Nat)) (Subtype fun (x : OAI.UniqueGamesTheorem.Inverse.KMS.Ambient (HAdd.hAdd ell m)) => Membership.mem A x))) (And (Eq (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.columns S) (HSub.hSub (HAdd.hAdd ell m) (Module.finrank (ZMod (2 : Nat)) (Subtype fun (x : OAI.UniqueGamesTheorem.Inverse.KMS.Ambient (HAdd.hAdd ell m)) => Membership.mem B x)))) (∀ (M : OAI.UniqueGamesTheorem.Inverse.Shortcode.Mat ell m), Iff (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.Contains S M) (And (LE.le A (Subtype.val (OAI.UniqueGamesTheorem.Inverse.MatrixChart.matrixVertex M))) (LE.le (Subtype.val (OAI.UniqueGamesTheorem.Inverse.MatrixChart.matrixVertex M)) B))))
  t97 : ∀ {X : Type 0} {S : Type 0} [inst : Fintype X] [Fintype S] (observe : X → S) (good : S → Prop) (chosen : S → Finset X), (∀ (s : S) (x : X), Membership.mem (chosen s) x → Eq (observe x) s) → ∀ (c : Real), (∀ (s : S), good s → LE.le (HMul.hMul c (Nat.cast (Finset.card (OAI.UniqueGamesTheorem.Inverse.RowErasure.SelectionPartition.fiber observe s)))) (Nat.cast (Finset.card (chosen s)))) → LE.le (HMul.hMul c (OAI.UniqueGamesTheorem.Inverse.RowErasure.uniformMass fun (x : X) => good (observe x))) (OAI.UniqueGamesTheorem.Inverse.RowErasure.uniformMass (OAI.UniqueGamesTheorem.Inverse.RowErasure.SelectionPartition.event observe good chosen))
  t98 : ∀ {X : Type 0} {S : Type 0} [inst : Fintype X] [Fintype S] (observe : X → S) (good : S → Prop) (chosen : S → Finset X), (∀ (s : S) (x : X), Membership.mem (chosen s) x → Eq (observe x) s) → ∀ (hit : S → X → Prop) (β : Real), (∀ (s : S), good s → LE.le (HMul.hMul β (Nat.cast (Finset.card (chosen s)))) (Finset.sum (chosen s) fun (x : X) => OAI.UniqueGamesTheorem.Inverse.RowErasure.indicator (hit s x))) → LE.le (HMul.hMul β (OAI.UniqueGamesTheorem.Inverse.RowErasure.uniformMass (OAI.UniqueGamesTheorem.Inverse.RowErasure.SelectionPartition.event observe good chosen))) (OAI.UniqueGamesTheorem.Inverse.RowErasure.uniformMass (OAI.UniqueGamesTheorem.Inverse.RowErasure.SelectionPartition.matchEvent observe good chosen hit))
  t99 : ∀ {X : Type 0} {Y : Type 0} {A : Type 0} {S : Type 0} {D : Type 0} (F : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily X Y A S D) (f : X → Y) (α : Real) (a : A) (s : S) (hgood : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.GoodAdvice F f α a s), Eq (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.selectedDescription F f α a s) (Option.some (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.chosenDescription F f α a s hgood))
  t100 : ∀ {X : Type 0} {Y : Type 0} {A : Type 0} {S : Type 0} {D : Type 0} (F : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily X Y A S D) (f : X → Y) (α : Real) (a : A) (s : S) {d : D}, Eq (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.selectedDescription F f α a s) (Option.some d) → And (Eq (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.rowMap F d) a) (And (Eq (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.rowValue F d) s) (And (Finset.Nonempty (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.points F d)) (LE.le (HDiv.hDiv α (2 : Real)) (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.agreement F f d))))
  t101 : ∀ {X : Type 0} {Y : Type 0} {A : Type 0} {S : Type 0} {D : Type 0} (F : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily X Y A S D) (f : X → Y) (α : Real) (a : A) (x : X), OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.selectedEvent F f α a x → OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.goodAt F f α a x
  t102 : ∀ {X : Type 0} {Y : Type 0} {A : Type 0} {S : Type 0} {D : Type 0} (F : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily X Y A S D) (f : X → Y) (α : Real) (a : A) (s : S) (hgood : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.GoodAdvice F f α a s) (x : X), Eq (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.advice F a x) s → Iff (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.selectedEvent F f α a x) (Membership.mem (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.points F (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.chosenDescription F f α a s hgood)) x)
  t103 : ∀ {X : Type 0} {Y : Type 0} {A : Type 0} {S : Type 0} {D : Type 0} (F : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily X Y A S D) (f : X → Y) (α : Real) (a : A) (x : X), OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.selectedMatch F f α a x → OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.selectedEvent F f α a x
  t104 : ∀ {X : Type 0} {Y : Type 0} {A : Type 0} {S : Type 0} {D : Type 0} (F : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily X Y A S D) (f : X → Y) (α : Real) (a : A) (s : S) (hgood : OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.GoodAdvice F f α a s) (x : X), Eq (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.advice F a x) s → Iff (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.selectedMatch F f α a x) (And (Membership.mem (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.points F (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.chosenDescription F f α a s hgood)) x) (Eq (f x) (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.target F (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.chosenDescription F f α a s hgood) x)))
  t105 : ∀ (η α : Real), LT.lt (0 : Real) η → LT.lt (0 : Real) α → LE.le α (1 : Real) → ∀ (ell r : Nat), LT.lt r ell → LE.le (HDiv.hDiv (1 : Real) (HPow.hPow (2 : Real) ell)) (HDiv.hDiv α (8 : Real)) → Exists fun (m₀ : Nat) => ∀ (m : Nat), LE.le m₀ m → (∀ (g : OAI.UniqueGamesTheorem.Inverse.Shortcode.Mat ell m → OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector ell), LE.le η (OAI.UniqueGamesTheorem.Inverse.Shortcode.equalityAcceptance g) → OAI.UniqueGamesTheorem.Inverse.Shortcode.HasAffineSlice g α r) → ∀ (Q : Type) [inst : Fintype Q] (f : Q → OAI.UniqueGamesTheorem.Inverse.Shortcode.Mat ell m → OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector ell), LE.le (HMul.hMul (10 : Real) η) (OAI.UniqueGamesTheorem.Inverse.RowErasure.uniformMass fun (q : Q) => LE.le (HMul.hMul (4 : Real) η) (OAI.UniqueGamesTheorem.Inverse.Shortcode.equalityAcceptance (f q))) → LE.le (HDiv.hDiv (HMul.hMul (10 : Real) (HPow.hPow η (2 : Nat))) (HPow.hPow (2 : Real) (HMul.hMul ell r))) (Finset.expect Finset.univ fun (q : Q) => OAI.UniqueGamesTheorem.Inverse.RowErasure.adviceMass (OAI.UniqueGamesTheorem.Inverse.RowErasure.SliceFamily.goodAt (OAI.UniqueGamesTheorem.Inverse.RowErasureMatrix.family ell m r) (f q) α))
  t106 : ∀ {ell m : Nat} (S : OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice ell m), Eq (Nat.card (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.Directions S)) (HPow.hPow (2 : Nat) (HMul.hMul (Module.finrank OAI.UniqueGamesTheorem.Inverse.Shortcode.F2 (HasQuotient.Quotient (OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector m) (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.columnSpan S))) (Module.finrank OAI.UniqueGamesTheorem.Inverse.Shortcode.F2 (Subtype fun (x : OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector ell) => Membership.mem (LinearMap.ker (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.rowMap S)) x))))
  t107 : ∀ {ell m : Nat} (S : OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice ell m) (M₀ : OAI.UniqueGamesTheorem.Inverse.Shortcode.Mat ell m), OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.Contains S M₀ → Eq (Finset.card (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.points S)) (Nat.card (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.Directions S))
  t108 : ∀ {ell m : Nat} (S : OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice ell m), LE.le (Module.finrank OAI.UniqueGamesTheorem.Inverse.Shortcode.F2 (Subtype fun (x : OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector m) => Membership.mem (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.columnSpan S) x)) (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.columns S)
  t109 : ∀ {ell m : Nat} (f : OAI.UniqueGamesTheorem.Inverse.Shortcode.Mat ell m → OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector ell) (α : Real) (r : Nat) (S : OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice ell m), LE.le (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.rows S) r → LE.le (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.columns S) r → Finset.Nonempty (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.points S) → ∀ (u : OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector ell), LE.le α (OAI.UniqueGamesTheorem.Inverse.Shortcode.Slice.constantAgreement S f u) → OAI.UniqueGamesTheorem.Inverse.Shortcode.HasAffineSlice f α r
  t110 : ∀ {ell m : Nat} (l : OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector m), Eq (OAI.UniqueGamesTheorem.Inverse.Shortcode.rankOne (0 : OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector ell) l) (0 : OAI.UniqueGamesTheorem.Inverse.Shortcode.Mat ell m)
  t111 : ∀ {ell m : Nat} (a : OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector ell), Eq (OAI.UniqueGamesTheorem.Inverse.Shortcode.rankOne a (0 : OAI.UniqueGamesTheorem.Inverse.Shortcode.Vector m)) (0 : OAI.UniqueGamesTheorem.Inverse.Shortcode.Mat ell m)
  t112 : ∀ (m k s d : Nat), Eq (List.length (OAI.UniqueGamesTheorem.Reduction.ActualEnumeration.queries m k s d)) (HMul.hMul (HPow.hPow m k) (HPow.hPow (2 : Nat) (HMul.hMul (HAdd.hAdd s d) (HAdd.hAdd (HMul.hMul (2 : Nat) k) (1 : Nat)))))
  t113 : ∀ (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (en : OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration g), Iff (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstanceWithEnumeration S k g en)) (OAI.UniqueGamesTheorem.Foundations.Target.CompleteAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstance S k g))
  t114 : ∀ (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (en : OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration g), Eq (List.length (OAI.UniqueGamesTheorem.Foundations.Target.Instance.constraints (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstanceWithEnumeration S k g en))) (OAI.UniqueGamesTheorem.Reduction.Explicit.edgeCount (OAI.UniqueGamesTheorem.Reduction.ActualSource.Source.occurrences S) k (HAdd.hAdd s d) (List.length (OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration.indices en)))
  t115 : ∀ (error : OAI.UniqueGamesTheorem.Foundations.Target.RationalError) (S : OAI.UniqueGamesTheorem.Reduction.ActualSource.Source) (k : Nat) {s d : Nat} (g : OAI.UniqueGamesTheorem.Reduction.ActualSource.SplitGadget s d) (en : OAI.UniqueGamesTheorem.Reduction.ActualSource.NoiseEnumeration g), Iff (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstanceWithEnumeration S k g en)) (OAI.UniqueGamesTheorem.Foundations.Target.SoundAt error (OAI.UniqueGamesTheorem.Reduction.ActualGame.outputInstance S k g))
  t116 : ∀ (n m k s d : Nat), Eq (Polynomial.eval (HAdd.hAdd n m) (OAI.UniqueGamesTheorem.Reduction.CanonicalAddress.capacityPolynomial k s d)) (OAI.UniqueGamesTheorem.Reduction.CanonicalAddress.capacity n m k s d)
  t117 : ∀ {Q : Type 0} {V : Type 0} [inst : DecidableEq V] (queries : List Q) (body : Q → V), LE.le (List.length (OAI.UniqueGamesTheorem.Reduction.Encoding.imageVertices queries body)) (List.length queries)
end

section
namespace OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1
def H1 : Prop := ∀ [_c0 : UgcCut0] [_c1 : UgcCut1], UgcCut2
def H2 : Prop := ∀ [_c0 : UgcCut0] [_c1 : UgcCut1], UgcCut2 → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε δ : ℝ, 0 < ε → ε < ε₀ → 0 < δ → δ < ε₀ → ∃ (k : ℕ) (g : List Bool → OMA.S_wp_unique_games_conjecture.Instance k), OMA.S_wp_unique_games_conjecture.PolyTime id OMA.S_wp_unique_games_conjecture.Instance.bits g ∧ ∀ x : List Bool, ((∃ cs : List (Fin 3 → ℕ × Bool), x = (cs.flatMap fun c => true :: (List.finRange 3).flatMap fun t => (c t).2 :: ((c t).1.bits.flatMap fun b => [true, b]) ++ [false]) ++ [false] ∧ ∃ a : ℕ → Bool, ∀ c ∈ cs, ∃ t, a (c t).1 = (c t).2) → ∃ a, 1 - δ ≤ (g x).fraction a) ∧ (¬ (∃ cs : List (Fin 3 → ℕ × Bool), x = (cs.flatMap fun c => true :: (List.finRange 3).flatMap fun t => (c t).2 :: ((c t).1.bits.flatMap fun b => [true, b]) ++ [false]) ++ [false] ∧ ∃ a : ℕ → Bool, ∀ c ∈ cs, ∃ t, a (c t).1 = (c t).2) → ∀ a, (g x).fraction a ≤ ε)
theorem main : H1 → H2 → OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1.H2 :=
  fun h1 h2 _c0 _c1 => @h2 _c0 _c1 (@h1 _c0 _c1)
end OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1
end
