import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[4] wrapped on R_A. -/
section
variable [_ca : H16CutA]
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.CauchyGreen.Band.InnerBand
private theorem junction : ∀ {P : CauchyGreen.Band} {G W Z : Complex → Complex} {d ε : Real} {v : Real → Real},CauchyGreen.Band.InnerBand P d v ε → CauchyGreen.Band.JunctionBounds P G W Z d v → Exists fun (b : Real) => And (GE.ge b d) (Exists fun (J : CauchyGreen.Band.Junction P G W Z) => Eq (CauchyGreen.Band.Junction.Ω J) (CauchyGreen.tube b v)) := @H16CutA.t1 _ca
private theorem propagate : ∀ {P : CauchyGreen.Band} {G W Z : Complex → Complex} {d ε : Real} {v : Real → Real},CauchyGreen.Band.InnerBand P d v ε → CauchyGreen.Band.JunctionBounds P G W Z d v → Exists fun (C : Real) => Filter.Eventually (fun (z : Complex) => LE.le (Norm.norm (G z)) (Real.exp (HAdd.hAdd (Complex.re (Z z)) C))) (Gluing.far (CauchyGreen.closedTube d v)) := @H16CutA.t3 _ca
end Hilbert16.CauchyGreen.Band.InnerBand
namespace Hilbert16.Continuation
private theorem zero_on_interval : ∀ {B : Type} [inst : NormedAddCommGroup B] [inst_1 : NormedSpace Real B] {I : Set Real} {g : Real → B},IsPreconnected I → Membership.mem Filter.atTop I → AnalyticOnNhd Real g I → Filter.Eventually (fun (t : Real) => Eq (g t) (0 : B)) Filter.atTop → EqOn g (fun (x : Real) => (0 : B)) I := @H16CutA.t8 _ca
end Hilbert16.Continuation
namespace Hilbert16.Continuation.Enlargement
private theorem escape : ∀ {X E : Type} [inst : TopologicalSpace X] [inst_1 : Zero E] {f : X → E} {z : Nat → X} {V W A B C : Type} [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : FiniteDimensional Real V] [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace Real W] [inst_7 : FiniteDimensional Real W] [inst_8 : NormedAddCommGroup A] [inst_9 : NormedSpace Real A] [inst_10 : FiniteDimensional Real A] [inst_11 : NormedAddCommGroup B] [inst_12 : NormedSpace Real B] [inst_13 : FiniteDimensional Real B] [inst_14 : NormedAddCommGroup C] [inst_15 : NormedSpace Real C] [inst_16 : FiniteDimensional Real C] (L : Continuation.Enlargement f z V W A B C),Injective z → (∀ (i : Nat),Membership.mem (isolatedZeros f) (z i)) → Filter.Tendsto (fun (i : Nat) => Norm.norm (DFunLike.coe (args L) (points L i))) Filter.atTop Filter.atTop := @H16CutA.t5 _ca
private theorem isolated : ∀ {X E : Type} [inst : TopologicalSpace X] [inst_1 : Zero E] {f : X → E} {z : Nat → X} {V W A B C : Type} [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : FiniteDimensional Real V] [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace Real W] [inst_7 : FiniteDimensional Real W] [inst_8 : NormedAddCommGroup A] [inst_9 : NormedSpace Real A] [inst_10 : FiniteDimensional Real A] [inst_11 : NormedAddCommGroup B] [inst_12 : NormedSpace Real B] [inst_13 : FiniteDimensional Real B] [inst_14 : NormedAddCommGroup C] [inst_15 : NormedSpace Real C] [inst_16 : FiniteDimensional Real C] (L : Continuation.Enlargement f z V W A B C),(∀ (i : Nat),Membership.mem (isolatedZeros f) (z i)) → ∀ (i : Nat),Membership.mem (isolatedZeros (eqn L)) (points L i) := @H16CutA.t6 _ca
end Hilbert16.Continuation.Enlargement
namespace Hilbert16.Defects
private theorem collarFactor_pos : ∀ (K R c ρ : Real),LT.lt (0 : Real) (collarFactor K R c ρ) := @H16CutA.t14 _ca
private theorem difference_le : ∀ {f g f' g' : Real → Real} {u v C : Real},LE.le u v → (∀ (x : Real),Membership.mem (Icc u v) x → HasDerivAt f (f' x) x) → (∀ (x : Real),Membership.mem (Icc u v) x → HasDerivAt g (g' x) x) → (∀ (x : Real),Membership.mem (Icc u v) x → LE.le (f' x) (HMul.hMul C (g' x))) → LE.le (HSub.hSub (f v) (f u)) (HMul.hMul C (HSub.hSub (g v) (g u))) := @H16CutA.t15 _ca
private theorem exponent_pos : ∀ (M c ρ : Real),LT.lt (0 : Real) (exponent M c ρ) := @H16CutA.t16 _ca
private theorem poly_exp : ∀ (C : Real) (N : Nat) {a : Real},LT.lt (0 : Real) a → Filter.Eventually (fun (x : Real) => LE.le (HMul.hMul C (HPow.hPow x N)) (Real.exp (HMul.hMul a x))) Filter.atTop := @H16CutA.t17 _ca
private theorem rpow_major : ∀ (C : Real) {a b : Real},LT.lt a b → Filter.Eventually (fun (x : Real) => LE.le (HMul.hMul C (HPow.hPow x a)) (HPow.hPow x b)) Filter.atTop := @H16CutA.t18 _ca
end Hilbert16.Defects
namespace Hilbert16.Defects.Rate
private theorem exp_weight : ∀ {S : Set Real} (g : Defects.Rate S) {u : Real},Membership.mem S u → LE.le (Real.exp (HDiv.hDiv (val g u) (2 : Real))) (HMul.hMul (16 : Real) (weight g u)) := @H16CutA.t9 _ca
private theorem mono : ∀ {S : Set Real} (g : Defects.Rate S),Convex Real S → MonotoneOn (val g) S := @H16CutA.t11 _ca
end Hilbert16.Defects.Rate
namespace Hilbert16.Elimination
private theorem contact : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {l : Filter P} {f : Prod P Real → Real} {t : Real} {m : Nat},LT.lt (0 : Nat) m → ∀ {c : Real},Ne c (0 : Real) → Filter.Eventually (fun (q : Prod P Real) => AnalyticAt Real f q) (SProd.sprod l (nhds t)) → Filter.Tendsto (vertical f m) (SProd.sprod l (nhds t)) (nhds c) → Filter.Tendsto (vertical f (HSub.hSub m (1 : Nat))) (SProd.sprod l (nhds t)) (nhds (0 : Real)) → Nonempty (Coordinate l (vertical f (HSub.hSub m (1 : Nat))) t) := @H16CutA.t143 _ca
private theorem flagged_of_escape : ∀ {ι : Type} [inst : Fintype ι] {a : Nat → ι → Real} {Y : Type} [inst_1 : NormedAddCommGroup Y] {q : (ι → Real) → Y},Continuous q → Filter.Tendsto (fun (i : Nat) => Norm.norm (q (a i))) Filter.atTop Filter.atTop → Nonempty (Flagged a) := @H16CutA.t145 _ca
private theorem newton_of_perturbation : ∀ {E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f g : E → E} {x : E} {A : ContinuousLinearMap (RingHom.id Real) E E} {σ M B ε : Real},LT.lt (0 : Real) σ → Injective (DFunLike.coe A) → Eq (ContinuousLinearMap.comp A (fderiv Real f x)) (ContinuousLinearMap.id Real E) → LE.le (Norm.norm A) M → LE.le (0 : Real) B → (∀ (y : E),Membership.mem (Metric.closedBall x σ) y → And (ContDiffAt Real (2 : WithTop ENat) f y) (LE.le (Norm.norm (iteratedFDeriv Real (2 : Nat) f y)) B)) → (∀ (y : E),Membership.mem (Metric.closedBall x σ) y → And (DifferentiableAt Real g y) (LE.le (Norm.norm (HSub.hSub (fderiv Real g y) (fderiv Real f y))) ε)) → LE.le (HMul.hMul M (HAdd.hAdd (HMul.hMul B σ) ε)) (1 / 2 : Real) → Newton g A x σ := @H16CutA.t148 _ca
private theorem vertical_zero : ∀ {P : Type} (f : Prod P Real → Real),Eq (vertical f (0 : Nat)) f := @H16CutA.t150 _ca
end Hilbert16.Elimination
namespace Hilbert16.Elimination.Box
private theorem stable_of_limit : ∀ {B : Elimination.Box} {F : Scalar B} {c : Real},Filter.Tendsto F (ranges B) (nhds c) → Ne c (0 : Real) → Stable B F := @H16CutA.t53 _ca
end Hilbert16.Elimination.Box
namespace Hilbert16.Elimination.Box.Axis
private theorem analytic_field : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real} (A : Elimination.Box.Axis B),Elimination.Box.Limits B F g → Filter.Eventually (fun (z : Prod (Prod (Elimination.Box.X B) (E A)) Real) => AnalyticAt Real (field A F) z) (SProd.sprod (Elimination.Box.ranges (rest A)) (nhds (t A))) := @H16CutA.t29 _ca
private theorem dim : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B),Eq (HAdd.hAdd (Elimination.Box.dim (rest A)) (1 : Nat)) (Elimination.Box.dim B) := @H16CutA.t32 _ca
private theorem put_limit : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B),Filter.Tendsto (put A) (SProd.sprod (Elimination.Box.ranges (rest A)) (nhds (t A))) (Elimination.Box.ranges B) := @H16CutA.t33 _ca
private theorem vertical_limit : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B) {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real},Elimination.Box.Limits B F g → ∀ (k : Nat),Filter.Tendsto (Elimination.vertical (field A F) k) (SProd.sprod (Elimination.Box.ranges (rest A)) (nhds (t A))) (nhds (Elimination.jet (profile A g) (t A) k)) := @H16CutA.t34 _ca
end Hilbert16.Elimination.Box.Axis
namespace Hilbert16.Elimination.Box.Axis.CentreImage
private theorem boundedLift : ∀ {B D : Elimination.Box} {F : Elimination.Box.Scalar B} {A : Elimination.Box.Axis B} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} (R : Elimination.Box.Axis.CentreImage C D),Elimination.Box.Axis.Transverse C → Nonempty (BoundedLift R) := @H16CutA.t21 _ca
end Hilbert16.Elimination.Box.Axis.CentreImage
namespace Hilbert16.Elimination.Box.Axis.Comparison
private theorem drop : ∀ {B D : Elimination.Box} {F : Elimination.Box.Scalar B} {G : Elimination.Box.Scalar D} {g : Elimination.Box.Y D → Real} {A : Elimination.Box.Axis B} {E : Elimination.Box.Axis D} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} (L : Elimination.Box.Axis.Comparison C E G g),Exists fun (k : Nat) => And (LT.lt k m) (Elimination.Box.Axis.Order E g k) := @H16CutA.t23 _ca
end Hilbert16.Elimination.Box.Axis.Comparison
namespace Hilbert16.Elimination.Box.Axis.Order
private theorem contacts : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real} {A : Elimination.Box.Axis B} {m : Nat},Elimination.Box.Axis.Order A g m → Elimination.Box.Limits B F g → LE.le (2 : Nat) m → Nonempty (Elimination.Box.Axis.Contacts A F m) := @H16CutA.t24 _ca
private theorem data : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real} {A : Elimination.Box.Axis B} {m : Nat},Elimination.Box.Axis.Order A g m → Elimination.Box.Limits B F g → And (Ne (Elimination.jet (Elimination.Box.Axis.profile A g) (Elimination.Box.Axis.t A) m) (0 : Real)) (∀ (k : Nat),LT.lt k m → Filter.Tendsto (Elimination.vertical (Elimination.Box.Axis.field A F) k) (SProd.sprod (Elimination.Box.ranges (Elimination.Box.Axis.rest A)) (nhds (Elimination.Box.Axis.t A))) (nhds (0 : Real))) := @H16CutA.t25 _ca
end Hilbert16.Elimination.Box.Axis.Order
namespace Hilbert16.Elimination.Box.Axis.Transverse
private theorem visible : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {A : Elimination.Box.Axis B} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} (h : Elimination.Box.Axis.Transverse C),Elimination.Floor.Visible (floor h) (comp (Elimination.Contact.H C) (Elimination.Box.atHit (Elimination.Box.Axis.rest A))) := @H16CutA.t28 _ca
end Hilbert16.Elimination.Box.Axis.Transverse
namespace Hilbert16.Elimination.Box.Isolated
private theorem sub : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B},Elimination.Box.Isolated B F → ∀ {σ : Nat → Nat} (hσ : StrictMono σ),Elimination.Box.Isolated (Elimination.Box.sub B σ hσ) F := @H16CutA.t37 _ca
private theorem transfer : ∀ {B : Elimination.Box} {F G : Elimination.Box.Scalar B},Elimination.Box.Isolated B F → Elimination.Box.SameZeros B F G → Elimination.Box.Isolated B G := @H16CutA.t38 _ca
end Hilbert16.Elimination.Box.Isolated
namespace Hilbert16.Elimination.Box.Lift
private theorem isolated : ∀ {X Y : Type} [inst : TopologicalSpace X] [inst_1 : Zero Y] {D : Elimination.Box} {G : Elimination.Box.Scalar D} {F : X → Y} {x : Nat → X} (L : Elimination.Box.Lift D G F x),Filter.Eventually (fun (i : Nat) => Membership.mem (isolatedZeros F) (x i)) Filter.atTop → Elimination.Box.Isolated D G := @H16CutA.t42 _ca
end Hilbert16.Elimination.Box.Lift
namespace Hilbert16.Elimination.Box.Limits
private theorem direction_of_zero : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real},Elimination.Box.Limits B F g → Not (Filter.EventuallyEq (nhds (Elimination.Box.b B)) g (0 : Elimination.Box.Y B → Real)) → Eq (g (Elimination.Box.b B)) (0 : Real) → Exists fun (A : Elimination.Box.Axis B) => Exists fun (m : Nat) => Elimination.Box.Axis.Order A g m := @H16CutA.t44 _ca
private theorem values : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real},Elimination.Box.Limits B F g → Filter.Tendsto F (Elimination.Box.ranges B) (nhds (g (Elimination.Box.b B))) := @H16CutA.t47 _ca
end Hilbert16.Elimination.Box.Limits
namespace Hilbert16.Elimination.Box.Stable
private theorem visible : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B},Elimination.Box.Stable B F → ∀ (L : Elimination.Floor Filter.atTop),Elimination.Floor.Visible L (comp F (Elimination.Box.atHit B)) := @H16CutA.t48 _ca
end Hilbert16.Elimination.Box.Stable
namespace Hilbert16.Elimination.Calculus
private theorem exact : ∀ (K : Elimination.Calculus) (B : Elimination.Box) (F : Elimination.Box.Scalar B),eligible K B F → Not (Elimination.Box.Isolated B F) := @H16CutA.t54 _ca
end Hilbert16.Elimination.Calculus
namespace Hilbert16.Elimination.Centre
private theorem dominant : ∀ {ι : Type} {l : Filter ι} {m : Nat} (D : Elimination.Centre l m) {r : ι → Real} {u : Real},Filter.Tendsto (fun (i : ι) => HDiv.hDiv (w D i) (r i)) l (nhds u) → Filter.Tendsto (fun (i : ι) => HDiv.hDiv (H D i) (HPow.hPow (r i) (HMul.hMul (2 : Nat) (Nat.factorial m)))) l (nhds (0 : Real)) → Filter.Tendsto (fun (i : ι) => HDiv.hDiv (field D i) (HPow.hPow (r i) m)) l (nhds (principal D u)) := @H16CutA.t56 _ca
private theorem narrow : ∀ {ι : Type} {l : Filter ι} {m : Nat} (D : Elimination.Centre l m) {r s : ι → Real} {M : Real},Filter.Eventually (fun (i : ι) => Ne (s i) (0 : Real)) l → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (HDiv.hDiv (H D i) (HPow.hPow (s i) (HMul.hMul (2 : Nat) (Nat.factorial m))))) M) l → Filter.Tendsto (fun (i : ι) => HDiv.hDiv (s i) (r i)) l (nhds (0 : Real)) → Filter.Tendsto (fun (i : ι) => HDiv.hDiv (H D i) (HPow.hPow (r i) (HMul.hMul (2 : Nat) (Nat.factorial m)))) l (nhds (0 : Real)) := @H16CutA.t57 _ca
private theorem negligible : ∀ {ι : Type} {l : Filter ι} {m : Nat} (D : Elimination.Centre l m) {L : Elimination.Floor l},Elimination.Floor.Negligible L (w D) → Elimination.Floor.Negligible L (H D) → Elimination.Floor.Negligible L (field D) := @H16CutA.t58 _ca
private theorem principal_nonzero : ∀ {ι : Type} {l : Filter ι} {m : Nat} (D : Elimination.Centre l m) {u : Real},Ne u (0 : Real) → Ne (principal D u) (0 : Real) := @H16CutA.t59 _ca
private theorem visible_of_dominant : ∀ {ι : Type} {l : Filter ι} {m : Nat} {L : Elimination.Floor l} (D : Elimination.Centre l m),Elimination.Floor.Visible L (w D) → Filter.Tendsto (fun (i : ι) => HDiv.hDiv (H D i) (HPow.hPow (w D i) (HMul.hMul (2 : Nat) (Nat.factorial m)))) l (nhds (0 : Real)) → Elimination.Floor.Visible L (field D) := @H16CutA.t60 _ca
end Hilbert16.Elimination.Centre
namespace Hilbert16.Elimination.Chart
private theorem basic : ∀ (B : Elimination.Chart) (a : Flags.Exponent (n B)),Unit B (Elimination.Scales.monomial (W B) a) a := @H16CutA.t67 _ca
private theorem compatible_sub : ∀ (B : Elimination.Chart) (σ : Nat → Nat) (hs : StrictMono σ),Compatible B (sub B σ hs) (Elimination.Box.Change.subseq (box B) σ hs) := @H16CutA.t68 _ca
private theorem image : ∀ {D : Elimination.Chart} {S : Elimination.Box} {F : Elimination.Box.Scalar S} {A : Elimination.Box.Axis S} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} (R : Elimination.Box.Change (Elimination.Box.Axis.rest A) (box D)),Monomial D (comp (Elimination.Contact.H C) (Elimination.Box.Change.map R)) → (∀ (a : Flags.Exponent (n D)),Unit D (comp (Elimination.Contact.H C) (Elimination.Box.Change.map R)) a → Elimination.Scales.Asymptotic (W D) (Elimination.Scales.normalize (W D) a (comp (Elimination.Contact.H C) (Elimination.Box.Change.map R)))) → Exists fun (I : Elimination.Box.Axis.CentreImage C (box D)) => And (Eq (Elimination.Box.Axis.CentreImage.σ I) (Elimination.Box.Change.σ R)) (And (Eq (Elimination.Box.Axis.CentreImage.forward I) (Elimination.Box.Change.map R)) (Exists fun (a : Flags.Exponent (n D)) => Eq (Elimination.Box.Axis.CentreImage.width I) (Elimination.Scales.monomial (W D) a))) := @H16CutA.t69 _ca
private theorem monomial_of_stable : ∀ {B : Elimination.Chart} {F : Scalar B},Elimination.Box.Stable (box B) F → Monomial B F := @H16CutA.t70 _ca
end Hilbert16.Elimination.Chart
namespace Hilbert16.Elimination.Chart.Compatible
private theorem compose : ∀ {B D E : Elimination.Chart} {R : Elimination.Box.Change (Elimination.Chart.box B) (Elimination.Chart.box D)} {S : Elimination.Box.Change (Elimination.Chart.box D) (Elimination.Chart.box E)},Elimination.Chart.Compatible B D R → Elimination.Chart.Compatible D E S → Elimination.Chart.Compatible B E (Elimination.Box.Change.compose R S) := @H16CutA.t61 _ca
private theorem pull : ∀ {B D : Elimination.Chart} {F : Elimination.Chart.Scalar B} {R : Elimination.Box.Change (Elimination.Chart.box B) (Elimination.Chart.box D)},Elimination.Chart.Compatible B D R → Elimination.Chart.Monomial B F → Elimination.Chart.Monomial D (comp F (Elimination.Box.Change.map R)) := @H16CutA.t62 _ca
end Hilbert16.Elimination.Chart.Compatible
namespace Hilbert16.Elimination.Chart.Monomial
private theorem congr : ∀ {B : Elimination.Chart} {F G : Elimination.Chart.Scalar B},Elimination.Chart.Monomial B F → Filter.EventuallyEq (Elimination.Box.slices (Elimination.Chart.box B)) (comp F (Elimination.Box.slice (Elimination.Chart.box B))) (comp G (Elimination.Box.slice (Elimination.Chart.box B))) → Elimination.Chart.Monomial B G := @H16CutA.t63 _ca
private theorem mul : ∀ {B : Elimination.Chart} {F G : Elimination.Chart.Scalar B},Elimination.Chart.Monomial B F → Elimination.Chart.Monomial B G → Elimination.Chart.Monomial B (HMul.hMul F G) := @H16CutA.t64 _ca
private theorem pow : ∀ {B : Elimination.Chart} {F : Elimination.Chart.Scalar B},Elimination.Chart.Monomial B F → ∀ (k : Nat),Elimination.Chart.Monomial B (HPow.hPow F k) := @H16CutA.t65 _ca
end Hilbert16.Elimination.Chart.Monomial
namespace Hilbert16.Elimination.Flagged
private theorem exponential : ∀ {ι : Type} [inst : Fintype ι] {a : Nat → ι → Real} (C : Elimination.Flagged a),Elimination.Scales.Exponential (weights C) := @H16CutA.t74 _ca
end Hilbert16.Elimination.Flagged
namespace Hilbert16.Elimination.Floor
private theorem moderate_const : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] (c : E),Moderate D fun (x : ι) => c := @H16CutA.t103 _ca
private theorem moderate_of_limit : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {v : E},Filter.Tendsto f l (nhds v) → Moderate D f := @H16CutA.t105 _ca
end Hilbert16.Elimination.Floor
namespace Hilbert16.Elimination.Floor.Negligible
private theorem div : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f g : ι → Real},Elimination.Floor.Negligible D f → Elimination.Floor.Visible D g → Elimination.Floor.Negligible D fun (i : ι) => HDiv.hDiv (f i) (g i) := @H16CutA.t85 _ca
private theorem factor : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v w : ι → Real},Elimination.Floor.Negligible D u → Elimination.Floor.Visible D v → Filter.Eventually (fun (i : ι) => Eq (u i) (HMul.hMul (v i) (w i))) l → Elimination.Floor.Negligible D w := @H16CutA.t86 _ca
private theorem pull : ∀ {ι : Type} {κ : Type} {l : Filter ι} {k : Filter κ} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {s : κ → ι},Elimination.Floor.Negligible D f → ∀ (hs : Filter.Tendsto s k l),Elimination.Floor.Negligible (Elimination.Floor.pull D hs) (comp f s) := @H16CutA.t89 _ca
private theorem zero : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Negligible D f → Filter.Tendsto f l (nhds (0 : Real)) := @H16CutA.t90 _ca
end Hilbert16.Elimination.Floor.Negligible
namespace Hilbert16.Elimination.Floor.Visible
private theorem congr : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Visible D f → Filter.EventuallyEq l f g → Elimination.Floor.Visible D g := @H16CutA.t91 _ca
private theorem factor : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v w : ι → Real},Elimination.Floor.Visible D u → Elimination.Floor.Moderate D v → Filter.Eventually (fun (i : ι) => Eq (u i) (HMul.hMul (v i) (w i))) l → Elimination.Floor.Visible D w := @H16CutA.t92 _ca
private theorem nonzero : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E},Elimination.Floor.Visible D f → Filter.Eventually (fun (i : ι) => Ne (f i) (0 : E)) l := @H16CutA.t95 _ca
private theorem not_negligible : ∀ {ι : Type} {l : Filter ι} {E : Type} [inst : NormedAddCommGroup E] {D : Elimination.Floor l} {f : ι → E} [Filter.NeBot l],Elimination.Floor.Visible D f → Not (Elimination.Floor.Negligible D f) := @H16CutA.t96 _ca
private theorem of_le : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Visible D f → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (f i)) (Norm.norm (g i))) l → Elimination.Floor.Visible D g := @H16CutA.t97 _ca
private theorem of_pow : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u : ι → Real} {n : Nat},(Elimination.Floor.Visible D fun (i : ι) => HPow.hPow (u i) n) → LT.lt (0 : Nat) n → Filter.Tendsto u l (nhds (0 : Real)) → Elimination.Floor.Visible D u := @H16CutA.t98 _ca
private theorem pow : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Visible D f → ∀ (k : Nat),Elimination.Floor.Visible D fun (i : ι) => HPow.hPow (f i) k := @H16CutA.t100 _ca
private theorem pull : ∀ {ι : Type} {κ : Type} {l : Filter ι} {k : Filter κ} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {s : κ → ι},Elimination.Floor.Visible D f → ∀ (hs : Filter.Tendsto s k l),Elimination.Floor.Visible (Elimination.Floor.pull D hs) (comp f s) := @H16CutA.t101 _ca
private theorem transfer : ∀ {ι : Type} {l : Filter ι} {D L : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E},Elimination.Floor.Visible L f → Elimination.Floor.Visible D (Elimination.Floor.r L) → Elimination.Floor.Visible D f := @H16CutA.t102 _ca
end Hilbert16.Elimination.Floor.Visible
namespace Hilbert16.Elimination.Scales
private theorem exact_regular : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f : Elimination.Box.Scalar B},Exponential D → LT.lt (0 : Nat) n → Regular D f → Not (Elimination.Box.Isolated B f) := @H16CutA.t129 _ca
private theorem same : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) (a : Flags.Exponent n) (F : Elimination.Box.Scalar B),Elimination.Box.SameZeros B F (normalize D a F) := @H16CutA.t136 _ca
end Hilbert16.Elimination.Scales
namespace Hilbert16.Elimination.Scales.Differentiated
private theorem bounded : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B},Elimination.Scales.Differentiated W F → Elimination.Box.BoundedValues B F → Exists fun (g : Elimination.Box.Y B → Real) => And (Elimination.Box.Converges B F g) (Elimination.Box.Limits B F g) := @H16CutA.t115 _ca
private theorem limits : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B},Elimination.Scales.Differentiated W F → ∀ {g : Elimination.Box.Y B → Real},AnalyticAt Real g (Elimination.Box.b B) → Elimination.Box.Converges B F g → Elimination.Box.Limits B F g := @H16CutA.t116 _ca
end Hilbert16.Elimination.Scales.Differentiated
namespace Hilbert16.Expansion.Chart
private theorem root_zero : ∀ {ι : Type} {A : Type} [inst : Zero A] (C : Expansion.Chart ι A),AllOrders C → ∀ {i : ι},ZeroAt C i → ∀ (S : Maximum.Setting),DifferentiableOn Complex (Maximum.Setting.G S) (Maximum.Setting.Ω S) → Eq (Maximum.Setting.q S) (0 : Nat) → IsPreconnected (Maximum.Setting.Ω S) → Filter.Eventually (fun (u : Real) => And (Eq (Maximum.Setting.G S (Complex.ofReal u)) (Expansion.Level.G (level C i) (Complex.ofReal u))) (LE.le (Complex.re (Maximum.Setting.L S (Complex.ofReal u))) (HAdd.hAdd (Expansion.Level.scale (level C i) u) (1 : Real)))) Filter.atTop → ∀ {a : Real},LE.le (0 : Real) a → (∀ (w : Complex),Membership.mem (frontier (Maximum.Setting.Ω S)) w → LE.le (Complex.re (Maximum.Setting.L S w)) a) → (Exists fun (z : Complex) => And (Membership.mem (Maximum.Setting.Ω S) z) (LT.lt a (Complex.re (Maximum.Setting.L S z)))) → EqOn (Maximum.Setting.G S) (fun (x : Complex) => (0 : Complex)) (Maximum.Setting.Ω S) := @H16CutA.t153 _ca
end Hilbert16.Expansion.Chart
namespace Hilbert16.Expansion.Decays
private theorem tendsto : ∀ {X : Type} {l : Filter X} {V : X → Real} {f : X → Complex},Expansion.Decays l V f → Filter.Tendsto V l Filter.atTop → Filter.Tendsto f l (nhds (0 : Complex)) := @H16CutA.t156 _ca
end Hilbert16.Expansion.Decays
namespace Hilbert16.Flags
private theorem norm_correction : ∀ (K : Real) {z : Complex},LT.lt (0 : Real) (Norm.norm z) → Eq (Norm.norm (correction K z)) (HDiv.hDiv (Norm.norm (Complex.exp z)) (HPow.hPow (Norm.norm z) K)) := @H16CutA.t411 _ca
end Hilbert16.Flags
namespace Hilbert16.Flags.Exponent
private theorem cons_add : ∀ {n : Nat} (a b : Real) (x y : Flags.Exponent n),Eq (cons (HAdd.hAdd a b) (HAdd.hAdd x y)) (HAdd.hAdd (cons a x) (cons b y)) := @H16CutA.t164 _ca
end Hilbert16.Flags.Exponent
namespace Hilbert16.Flags.Generated
private theorem exists_expansion : ∀ {K : Type} {E : Type} {P : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [Fintype P] [inst_4 : Fintype I] [DecidableEq I] {b : E} {F : P → Space E I K → K},(∀ (p : P),AnalyticAt K (F p) (Prod.mk (b) ((0 : I → K)))) → Nonempty (Expansion b F) := @H16CutA.t189 _ca
end Hilbert16.Flags.Generated
namespace Hilbert16.Flags.Generated.Expansion
private theorem majorant : ∀ {K : Type} {E : Type} {P : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype I] {b : E} {F : P → Flags.Generated.Space E I K → K} (T : Flags.Generated.Expansion b F) {y : E},Membership.mem (Metric.ball b (radius T)) y → ∀ (u : Prod P (List I)),LE.le (HMul.hMul (Norm.norm (raw T u y)) (HPow.hPow (radius T) (List.length (Prod.snd u)))) (bound T u) := @H16CutA.t176 _ca
private theorem nonneg : ∀ {K : Type} {E : Type} {P : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype I] {b : E} {F : P → Flags.Generated.Space E I K → K} (T : Flags.Generated.Expansion b F) (u : Prod P (List I)),LE.le (0 : Real) (bound T u) := @H16CutA.t177 _ca
private theorem summable : ∀ {K : Type} {E : Type} {P : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [Fintype P] [inst_4 : Fintype I] {b : E} {F : P → Flags.Generated.Space E I K → K} (T : Flags.Generated.Expansion b F),Summable (bound T) := @H16CutA.t179 _ca
private theorem sums : ∀ {K : Type} {E : Type} {P : Type} {I : Type} {α : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype P] [inst_4 : Fintype I] {n : Nat} {b : E} {F : P → Flags.Generated.Space E I K → K} (T : Flags.Generated.Expansion b F) (A : Flags.Generated.Generators n P I) (χ : MonoidHom (Multiplicative (Flags.Exponent n)) (α → K)) {t : α} {y : E},Membership.mem (Metric.ball b (radius T)) y → LE.le (Norm.norm (Flags.Generated.Generators.inputs A χ t)) (radius T) → HasSum (fun (u : Prod P (List I)) => HMul.hMul (DFunLike.coe χ (DFunLike.coe Multiplicative.ofAdd (Flags.Generated.Generators.index A u)) t) (raw T u y)) (Flags.Generated.Generators.read A χ F y t) := @H16CutA.t180 _ca
end Hilbert16.Flags.Generated.Expansion
namespace Hilbert16.Flags.Generated.Generators
private theorem inputs_small : ∀ {K : Type} {P : Type} {I : Type} {α : Type} [inst : RCLike K] {n : Nat} (A : Flags.Generated.Generators n P I) (χ : MonoidHom (Multiplicative (Flags.Exponent n)) (α → K)) {l : Filter α},(∀ (a : Flags.Exponent n),LT.lt (0 : Flags.Exponent n) a → Filter.Tendsto (DFunLike.coe χ (DFunLike.coe Multiplicative.ofAdd a)) l (nhds (0 : K))) → Filter.Tendsto (inputs A χ) l (nhds (0 : I → K)) := @H16CutA.t182 _ca
private theorem uniform_tail : ∀ {I : Type} {P : Type} [Finite I] [Finite P] {n : Nat} (A : Flags.Generated.Generators n P I) {K : Type} {α : Type} [inst : RCLike K] {l : Filter α} (χ : MonoidHom (Multiplicative (Flags.Exponent n)) (α → K)),(∀ (a : Flags.Exponent n),LT.lt (0 : Flags.Exponent n) a → Filter.Tendsto (DFunLike.coe χ (DFunLike.coe Multiplicative.ofAdd a)) l (nhds (0 : K))) → ∀ (a : Flags.Exponent n) {r : Real},LT.lt (0 : Real) r → Filter.Eventually (fun (z : α) => ∀ (u : Prod P (List I)),LT.lt a (index A u) → LE.le (Norm.norm (DFunLike.coe χ (DFunLike.coe Multiplicative.ofAdd (HSub.hSub (index A u) a)) z)) (HPow.hPow r (List.length (Prod.snd u)))) l := @H16CutA.t183 _ca
end Hilbert16.Flags.Generated.Generators
namespace Hilbert16.Flags.Layout
private theorem collar_estimate : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {j : Fin (HAdd.hAdd n (1 : Nat))} {ε : Real} {z : Complex},LT.lt (0 : Real) (rate L a b j (Complex.re z)) → Membership.mem (goodCollar L a b j ε) z → LE.le (HMul.hMul (HDiv.hDiv (Real.exp (realPath L a b j (Complex.re z))) (2 : Real)) (cosine L a b j z)) (reScale L a b j z) → LE.le (reScale L a b j z) (HMul.hMul (HMul.hMul (2 : Real) (Real.exp (realPath L a b j (Complex.re z)))) (cosine L a b j z)) → And (LE.le (0 : Real) (junctionWeight L a b j (Complex.re z))) (And (LE.le (HMul.hMul (HDiv.hDiv ε (3 : Real)) (junctionWeight L a b j (Complex.re z))) (reScale L a b j z)) (LE.le (reScale L a b j z) (HMul.hMul (HMul.hMul (3 : Real) ε) (junctionWeight L a b j (Complex.re z))))) := @H16CutA.t335 _ca
private theorem exists_request : ∀ (M C U ε J : Real),LE.le (2 : Real) U → LT.lt (0 : Real) ε → Exists fun (K : Real) => Exists fun (N : Nat) => Request M C U ε J K N := @H16CutA.t337 _ca
private theorem extent_pos : ∀ (M : Real),LT.lt (0 : Real) (extent M) := @H16CutA.t338 _ca
private theorem forward_estimate : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {i r : Fin (HAdd.hAdd n (1 : Nat))} [Filter.NeBot l] (B M C : Real) (k : Nat),LE.le i r → Exists fun (K : Real) => And (LT.lt (0 : Real) K) (∀ (ε : Real),GT.gt ε (0 : Real) → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex),Holo L B M b → ∀ (s : Complex),Membership.mem (angularStrip L a b r B C) s → Flags.Estimate (path L a b i) s (realPath L a b i (Complex.re s)) (rate L a b i (Complex.re s)) k K ε) l) := @H16CutA.t342 _ca
private theorem forward_rates : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) [Filter.NeBot l] (B M : Real),Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex),Holo L B M b → ∀ (u : Real),LE.le (Neg.neg B) u → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),And (Flags.PointRate (realPath L a b i) u) (∀ (j : Fin (HAdd.hAdd n (1 : Nat))),LT.lt j i → Flags.PointRate (HSub.hSub (realPath L a b i) (realPath L a b j)) u)) l := @H16CutA.t343 _ca
private theorem forward_slab : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {W : Real} [Filter.NeBot l] (B Y : Real) (i : Fin (HAdd.hAdd n (1 : Nat))),LT.lt (0 : Real) W → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex),Holo L (HAdd.hAdd B (1 : Real)) Y b → SlabData L a b i (Flags.envelope (Neg.neg B) (rate L a b (prev i))) (path L a b i) (Neg.neg B) W) l := @H16CutA.t344 _ca
private theorem holomorphic_band : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) (i : Fin (HAdd.hAdd n (1 : Nat))) (B M : Real) {A : Real} (U : Real) [Filter.NeBot l],LE.le (0 : Real) A → ∀ (m : Nat),LE.le (1 : Nat) m → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex),Holo L (HAdd.hAdd B (1 : Real)) M b → ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → Exists fun (P : CauchyGreen.Band) => And (Eq (CauchyGreen.Band.f P) (path L a b i)) (And (Eq (CauchyGreen.Band.L P) (sideFn L a b i A K)) (And (Eq (CauchyGreen.Band.O P) (Flags.envelope (Neg.neg B) (rate L a b i))) (And (Eq (CauchyGreen.Band.D P) (CauchyGreen.Band.O P)) (And (Eq (CauchyGreen.Band.order P) m) (And (Eq (CauchyGreen.Band.b P) (Neg.neg B)) (And (Eq (CauchyGreen.Band.δ P) (0 : Real)) (And (Eq (CauchyGreen.Band.v P) (sideLevel L a b i A K)) (And (Eq (CauchyGreen.Band.m P) (Flags.steepness (velocity L a b i))) (∀ (z : Complex),Membership.mem (CauchyGreen.Band.W P) z → And (LE.le (Neg.neg B) (Complex.re z)) (And (LE.le (abs (Complex.im z)) (HDiv.hDiv (2 : Real) (rate L a b i (Complex.re z)))) (LE.le (abs (Complex.im (CauchyGreen.Band.f P z))) (HDiv.hDiv Real.pi (2 : Real)))))))))))))) l := @H16CutA.t346 _ca
private theorem holomorphic_geometry : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) (i : Fin (HAdd.hAdd n (1 : Nat))) (B : Real) {C A ε : Real} [Filter.NeBot l] (M U : Real),LT.lt (HDiv.hDiv Real.pi (2 : Real)) C → LE.le (0 : Real) A → LT.lt (0 : Real) ε → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex),Holo L (HAdd.hAdd B (1 : Real)) M b → ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → Geometry L a b i B C A K ε) l := @H16CutA.t347 _ca
private theorem junction_tendsto : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B : Real},(∀ (u : Real),LE.le (Neg.neg B) u → Flags.PointRate (realPath L a b i) u) → Filter.Tendsto (junctionWeight L a b i) Filter.atTop Filter.atTop := @H16CutA.t349 _ca
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Along
private theorem side_bounded : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M A B C U ε T : Real} {N : Nat} {z : Complex},Flags.Layout.Along L a b M A B C U ε N i T → ∀ {p d : Real},Membership.mem (Icc (2 : Real) U) p → Flags.Layout.FirstSector L a b B C (Flags.Layout.prev i) z → LE.le (Complex.re z) d → LE.le (Complex.re (Flags.Layout.sideFn L a b (Flags.Layout.prev i) A p z)) (HMul.hMul (2 : Real) (Real.exp (Flags.Layout.realPath L a b (Flags.Layout.prev i) d))) := @H16CutA.t201 _ca
private theorem side_size : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M A B C U ε T : Real} {N : Nat},Flags.Layout.Along L a b M A B C U ε N i T → ∀ {u : Real},LE.le (Neg.neg B) u → And (LE.le (HDiv.hDiv (Flags.Layout.junctionWeight L a b (Flags.Layout.prev i) u) (128 : Real)) (Flags.Layout.collarSize L a b i u)) (LE.le (Flags.Layout.collarSize L a b i u) (HMul.hMul (1 / 64 : Real) (Real.exp (Flags.Layout.realPath L a b (Flags.Layout.prev i) u)))) := @H16CutA.t202 _ca
private theorem targets : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} {M K A B C U ε J T p : Real} {N : Nat} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {G : Expansion.Level} {S : Gluing.Terms Complex} {P : CauchyGreen.Band} {ψ : Complex → Complex} {d : Real},Flags.Layout.Along L a b M A B C U ε N i T → Flags.Layout.Request M C U ε J K N → LT.lt (0 : Real) ε → LE.le (2 : Real) C → Membership.mem (Icc (2 : Real) U) p → Eq (CauchyGreen.Band.f P) (Flags.Layout.path L a b (Flags.Layout.prev i)) → Eq (CauchyGreen.Band.L P) (Flags.Layout.sideFn L a b (Flags.Layout.prev i) A p) → (∀ (z : Complex),Membership.mem (CauchyGreen.Band.W P) z → Flags.Layout.FirstSector L a b B C (Flags.Layout.prev i) z) → Flags.Layout.SlabData L a b i (CauchyGreen.Band.O P) ψ d (Flags.Layout.extent M) → Flags.Layout.DefectList L a b A B C U ε J i (CauchyGreen.Band.W P) S → Flags.Layout.GlueBounds P G S → ∀ (F : Flags.Layout.CollarData L a b i),Expansion.Level.Targets G (Flags.Layout.CollarData.collars F) := @H16CutA.t204 _ca
end Hilbert16.Flags.Layout.Along
namespace Hilbert16.Flags.Layout.CostBounds
private theorem exponential : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M K B X W c ρ R q Y : Real} {z : Complex},Flags.Layout.CostBounds L a b M K B c ρ R q Y i z X W → LE.le (Real.exp (HDiv.hDiv (Complex.re z) (2 : Real))) W := @H16CutA.t211 _ca
end Hilbert16.Flags.Layout.CostBounds
namespace Hilbert16.Flags.Layout.DefectList
private theorem cofactor : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M K A B C U ε J T Y : Real} {N : Nat} {O : Set Complex} {S : Gluing.Terms Complex} {G : Complex → Complex},Flags.Layout.DefectList L a b A B C U ε J i O S → Flags.Layout.Along L a b M A B C U ε N i T → Flags.Layout.Request M C U ε J K N → LE.le (0 : Real) Y → (∀ (t : Gluing.Term Complex),Membership.mem S t → Filter.Eventually (fun (z : Complex) => LE.le (Norm.norm (G z)) (Real.exp (HMul.hMul Y (HAdd.hAdd (HAdd.hAdd (1 : Real) (Flags.Layout.reScale L a b (Flags.Layout.prev i) z)) (Flags.Layout.realPath L a b (Flags.Layout.prev i) (Complex.re z)))))) (Min.min (Gluing.far O) (Filter.principal (Gluing.Term.support t)))) → Gluing.Cofactor (Gluing.far O) S G := @H16CutA.t214 _ca
private theorem dominates : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M K A B C U ε J T : Real} {N : Nat} {O Ω : Set Complex} {S : Gluing.Terms Complex} {G : Complex → Complex},Flags.Layout.DefectList L a b A B C U ε J i O S → Flags.Layout.Along L a b M A B C U ε N i T → Flags.Layout.Request M C U ε J K N → ∀ {p r : Real},Membership.mem (Icc (2 : Real) U) p → LT.lt (0 : Real) r → ∀ {E : CauchyGreen.Defects Ω G},Gluing.Represents S r E → LE.le Ω O → CauchyGreen.Defects.Dominates E (Flags.Layout.sideFn L a b (Flags.Layout.prev i) A p) := @H16CutA.t215 _ca
private theorem exponential : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M K A B C U ε J T : Real} {N : Nat} {O : Set Complex} {S : Gluing.Terms Complex},Flags.Layout.DefectList L a b A B C U ε J i O S → Flags.Layout.Along L a b M A B C U ε N i T → Flags.Layout.Request M C U ε J K N → Gluing.Exponential O S (1 / 2 : Real) (1 : Real) := @H16CutA.t216 _ca
private theorem mono : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {A B C U ε J : Real} {O Ω : Set Complex} {S : Gluing.Terms Complex},Flags.Layout.DefectList L a b A B C U ε J i O S → LE.le Ω O → Flags.Layout.DefectList L a b A B C U ε J i Ω S := @H16CutA.t217 _ca
end Hilbert16.Flags.Layout.DefectList
namespace Hilbert16.Flags.Layout.Fixed
private theorem along : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} {M A B C U ε : Real} {N : Nat} {T Y : Real},Flags.Layout.Fixed L M → ∀ [Filter.NeBot l],Ne i (0 : Fin (HAdd.hAdd n (1 : Nat))) → LE.le M A → LT.lt (HAdd.hAdd U (1 : Real)) (Nat.cast N) → LT.lt (0 : Real) ε → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex),Flags.Layout.Holo L B Y b → Flags.Layout.Along L a b M A B C U ε N i T) l := @H16CutA.t218 _ca
private theorem forward_strip : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {M A U ε : Real} {N : Nat} [Filter.NeBot l],Flags.Layout.Fixed L M → ∀ {B Y C : Real},LE.le M A → LT.lt (HAdd.hAdd U (1 : Real)) (Nat.cast N) → LT.lt (0 : Real) ε → ∀ (j : Fin (HAdd.hAdd n (1 : Nat))),Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex),Flags.Layout.Holo L B Y b → ∀ (u : Real),LE.le (Neg.neg B) u → ∀ (t : Real),LE.le (abs t) (HDiv.hDiv C (Flags.Layout.rate L a b j u)) → LE.le (abs (Flags.Layout.phase L a b j u t)) (HDiv.hDiv Real.pi (2 : Real)) → Flags.Layout.Strip L M U ε N j t (fun (k : Fin (HAdd.hAdd n (1 : Nat))) => Flags.Layout.realPath L a b k u) (fun (k : Fin (HAdd.hAdd n (1 : Nat))) => Flags.Layout.rate L a b k u) (fun (k : Fin (HAdd.hAdd n (1 : Nat))) => Flags.Layout.path L a b k (Flags.point u t)) fun (k : Fin (HAdd.hAdd n (1 : Nat))) (p : Real) => Flags.Layout.sideRe L a b k A p u t) l := @H16CutA.t219 _ca
private theorem pos : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {M : Real} {L : Flags.Layout f l n},Flags.Layout.Fixed L M → LT.lt (0 : Real) M := @H16CutA.t222 _ca
end Hilbert16.Flags.Layout.Fixed
namespace Hilbert16.Flags.Layout.Geometry
private theorem at_height : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.Geometry L a b i B C A K ε → ∀ {u : Real},LE.le (Neg.neg B) u → Flags.SideSegment (Flags.Layout.phase L a b i u) (Flags.Layout.sideRe L a b i A K u) C (Flags.Layout.rate L a b i u) ε := @H16CutA.t226 _ca
private theorem closed_sector : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.Geometry L a b i B C A K ε → ∀ {s : Complex},Membership.mem (Flags.closedRegion B (Flags.Layout.sideLevel L a b i A K)) s → And (Membership.mem (Flags.Layout.angularStrip L a b i B C) s) (And (LT.lt (abs (Complex.im (Flags.Layout.path L a b i s))) (HDiv.hDiv Real.pi (2 : Real))) (LE.le (0 : Real) (Complex.re (Flags.Layout.sideFn L a b i A K s)))) := @H16CutA.t228 _ca
private theorem shape : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.Geometry L a b i B C A K ε → Flags.Layout.ShapeGeometry L a b i B C A K ε := @H16CutA.t232 _ca
end Hilbert16.Flags.Layout.Geometry
namespace Hilbert16.Flags.Layout.GoodLevels
private theorem inner_band : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B ε : Real} {v : Real → Real} {P : CauchyGreen.Band},Flags.Layout.GoodLevels L a b i B ε v → Eq (CauchyGreen.Band.f P) (Flags.Layout.path L a b i) → Filter.Eventually (fun (z : Complex) => Membership.mem (CauchyGreen.Band.D P) z) (Gluing.far (CauchyGreen.closedTube (Neg.neg B) v)) → Filter.Tendsto (Flags.Layout.junctionWeight L a b i) Filter.atTop Filter.atTop → (∀ (z : Complex),Membership.mem (CauchyGreen.closedTube (Neg.neg B) v) z → LE.le (HMul.hMul (HDiv.hDiv (Real.exp (Flags.Layout.realPath L a b i (Complex.re z))) (2 : Real)) (Flags.Layout.cosine L a b i z)) (Flags.Layout.reScale L a b i z)) → CauchyGreen.Band.InnerBand P (Neg.neg B) v ε := @H16CutA.t238 _ca
private theorem inside : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B ε : Real} {v : Real → Real} {P : CauchyGreen.Band},Flags.Layout.GoodLevels L a b i B ε v → Eq (CauchyGreen.Band.D P) (Flags.envelope (Neg.neg B) (Flags.Layout.rate L a b i)) → LE.le (CauchyGreen.closedTube (Neg.neg B) v) (CauchyGreen.Band.D P) := @H16CutA.t239 _ca
end Hilbert16.Flags.Layout.GoodLevels
namespace Hilbert16.Flags.Layout.Passage
private theorem atPoint : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} (H : Flags.Layout.Passage L a b i G) {d : Real} {ψ : Complex → Complex},Operating H ψ d → ∀ {z : Complex},LT.lt d (Complex.re z) → LE.le (HAdd.hAdd (Flags.Layout.realPath L a b i d) (3 : Real)) (Flags.Layout.realPath L a b i (Complex.re z)) → Membership.mem (CauchyGreen.Band.O (P H)) z → Flags.Layout.FirstSector L a b (B H) (C H) i z → LE.le (height H z) (3 : Real) → Or (Nonempty (Expansion.Level.Direct G z (HMul.hMul (decayRate H) (Flags.Layout.junctionWeight L a b i (Complex.re z))) (prefactor H))) (Nonempty (Expansion.Level.Tube G z (HMul.hMul (decayRate H) (Flags.Layout.junctionWeight L a b i (Complex.re z))) (prefactor H))) := @H16CutA.t252 _ca
private theorem decay_pos : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} (H : Flags.Layout.Passage L a b i G),LT.lt (0 : Real) (decayRate H) := @H16CutA.t253 _ca
private theorem fixed_pos : ∀ (M : Real),LT.lt (0 : Real) (fixedExponent M) := @H16CutA.t254 _ca
private theorem short_outer : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} {d : Real} (H : Flags.Layout.Passage L a b i G) {ψ : Complex → Complex} {z : Complex},Flags.Layout.SlabData L a b i (CauchyGreen.Band.O (P H)) ψ d (span H) → LE.le d (Complex.re z) → LE.le (Neg.neg (B H)) (Complex.re z) → LE.le (height H z) (2 : Real) → Membership.mem (CauchyGreen.Band.O (P H)) z := @H16CutA.t257 _ca
private theorem small_bounds : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} (H : Flags.Layout.Passage L a b i G),And (LE.le (smallRate H) (1 : Real)) (And (LE.le (HMul.hMul (smallRate H) (Real.exp (6 : Real))) (HDiv.hDiv (multiple H (steep H)) (1024 : Real))) (LE.le (HMul.hMul (HMul.hMul (smallRate H) (Real.exp (6 : Real))) (HAdd.hAdd (Defects.factor (K H)) (1 : Real))) (rate H))) := @H16CutA.t259 _ca
private theorem small_pos : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} (H : Flags.Layout.Passage L a b i G),LT.lt (0 : Real) (smallRate H) := @H16CutA.t260 _ca
private theorem wide : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} {d : Real} (H : Flags.Layout.Passage L a b i G) {ψ : Complex → Complex},LE.le (2 : Real) (C H) → Flags.Layout.SlabData L a b i (CauchyGreen.Band.O (P H)) ψ d (span H) → Wide H ψ (Max.max d (Neg.neg (B H))) := @H16CutA.t261 _ca
private theorem window_slope : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} (H : Flags.Layout.Passage L a b i G) {z : Complex} {d : Real},LE.le (Neg.neg (B H)) d → Membership.mem (closedWindow H d) z → LE.le (HMul.hMul (HMul.hMul (4 : Real) (abs (Complex.im z))) (Flags.Layout.rate L a b (Flags.Layout.prev i) (Complex.re z))) (1 : Real) := @H16CutA.t262 _ca
end Hilbert16.Flags.Layout.Passage
namespace Hilbert16.Flags.Layout.Passage.Active
private theorem mem_band : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} {H : Flags.Layout.Passage L a b i G} {z : Complex} {R : Real},Flags.Layout.Passage.Active H R (Complex.re z) → Membership.mem (CauchyGreen.Band.O (Flags.Layout.Passage.P H)) z → Or (Flags.Layout.Passage.Central H z) (Flags.Layout.FirstSector L a b (Flags.Layout.Passage.B H) (Flags.Layout.Passage.C H) i z) → Membership.mem (CauchyGreen.Band.W (Flags.Layout.Passage.P H)) z := @H16CutA.t246 _ca
end Hilbert16.Flags.Layout.Passage.Active
namespace Hilbert16.Flags.Layout.Request
private theorem comparisons : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {M K A C U ε J c ρ R q Y : Real} {N : Nat},Flags.Layout.Request M C U ε J K N → LT.lt (0 : Real) M → LT.lt (0 : Real) c → LT.lt (0 : Real) ρ → LE.le (0 : Real) R → LT.lt (0 : Real) q → LE.le (0 : Real) Y → Exists fun (T : Real) => And (LE.le ε (HMul.hMul (HMul.hMul (2 : Real) c) T)) (∀ {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B : Real},Flags.Layout.Along L a b M A B C U ε N i T → Flags.Layout.Comparisons L a b M K A B C U ε J c ρ R q Y i) := @H16CutA.t314 _ca
private theorem larger : ∀ {M K C U ε J : Real} {N : Nat},Flags.Layout.Request M C U ε J K N → LT.lt (0 : Real) ε → ∀ {K' : Real},LE.le K K' → Flags.Layout.Request M C U ε J K' N := @H16CutA.t316 _ca
end Hilbert16.Flags.Layout.Request
namespace Hilbert16.Flags.Layout.ShapeGeometry
private theorem at_height : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ {u : Real},LE.le (Neg.neg B) u → Flags.SideSegment (Flags.Layout.phase L a b i u) (Flags.Layout.sideRe L a b i A K u) C (Flags.Layout.rate L a b i u) ε := @H16CutA.t319 _ca
private theorem closed_sector : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ {s : Complex},Membership.mem (Flags.closedRegion B (Flags.Layout.sideLevel L a b i A K)) s → And (Membership.mem (Flags.Layout.angularStrip L a b i B C) s) (And (LT.lt (abs (Complex.im (Flags.Layout.path L a b i s))) (HDiv.hDiv Real.pi (2 : Real))) (LE.le (0 : Real) (Complex.re (Flags.Layout.sideFn L a b i A K s)))) := @H16CutA.t320 _ca
private theorem good_levels : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε δ : Real},Flags.Layout.ShapeGeometry L a b i B C A K δ → LT.lt (0 : Real) ε → LE.le ε δ → Flags.Layout.GoodLevels L a b i B ε (Flags.Layout.innerLevel L a b i B ε) := @H16CutA.t321 _ca
private theorem phase_even : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ {u v : Real},LE.le (Neg.neg B) u → LE.le (abs v) (HDiv.hDiv C (Flags.Layout.rate L a b i u)) → Eq (Flags.Layout.phase L a b i u (abs v)) (abs (Flags.Layout.phase L a b i u v)) := @H16CutA.t322 _ca
private theorem sign : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ {u v : Real},LE.le (Neg.neg B) u → LE.le (abs v) (HDiv.hDiv (Min.min C (2 : Real)) (Flags.Layout.rate L a b i u)) → And (Iff (LT.lt (0 : Real) (Flags.Layout.sideRe L a b i A K u v)) (LT.lt (abs v) (Flags.Layout.sideLevel L a b i A K u))) (Iff (LT.lt (Flags.Layout.sideRe L a b i A K u v) (0 : Real)) (LT.lt (Flags.Layout.sideLevel L a b i A K u) (abs v))) := @H16CutA.t325 _ca
end Hilbert16.Flags.Layout.ShapeGeometry
namespace Hilbert16.Flags.PhaseComparison
private theorem ratio : ∀ {θ φ D d ε : Real},Flags.PhaseComparison θ φ D d → LT.lt (0 : Real) ε → LT.lt (0 : Real) D → LE.le d D → LE.le ε (HMul.hMul D (Real.cos θ)) → LE.le (Real.cos φ) (HMul.hMul (HMul.hMul (8 : Real) (HAdd.hAdd (1 : Real) (HDiv.hDiv (HSub.hSub D d) ε))) (Real.cos θ)) := @H16CutA.t360 _ca
end Hilbert16.Flags.PhaseComparison
namespace Hilbert16.Flags.PointRate
private theorem grows : ∀ {F : Real → Real} {A : Real},(∀ (u : Real),LE.le A u → Flags.PointRate F u) → Filter.Tendsto F Filter.atTop Filter.atTop := @H16CutA.t362 _ca
end Hilbert16.Flags.PointRate
namespace Hilbert16.Gluing
private theorem dbar_congr : ∀ {f g : Complex → Complex} {z : Complex},Filter.EventuallyEq (nhds z) f g → Eq (CauchyGreen.dbar f z) (CauchyGreen.dbar g z) := @H16CutA.t431 _ca
private theorem dbar_exp : ∀ {f : Complex → Complex} {z : Complex},DifferentiableAt Real f z → Eq (CauchyGreen.dbar (fun (v : Complex) => Complex.exp (f v)) z) (HMul.hMul (Complex.exp (f z)) (CauchyGreen.dbar f z)) := @H16CutA.t432 _ca
private theorem envelope_nonneg : ∀ {X : Type} (D : Terms X) (c : Real) (x : X),LE.le (0 : Real) (envelope D c x) := @H16CutA.t433 _ca
private theorem eventually_far : ∀ {O : Set Complex} {P : Complex → Prop},Iff (Filter.Eventually (fun (z : Complex) => P z) (far O)) (Exists fun (b : Real) => ∀ (z : Complex),Membership.mem O z → LE.le b (Complex.re z) → P z) := @H16CutA.t434 _ca
private theorem glue_outer : ∀ {z : Complex} {χ Z G S : Complex → Complex},Eq (χ z) (0 : Complex) → Eq (glue χ Z G S z) (S z) := @H16CutA.t435 _ca
end Hilbert16.Gluing
namespace Hilbert16.Gluing.Control
private theorem add : ∀ {X : Type} {l : Filter X} {D : Gluing.Terms X} {f g : X → Complex},Gluing.Control l D f → Gluing.Control l D g → Gluing.Grows l D → Gluing.Control l D (HAdd.hAdd f g) := @H16CutA.t420 _ca
private theorem congr : ∀ {X : Type} {l : Filter X} {D : Gluing.Terms X} {f g : X → Complex},Gluing.Control l D f → Filter.EventuallyEq l f g → Gluing.Control l D g := @H16CutA.t421 _ca
private theorem mono : ∀ {X : Type} {l : Filter X} {D E : Gluing.Terms X} {f : X → Complex},Gluing.Control l D f → LE.le D E → Gluing.Control l E f := @H16CutA.t422 _ca
private theorem mul : ∀ {X : Type} {l : Filter X} {D : Gluing.Terms X} {f g : X → Complex},Gluing.Control l D f → Gluing.Cofactor l D g → Gluing.Grows l D → Gluing.Control l D (HMul.hMul g f) := @H16CutA.t423 _ca
private theorem single : ∀ {X : Type} {l : Filter X} {f : X → Complex} {T : Gluing.Term X},Filter.Tendsto (Gluing.Term.cost T) (Min.min l (Filter.principal (Gluing.Term.support T))) Filter.atTop → Expansion.Decays (Min.min l (Filter.principal (Gluing.Term.support T))) (Gluing.Term.cost T) f → Filter.Eventually (fun (x : X) => Not (Membership.mem (Gluing.Term.support T) x) → Eq (f x) (0 : Complex)) l → Gluing.Control l (Singleton.singleton T) f := @H16CutA.t424 _ca
private theorem zero : ∀ {X : Type} {l : Filter X} {D : Gluing.Terms X} {f : X → Complex},Filter.EventuallyEq l f (0 : X → Complex) → Gluing.Control l D f := @H16CutA.t425 _ca
end Hilbert16.Gluing.Control
namespace Hilbert16.Gluing.Exponential
private theorem grows : ∀ {O : Set Complex} {D : Gluing.Terms Complex} {c k : Real},Gluing.Exponential O D c k → LT.lt (0 : Real) c → LT.lt (0 : Real) k → Gluing.Grows (Gluing.far O) D := @H16CutA.t426 _ca
end Hilbert16.Gluing.Exponential
namespace Hilbert16.Gluing.Grows
private theorem weaken : ∀ {X : Type} {l : Filter X} {D : Gluing.Terms X} {c d : Real},Gluing.Grows l D → LT.lt d c → ∀ (B : Real),Filter.Eventually (fun (x : X) => LE.le (HMul.hMul B (Gluing.envelope D c x)) (Gluing.envelope D d x)) l := @H16CutA.t427 _ca
end Hilbert16.Gluing.Grows
namespace Hilbert16.Gluing.JunctionAt
private theorem formula : ∀ {z : Complex} {χ Z G S : Complex → Complex},Gluing.JunctionAt χ Z G S z → And (ContDiffAt Real (1 : WithTop ENat) (Gluing.glue χ Z G S) z) (Eq (CauchyGreen.dbar (Gluing.glue χ Z G S) z) (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HMul.hMul (HMul.hMul (χ z) (Complex.exp (Z z))) (CauchyGreen.dbar G z)) (HMul.hMul (HMul.hMul (HMul.hMul (χ z) (Complex.exp (Z z))) (G z)) (CauchyGreen.dbar Z z))) (HMul.hMul (HSub.hSub (1 : Complex) (χ z)) (CauchyGreen.dbar S z))) (HMul.hMul (CauchyGreen.dbar χ z) (HSub.hSub (HMul.hMul (Complex.exp (Z z)) (G z)) (S z))))) := @H16CutA.t428 _ca
end Hilbert16.Gluing.JunctionAt
namespace Hilbert16.Gluing.Term
private theorem bound_nonneg : ∀ {X : Type} (T : Gluing.Term X) (c : Real) (x : X),LE.le (0 : Real) (bound T c x) := @H16CutA.t429 _ca
end Hilbert16.Gluing.Term
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
section -- module Hilbert16.Elimination.PowerApprox
noncomputable section
open Metric Filter Function Set Topology
namespace Hilbert16.Elimination
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → E} {x p : E} {A : E →L[ℝ] E} {r : ℝ} {N b c : ℕ}
theorem newton_nat (hr : 0 < r) (hr' : r ≤ 1/4) (hb : b+c+1 ≤ N)
    (hi : Injective A) (hinv : A.comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E)
    (hA : ‖A‖ * r^c ≤ 1)
    (hf : ∀ y ∈ closedBall x (r^N), ContDiffAt ℝ 2 f y ∧ ‖iteratedFDeriv ℝ 2 f y‖ * r^b ≤ 1)
    (hg : ∀ y ∈ closedBall x (r^N), DifferentiableAt ℝ g y ∧
      ‖fderiv ℝ g y - fderiv ℝ f y‖ ≤ r^(c+1)) : Newton g A x (r^N) := by
  have hh := pow_le_pow_of_le_one hr.le (by linarith : r ≤ 1) hb
  refine newton_of_perturbation (B := 1 / r^b) (pow_pos hr N) hi hinv
    ((le_div_iff₀ (pow_pos hr c)).mpr hA) (by positivity)
    (fun y hy => ⟨(hf y hy).1,(le_div_iff₀ (pow_pos hr b)).mpr (hf y hy).2⟩) hg ?_
  calc
    _ ≤ 1/r^c * (1/r^b*r^(b+c+1) + r^(c+1)) := by gcongr
    _ = 2*r := by rw [pow_succ,pow_add,pow_succ]; field_simp; ring
    _ ≤ _ := by linarith
theorem inverse_error_nat (hr : 0 < r) (hr' : r ≤ 1/4) (hA : ‖A‖ * r^c ≤ 1)
    (hd : ‖p‖ ≤ r^(c+N+1)) : ‖A p‖ < r^N/2 := by
  calc
    _ ≤ ‖A‖ * ‖p‖ := A.le_opNorm _
    _ ≤ ‖A‖ * r^(c+N+1) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = (‖A‖ * r^c) * (r^N*r) := by rw [pow_succ,pow_add]; ring
    _ ≤ r^N*r := mul_le_of_le_one_left (by positivity) hA
    _ < _ := by rw [div_eq_mul_inv]; exact mul_lt_mul_of_pos_left (by linarith) (pow_pos hr _)
end
namespace Box.Axis
variable {B D : Box} {F : B.Scalar} {U : B.Axis} {m : ℕ} {C : U.Contacts F m}
/-- Numerical bounds on the *reference* model. The inverse
may depend on the anchor. -/
public structure InverseData (C : U.Contacts F m) (D : Box) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  J : ((B.X × U.E) × ℝ) ≃L[ℝ] (D.X × D.Y)
  reference : ℕ → D.X × D.Y → D.X × D.Y
  inverse : ℕ → (D.X × D.Y) →L[ℝ] (D.X × D.Y)
  floor : Floor (atTop : Filter ℕ)
  a : ℕ
  b : ℕ
  c : ℕ
  linear : ∀ᶠ i in atTop, Injective (inverse i) ∧
    (inverse i).comp (fderiv ℝ (reference i) (D.atHit i)) = ContinuousLinearMap.id ℝ _ ∧
    ‖inverse i‖ * floor.r i ^ c ≤ 1
  smooth : ∀ᶠ i in atTop, ∀ q ∈ closedBall (D.atHit i) (floor.r i ^ a),
    ContDiffAt ℝ 2 (reference i) q ∧ ‖iteratedFDeriv ℝ 2 (reference i) q‖ * floor.r i ^ b ≤ 1
namespace InverseData
variable (I : InverseData C D)
public def N := I.a + I.b + I.c + 1
public def radius (i : ℕ) := I.floor.r i ^ I.N
public def goal (i : ℕ) := I.J (U.rest.atHit (I.σ i),U.w F m (I.σ i))
public def accuracy (P : ℕ) := I.c + max I.N P + 1
theorem tiny : ∀ᶠ i in atTop, 0 < I.floor.r i ∧ I.floor.r i ≤ 1/4 :=
  I.floor.pos.and (I.floor.zero.eventually (eventually_le_nhds (by norm_num)))
/-- A single forward map and width after the depth is fixed. -/
public structure Perturbation (P : ℕ) where
  forward : D.X × D.Y → (B.X × U.E) × ℝ
  width : D.Scalar
  error : ∀ᶠ i in atTop, ‖I.goal i - I.J (forward (D.atHit i))‖ ≤ I.floor.r i ^ I.accuracy P
  derivatives : ∀ᶠ i in atTop, ∀ q ∈ closedBall (D.atHit i) (I.radius i),
    DifferentiableAt ℝ (I.J ∘ forward) q ∧
    ‖fderiv ℝ (I.J ∘ forward) q - fderiv ℝ (I.reference i) q‖ ≤ I.floor.r i ^ (I.c+1)
  unit : ∀ᶠ i in atTop, ∀ q ∈ Metric.ball (D.atHit i) (I.radius i), width q ≠ 0
namespace Perturbation
variable {I} {P : ℕ} (M : I.Perturbation P)
theorem cost {n : ℕ} (h : n ≤ max I.N P) : ∀ᶠ i in atTop,
    ‖I.inverse i (I.goal i - I.J (M.forward (D.atHit i)))‖ < I.floor.r i ^ n / 2 := by
  filter_upwards [I.linear,M.error,I.tiny] with i hi he hr
  refine inverse_error_nat hr.1 hr.2 hi.2.2 (he.trans ?_)
  apply pow_le_pow_of_le_one hr.1.le (by linarith [hr.2])
  unfold accuracy
  omega
public def approximate : Approximate C D where
  σ := I.σ
  inc := I.inc
  J := I.J
  forward := M.forward
  width := M.width
  radius := I.radius
  inverse := I.inverse
  small := by
    have hh := I.floor.zero.pow I.N
    rw [zero_pow (by unfold N; omega)] at hh
    exact hh
  ball := by
    filter_upwards [I.tiny,I.linear,I.smooth,M.derivatives] with i hr hi hs hd
    have hh : I.radius i ≤ I.floor.r i ^ I.a :=
      pow_le_pow_of_le_one hr.1.le (by linarith [hr.2]) (by unfold N; omega)
    exact newton_nat (N := I.N) hr.1 hr.2 (by unfold N; omega) hi.1 hi.2.1 hi.2.2
      (fun q hq => hs q (closedBall_subset_closedBall hh hq)) hd
  defect := M.cost (le_max_left _ _)
  unit := M.unit
end Perturbation
end InverseData
end Box.Axis
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.PowerApprox
section -- module Hilbert16.Elimination.Promoted
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Elimination.Box.Axis.Calibrated
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
  (R : Calibrated C D)
public def inputs := R.forward ∘ D.slice
public structure Range : Prop where
  dim : D.dim ≤ B.dim
  fixed : ∀ᶠ q in D.slices, (R.inputs q).1.1 = B.x (R.σ q.1)
  param : Tendsto (fun q => (R.inputs q).1.2) D.slices (𝓝 A.b)
  height : Tendsto (fun q => (R.inputs q).2) D.slices (𝓝 0)
variable {R}
theorem Range.large (h : R.Range) : Tendsto R.inputs D.slices (A.rest.ranges ×ˢ 𝓝 0) := by
  have he := ((B.hx.comp R.inc.tendsto_atTop).comp
    (show Tendsto Prod.fst D.slices atTop from tendsto_fst)).congr' (h.fixed.mono fun _ he => he.symm)
  exact (he.prodMk h.param).prodMk h.height
public def Range.change (h : R.Range) : B.Change D where
  σ := R.σ
  inc := R.inc
  dim := h.dim
  map := R.project
  hit := R.lift.hit
  cont := R.lift.cont
  fixed := h.fixed
  unique := by
    filter_upwards [R.anchor,R.continuous,R.unique] with i hi hc hu
    filter_upwards [hc.eventually (C.chart.box.openSet.eventually_mem hi.1),hu] with q hq hu he
    exact hu (C.chart.injOn hq hi.1 (A.injective he))
  ordinary := by
    have ht := C.chart.limit.comp h.large
    have he : Tendsto (C.chart.restore ∘ R.inputs) D.slices (A.rest.ranges ×ˢ 𝓝 A.t) :=
      (tendsto_fst.comp h.large).prodMk ht
    exact tendsto_snd.comp (A.put_limit.comp he)
theorem atHits (R : Calibrated C D) : ∀ᶠ i in atTop,
    F (B.atHit (R.σ i)) = R.width (D.atHit i)^m * R.field (D.atHit i) := by
  filter_upwards [R.anchor,R.unit] with i hi hu
  rw [← hi.2,field,mul_div_cancel₀ _ (pow_ne_zero _ hu.self_of_nhds)]
theorem stable_dominant (h : R.Range) {v : ℝ} (hv : v ≠ 0)
    (hw : Tendsto (fun q => (R.inputs q).2 / R.width (D.slice q)) D.slices (𝓝 v))
    (hm : Tendsto (fun q => C.H (R.inputs q).1 / R.width (D.slice q)^(2*m.factorial)) D.slices (𝓝 0)) :
    D.Stable R.field := by
  let T := C.along (tendsto_fst.comp h.large) (C.chart.limit.comp h.large)
  have he : Tendsto (fun q => T.w q / R.width (D.slice q)) D.slices (𝓝 v) := by
    refine hw.congr' ?_
    filter_upwards [h.large.eventually C.chart.large] with q hq
    exact congrArg (· / R.width (D.slice q)) (C.chart.apply_restore hq).symm
  exact ⟨T.principal v,T.principal_nonzero hv,T.dominant he hm⟩
variable {S : Chart} {R' : Calibrated C S.box}
theorem _root_.Hilbert16.Elimination.Chart.Unit.nonzero {f : S.Scalar} {a : Flags.Exponent S.n} (h : S.Unit f a) :
    ∀ᶠ q in S.box.slices, f (S.box.slice q) ≠ 0 := by
  obtain ⟨c,hc,ht⟩ := h
  exact (ht.eventually_ne hc).mono fun _ hn => (div_ne_zero_iff.mp hn).1
theorem factor (hw : S.Monomial R'.width) :
    (R'.width^m * R'.field) ∘ S.box.slice =ᶠ[S.box.slices] F ∘ R'.project ∘ S.box.slice := by
  obtain ⟨a,ha⟩ := hw
  filter_upwards [Chart.Unit.nonzero ha] with q hq
  exact mul_div_cancel₀ _ (pow_ne_zero _ hq)
theorem promoted (h : R'.Range) (hw : S.Monomial R'.width) {v : ℝ} (hv : v ≠ 0)
    (ht : Tendsto (fun q => (R'.inputs q).2 / R'.width (S.box.slice q)) S.box.slices (𝓝 v))
    (hm : Tendsto (fun q => C.H (R'.inputs q).1 / R'.width (S.box.slice q)^(2*m.factorial))
      S.box.slices (𝓝 0)) : S.Monomial (F ∘ R'.project) :=
  ((hw.pow m).mul (Chart.monomial_of_stable (B := S) (stable_dominant h hv ht hm))).congr (factor hw)
end Hilbert16.Elimination.Box.Axis.Calibrated
end
end -- module Hilbert16.Elimination.Promoted
section -- module Hilbert16.Elimination.Records
noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Elimination
open Box
public abbrev HitFloor := Floor (atTop : Filter ℕ)
public def Chart.values (B : Chart) (F : B.Scalar) := F ∘ B.box.atHit
public structure Records where
  holds : ∀ (B D : Chart), B.box.Change D.box → HitFloor → Prop
  sub : ∀ (B : Chart) σ hs L, holds B (B.sub σ hs) (Change.subseq _ σ hs) L
  compose : ∀ B D E R S L, holds B D R L → holds D E S (L.pull R.inc.tendsto_atTop) →
    holds B E (R.compose S) L
namespace Records
variable (K : Records) (B D : Chart)
public def Valid (R : B.box.Change D.box) (F : B.Scalar) : Prop :=
  B.Compatible D R ∧ ∀ L : HitFloor, L.Visible (B.values F) → K.holds B D R L
/-- One fixed map with exact hits. The floor used in the call
does not appear in the data. -/
public def Returns (F : B.Scalar) : Prop :=
  ∃ D : Chart, ∃ R : B.box.Change D.box, K.Valid B D R F ∧ D.Monomial (F ∘ R.map)
variable {K B D} {E : Chart} {F G : B.Scalar} {R : B.box.Change D.box}
theorem valid_sub (K : Records) (B : Chart) (F : B.Scalar) (σ : ℕ → ℕ) (hs : StrictMono σ) :
    K.Valid B (B.sub σ hs) (Change.subseq _ σ hs) F :=
  ⟨B.compatible_sub σ hs,fun L _ => K.sub B σ hs L⟩
theorem returns_of_unit (hm : B.Monomial F) : K.Returns B F :=
  ⟨B,Change.same B.box,K.valid_sub B F id strictMono_id,hm⟩
/-- A bounded exterior factor transfers visibility to the new
equation. The two maps can then be composed with the indicated
record bounds. -/
theorem Valid.extend {G M : D.Scalar} (h : K.Valid B D R F)
    (hm : D.Monomial M) (hb : ∀ L : HitFloor, L.Moderate (D.values M))
    (he : (M*G) ∘ D.box.slice =ᶠ[D.box.slices] (F ∘ R.map) ∘ D.box.slice)
    (hg : K.Returns D G) : K.Returns B F := by
  obtain ⟨E,S,hs,hu⟩ := hg
  refine ⟨E,R.compose S,⟨h.1.compose hs.1,?_⟩,?_⟩
  · intro L hl
    apply K.compose B D E _ _ L (h.2 L hl)
    apply hs.2
    refine (hl.pull R.inc.tendsto_atTop).factor (hb _) ?_
    filter_upwards [R.hit,(tendsto_id.prodMk D.box.hy).eventually he] with i hi he
    exact (congrArg F hi.symm).trans he.symm
  apply ((hs.1.pull hm).mul hu).congr
  filter_upwards [S.approach.eventually he,S.onSlice] with q he hs
  change M (S.map (E.box.slice q)) * G (S.map (E.box.slice q)) = F (R.map (S.map (E.box.slice q)))
  rw [show S.map (E.box.slice q) = _ from hs]
  exact he
theorem Returns.of_sub {σ : ℕ → ℕ} {hs : StrictMono σ} (h : K.Returns (B.sub σ hs) F) :
    K.Returns B F := by
  obtain ⟨D,R,hr,hm⟩ := h
  let T := Change.subseq B.box σ hs
  exact ⟨D,T.compose R,⟨(B.compatible_sub σ hs).compose hr.1,
    fun L hl => K.compose _ _ _ T R L (K.sub _ _ _ _) (hr.2 _ (hl.pull hs.tendsto_atTop))⟩,hm⟩
theorem monomial_moderate {a : Flags.Exponent B.n} (ha : 0 ≤ a) (L : HitFloor) :
    L.Moderate (B.values (B.W.monomial a)) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [Scales.one]; exact Floor.moderate_const 1
  exact Floor.moderate_of_limit ((B.W.small ha _).comp B.box.hits)
theorem Returns.normalize {a : Flags.Exponent B.n} (ha : 0 ≤ a)
    (h : K.Returns B (B.W.normalize a F)) : K.Returns B F := by
  have hv : K.Valid B B (Change.same B.box) F := K.valid_sub B F id strictMono_id
  exact hv.extend ⟨a,B.basic a⟩ (monomial_moderate ha)
    (Eventually.of_forall fun _ => mul_div_cancel₀ _ (B.W.pos _ _).ne') h
end Records
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Records
section -- module Hilbert16.Elimination.Site
noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Elimination
open Box
public abbrev Box.Axis.sub {B : Box} (A : B.Axis) (σ : ℕ → ℕ) (h : StrictMono σ) : (B.sub σ h).Axis :=
  ⟨A.E,A.e,A.origin⟩
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ}
public structure Site (B : Chart) (F : B.Scalar) (A : B.box.Axis) (m : ℕ) where
  C : A.Contacts F m
  n : ℕ
  W : Scales A.rest n
namespace Site
variable (S : Site B F A m)
public abbrev lower : Chart := ⟨A.rest,S.n,S.W⟩
public def mass := S.lower.values S.C.H
public def w (_S : Site B F A m) := A.w F m
public def along := S.C.along A.rest.hits A.z_limit
theorem along_field : S.along.field = B.values F := by
  funext i
  exact congrArg F (Prod.ext rfl (A.read_coords _))
public abbrev sub (σ : ℕ → ℕ) (hs : StrictMono σ) : Site (B.sub σ hs) F (A.sub σ hs) m :=
  ⟨S.C,S.n,⟨S.W.Z,S.W.grows,S.W.separated,S.W.seeds⟩⟩
variable {L : HitFloor}
public def floor (hw : L.Visible S.w) : HitFloor :=
  ⟨fun i => |S.w i|,hw.nonzero.mono fun _ hi => abs_pos.mpr hi,
    by simpa only [abs_zero,w] using (Axis.w_limit S.C).abs⟩
theorem visible_floor (hw : L.Visible S.w) : L.Visible (S.floor hw).r :=
  hw.of_le (Eventually.of_forall fun i => by simp [floor])
theorem floor_w (hw : L.Visible S.w) : (S.floor hw).Visible S.w :=
  ⟨1,1,one_pos,Eventually.of_forall fun i => by simp [floor]⟩
/-- The possibilities for the centre and the transverse
coordinate after two binary numerical classifications. -/
public inductive Position (S : Site B F A m) (L : HitFloor) : Prop
  | wide (h : L.Visible S.mass)
      (control : L.Negligible S.w ∨ ∃ hw : L.Visible S.w, (S.floor hw).Visible S.mass)
  | narrow (h : L.Visible S.w) (k : (S.floor h).Negligible S.mass)
  | coarse (h : L.Negligible S.w) (k : L.Negligible S.mass)
theorem position (L : HitFloor) :
    ∃ (σ : ℕ → ℕ) (hs : StrictMono σ), (S.sub σ hs).Position (L.pull hs.tendsto_atTop) := by
  obtain ⟨σ,hs,h⟩ := L.classify S.w
  let T := S.sub σ hs
  let R := L.pull hs.tendsto_atTop
  rcases h with h | h
  · have hw : R.Visible T.w := h
    obtain ⟨τ,ht,k⟩ := (T.floor hw).classify T.mass
    refine ⟨σ ∘ τ,hs.comp ht,?_⟩
    rcases k with k | k
    · exact .wide (k.transfer ((T.visible_floor hw).pull ht.tendsto_atTop))
        (.inr ⟨hw.pull ht.tendsto_atTop,k⟩)
    exact .narrow (hw.pull ht.tendsto_atTop) k
  obtain ⟨τ,ht,k⟩ := R.classify T.mass
  refine ⟨σ ∘ τ,hs.comp ht,?_⟩
  rcases k with k | k
  · exact .wide k (.inl (h.pull ht.tendsto_atTop))
  exact .coarse (h.pull ht.tendsto_atTop) k
theorem narrow_visible (hw : L.Visible S.w) (hc : (S.floor hw).Negligible S.mass) :
    L.Visible (B.values F) := by
  rw [← S.along_field]
  exact S.along.visible_of_dominant hw (hc.div ((S.floor_w hw).pow _)).zero
theorem coarse_negligible (hw : L.Negligible S.w) (hc : L.Negligible S.mass) :
    L.Negligible (B.values F) := by
  rw [← S.along_field]
  exact S.along.negligible hw hc
end Site
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Site
section -- module Hilbert16.Elimination.LargeRatio
noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Elimination.Box.Axis.CentreImage
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  (R : CentreImage C D) {L : HitFloor}
public def widths := R.width ∘ D.atHit
public def heights := A.w F m ∘ R.σ
theorem unit_ratio : Tendsto (fun i => C.H (A.rest.atHit (R.σ i)) / R.widths i^(2*m.factorial))
    atTop (𝓝 R.limit) := by
  apply (R.converges.comp D.hits).congr'
  filter_upwards [R.hit] with i hi
  exact (R.identity _).symm.trans (congrArg (fun p => C.H p / R.widths i^(2*m.factorial)) hi)
theorem width_visible (h : L.Visible (C.H ∘ A.rest.atHit)) :
    (L.pull R.inc.tendsto_atTop).Visible R.widths := by
  have h₁ := h.pull R.inc.tendsto_atTop
  have h₂ := Floor.moderate_of_limit (D := L.pull R.inc.tendsto_atTop) R.unit_ratio
  have he : (L.pull R.inc.tendsto_atTop).Visible (fun i => R.widths i^(2*m.factorial)) :=
    h₁.factor h₂ (Eventually.of_forall fun i => (div_mul_cancel₀ _ (pow_ne_zero _ (R.width_pos _).ne')).symm)
  exact he.of_pow (by positivity) (R.small.comp D.hits)
public def Escapes := Tendsto (fun i => |R.ratio i|) atTop atTop
theorem alternatives : Nonempty R.BoundedLift ∨ R.Escapes := by
  by_cases h : ∃ M : ℝ, ∃ᶠ i in atTop, |R.ratio i| ≤ M
  · obtain ⟨M,h⟩ := h
    have he : ∃ᶠ i in atTop, R.ratio i ∈ Icc (-M) M := h.mono fun _ hi => abs_le.mp hi
    obtain ⟨v,_,φ,hφ,hv⟩ := isCompact_Icc.tendsto_subseq' he
    exact Or.inl ⟨⟨φ,hφ,v,hv⟩⟩
  right
  apply tendsto_atTop.mpr
  intro M
  have hh := not_frequently.mp (not_exists.mp h M)
  exact hh.mono fun _ hi => (lt_of_not_ge hi).le
variable {R}
theorem Escapes.relative (h : R.Escapes) :
    Tendsto (fun i => R.widths i / R.heights i) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs,← abs_inv,inv_div,comp_def,ratio,widths,heights] using
    tendsto_inv_atTop_zero.comp h
theorem Escapes.height_visible (h : R.Escapes) (hh : L.Visible (C.H ∘ A.rest.atHit)) :
    (L.pull R.inc.tendsto_atTop).Visible R.heights := by
  refine (R.width_visible hh).of_le ?_
  filter_upwards [h.eventually_ge_atTop 1] with i hi
  have hp := R.width_pos (D.atHit i)
  change |R.width (D.atHit i)| ≤ |A.w F m (R.σ i)|
  rwa [ratio,abs_div,le_div_iff₀ (abs_pos.mpr hp.ne'),one_mul] at hi
theorem Escapes.field_visible (h : R.Escapes) (hh : L.Visible (C.H ∘ A.rest.atHit)) :
    (L.pull R.inc.tendsto_atTop).Visible (F ∘ B.atHit ∘ R.σ) := by
  let T := C.along (A.rest.hits.comp R.inc.tendsto_atTop) (A.z_limit.comp R.inc.tendsto_atTop)
  have hm := T.narrow (s := R.widths) (r := R.heights)
    (Eventually.of_forall fun _ => (R.width_pos _).ne')
    (R.unit_ratio.norm.eventually (eventually_le_nhds (lt_add_one _))) h.relative
  apply (T.visible_of_dominant (h.height_visible hh) hm).congr
  exact Eventually.of_forall fun i => congrArg F (Prod.ext rfl (A.read_coords _))
end Hilbert16.Elimination.Box.Axis.CentreImage
end
end -- module Hilbert16.Elimination.LargeRatio
section -- module Hilbert16.Elimination.Stages
noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Elimination
open Box
namespace Box.Axis.Calibrated
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
    (R : Calibrated C D) (E : D.Axis)
/-- A line comparison for every limiting profile. It can be
supplied by a moving reference or by convergence of the jets. -/
public structure ReferenceComparison : Prop where
  exists_comparison : ∀ {g : D.Y → ℝ}, D.Converges R.field g → Nonempty (Comparison C E R.field g)
variable {R E}
public def ReferenceComparison.comparison (h : R.ReferenceComparison E) {g : D.Y → ℝ} (hg : D.Converges R.field g) :
    Comparison C E R.field g := (h.exists_comparison hg).some
theorem Reference.compare (h : R.Reference E) : R.ReferenceComparison E :=
  ⟨fun hg => ⟨h.comparison hg⟩⟩
public instance : Coe (R.Reference E) (R.ReferenceComparison E) := ⟨Reference.compare⟩
end Box.Axis.Calibrated
public structure Language where
  records : Records
  eligible : (B : Chart) → B.Scalar → Prop
  normal : (B : Chart) → B.Scalar → Prop
  site : ∀ {B F A m}, Site B F A m → Prop
namespace Language
variable (P : Language) {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)
/-- A completed lower-dimensional visible answer, with the
regular first coefficient of the transformed mass. -/
public structure Image where
  D : Chart
  R : A.rest.Change D.box
  valid : P.records.Valid S.lower D R S.C.H
  chart : Axis.CentreImage S.C D.box
  index : chart.σ = R.σ
  forward : chart.forward = R.map
  width : ∃ a, chart.width = D.W.monomial a
public structure Rescaling where
  D : Chart
  R : Axis.Calibrated S.C D.box
  range : R.Range
  E : D.box.Axis
  reference : R.ReferenceComparison E
  bounded : D.box.BoundedValues R.field
  expanded : D.W.Differentiated R.field
  normal : P.normal D R.field
  compatible : B.Compatible D range.change
  record : ∀ L : HitFloor, L.Visible S.mass → P.records.holds B D range.change L
  monomial : D.Monomial R.width
  small : Tendsto (D.values R.width) atTop (𝓝 0)
  mass : ∃ c : ℝ, 0 < c ∧ Tendsto (fun i => S.mass (R.σ i) / R.width (D.box.atHit i)^(2*m.factorial))
    atTop (𝓝 c)
  recordField : ∀ L : HitFloor, L.Visible (B.values F) → P.records.holds B D range.change L
/-- Returned by either kind of dominant promotion. -/
public structure Promotion where
  D : Chart
  R : Axis.Calibrated S.C D.box
  range : R.Range
  record : P.records.Valid B D range.change F
  monomial : D.Monomial R.width
  v : ℝ
  nonzero : v ≠ 0
  transverse : Tendsto (fun q => (R.inputs q).2 / R.width (D.box.slice q)) D.box.slices (𝓝 v)
  mass : Tendsto (fun q => S.C.H (R.inputs q).1 / R.width (D.box.slice q)^(2*m.factorial))
    D.box.slices (𝓝 0)
variable {P S}
theorem Promotion.returns (T : P.Promotion S) : P.records.Returns B F :=
  ⟨T.D,T.range.change,T.record,
    Axis.Calibrated.promoted T.range T.monomial T.nonzero T.transverse T.mass⟩
namespace Rescaling
variable (T : P.Rescaling S) {L : HitFloor}
public abbrev width := T.D.values T.R.width
public abbrev next (L : HitFloor) := L.pull T.R.inc.tendsto_atTop
theorem smaller : ∃ (g : T.D.box.Y → ℝ) (k : ℕ), k < m ∧
    T.D.box.Limits T.R.field g ∧ T.E.Order g k := by
  obtain ⟨g,ht,hl⟩ := T.expanded.bounded T.bounded
  obtain ⟨k,hk,ho⟩ := (T.reference.comparison ht).drop
  exact ⟨g,k,hk,hl,ho⟩
theorem moderate (L : HitFloor) : L.Moderate (fun i => T.width i^m) :=
  Floor.moderate_of_limit (T.small.pow m)
theorem visibleWidth (h : L.Visible S.mass) : (T.next L).Visible T.width := by
  obtain ⟨c,hc,ht⟩ := T.mass
  have hv : (T.next L).Visible (fun i => T.width i^(2*m.factorial)) := by
    refine (h.pull T.R.inc.tendsto_atTop).factor (Floor.moderate_of_limit ht) ?_
    filter_upwards [T.R.unit] with i hi
    exact (div_mul_cancel₀ _ (pow_ne_zero _ hi.self_of_nhds)).symm
  exact hv.of_pow (by positivity) T.small
theorem visible (h : L.Visible (B.values F)) : (T.next L).Visible (T.D.values T.R.field) :=
  (h.pull T.R.inc.tendsto_atTop).factor (T.moderate _) T.R.atHits
theorem negligible (h : L.Negligible (B.values F)) (hc : L.Visible S.mass) :
    (T.next L).Negligible (T.D.values T.R.field) :=
  (h.pull T.R.inc.tendsto_atTop).factor ((T.visibleWidth hc).pow m) T.R.atHits
theorem returns (he : P.records.Returns T.D T.R.field) : P.records.Returns B F := by
  have h : P.records.Valid B T.D T.range.change F := ⟨T.compatible,T.recordField⟩
  exact h.extend (T.monomial.pow _) T.moderate (Axis.Calibrated.factor T.monomial) he
end Rescaling
end Language
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Stages
section -- module Hilbert16.Elimination.Simple
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
open Box
variable {B : Box} {F : B.Scalar} {g : B.Y → ℝ} {A : B.Axis} {m : ℕ}
theorem Box.Axis.Order.positive (h : A.Order g m) (hl : B.Limits F g) (hz : g B.b = 0) : 0 < m := by
  apply Nat.pos_of_ne_zero
  rintro rfl
  apply (h.data hl).1
  rw [jet,iteratedDeriv_zero,Axis.profile,show (A.b,A.t) = A.coords B.b from rfl,A.read_coords]
  exact hz
public abbrev Box.Axis.Simple (A : B.Axis) (F : B.Scalar) := Coordinate A.rest.ranges (A.field F) A.t
theorem Box.Axis.Order.simple (h : A.Order g 1) (hl : B.Limits F g) : Nonempty (A.Simple F) := by
  obtain ⟨ht,hz⟩ := h.data hl
  simpa only [Nat.sub_self,vertical_zero] using
    contact one_pos ht (A.analytic_field hl) (A.vertical_limit hl 1) (hz 0 one_pos)
namespace Language
variable (P : Language) {Q : Chart} {G : Q.Scalar} {U : Q.box.Axis}
/-- Here the new coordinate *is* the equation. Its signed
positive width is a monomial times a regular unit. -/
public structure SimpleLift (C : U.Simple G) where
  D : Chart
  R : Q.box.Change D.box
  valid : P.records.Valid Q D R G
  input : D.box.X × D.box.Y → (Q.box.X × U.E) × ℝ
  large : Tendsto (input ∘ D.box.slice) D.box.slices (U.rest.ranges ×ˢ 𝓝 0)
  restores : ∀ᶠ q in D.box.slices, R.map (D.box.slice q) = U.put (C.restore (input (D.box.slice q)))
  monomial : D.Monomial (Prod.snd ∘ input)
theorem SimpleLift.returns {P : Language} {C : U.Simple G} (T : P.SimpleLift C) :
    P.records.Returns Q G := by
  refine ⟨T.D,T.R,T.valid,T.monomial.congr ?_⟩
  filter_upwards [T.restores,T.large.eventually C.large] with q he hq
  change _ = G (T.R.map (T.D.box.slice q))
  rw [he]
  exact (C.apply_restore hq).symm
end Language
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Simple
section -- module Hilbert16.Elimination.Skeleton
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Elimination.Language
open Box
variable (P : Language)
public inductive Skeleton : (B : Chart) → B.Scalar → HitFloor → Prop
  | sub {B : Chart} {F : B.Scalar} {L : HitFloor} (σ : ℕ → ℕ) (hs : StrictMono σ)
      (tail : Skeleton (B.sub σ hs) F (L.pull hs.tendsto_atTop)) : Skeleton B F L
  | identity {B : Chart} {F : B.Scalar} {L : HitFloor} (he : B.box.Identical F) : Skeleton B F L
  | small {B : Chart} {F : B.Scalar} {L : HitFloor} (H : B.W.First F) (hd : P.normal B (B.W.normalize H.order F))
      (hm : L.Negligible (B.values (B.W.monomial H.order))) : Skeleton B F L
  | divide {B : Chart} {F : B.Scalar} {L : HitFloor} (H : B.W.First F) (ho : 0 ≤ H.order)
      (hm : L.Visible (B.values (B.W.monomial H.order)))
      (tail : Skeleton B (B.W.normalize H.order F) L) : Skeleton B F L
  | simple {B : Chart} {F : B.Scalar} {L : HitFloor} (hn : P.normal B F) (A : B.box.Axis) (C : A.Simple F)
      (hh : L.Negligible (B.values F)) : Skeleton B F L
  | coarse {B : Chart} {F : B.Scalar} {L : HitFloor} {A m} (S : Site B F A m) (hs : P.site S)
      (hw : L.Negligible S.w) (hm : L.Negligible S.mass)
      (tail : Skeleton S.lower S.C.H L) : Skeleton B F L
  | rescale {B : Chart} {F : B.Scalar} {L : HitFloor} {A m} (S : Site B F A m) (hs : P.site S) (T : P.Rescaling S)
      (hm : L.Visible S.mass) (tail : Skeleton T.D T.R.field (T.next L)) : Skeleton B F L
public def Ends (B : Chart) (F : B.Scalar) (L : HitFloor) : Prop :=
  (L.Visible (B.values F) → P.records.Returns B F) ∧
  (L.Negligible (B.values F) → P.Skeleton B F L)
/-- Construction requirements for the induction. In particular
the last condition requires a genuine promotion from a *lower*
negligible tree. Its proof must supply the re-expansion bounds
needed by the promotion. -/
public structure Constructions : Prop where
  first : ∀ B F, P.eligible B F → B.box.Identical F ∨
    ∃ H : B.W.First F, 0 ≤ H.order ∧ P.normal B (B.W.normalize H.order F) ∧
      B.W.Differentiated (B.W.normalize H.order F)
  normal_sub : ∀ B F, P.normal B F → ∀ σ hs, P.normal (B.sub σ hs) F
  simple : ∀ B F, P.normal B F → ∀ (A : B.box.Axis), (∃ g, B.box.Limits F g ∧ A.Order g 1) →
    (∀ᶠ i in atTop, B.values F i ≠ 0) → Tendsto (B.values F) atTop (𝓝 0) →
    ∃ C : A.Simple F, Nonempty (P.SimpleLift C)
  site : ∀ B F, P.normal B F → ∀ (A : B.box.Axis) m, Nonempty (A.Contacts F m) →
    ∃ S : Site B F A m, P.site S
  site_sub : ∀ {B F A m} (S : Site B F A m), P.site S → ∀ σ hs, P.site (S.sub σ hs)
  mass : ∀ {B F A m} (S : Site B F A m), P.site S → P.eligible S.lower S.C.H
  restrict : ∀ {B F A m} (S : Site B F A m), P.site S →
    (∀ i, S.w i = 0) → P.eligible S.lower (Axis.restrict S.C)
  expanded : ∀ {B F A m} (S : Site B F A m), P.site S →
    (∃ L : HitFloor, L.Visible S.mass) → ∀ (D : Chart) (R : A.rest.Change D.box), P.records.Valid S.lower D R S.C.H →
    ∀ a, D.Unit (S.C.H ∘ R.map) a → D.W.Asymptotic (D.W.normalize a (S.C.H ∘ R.map))
  bounded : ∀ {B F A m} (S : Site B F A m), P.site S → (∃ L : HitFloor, L.Visible S.mass) → ∀ I : P.Image S,
    Nonempty I.chart.BoundedLift → Nonempty (P.Rescaling S)
  escape : ∀ {B F A m} (S : Site B F A m), P.site S → ∀ (L : HitFloor) (hw : L.Visible S.w),
    (S.floor hw).Visible S.mass → ∀ I : P.Image S, I.chart.Escapes → Nonempty (P.Promotion S)
  realize : ∀ {B F A m} (S : Site B F A m), P.site S → ∀ (L : HitFloor) (hw : L.Visible S.w),
    (S.floor hw).Negligible S.mass → P.Skeleton S.lower S.C.H (S.floor hw) →
    Nonempty (P.Promotion S)
variable {P} {B : Chart} {F : B.Scalar} {L : HitFloor}
theorem Ends.of_sub {σ : ℕ → ℕ} {hs : StrictMono σ}
    (h : P.Ends (B.sub σ hs) F (L.pull hs.tendsto_atTop)) : P.Ends B F L :=
  ⟨fun hv => (h.1 (hv.pull hs.tendsto_atTop)).of_sub,
   fun hn => .sub σ hs (h.2 (hn.pull hs.tendsto_atTop))⟩
theorem ends_of_identical (h : B.box.Identical F) : P.Ends B F L := by
  refine ⟨fun hv => ?_,fun _ => .identity h⟩
  obtain ⟨_,hz,hn⟩ := (h.and hv.nonzero).exists
  exact (hn hz.self_of_nhds).elim
theorem ends_of_stable (h : B.box.Stable F) : P.Ends B F L :=
  ⟨fun _ => Records.returns_of_unit (Chart.monomial_of_stable h),
   fun hn => ((h.visible L).not_negligible hn).elim⟩
variable {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
theorem Constructions.image (K : P.Constructions) (h : P.site S) (hv : ∃ L : HitFloor, L.Visible S.mass)
    (hr : P.records.Returns S.lower S.C.H) :
    Nonempty (P.Image S) := by
  obtain ⟨D,R,hk,hm⟩ := hr
  obtain ⟨I,hi,hf,hw⟩ := Chart.image R hm (K.expanded S h hv D R hk)
  exact ⟨⟨D,R,hk,I,hi,hf,hw⟩⟩
theorem Rescaling.ends (T : P.Rescaling S) (hs : P.site S) (hm : L.Visible S.mass)
    (ht : P.Ends T.D T.R.field (T.next L)) : P.Ends B F L :=
  ⟨fun hv => T.returns (ht.1 (T.visible hv)),
    fun hn => .rescale S hs T hm (ht.2 (T.negligible hn hm))⟩
end Hilbert16.Elimination.Language
end
end -- module Hilbert16.Elimination.Skeleton
section -- module Hilbert16.Elimination.Steps
noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Language
open Box
variable {P : Language} {B : Chart} {F : B.Scalar} {L : HitFloor}
  {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
namespace Constructions
variable (K : P.Constructions)
include K
theorem positioned (hs : P.site S) (hp : S.Position L)
    (lower : ∀ δ, P.Ends S.lower S.C.H δ)
    (smaller : ∀ T : P.Rescaling S, P.Ends T.D T.R.field (T.next L)) : P.Ends B F L := by
  cases hp with
  | coarse hw hm =>
    exact ⟨fun hv => (hv.not_negligible (S.coarse_negligible hw hm)).elim,
      fun _ => .coarse S hs hw hm ((lower L).2 hm)⟩
  | narrow hw hm =>
    have h := (lower (S.floor hw)).2 hm
    obtain ⟨T⟩ := K.realize S hs L hw hm h
    exact ⟨fun _ => T.returns,fun hn => ((S.narrow_visible hw hm).not_negligible hn).elim⟩
  | wide hm control =>
    obtain ⟨I⟩ := K.image hs ⟨L,hm⟩ ((lower L).1 hm)
    rcases I.chart.alternatives with hb | ht
    · obtain ⟨T⟩ := K.bounded S hs ⟨L,hm⟩ I hb
      exact T.ends hs hm (smaller T)
    rcases control with hw | ⟨hw,hh⟩
    · exact ((ht.height_visible hm).not_negligible (hw.pull I.chart.inc.tendsto_atTop)).elim
    obtain ⟨T⟩ := K.escape S hs L hw hh I ht
    exact ⟨fun _ => T.returns,fun hn =>
      ((ht.field_visible hm).not_negligible (hn.pull I.chart.inc.tendsto_atTop)).elim⟩
theorem regular (hn : P.normal B F) {g : B.box.Y → ℝ} (hl : B.box.Limits F g) (ho : A.Order g 1)
    (hz : Tendsto (B.values F) atTop (𝓝 0)) : P.Ends B F L := by
  refine ⟨fun hv => ?_,fun h => .simple hn A (ho.simple hl).some h⟩
  obtain ⟨C,⟨T⟩⟩ := K.simple B F hn A ⟨g,hl,ho⟩ hv.nonzero hz
  exact T.returns
end Constructions
theorem ends_of_first (H : B.W.First F) (ha : 0 ≤ H.order)
    (hn : P.normal B (B.W.normalize H.order F))
    (he : L.Visible (B.values (B.W.monomial H.order)) ∨ L.Negligible (B.values (B.W.monomial H.order)))
    (h : P.Ends B (B.W.normalize H.order F) L) : P.Ends B F L := by
  let a := B.W.monomial H.order
  let G := B.W.normalize H.order F
  have heq : ∀ᶠ i in atTop, B.values F i = B.values a i * B.values G i :=
    Eventually.of_forall fun _ => (mul_div_cancel₀ _ (B.W.pos _ _).ne').symm
  refine ⟨fun hv => ?_,fun hh => ?_⟩
  · exact (h.1 (hv.factor (Records.monomial_moderate ha L) heq)).normalize ha
  rcases he with he | he
  · exact .divide H ha he (h.2 (hh.factor he heq))
  exact .small H hn he
public abbrev reindex (H : B.W.First F) (σ : ℕ → ℕ) (hs : StrictMono σ) : (B.sub σ hs).W.First F :=
  ⟨H.order,H.coeff,H.analytic,H.nonzero,H.limit⟩
theorem Constructions.leading (K : P.Constructions) (H : B.W.First F)
    (ha : 0 ≤ H.order) (hn : P.normal B (B.W.normalize H.order F))
    (hd : B.W.Differentiated (B.W.normalize H.order F))
    (next : ∀ (D : Chart), D.box.dim ≤ B.box.dim → ∀ G, P.normal D G →
      ∀ g, D.box.Limits G g → ¬ g =ᶠ[𝓝 D.box.b] 0 → ∀ δ, P.Ends D G δ) : P.Ends B F L := by
  obtain ⟨σ,hs,he⟩ := L.classify (B.values (B.W.monomial H.order))
  let T := reindex H σ hs
  have hn' := K.normal_sub _ _ hn σ hs
  have ht := hd.limits H.analytic H.limit
  have ht' : (B.sub σ hs).box.Limits ((B.sub σ hs).W.normalize T.order F) T.coeff :=
    ⟨ht.analytic,ht.ordinary,ht.jets⟩
  apply Ends.of_sub (σ := σ) (hs := hs)
  exact ends_of_first T ha hn' he (next (B.sub σ hs) le_rfl _ hn' _ ht' T.nonzero _)
end Hilbert16.Elimination.Language
end
end -- module Hilbert16.Elimination.Steps
section -- module Hilbert16.Elimination.Modes
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Language
open Box
variable {P : Language} {B : Chart} {F : B.Scalar} {L : HitFloor}
namespace Constructions
variable (K : P.Constructions)
include K
theorem modes (h : P.eligible B F) : P.Ends B F L := by
  suffices H : ∀ (n : ℕ) (D : Chart), D.box.dim ≤ n → ∀ G, P.eligible D G →
      ∀ δ, P.Ends D G δ from H B.box.dim B le_rfl F h L
  intro n
  induction n using Nat.strong_induction_on with
  | h n lower =>
    have H : ∀ (m : ℕ) (D : Chart), D.box.dim ≤ n → ∀ (G : D.Scalar) (g : D.box.Y → ℝ)
        (A : D.box.Axis), P.normal D G → D.box.Limits G g → A.Order g m → ∀ δ, P.Ends D G δ := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m smaller =>
        intro D hD G g A hn hl ho δ
        by_cases hz : g D.box.b = 0
        swap
        · exact ends_of_stable (stable_of_limit hl.values hz)
        have hpos := ho.positive hl hz
        by_cases hu : m = 1
        · subst m
          exact K.regular hn hl ho (hz ▸ hl.values.comp D.box.hits)
        obtain ⟨S,hS⟩ := K.site D G hn A m (ho.contacts hl (by omega))
        obtain ⟨σ,hs,hp⟩ := S.position δ
        let T := S.sub σ hs
        have hT := K.site_sub S hS σ hs
        apply Ends.of_sub (σ := σ) (hs := hs)
        refine K.positioned hT hp ?_ ?_
        · have ht : T.lower.box.dim < n := by
            change A.rest.dim < n
            have := A.dim
            omega
          exact lower _ ht T.lower le_rfl _ (K.mass _ hT)
        intro R
        obtain ⟨u,k,hk,he,hk'⟩ := R.smaller
        exact smaller k hk R.D (R.range.dim.trans hD) _ u R.E R.normal he hk' _
    intro D hD G he δ
    rcases K.first _ _ he with hi | ⟨U,ha,hn,hd⟩
    · exact ends_of_identical hi
    refine K.leading U ha hn hd ?_
    intro E hE J hj g hg hne δ'
    by_cases hz : g E.box.b = 0
    · obtain ⟨A,m,ho⟩ := hg.direction_of_zero hne hz
      exact H m E (hE.trans hD) _ _ _ hj hg ho δ'
    exact ends_of_stable (stable_of_limit hg.values hz)
/-- At exact zeros the lower call is always visible if the
transverse coordinate is nonzero. -/
theorem transverse {A : B.box.Axis} {m : ℕ} (S : Site B F A m) (hs : P.site S)
    (ht : Axis.Transverse S.C) : Nonempty (P.Rescaling S) := by
  obtain ⟨I⟩ := K.image hs ⟨_,ht.visible⟩ ((K.modes (K.mass S hs)).1 ht.visible)
  exact K.bounded S hs ⟨_,ht.visible⟩ I (I.chart.boundedLift ht)
end Constructions
/-- Forget the scale layout but retain the underlying box. -/
public def unbundle (p : (B : Chart) → B.Scalar → Prop) (D : Box) (G : D.Scalar) : Prop :=
  ∃ (n : ℕ) (W : Scales D n), p ⟨D,n,W⟩ G
/-- The abstract calculus for the exact mode is a consequence
of the elementary constructions and the joint induction. -/
public def Constructions.calculus (K : P.Constructions) : Calculus where
  eligible := unbundle P.eligible
  normalized := unbundle P.normal
  first := by
    rintro B F ⟨n,W,h⟩
    rcases K.first _ _ h with hi | ⟨U,_,hn,hd⟩
    · exact ⟨id,strictMono_id,Or.inl hi⟩
    exact ⟨id,strictMono_id,Or.inr ⟨_,_,⟨n,W,hn⟩,W.same _ _,hd.limits U.analytic U.limit,U.nonzero⟩⟩
  operations := by
    rintro B F ⟨n,W,h⟩ g A m _ _ _ he
    obtain ⟨S,hs⟩ := K.site _ _ h A m he
    refine ⟨S.C,?_,?_⟩
    · intro σ hσ hw
      have he := K.restrict (S.sub σ hσ) (K.site_sub S hs σ hσ) hw
      exact ⟨_,(S.sub σ hσ).W,he⟩
    intro ht
    obtain ⟨T⟩ := K.transverse S hs ht
    obtain ⟨u,hu,hl⟩ := T.expanded.bounded T.bounded
    exact ⟨T.D.box,T.E,T.R.field,u,T.range.dim,⟨_,T.D.W,T.normal⟩,⟨T.R.lift⟩,hl,⟨T.reference.comparison hu⟩⟩
theorem Constructions.exact (K : P.Constructions) (h : P.eligible B F) : ¬ B.box.Isolated F :=
  K.calculus.exact B.box F ⟨_,B.W,h⟩
end Hilbert16.Elimination.Language
end
end -- module Hilbert16.Elimination.Modes
section -- module Hilbert16.Elimination.Application
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
/-- A convergent expression on an exponential chart admits
the direct graph argument. A more general expression needs
the calculus of the exact mode. -/
public def Treatable (D : Box) (G : D.Scalar) : Prop :=
  (∃ n, ∃ W : Scales D n, 0 < n ∧ W.Exponential ∧ W.Regular G) ∨
  (∃ K : Calculus, K.eligible D G)
theorem Treatable.exact {D : Box} {G : D.Scalar} (h : Treatable D G) : ¬ D.Isolated G := by
  rcases h with ⟨_,W,hn,he,hr⟩ | ⟨K,h⟩
  · exact Scales.exact_regular he hn hr
  exact K.exact D G h
theorem Language.Constructions.treatable {P : Language} (K : P.Constructions)
    {B : Chart} {F : B.Scalar} (h : P.eligible B F) : Treatable B.box F :=
  Or.inr ⟨K.calculus,_,B.W,h⟩
end Hilbert16.Elimination
namespace Hilbert16.Continuation
open Elimination
variable {X E : Type} [TopologicalSpace X] [Zero E] {f : X → E} {z : ℕ → X}
variable {V W A B C : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
namespace Enlargement
variable (L : Enlargement f z V W A B C)
public def AdmitsElimination : Prop :=
  Tendsto (fun i => ‖L.args (L.points i)‖) atTop atTop →
    ∃ (n : ℕ) (e : (Fin n → ℝ) ≃L[ℝ] V),
      ∀ H : Flagged (e.symm ∘ L.points), ∃ (σ : ℕ → ℕ) (hs : StrictMono σ)
        (G : H.box.Scalar), Treatable (H.box.sub σ hs) G ∧
        (H.box.sub σ hs).SameZeros (Domain.quad ∘ L.eqn ∘ e ∘ H.back) G
theorem impossible_of_elimination (h : L.AdmitsElimination) (hi : Injective z)
    (hz : ∀ i, z i ∈ isolatedZeros f) : False := by
  have he := L.escape hi hz
  obtain ⟨n,e,h⟩ := h he
  let a := e.symm ∘ L.points
  have he' : Tendsto (fun i => ‖(L.args ∘ e) (a i)‖) atTop atTop := by
    simpa only [a,comp_apply,ContinuousLinearEquiv.apply_symm_apply] using he
  obtain ⟨H⟩ := flagged_of_escape (L.args.continuous.comp e.continuous) he'
  obtain ⟨σ,hs,G,hK,hG⟩ := h H
  let g := Domain.quad ∘ L.eqn ∘ e ∘ H.back
  have hh : ∀ᶠ i in atTop, ∀ᶠ v in 𝓝 (H.box.atHit i), g v = 0 ↔ L.eqn (e (H.back v)) = 0 :=
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp [g,Domain.quad]
  have hp : ∀ᶠ i in atTop, (e ∘ a) i ∈ isolatedZeros L.eqn :=
    Eventually.of_forall fun i => by simpa [a] using L.isolated hz i
  have hg := (H.lift e L.eqn g hh).isolated hp
  exact hK.exact ((hg.sub hs).transfer hG)
end Enlargement
public def HasElimination (f : X → E) (z : ℕ → X) : Prop :=
  ∃ (V W A B C : Type)
    (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
    (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : FiniteDimensional ℝ A)
    (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : FiniteDimensional ℝ B)
    (_ : NormedAddCommGroup C) (_ : NormedSpace ℝ C) (_ : FiniteDimensional ℝ C)
    (L : Enlargement f z V W A B C), L.AdmitsElimination
/-- Required on sequences of solutions in the total space of
each derived system. No isolation hypothesis enters these data. -/
public def Eliminable (D : Datum A B C) : Prop :=
  ∀ {P Q R : Type}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
      [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    (G : Datum P Q R), D.Derived G → ∀ z : ℕ → P × Q, Injective z →
      (∀ i, z i ∈ G.dom.U ∧ G.f (z i) = 0) → HasElimination G.f z
theorem Eliminable.hereditary {D : Datum A B C} (h : Eliminable D) : D.HF := by
  intro P Q R _ _ _ _ _ _ _ _ _ G hd
  by_contra hn
  rw [G.isolated_eq] at hn
  let e := Set.Infinite.natEmbedding _ hn
  let z := fun i => (e i).val
  have hi : Injective z := Subtype.val_injective.comp e.injective
  have hz : ∀ i, z i ∈ G.dom.U ∩ isolatedZeros G.f := fun i => (e i).property
  obtain ⟨V,W,A,B,C,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,L,hL⟩ :=
    h G hd z hi (fun i => ⟨(hz i).1,(hz i).2.1⟩)
  exact L.impossible_of_elimination hL hi (fun i => (hz i).2)
end Hilbert16.Continuation
end
end -- module Hilbert16.Elimination.Application
section -- module Hilbert16.Interior.Bounds
namespace Hilbert16.Interior
open Dulac Filter Set Function
open scoped Topology NNReal
noncomputable section
public abbrev Time := Icc (0:ℝ) 1
public abbrev Strip (r : ℝ) := Time ×ˢ Icc (-r) r
public def clip (a b t : ℝ) := max a (min b t)
theorem clip_mem {a b : ℝ} (h : a ≤ b) (t : ℝ) : clip a b t ∈ Icc a b :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩
theorem clip_self {a b t : ℝ} (h : t ∈ Icc a b) : clip a b t = t := by
  simp [clip,h.1,h.2]
theorem clipped {F : Plane → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℝ F (Strip r)) (u : ℝ) :
    ∃ z : ℝ → ℝ, z 0 = u ∧ ∀ t ∈ Time, HasDerivAt z (F (t,clip (-r) r (z t))) t := by
  let q := fun t x => (clip 0 1 t,clip (-r) r x)
  have hq (t x : ℝ) : q t x ∈ Strip r := ⟨clip_mem zero_le_one _,clip_mem (neg_le_self hr.le) _⟩
  have hs : IsCompact (Strip r) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨L,hL⟩ := hs.exists_bound_of_continuousOn ha.continuousOn
  have hL' : 0 ≤ L := (norm_nonneg _).trans (hL _ (hq 0 0))
  let M : ℝ≥0 := ⟨L,hL'⟩
  have hlip : LocallyLipschitzOn (Strip r) F := by
    intro x hx
    obtain ⟨K,U,hU,hK⟩ := ((ha x hx).contDiffAt (n := 1)).exists_lipschitzOnWith
    exact ⟨K,U,nhdsWithin_le_nhds hU,hK⟩
  obtain ⟨K,hK⟩ := hlip.exists_lipschitzOnWith_of_compact hs
  let f := fun t x => F (q t x)
  let t₀ : Icc (-1:ℝ) 2 := ⟨0,by norm_num⟩
  have h : IsPicardLindelof f t₀ u (2*M) 0 M K := by
    refine ⟨fun t _ => ?_,fun x _ => ?_,fun t _ x _ => hL _ (hq _ _),?_⟩
    · have hc : LipschitzWith 1 (clip (-r) r) :=
        (LipschitzWith.id.const_min r).const_max (-r)
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro x y
      apply (hK.dist_le_mul _ (hq t x) _ (hq t y)).trans
      have hd := hc.dist_le_mul x y
      simp only [NNReal.coe_one,one_mul] at hd
      exact mul_le_mul_of_nonneg_left (by simpa [q,Prod.dist_eq] using hd) K.coe_nonneg
    · have hc : Continuous (fun t => q t x) := by unfold q clip; fun_prop
      exact (ha.continuousOn.comp_continuous hc (fun t => hq t x)).continuousOn
    simp [t₀,mul_comm]
  obtain ⟨z,h₀,hd⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨z,h₀,fun t ht => ?_⟩
  have ht' : t ∈ Ioo (-1:ℝ) 2 := by constructor <;> linarith [ht.1,ht.2]
  have hh := (hd t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  simpa [f,q,clip_self ht] using hh
theorem solution_of_barrier {F : Plane → ℝ} {r u : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℝ F (Strip r)) {b b' : ℝ → ℝ} (hu : |u| ≤ b 0)
    (hb : ∀ t ∈ Time, HasDerivAt b (b' t) t ∧ 0 ≤ b t ∧ b t < r)
    (h₁ : ∀ t ∈ Time, F (t,b t) < b' t)
    (h₂ : ∀ t ∈ Time, - F (t,-b t) < b' t) :
    ∃ z : ℝ → ℝ, z 0 = u ∧ ∀ t ∈ Time, HasDerivAt z (F (t,z t)) t ∧ |z t| ≤ b t := by
  obtain ⟨z,h₀,hd⟩ := clipped hr ha u
  have hplus (t) (ht : t ∈ Time) : b t ∈ Icc (-r) r :=
    ⟨(neg_neg_of_pos hr).le.trans (hb _ ht).2.1,(hb _ ht).2.2.le⟩
  have hminus (t) (ht : t ∈ Time) : -b t ∈ Icc (-r) r :=
    ⟨neg_le_neg (hplus _ ht).2,(neg_nonpos.mpr (hb _ ht).2.1).trans hr.le⟩
  have upper {f f' : ℝ → ℝ} (hf : ∀ t ∈ Time, HasDerivAt f (f' t) t)
      (hinit : f 0 ≤ b 0) (hineq : ∀ t ∈ Time, f t = b t → f' t < b' t) :
      ∀ t ∈ Time, f t ≤ b t :=
    fun _ ht => image_le_of_deriv_right_lt_deriv_boundary'
      (fun t h => (hf t h).continuousAt.continuousWithinAt)
      (fun t h => (hf t (Ico_subset_Icc_self h)).hasDerivWithinAt) hinit
      (fun t h => (hb t h).1.continuousAt.continuousWithinAt)
      (fun t h => (hb t (Ico_subset_Icc_self h)).1.hasDerivWithinAt)
      (fun t h => hineq t (Ico_subset_Icc_self h)) ht
  have hu' : |z 0| ≤ b 0 := by rwa [h₀]
  have hz := upper hd ((le_abs_self _).trans hu') (fun t ht he => by
    rw [he,clip_self (hplus _ ht)]
    exact h₁ _ ht)
  have hz' := upper (fun t ht => (hd t ht).neg) ((neg_le_abs _).trans hu') (fun t ht he => by
    rw [show z t = -b t by simpa using congrArg Neg.neg he,clip_self (hminus _ ht)]
    exact h₂ _ ht)
  refine ⟨z,h₀,fun t ht => ?_⟩
  have hv : |z t| ≤ b t := abs_le.mpr ⟨neg_le.mp (hz' _ ht),hz _ ht⟩
  have hm : z t ∈ Icc (-r) r := abs_le.mp (hv.trans (hb _ ht).2.2.le)
  exact ⟨by simpa only [clip_self hm] using hd t ht,hv⟩
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Bounds
section -- module Hilbert16.Interior.Control
namespace Hilbert16.Interior
open Dulac Filter Set Function
noncomputable section
/-- A nonnegative rate and its primitive on the unit time interval. -/
public structure Cost where
  rate : ℝ → ℝ
  primitive : ℝ → ℝ
  zero : primitive 0 = 0
  positive : ∀ t ∈ Time, 0 ≤ rate t
  ode : ∀ t ∈ Time, HasDerivAt primitive (rate t) t
theorem Cost.monotone (A : Cost) : MonotoneOn A.primitive Time :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t h => (A.ode t h).continuousAt.continuousWithinAt)
    (fun t h => (A.ode t (interior_subset h)).differentiableAt.differentiableWithinAt)
    (fun t h => (A.ode t (interior_subset h)).deriv.symm ▸ A.positive t (interior_subset h))
theorem Cost.bounds (A : Cost) {t : ℝ} (ht : t ∈ Time) :
    0 ≤ A.primitive t ∧ A.primitive t ≤ A.primitive 1 :=
  ⟨A.zero ▸ A.monotone (left_mem_Icc.mpr zero_le_one) ht ht.1,
    A.monotone ht (right_mem_Icc.mpr zero_le_one) ht.2⟩
public def Cost.const (c : ℝ) (h : 0 ≤ c) : Cost where
  rate _ := c
  primitive t := c*t
  zero := mul_zero _
  positive _ _ := h
  ode t _ := by simpa using (hasDerivAt_id t).const_mul c
public def Cost.integrate (f : ℝ → ℝ) (h : ContinuousOn f Time) (hf : ∀ t ∈ Time, 0 ≤ f t) : Cost where
  rate := f
  primitive t := ∫ s in 0..t, f (max 0 (min 1 s))
  zero := by simp
  positive := hf
  ode t ht := by
    have hg : Continuous (fun s => f (max 0 (min 1 s))) :=
      h.comp_continuous (by fun_prop) (fun _ => ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩)
    have hd := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    simpa [ht.1,ht.2] using hd
public def Majorizes (F : Plane → ℝ) (r : ℝ) (A B : Cost) :=
  ∀ t ∈ Time, ∀ s ∈ Icc 0 r, F (t,s) ≤ A.rate t+B.rate t*s ∧ -F (t,-s) ≤ A.rate t+B.rate t*s
theorem solution_of_integrated {F : Plane → ℝ} {r u : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℝ F (Strip r)) {A B : Cost} (hm : Majorizes F r A B)
    (hs : (|u|+A.primitive 1)*Real.exp (B.primitive 1) < r) :
    ∃ z : ℝ → ℝ, z 0 = u ∧ ∀ t ∈ Time, HasDerivAt z (F (t,z t)) t ∧ |z t| < r := by
  let ε := (r / Real.exp (B.primitive 1)-(|u|+A.primitive 1))/4
  have hr' := (lt_div_iff₀ (Real.exp_pos _)).mpr hs
  have he : 0 < ε := by unfold ε; linarith
  let a := fun t => |u|+A.primitive t+ε*(1+t)
  let b := fun t => a t*Real.exp (B.primitive t)
  let b' := fun t => (A.rate t+ε)*Real.exp (B.primitive t)+B.rate t*b t
  have ha' (t) (ht : t ∈ Time) : HasDerivAt a (A.rate t+ε) t := by
    simpa [a] using ((A.ode t ht).const_add |u|).fun_add (((hasDerivAt_id t).const_add 1).const_mul ε)
  have hb (t) (ht : t ∈ Time) : HasDerivAt b (b' t) t ∧ 0 ≤ b t ∧ b t < r := by
    have hA := A.bounds ht
    have hB := B.bounds ht
    have h₀ : 0 ≤ a t := by unfold a; nlinarith [abs_nonneg u,ht.1]
    have h₁ : a t < r/Real.exp (B.primitive 1) := by
      have hv := mul_le_mul_of_nonneg_left ht.2 he.le
      unfold a
      have hv' : 4*ε = r/Real.exp (B.primitive 1)-(|u|+A.primitive 1) := by unfold ε; ring
      linarith
    refine ⟨?_,mul_nonneg h₀ (Real.exp_pos _).le,
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB.2) h₀).trans_lt ((lt_div_iff₀ (Real.exp_pos _)).mp h₁)⟩
    simpa [b,b',mul_comm,mul_left_comm,mul_assoc] using (ha' _ ht).fun_mul (B.ode _ ht).exp
  have hu : |u| ≤ b 0 := by simp [a,b,A.zero,B.zero,he.le]
  have hh t (ht : t ∈ Time) : F (t,b t) < b' t ∧ -F (t,-b t) < b' t := by
    obtain ⟨h₁,h₂⟩ := hm _ ht _ ⟨(hb _ ht).2.1,(hb _ ht).2.2.le⟩
    have hi : 1 ≤ Real.exp (B.primitive t) := by simpa using Real.exp_le_exp.mpr (B.bounds ht).1
    have hv := le_mul_of_one_le_right (add_nonneg (A.positive _ ht) he.le) hi
    unfold b'
    constructor <;> linarith
  obtain ⟨z,h₀,hz⟩ := solution_of_barrier hr ha hu hb (fun _ h => (hh _ h).1) (fun _ h => (hh _ h).2)
  exact ⟨z,h₀,fun _ h => ⟨(hz _ h).1,(hz _ h).2.trans_lt (hb _ h).2.2⟩⟩
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Control
section -- module Hilbert16.Interior.Endpoint
namespace Hilbert16.Interior
open Dulac Set Filter Function
open scoped Topology
noncomputable section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
public def lift (F : P × Plane → ℝ) (q : P × Plane) : Plane := (1,F q)
public def Solves (F : P × Plane → ℝ) (p : P × ℝ) (z : ℝ → ℝ) : Prop :=
  z 0 = p.2 ∧ ∀ t ∈ Time, HasDerivAt z (F (p.1,t,z t)) t ∧ AnalyticAt ℝ F (p.1,t,z t)
public def valid (F : P × Plane → ℝ) := {p | ∃ z, Solves F p z}
public def solution (F : P × Plane → ℝ) (p : P × ℝ) :=
  Classical.epsilon (Solves F p)
public def endpoint (F : P × Plane → ℝ) (p : P × ℝ) := solution F p 1
variable {F : P × Plane → ℝ} {p : P × ℝ} {z : ℝ → ℝ}
theorem solves (h : p ∈ valid F) : Solves F p (solution F p) :=
  Classical.epsilon_spec h
theorem Solves.lifted (h : Solves F p z) (t : ℝ) (ht : t ∈ Time) :
    GermFlow.Solution (lift F) p.1 (fun s => (s,z s)) t :=
  ⟨(hasDerivAt_id' t).prodMk (h.2 _ ht).1,analyticAt_const.prod (h.2 _ ht).2⟩
theorem Solves.unique {w : ℝ → ℝ} (hz : Solves F p z) (hw : Solves F p w) : EqOn z w Time := by
  have h := GermFlow.Solution.unique hz.lifted hw.lifted (Prod.ext rfl (hz.1.trans hw.1.symm))
  exact fun _ ht => congrArg Prod.snd (h ht)
theorem Solves.endpoint (hz : Solves F p z) : endpoint F p = z 1 :=
  (solves ⟨z,hz⟩).unique hz (right_mem_Icc.mpr zero_le_one)
theorem controlled {r : ℝ} (hr : 0 < r) (ha : ∀ x ∈ Strip r, AnalyticAt ℝ F (p.1,x))
    {A B : Cost} (hm : Majorizes (fun x => F (p.1,x)) r A B)
    (hs : (|p.2|+A.primitive 1)*Real.exp (B.primitive 1) < r) :
    p ∈ valid F ∧ ∀ t ∈ Time, |solution F p t| < r := by
  obtain ⟨z,h₀,hz⟩ := solution_of_integrated hr (fun x hx =>
    (ha x hx).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) hm hs
  have h : Solves F p z := ⟨h₀,fun t ht =>
    ⟨(hz t ht).1,ha (t,z t) ⟨ht,abs_le.mp (hz t ht).2.le⟩⟩⟩
  have hv : p ∈ valid F := ⟨z,h⟩
  exact ⟨hv,fun t ht => by rw [(solves hv).unique h ht]; exact (hz _ ht).2⟩
variable [CompleteSpace P]
/-- One analytic trajectory family on the entire time interval,
jointly analytic also at both end times. -/
theorem local_family (h : p ∈ valid F) :
    ∃ f : (P × ℝ) × ℝ → ℝ, ∀ᶠ q in 𝓝 p, Solves F q (fun t => f (q,t)) ∧
      ∀ t ∈ Time, AnalyticAt ℝ f (q,t) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨ψ,U,hU,δ,hδ,_,hr⟩ := GermFlow.analytic_along p.1 zero_le_one hz.lifted
  let k := fun q : P × ℝ => (q.1,((0:ℝ),q.2))
  have hk (q) : AnalyticAt ℝ k q := analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
  have hp : U ∈ 𝓝 (k p) := by simpa [k,hz.1] using hU
  let g := fun w : (P × ℝ) × ℝ => ψ (k w.1,w.2)
  let f := fun w => (g w).2
  refine ⟨f,?_⟩
  filter_upwards [(hk p).continuousAt hp] with q hq
  have h₀ : g (q,0) = (0,q.2) := (hr _ hq).1
  have hall (t) (ht : t ∈ Time) : AnalyticAt ℝ g (q,t) ∧
      GermFlow.Solution (lift F) q.1 (fun u => g (q,u)) t := by
    obtain ⟨ha,hd⟩ := (hr _ hq).2 t
      ⟨(neg_neg_of_pos hδ).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ hδ)⟩
    exact ⟨ha.comp_of_eq (((hk _).comp analyticAt_fst).prod analyticAt_snd) rfl,hd⟩
  have he (t) (ht : t ∈ Time) : g (q,t) = (t,f (q,t)) := by
    let v := fun s => (g (q,s)).1 - s
    have hd (s) (hs : s ∈ Time) : HasDerivAt v 0 s := by
      refine (((hall s hs).2.1.hasFDerivAt.fst.hasDerivAt).sub (hasDerivAt_id' s)).congr_deriv ?_
      simp [lift]
    have hh := constant_of_derivWithin_zero (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t (Ico_subset_Icc_self ht))) t ht
    have hv : v 0 = 0 := by simp [v,h₀]
    exact Prod.ext (sub_eq_zero.mp (hh.trans hv)) rfl
  refine ⟨⟨congrArg Prod.snd h₀,fun t ht => ?_⟩,fun t ht => analyticAt_snd.comp (hall _ ht).1⟩
  have h' : HasDerivAt (fun s => g (q,s)) (lift F (q.1,g (q,t))) t ∧
      AnalyticAt ℝ (lift F) (q.1,g (q,t)) := (hall _ ht).2
  rw [he _ ht] at h'
  exact ⟨by simpa [lift] using h'.1.hasFDerivAt.snd.hasDerivAt,analyticAt_snd.comp h'.2⟩
theorem analytic_endpoint (h : p ∈ valid F) : AnalyticAt ℝ (endpoint F) p := by
  obtain ⟨f,hf⟩ := local_family h
  have ha := hf.self_of_nhds.2 1 (right_mem_Icc.mpr zero_le_one)
  have he : AnalyticAt ℝ (fun q => f (q,1)) p := ha.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  exact he.congr (hf.mono fun _ h => h.1.endpoint.symm)
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Endpoint
section -- module Hilbert16.Interior.Layer
namespace Hilbert16.Interior
open Dulac Set Filter Function
open scoped Topology
noncomputable section
public def side (e : Bool) (t : ℝ) := if e then t else 1-t
public def layer (e : Bool) (r L t : ℝ) := Real.exp (-(r*L)*side e t)
theorem layer_positive (e : Bool) (r L t : ℝ) : 0 < layer e r L t := Real.exp_pos _
theorem layer_le_one (e : Bool) {r L t : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) (ht : t ∈ Time) :
    layer e r L t ≤ 1 := by
  have hs : 0 ≤ side e t := by cases e <;> simp [side,ht.1,ht.2]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hr hL)) hs)
theorem analytic_layer {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    (e : Bool) (r : ℝ) {L t : X → ℝ} (hL : AnalyticAt ℝ L x) (ht : AnalyticAt ℝ t x) :
    AnalyticAt ℝ (fun y => layer e r (L y) (t y)) x := by
  have hs : AnalyticAt ℝ (fun y => side e (t y)) x := by
    cases e
    · exact analyticAt_const.sub ht
    exact ht
  exact (((analyticAt_const.mul hL).neg).mul hs).rexp'
theorem layer_deriv (e : Bool) (r L t : ℝ) :
    HasDerivAt (layer e r L) ((if e then -(r*L) else r*L) * layer e r L t) t := by
  cases e
  · refine ((((hasDerivAt_id' t).const_sub 1).const_mul (-(r*L))).exp).congr_deriv ?_
    simp [layer,side,mul_comm]
  refine (((hasDerivAt_id' t).const_mul (-(r*L))).exp).congr_deriv ?_
  simp [layer,side,mul_comm]
public def layerCost (e : Bool) (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L) : Cost where
  rate t := L * layer e r L t
  primitive t := (layer e r L t-layer e r L 0)/(if e then -r else r)
  zero := by simp
  positive _ _ := mul_nonneg hL (layer_positive ..).le
  ode t _ := by
    refine (((layer_deriv e r L t).sub_const _).div_const _).congr_deriv ?_
    cases e <;> simp <;> field_simp
theorem layer_value (e : Bool) (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L) :
    (layerCost e r L hr hL).primitive 1 = (1-Real.exp (-(r*L)))/r := by
  cases e <;> simp [layerCost,layer,side]
  ring
theorem layer_bound (e : Bool) (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L) :
    (layerCost e r L hr hL).primitive 1 ≤ min L (1/r) := by
  rw [layer_value,le_min_iff]
  refine ⟨(div_le_iff₀ hr).mpr ?_,(div_le_div_iff_of_pos_right hr).mpr ?_⟩
  · linarith [Real.add_one_le_exp (-(r*L))]
  linarith [Real.exp_pos (-(r*L))]
public def Cost.mul (A : Cost) (c : ℝ) (h : 0 ≤ c) : Cost where
  rate t := c*A.rate t
  primitive t := c*A.primitive t
  zero := by simp [A.zero]
  positive _ ht := mul_nonneg h (A.positive _ ht)
  ode _ ht := (A.ode _ ht).const_mul c
public def Cost.add (A B : Cost) : Cost where
  rate t := A.rate t + B.rate t
  primitive t := A.primitive t + B.primitive t
  zero := by simp [A.zero,B.zero]
  positive _ ht := add_nonneg (A.positive _ ht) (B.positive _ ht)
  ode _ ht := (A.ode _ ht).add (B.ode _ ht)
public def Cost.sum {n : ℕ} (A : Fin n → Cost) : Cost where
  rate t := ∑ i, (A i).rate t
  primitive t := ∑ i, (A i).primitive t
  zero := by simp [Cost.zero]
  positive _ ht := Finset.sum_nonneg fun i _ => (A i).positive _ ht
  ode _ ht := HasDerivAt.fun_sum fun i _ => (A i).ode _ ht
public structure Profile (n : ℕ) where
  endAt : Fin n → Bool
  r : Fin n → ℝ
  positive : ∀ i, 0 < r i
namespace Profile
variable {n : ℕ} (E : Profile n) {L : ℝ} (a : Fin n → ℝ)
public def val (L t : ℝ) (i : Fin n) := a i * layer (E.endAt i) (E.r i) L t
theorem abs_val_le (hL : 0 ≤ L) {t : ℝ} (ht : t ∈ Time) (i : Fin n) :
    |E.val a L t i| ≤ |a i| := by
  rw [val,abs_mul,abs_of_pos (layer_positive ..)]
  exact mul_le_of_le_one_right (abs_nonneg _) (layer_le_one _ (E.positive i).le hL ht)
theorem norm_val_le (hL : 0 ≤ L) {t : ℝ} (ht : t ∈ Time) : ‖E.val a L t‖ ≤ ‖a‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (E.abs_val_le a hL ht i).trans (norm_le_pi_norm a i)
theorem analytic_val {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {f : X → Fin n → ℝ} {g t : X → ℝ} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) (ht : AnalyticAt ℝ t x) :
    AnalyticAt ℝ (fun y => E.val (f y) (g y) (t y)) x :=
  analyticAt_pi_iff.mpr fun i =>
    (analyticAt_pi_iff.mp hf i).mul (analytic_layer _ _ hg ht)
public def cost (hL : 0 ≤ L) : Cost :=
  Cost.sum fun i => (layerCost (E.endAt i) (E.r i) L (E.positive i) hL).mul |a i| (abs_nonneg _)
public def mass := ∑ i, |a i| / E.r i
theorem cost_bound (hL : 0 ≤ L) : (E.cost a hL).primitive 1 ≤ E.mass a := by
  unfold cost Cost.sum mass
  dsimp only
  refine Finset.sum_le_sum fun i _ => ?_
  change |a i| * (layerCost _ _ _ _ _).primitive 1 ≤ |a i| / E.r i
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((layer_bound _ _ _ _ _).trans (min_le_right _ _)) (abs_nonneg _)
theorem cost_rate (hL : 0 ≤ L) (t : ℝ) :
    (E.cost a hL).rate t = L * ∑ i, |E.val a L t i| := by
  rw [Finset.mul_sum]
  unfold cost Cost.sum
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  change |a i| * (L * layer _ _ _ _) = _
  rw [val,abs_mul,abs_of_pos (layer_positive ..),mul_left_comm]
theorem cost_controls (hL : 0 ≤ L) (t : ℝ) : L * ‖E.val a L t‖ ≤ (E.cost a hL).rate t := by
  rw [cost_rate]
  apply mul_le_mul_of_nonneg_left _ hL
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i => ?_
  exact Finset.single_le_sum (f := fun i => |E.val a L t i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
end Profile
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Layer
section -- module Hilbert16.Interior.Model
namespace Hilbert16.Interior
open Dulac Filter Set Function
open scoped Topology
noncomputable section
public abbrev Amplitudes (n : ℕ) := Fin n → ℝ
public abbrev Tensor (P : Type) (n : ℕ) := P × Amplitudes n × ℝ × ℝ
public abbrev Args (P : Type) (n : ℕ) := P × Amplitudes n × (Fin 5 → ℝ)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
public def working (K : Set P) (ρ r : ℝ) : Set (Tensor P n) :=
  K ×ˢ Metric.closedBall 0 ρ ×ˢ Time ×ˢ Icc (-r) r
omit [NormedSpace ℝ P] in
theorem compact_working {K : Set P} (h : IsCompact K) (ρ r : ℝ) :
    IsCompact (working (n := n) K ρ r) :=
  h.prod ((isCompact_closedBall ..).prod (isCompact_Icc.prod isCompact_Icc))
public structure Model (P : Type) (n : ℕ) where
  profiles : Profile n
  endAt : Bool
  lam : ℝ
  pos : 0 < lam
  base : Tensor P n → ℝ
  gain : Tensor P n → ℝ
  diff : Tensor P n → ℝ
  damp : Tensor P n → ℝ
namespace Model
variable (M : Model P n)
public def tensor (a : Args P n) (u : Plane) : Tensor P n :=
  (a.1,M.profiles.val a.2.1 (a.2.2 0) u.1,layer M.endAt M.lam (a.2.2 0) u.1,u.2)
public def reset (q : Tensor P n) : Tensor P n := (q.1,0,q.2.2)
/-- Independent scalar slots in order are L, b, B, c and W. -/
public def field (q : Args P n × Plane) : ℝ :=
  let k := q.1.2.2
  let v := M.tensor q.1 q.2
  (-(k 4*M.damp v))*q.2.2 + k 1*M.base v + k 0*k 2*v.2.2.1*M.gain v +
    k 0*k 3*(M.diff v-M.diff (reset v))
public def Regular (K : Set P) (ρ r : ℝ) : Prop :=
  AnalyticOnNhd ℝ M.base (working K ρ r) ∧ AnalyticOnNhd ℝ M.gain (working K ρ r) ∧
  AnalyticOnNhd ℝ M.diff (working K ρ r) ∧ AnalyticOnNhd ℝ M.damp (working K ρ r) ∧
  ∀ v ∈ working K ρ r, 0 ≤ M.damp v
public def Input (K : Set P) (ρ : ℝ) (a : Args P n) : Prop :=
  a.1 ∈ K ∧ ‖a.2.1‖ ≤ ρ ∧ 0 ≤ a.2.2 0 ∧ 0 ≤ a.2.2 4
variable {K : Set P} {ρ r : ℝ} {a : Args P n}
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem tensor_mem (hi : Input K ρ a) {u : Plane} (hu : u ∈ Strip r) :
    M.tensor a u ∈ working K ρ r := by
  refine ⟨hi.1,mem_closedBall_zero_iff.mpr ((M.profiles.norm_val_le _ hi.2.2.1 hu.1).trans hi.2.1),
    ⟨(layer_positive ..).le,layer_le_one _ M.pos.le hi.2.2.1 hu.1⟩,hu.2⟩
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem reset_mem {q : Tensor P n} (hq : q ∈ working K ρ r) : reset q ∈ working K ρ r := by
  have h := (norm_nonneg _).trans (mem_closedBall_zero_iff.mp hq.2.1)
  exact ⟨hq.1,Metric.mem_closedBall_self h,hq.2.2⟩
theorem analytic_field (h : M.Regular K ρ r) (hi : Input K ρ a) {u : Plane} (hu : u ∈ Strip r) :
    AnalyticAt ℝ M.field (a,u) := by
  let q := (a,u)
  have hq : AnalyticAt ℝ (fun x : Args P n × Plane => x.1.2) q := analyticAt_snd.comp analyticAt_fst
  have hk (i : Fin 5) : AnalyticAt ℝ (fun x : Args P n × Plane => x.1.2.2 i) q :=
    analyticAt_pi_iff.mp (analyticAt_snd.comp hq) i
  have ht : AnalyticAt ℝ (fun x : Args P n × Plane => x.2.1) q := analyticAt_fst.comp analyticAt_snd
  have hz : AnalyticAt ℝ (fun x : Args P n × Plane => x.2.2) q := analyticAt_snd.comp analyticAt_snd
  have hl := analytic_layer M.endAt M.lam (hk 0) ht
  have hP : AnalyticAt ℝ (fun x : Args P n × Plane => x.1.1) q := analyticAt_fst.comp analyticAt_fst
  have hv : AnalyticAt ℝ (fun x : Args P n × Plane => M.tensor x.1 x.2) q :=
    hP.prod ((M.profiles.analytic_val (analyticAt_fst.comp hq) (hk 0) ht).prod (hl.prod hz))
  have hzero : AnalyticAt ℝ (fun x : Args P n × Plane => reset (M.tensor x.1 x.2)) q :=
    hP.prod (analyticAt_const.prod (hl.prod hz))
  have hm := M.tensor_mem hi hu
  have h₁ := (h.1 _ hm).comp_of_eq hv rfl
  have h₂ := (h.2.1 _ hm).comp_of_eq hv rfl
  have h₃ := (h.2.2.1 _ hm).comp_of_eq hv rfl
  have h₄ := (h.2.2.2.1 _ hm).comp_of_eq hv rfl
  have h₅ := (h.2.2.1 _ (reset_mem hm)).comp_of_eq hzero rfl
  exact (((((hk 4).mul h₄).neg.mul hz).add ((hk 1).mul h₁)).add
    ((((hk 0).mul (hk 2)).mul hl).mul h₂)).add (((hk 0).mul (hk 3)).mul (h₃.sub h₅))
public def Bounded (K : Set P) (ρ r C : ℝ) : Prop :=
  ∀ q ∈ working K ρ r, |M.base q| ≤ C ∧ |M.gain q| ≤ C ∧
    |M.diff q-M.diff (reset q)| ≤ C * ‖q.2.1‖
theorem bound (hc : IsCompact K) (h : M.Regular K ρ r) : ∃ C > 0, M.Bounded K ρ r C := by
  have hw := compact_working (n := n) hc ρ r
  obtain ⟨A,hA⟩ := hw.exists_bound_of_continuousOn h.1.continuousOn
  obtain ⟨B,hB⟩ := hw.exists_bound_of_continuousOn h.2.1.continuousOn
  have hl : LocallyLipschitzOn (working K ρ r) M.diff := by
    intro x hx
    obtain ⟨L,U,hU,hL⟩ := ((h.2.2.1 x hx).contDiffAt (n := 1)).exists_lipschitzOnWith
    exact ⟨L,U,nhdsWithin_le_nhds hU,hL⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hw
  let C := |A| + |B| + L + 1
  have ha : A ≤ C := by dsimp [C]; linarith [le_abs_self A,abs_nonneg B,L.coe_nonneg]
  have hb : B ≤ C := by dsimp [C]; linarith [le_abs_self B,abs_nonneg A,L.coe_nonneg]
  have hd : (L:ℝ) ≤ C := by dsimp [C]; linarith [abs_nonneg A,abs_nonneg B]
  refine ⟨C,by unfold C; positivity,fun q hq => ⟨(hA _ hq).trans ha,(hB _ hq).trans hb,?_⟩⟩
  have he : dist q (reset q) = ‖q.2.1‖ := by simp [reset,Prod.dist_eq]
  have h' := hL.dist_le_mul _ hq _ (reset_mem hq)
  rw [Real.dist_eq,he] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
end Model
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Model
section -- module Hilbert16.Interior.Estimates
namespace Hilbert16.Interior.Model
open Dulac Filter Set Function
open scoped Topology
noncomputable section
variable {P : Type} {n : ℕ} (M : Model P n) {K : Set P} {ρ r : ℝ}
public def cost (a : Args P n) (hL : 0 ≤ a.2.2 0) (C : ℝ) (hC : 0 ≤ C) : Cost :=
  ((Cost.const (C*|a.2.2 1|) (mul_nonneg hC (abs_nonneg _))).add
    ((layerCost M.endAt M.lam _ M.pos hL).mul (C*|a.2.2 2|) (mul_nonneg hC (abs_nonneg _)))).add
      ((M.profiles.cost a.2.1 hL).mul (C*|a.2.2 3|) (mul_nonneg hC (abs_nonneg _)))
public def mass (a : Args P n) :=
  |a.2.2 1| + |a.2.2 2| * min (a.2.2 0) (1/M.lam) + |a.2.2 3| * M.profiles.mass a.2.1
theorem cost_bound (a : Args P n) (hL : 0 ≤ a.2.2 0) (C : ℝ) (hC : 0 ≤ C) :
    (M.cost a hL C hC).primitive 1 ≤ C * M.mass a := by
  simp only [cost,Cost.const,Cost.add,Cost.mul,mul_one,mass,mul_add,← mul_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (layer_bound ..)
    (mul_nonneg hC (abs_nonneg _))))
    (mul_le_mul_of_nonneg_left (M.profiles.cost_bound _ _) (mul_nonneg hC (abs_nonneg _)))
variable {C : ℝ} {a : Args P n}
theorem forcing (hC : 0 ≤ C) (hb : M.Bounded K ρ r C)
    (hi : Input K ρ a) {t z : ℝ} (ht : t ∈ Time) (hz : |z| ≤ r) :
    |M.field (a,t,z) + (a.2.2 4*M.damp (M.tensor a (t,z)))*z| ≤
      (M.cost a hi.2.2.1 C hC).rate t := by
  let k := a.2.2
  let v := M.tensor a (t,z)
  let X := k 1 * M.base v
  let Y := k 0 * k 2 * v.2.2.1 * M.gain v
  let Z := k 0 * k 3 * (M.diff v - M.diff (reset v))
  have hv : v ∈ working K ρ r := M.tensor_mem hi ⟨ht,abs_le.mp hz⟩
  obtain ⟨h₁,h₂,h₃⟩ := hb v hv
  have hL : 0 ≤ k 0 := hi.2.2.1
  have he : 0 ≤ v.2.2.1 := hv.2.2.1.1
  have hx : |X| ≤ C*|k 1| := by
    rw [show |X| = |M.base v| * |k 1| by unfold X; rw [abs_mul,mul_comm]]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  have hy : |Y| ≤ C*|k 2| * (k 0*v.2.2.1) := by
    calc
      |Y| = (k 0*|k 2| * v.2.2.1)*|M.gain v| := by
        simp only [Y,abs_mul,abs_of_nonneg hL,abs_of_nonneg he]
      _ ≤ (k 0*|k 2| * v.2.2.1)*C :=
        mul_le_mul_of_nonneg_left h₂ (mul_nonneg (mul_nonneg hL (abs_nonneg _)) he)
      _ = _ := by ring
  have hz' : |Z| ≤ C*|k 3| * (M.profiles.cost a.2.1 hi.2.2.1).rate t := by
    calc
      |Z| = k 0*|k 3| * |M.diff v - M.diff (reset v)| := by
        simp only [Z,abs_mul,abs_of_nonneg hL]
      _ ≤ k 0*|k 3| * (C*‖v.2.1‖) := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hL (abs_nonneg _))
      _ = C*|k 3| * (k 0*‖v.2.1‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (M.profiles.cost_controls _ _ _) (mul_nonneg hC (abs_nonneg _))
  change |-(k 4 * M.damp v)*z + X + Y + Z + (k 4*M.damp v)*z| ≤ _
  rw [show -(k 4 * M.damp v)*z + X + Y + Z + (k 4*M.damp v)*z = X+Y+Z by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) hz')
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
theorem majorizes (h : M.Regular K ρ r) (hC : 0 ≤ C) (hb : M.Bounded K ρ r C)
    (hi : Input K ρ a) :
    Majorizes (fun u => M.field (a,u)) r (M.cost a hi.2.2.1 C hC) (Cost.const 0 le_rfl) := by
  intro t ht s hs
  have hm (z : ℝ) (hz : |z| ≤ r) :
      0 ≤ (a.2.2 4*M.damp (M.tensor a (t,z)))*s :=
    mul_nonneg (mul_nonneg hi.2.2.2 (h.2.2.2.2 _ (M.tensor_mem hi ⟨ht,abs_le.mp hz⟩))) hs.1
  have hp : |s| ≤ r := by simpa [abs_of_nonneg hs.1] using hs.2
  have hn : |-s| ≤ r := by rwa [abs_neg]
  have h₁ := (abs_le.mp (M.forcing hC hb hi ht hp)).2
  have h₂ := (abs_le.mp (M.forcing hC hb hi ht hn)).1
  simp only [Cost.const,zero_mul,add_zero]
  constructor <;> linarith [hm s hp,hm (-s) hn]
theorem solve [CompleteSpace P] (hc : IsCompact K) (hr : 0 < r) (h : M.Regular K ρ r) :
    ∃ C > 0, ∀ (a : Args P n) (u : ℝ), Input K ρ a → |u|+C*M.mass a < r →
      (a,u) ∈ valid M.field ∧ (∀ t ∈ Time, |solution M.field (a,u) t| < r) ∧
        AnalyticAt ℝ (endpoint M.field) (a,u) := by
  obtain ⟨C,hC,hb⟩ := M.bound hc h
  refine ⟨C,hC,fun a u hi hs => ?_⟩
  have hs' : (|u|+(M.cost a hi.2.2.1 C hC.le).primitive 1) *
      Real.exp ((Cost.const 0 le_rfl).primitive 1) < r := by
    simp only [Cost.const,zero_mul,Real.exp_zero,mul_one]
    exact (add_le_add le_rfl (M.cost_bound a hi.2.2.1 C hC.le)).trans_lt hs
  obtain ⟨h₁,h₂⟩ := controlled (p := (a,u)) hr (fun _ hv => M.analytic_field h hi hv)
    (M.majorizes h hC.le hb hi) hs'
  exact ⟨h₁,h₂,analytic_endpoint h₁⟩
end
end Hilbert16.Interior.Model
end -- module Hilbert16.Interior.Estimates
section -- module Hilbert16.Interior.Domain
namespace Hilbert16.Interior
open Dulac Filter Set Function
open scoped Topology
noncomputable section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
public def window (D : Domain P) (f : P → ℝ) (hf : ∀ p, AnalyticAt ℝ f p) (r : ℝ) : Domain P :=
  D.restrict (fun x => r^2-(f x)^2) (fun x _ => analyticAt_const.sub ((hf x).fun_pow 2))
theorem mem_window (D : Domain P) (f : P → ℝ) (hf : ∀ p, AnalyticAt ℝ f p)
    {r : ℝ} (hr : 0 ≤ r) (x : P) :
    x ∈ (window D f hf r).U ↔ x ∈ D.U ∧ |f x| < r := by
  change (x ∈ D.U ∧ 0 < r^2-(f x)^2) ↔ _
  rw [sub_pos,← sq_abs (f x),sq_lt_sq₀ (abs_nonneg _) hr]
public def ampBox (δ : ℝ) : Domain (Amplitudes n) :=
  Domain.all fun i : Fin n => window Domain.whole (fun a => a i)
    (fun _ => analyticAt_pi_iff.mp analyticAt_id i) δ
theorem mem_ampBox {δ : ℝ} (hδ : 0 < δ) (a : Amplitudes n) :
    a ∈ (ampBox δ).U ↔ ‖a‖ < δ := by
  rw [ampBox,Domain.mem_all,pi_norm_lt_iff hδ]
  simp only [mem_window _ _ _ hδ.le,Domain.whole,mem_univ,true_and,Real.norm_eq_abs]
public def both (D E : Domain P) := Domain.all (fun b : Bool => if b then D else E)
theorem mem_both (D E : Domain P) (p : P) : p ∈ (both D E).U ↔ p ∈ D.U ∧ p ∈ E.U := by
  rw [both,Domain.mem_all]
  exact ⟨fun h => ⟨h true,h false⟩,fun h b => by cases b; exact h.2; exact h.1⟩
namespace Model
public abbrev Point (P : Type) (n : ℕ) := Args P n × ℝ
public def slots (i : Fin 5) (p : Point P n) := p.1.2.2 i
theorem analytic_slots (i : Fin 5) (x : Point P n) : AnalyticAt ℝ (slots i) x :=
  analyticAt_pi_iff.mp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)) i
public def domain (D : Domain P) (δ : ℝ) : Domain (Point P n) :=
  let F : Domain (Point P n) := both
    (D.pull (fun p => p.1.1) (fun _ => analyticAt_fst.comp analyticAt_fst))
    ((ampBox δ).pull (fun p => p.1.2.1)
      (fun _ => analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)))
  let F := F.restrict (slots 0) (fun x _ => analytic_slots _ x)
  let F := F.restrict (slots 4) (fun x _ => analytic_slots _ x)
  let F := window F (slots 3) (analytic_slots 3) 2
  let F := window F (slots 1) (analytic_slots 1) δ
  let F := window F (slots 2) (analytic_slots 2) δ
  window F Prod.snd (fun _ => analyticAt_snd) δ
theorem mem_domain (D : Domain P) {δ : ℝ} (hδ : 0 < δ) (p : Point P n) :
    p ∈ (domain D δ).U ↔ p.1.1 ∈ D.U ∧ ‖p.1.2.1‖ < δ ∧
      0 < slots 0 p ∧ 0 < slots 4 p ∧ |slots 3 p| < 2 ∧
      |slots 1 p| < δ ∧ |slots 2 p| < δ ∧ |p.2| < δ := by
  unfold domain
  simp only [mem_window _ _ _ hδ.le,mem_window _ _ _ (show (0:ℝ) ≤ 2 by norm_num),
    Domain.restrict,mem_inter_iff,mem_preimage,mem_Ioi,mem_both,Domain.pull,mem_ampBox hδ,and_assoc]
public def corner (K : Set P) (δ : ℝ) : Set (Point P n) :=
  {p | p.1.1 ∈ K ∧ ‖p.1.2.1‖ ≤ δ ∧ 0 ≤ slots 0 p ∧ 0 ≤ slots 4 p ∧ |slots 3 p| ≤ 2 ∧
    |slots 1 p| ≤ δ ∧ |slots 2 p| ≤ δ ∧ |p.2| ≤ δ}
theorem domain_sub {K : Set P} (D : Domain P) (h : D.U ⊆ K) {δ : ℝ} (hδ : 0 < δ) :
    (domain (n := n) D δ).U ⊆ corner K δ := by
  intro x hx
  obtain ⟨hK,ha,hL,hW,hc,hb,hB,hu⟩ := (mem_domain D hδ x).mp hx
  exact ⟨h hK,ha.le,hL.le,hW.le,hc.le,hb.le,hB.le,hu.le⟩
variable (M : Model P n)
public def weight := 1 + 1/M.lam + 2*∑ i, 1/M.profiles.r i
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem weight_pos : 0 < M.weight := by
  have h : 0 ≤ ∑ i, 1/M.profiles.r i :=
    Finset.sum_nonneg fun i _ => (one_div_pos.mpr (M.profiles.positive i)).le
  unfold weight
  linarith [one_div_pos.mpr M.pos]
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem mass_le {K : Set P} {δ : ℝ} {p : Point P n} (hp : p ∈ corner K δ) :
    M.mass p.1 ≤ δ*M.weight := by
  obtain ⟨_,ha,hL,_,hc,hb,hB,_⟩ := hp
  have hδ : 0 ≤ δ := (norm_nonneg _).trans ha
  have h₁ : 0 ≤ M.profiles.mass p.1.2.1 :=
    Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (M.profiles.positive i).le
  have h₂ : M.profiles.mass p.1.2.1 ≤ δ*∑ i, 1/M.profiles.r i := by
    rw [Profile.mass,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ i).trans ha)
      (one_div_pos.mpr (M.profiles.positive i)).le
  have h₃ := mul_le_mul hB (min_le_right (slots 0 p) (1/M.lam))
    (le_min hL (one_div_pos.mpr M.pos).le) hδ
  have h₄ := mul_le_mul hc h₂ h₁ (show (0:ℝ) ≤ 2 by norm_num)
  exact (add_le_add (add_le_add hb h₃) h₄).trans_eq (by unfold weight; ring)
theorem box [CompleteSpace P] {K : Set P} {ρ r : ℝ} (hc : IsCompact K)
    (hρ : 0 < ρ) (hr : 0 < r) (h : M.Regular K ρ r) :
    ∃ δ > 0, δ ≤ ρ ∧ ∀ p ∈ corner K δ,
      p ∈ valid M.field ∧ (∀ t ∈ Time, |solution M.field p t| < r) ∧
        AnalyticAt ℝ (endpoint M.field) p := by
  obtain ⟨C,hC,hs⟩ := M.solve hc hr h
  have hd : 0 < 1 + C*M.weight := add_pos zero_lt_one (mul_pos hC M.weight_pos)
  let δ := min ρ ((r/2)/(1+C*M.weight))
  have he : δ*(1+C*M.weight) ≤ r/2 := (le_div_iff₀ hd).mp (min_le_right _ _)
  refine ⟨δ,lt_min hρ (div_pos (half_pos hr) hd),min_le_left _ _,fun p hp => ?_⟩
  have hm := M.mass_le hp
  obtain ⟨hK,ha,hL,hW,_,_,_,hu⟩ := hp
  apply hs p.1 p.2 ⟨hK,ha.trans (min_le_left _ _),hL,hW⟩
  linarith [mul_le_mul_of_nonneg_left hm hC.le]
end Model
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Domain
section -- module Hilbert16.Interior.Trace
namespace Hilbert16.Interior
open Dulac Filter Set Function
open scoped Topology
noncomputable section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
public structure Change (F : P × Plane → ℝ) (p : P × ℝ) (V : Plane → Plane) (U : Set Plane)
    (x y : Plane) (out : ℝ) where
  clock : Plane → ℝ
  state : Plane → ℝ
  speed : Plane → ℝ
  init : clock x = 0
  stop : clock y = 1
  input : state x = p.2
  output : state y = out
  av : AnalyticOnNhd ℝ V U
  ac : AnalyticOnNhd ℝ clock U
  aspeed : AnalyticOnNhd ℝ speed U
  ast : DifferentiableOn ℝ state U
  increasing : ∀ q ∈ U, 0 ≤ speed q
  velocity : ∀ q ∈ U, fderiv ℝ clock q (V q) = speed q
  equation : ∀ q ∈ U, clock q ∈ Time →
    fderiv ℝ state q (V q) = F (p.1,clock q,state q) * speed q ∧
    AnalyticAt ℝ F (p.1,clock q,state q)
variable {F : P × Plane → ℝ} {p : P × ℝ} {V : Plane → Plane} {U : Set Plane}
  {x y : Plane} {out : ℝ}
/-- Comparison on a prefix of a normalized physical passage. -/
theorem trace_prefix {γ : ℝ → Plane} {T : ℝ} {speed clock : Plane → ℝ} {u : ℝ → ℝ}
    (hp : p ∈ valid F) (av : AnalyticOnNhd ℝ V U) (ac : AnalyticOnNhd ℝ clock U)
    (aspeed : AnalyticOnNhd ℝ speed U) (h₀ : clock (γ 0) = 0) (hu₀ : u 0 = p.2)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt γ (V (γ t)) t ∧ γ t ∈ U)
    (hc : ∀ t ∈ Icc 0 T, HasDerivAt (clock ∘ γ) (speed (γ t)) t)
    (hi : ∀ t ∈ Icc 0 T, clock (γ t) ∈ Time)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (F (p.1,clock (γ t),u t)*speed (γ t)) t ∧
      AnalyticAt ℝ F (p.1,clock (γ t),u t)) :
    ∀ t ∈ Icc 0 T, u t = solution F p (clock (γ t)) := by
  let c := clock ∘ γ
  let z := solution F p
  have hz : Solves F p z := solves hp
  let H := fun w : Plane × ℝ => (V w.1,F (p.1,clock w.1,w.2)*speed w.1)
  let G := fun v : ℝ × (Plane × ℝ) => H v.2
  have hG (q : Plane) (s : ℝ) (hq : q ∈ U) (ha : AnalyticAt ℝ F (p.1,clock q,s)) :
      AnalyticAt ℝ G (0,q,s) := by
    have hh : AnalyticAt ℝ H (q,s) :=
      ((av q hq).comp_of_eq analyticAt_fst rfl).prod
        ((ha.comp_of_eq (analyticAt_const.prod
          (((ac q hq).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd)) rfl).mul
            ((aspeed q hq).comp_of_eq analyticAt_fst rfl))
    exact hh.comp_of_eq analyticAt_snd rfl
  have ha (t) (ht : t ∈ Icc 0 T) : GermFlow.Solution G 0 (fun t => (γ t,u t)) t :=
    ⟨(h t ht).1.prodMk (hu t ht).1,hG _ _ (h t ht).2 (hu t ht).2⟩
  have hb (t) (ht : t ∈ Icc 0 T) : GermFlow.Solution G 0 (fun t => (γ t,z (c t))) t := by
    obtain ⟨hd,hu⟩ := h t ht
    obtain ⟨hE,hF⟩ := hz.2 _ (hi t ht)
    exact ⟨hd.prodMk (hE.comp t (hc t ht)),hG _ _ hu hF⟩
  have hinit : (γ 0,u 0) = (γ 0,z (c 0)) := by rw [show c 0 = 0 from h₀,hz.1,hu₀]
  exact fun _ ht => congrArg Prod.snd (GermFlow.Solution.unique ha hb hinit ht)
theorem Change.trace (D : Change F p V U x y out) (ho : IsOpen U) (hp : p ∈ valid F)
    {γ : ℝ → Plane} {T : ℝ} (hT : 0 ≤ T) (hx : γ 0 = x) (hy : γ T = y)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt γ (V (γ t)) t ∧ γ t ∈ U) :
    ∀ t ∈ Icc 0 T, D.state (γ t) = solution F p (D.clock (γ t)) := by
  let c := D.clock ∘ γ
  have hc (t) (ht : t ∈ Icc 0 T) : HasDerivAt c (D.speed (γ t)) t := by
    have hd := (D.ac _ (h t ht).2).differentiableAt.hasFDerivAt.comp_hasDerivAt t (h t ht).1
    rwa [D.velocity _ (h t ht).2] at hd
  have hm : MonotoneOn c (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hc t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hc t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => (hc t (interior_subset ht)).deriv.symm ▸ D.increasing _ (h t (interior_subset ht)).2)
  have h₀ : c 0 = 0 := by simp [c,hx,D.init]
  have h₁ : c T = 1 := by simp [c,hy,D.stop]
  have hi (t) (ht : t ∈ Icc 0 T) : c t ∈ Time :=
    ⟨h₀ ▸ hm (left_mem_Icc.mpr hT) ht ht.1,h₁ ▸ hm ht (right_mem_Icc.mpr hT) ht.2⟩
  refine trace_prefix (u := D.state ∘ γ) hp D.av D.ac D.aspeed h₀ (by simp [hx,D.input]) h hc hi ?_
  intro t ht
  obtain ⟨hd,hu⟩ := h t ht
  obtain ⟨hE,hF⟩ := D.equation _ hu (hi t ht)
  have hv := (D.ast.differentiableAt (ho.mem_nhds hu)).hasFDerivAt.comp_hasDerivAt t hd
  rw [hE] at hv
  exact ⟨hv,hF⟩
theorem Change.exact_match (D : Change F p V U x y out) (ho : IsOpen U) (hp : p ∈ valid F)
    (h : Surface.Runs V U x y) : endpoint F p = out := by
  obtain ⟨T,γ,hT,hx,hy,hd⟩ := h
  have he := D.trace ho hp hT.le hx hy hd T (right_mem_Icc.mpr hT.le)
  rw [hy,D.stop,D.output] at he
  exact he.symm
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Trace
section -- module Hilbert16.Interior.Graph
namespace Hilbert16.Interior
open Dulac Filter Set Function Assembly
open scoped Topology
noncomputable section
variable (P Z Q : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
/-- Read only the slots of the common auxiliary space needed in this rule. -/
public structure Graph where
  field : Q × Plane → ℝ
  dom : Domain (Q × ℝ)
  solves : dom.U ⊆ valid field
  base : Domain (P × Ends)
  value : P × Ends → Z
  read : Z →L[ℝ] Q × ℝ
  out : P × Ends → ℝ
  analytic_value : AnalyticOnNhd ℝ value base.U
  analytic_out : AnalyticOnNhd ℝ out base.U
variable {P Z Q}
namespace Graph
variable (G : Graph P Z Q)
public def known (p : P × Ends × Z) := (p.1,p.2.1)
theorem analytic_known (x : P × Ends × Z) : AnalyticAt ℝ known x :=
  analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
public def domain := both (G.base.pull known analytic_known)
  (G.dom.pull (fun x : P × Ends × Z => G.read x.2.2)
    (fun _ => (G.read.analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)))
public def equation (x : P × Ends × Z) :=
  (x.2.2-G.value (known x),endpoint G.field (G.read x.2.2)-G.out (known x))
public def arg (p : P) (e : Ends) := G.read (G.value (p,e))
public def output (p : P) (e : Ends) := G.out (p,e)
public def residual (p : P) (e : Ends) := endpoint G.field (G.arg p e) - G.output p e
public def admissible (p : P) (e : Ends) := (p,e) ∈ G.base.U ∧ G.arg p e ∈ G.dom.U
variable {p : P} {e : Ends}
theorem analytic_arg (h : G.admissible p e) : AnalyticAt ℝ (G.arg p) e :=
  (G.read.analyticAt _).comp ((G.analytic_value _ h.1).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
theorem analytic_output (h : G.admissible p e) : AnalyticAt ℝ (G.output p) e :=
  (G.analytic_out _ h.1).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
theorem near_admissible (h : G.admissible p e) : ∀ᶠ b in 𝓝 e, G.admissible p b :=
  ((continuousAt_const.prodMk continuousAt_id).eventually (G.base.isOpen.mem_nhds h.1)).and
    ((G.analytic_arg h).continuousAt.eventually (G.dom.isOpen.mem_nhds h.2))
variable [CompleteSpace Q]
public def rule : Rule P Z where
  dom := G.domain
  f := G.equation
  analytic x hx := by
    obtain ⟨h,h'⟩ := (mem_both _ _ _).mp hx
    have he : AnalyticAt ℝ (endpoint G.field) (G.read x.2.2) := analytic_endpoint (G.solves h')
    have hz : AnalyticAt ℝ (fun q : P × Ends × Z => q.2.2) x := analyticAt_snd.comp analyticAt_snd
    exact (hz.sub ((G.analytic_value _ h).comp (analytic_known x))).prod
      ((he.comp_of_eq ((G.read.analyticAt _).comp hz) rfl).sub ((G.analytic_out _ h).comp (analytic_known x)))
theorem regular (h : G.admissible p e) (v : Ends)
    (hz : fderiv ℝ (G.arg p) e v = 0) (ho : fderiv ℝ (G.output p) e v ≠ 0) :
    AnalyticAt ℝ (G.residual p) e ∧ fderiv ℝ (G.residual p) e ≠ 0 := by
  have ht := analytic_endpoint (G.solves h.2)
  have ha := G.analytic_arg h
  have hb := G.analytic_output h
  refine ⟨(ht.comp ha).sub hb,fun he => ho ?_⟩
  have hd := ((ht.differentiableAt.hasFDerivAt.comp _ ha.differentiableAt.hasFDerivAt).sub
    hb.differentiableAt.hasFDerivAt).fderiv
  change fderiv ℝ (G.residual p) e = _ at hd
  rw [he] at hd
  simpa [hz] using DFunLike.congr_fun hd.symm v
theorem physical_of_match {V : Plane → Plane} {U : Set Plane}
    (h : G.admissible p e) (v : Ends)
    (hv : fderiv ℝ (G.arg p) e v = 0) (ho : fderiv ℝ (G.output p) e v ≠ 0)
    (hu : IsOpen U) (hrun : Surface.Runs V U e.1 e.2)
    (hmatch : ∀ᶠ b in 𝓝 e, G.admissible p b → Surface.Runs V U b.1 b.2 → G.residual p b = 0) :
    Nonempty (Physical G.rule p V e (G.value (p,e))) := by
  let u := G.value (p,e)
  obtain ⟨ha,hd⟩ := G.regular h v hv ho
  refine ⟨⟨(mem_both _ _ _).mpr h,sub_self u,?_,U,hu,hrun,G.residual p,ha,hd,?_,?_⟩⟩
  · change Surjective (fderiv ℝ (fun a => a - u) u)
    have he : fderiv ℝ (fun a => a - u) u = ContinuousLinearMap.id ℝ _ :=
      ((hasFDerivAt_id (𝕜 := ℝ) u).sub_const u).fderiv
    rw [he]
    exact surjective_id
  · apply Eventually.of_forall
    intro y hy
    have he : y.2 = G.value (p,y.1) := sub_eq_zero.mp hy
    change endpoint G.field (G.read y.2) - G.out (p,y.1) = _
    rw [he]
    rfl
  filter_upwards [G.near_admissible h,hmatch] with b hb hc
  exact hc hb
theorem physical {V : Plane → Plane} {U : Set Plane}
    (h : G.admissible p e) (v : Ends)
    (hv : fderiv ℝ (G.arg p) e v = 0) (ho : fderiv ℝ (G.output p) e v ≠ 0)
    (hu : IsOpen U) (hrun : Surface.Runs V U e.1 e.2)
    (hchange : ∀ᶠ b in 𝓝 e, Surface.Runs V U b.1 b.2 →
      Nonempty (Change G.field (G.arg p b) V U b.1 b.2 (G.output p b))) :
    Nonempty (Physical G.rule p V e (G.value (p,e))) := by
  apply G.physical_of_match h v hv ho hu hrun
  filter_upwards [hchange] with b hc hb hR
  obtain ⟨D⟩ := hc hR
  exact sub_eq_zero.mpr (D.exact_match hu (G.solves hb.2) hR)
end Graph
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Graph
section -- module Hilbert16.Interior.Frame
namespace Hilbert16.Interior
open Dulac Filter Set Function Assembly
open scoped Topology
noncomputable section
variable (P Q Z : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
public structure Slots where
  put : Q × ℝ →L[ℝ] Z
  get : Z →L[ℝ] Q × ℝ
  undo : LeftInverse get put
public structure Frame where
  region : Domain (P × Plane)
  t : P × Plane → ℝ
  z : P × Plane → ℝ
  analytic_t : AnalyticOnNhd ℝ t region.U
  analytic_z : AnalyticOnNhd ℝ z region.U
variable {P Q Z}
namespace Frame
variable (D : Frame P)
public def time (p : P) (q : Plane) := D.t (p,q)
public def state (p : P) (q : Plane) := D.z (p,q)
public def times (w : P × Ends) : P × Plane := (w.1,D.time w.1 w.2.1,D.time w.1 w.2.2)
public def start (w : P × Ends) := (w.1,w.2.1)
public def finish (w : P × Ends) := (w.1,w.2.2)
theorem analytic_start (w : P × Ends) : AnalyticAt ℝ start w :=
  analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
theorem analytic_finish (w : P × Ends) : AnalyticAt ℝ finish w :=
  analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)
public def pair := both (D.region.pull start analytic_start) (D.region.pull finish analytic_finish)
theorem mem_pair (w : P × Ends) : w ∈ D.pair.U ↔ start w ∈ D.region.U ∧ finish w ∈ D.region.U :=
  mem_both _ _ _
theorem analytic_times : AnalyticOnNhd ℝ D.times D.pair.U := by
  intro w hw
  obtain ⟨hx,hy⟩ := (D.mem_pair w).mp hw
  exact analyticAt_fst.prod (((D.analytic_t _ hx).comp (analytic_start w)).prod
    ((D.analytic_t _ hy).comp (analytic_finish w)))
public def length (p : P) (e : Ends) := D.time p e.2 - D.time p e.1
public def base := D.pair.restrict (fun w => D.length w.1 w.2) (fun w hw =>
  (analyticAt_snd.comp (analyticAt_snd.comp (D.analytic_times w hw))).sub
    (analyticAt_fst.comp (analyticAt_snd.comp (D.analytic_times w hw))))
theorem mem_base (p : P) (e : Ends) : (p,e) ∈ D.base.U ↔
    (p,e.1) ∈ D.region.U ∧ (p,e.2) ∈ D.region.U ∧ 0 < D.length p e := by
  change ((p,e) ∈ D.pair.U ∧ 0 < D.length p e) ↔ _
  rw [mem_pair,and_assoc]
  rfl
public def speed (p : P) (V : Plane → Plane) (q : Plane) := fderiv ℝ (D.time p) q (V q)
public structure Regular (p : P) (V : Plane → Plane) (U : Set Plane) : Prop where
  open_U : IsOpen U
  sub : ∀ q ∈ U, (p,q) ∈ D.region.U
  av : AnalyticOnNhd ℝ V U
  inc : ∀ q ∈ U, 0 < D.speed p V q
  transverse : ∀ q ∈ U, ∃ v, fderiv ℝ (D.time p) q v = 0 ∧ fderiv ℝ (D.state p) q v ≠ 0
variable {D} {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}
theorem Regular.time (h : D.Regular p V U) : AnalyticOnNhd ℝ (D.time p) U :=
  fun _ hx => (D.analytic_t _ (h.sub _ hx)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
theorem Regular.state (h : D.Regular p V U) : AnalyticOnNhd ℝ (D.state p) U :=
  fun _ hx => (D.analytic_z _ (h.sub _ hx)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
theorem Regular.speed (h : D.Regular p V U) : AnalyticOnNhd ℝ (D.speed p V) U :=
  fun _ hx => analytic_bilin (ContinuousLinearMap.apply ℝ ℝ) (h.av _ hx) (h.time _ hx).fderiv
theorem Regular.positive (h : D.Regular p V U) (hrun : Surface.Runs V U x y) :
    0 < D.length p (x,y) := by
  obtain ⟨T,γ,hT,rfl,rfl,hγ⟩ := hrun
  have hd (s) (hs : s ∈ Icc 0 T) : HasDerivAt (D.time p ∘ γ) (D.speed p V (γ s)) s :=
    (h.time _ (hγ s hs).2).differentiableAt.hasFDerivAt.comp_hasDerivAt s (hγ s hs).1
  have hm : StrictMonoOn (D.time p ∘ γ) (Icc 0 T) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).deriv.symm ▸ h.inc _ (hγ s (interior_subset hs)).2)
  exact sub_pos.mpr (hm (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT)
theorem Regular.base (h : D.Regular p V U) (hrun : Surface.Runs V U x y) : (p,x,y) ∈ D.base.U :=
  (D.mem_base _ _).mpr ⟨h.sub _ hrun.start,h.sub _ hrun.stop,h.positive hrun⟩
variable (D)
public def clock (p : P) (e : Ends) (q : Plane) := (D.time p q - D.time p e.1) / D.length p e
public def args (g : P × Plane → Q) (w : P × Ends) := (g (D.times w),D.z (start w))
public structure Transfer (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  coeff : P × Plane → Q
  analytic_coeff : ∀ w ∈ D.base.U, AnalyticAt ℝ coeff (D.times w)
  F : Q × Plane → ℝ
  dom : Domain (Q × ℝ)
  solves : dom.U ⊆ valid F
variable {D}
public def Transfer.graph (R : D.Transfer Q) (S : Slots Q Z) : Graph P Z Q where
  field := R.F
  dom := R.dom
  solves := R.solves
  base := D.base
  value w := S.put (D.args R.coeff w)
  read := S.get
  out w := D.z (finish w)
  analytic_value w hw := (S.put.analyticAt _).comp
    (((R.analytic_coeff w hw).comp (D.analytic_times _ hw.1)).prod
      ((D.analytic_z _ ((D.mem_pair _).mp hw.1).1).comp (analytic_start w)))
  analytic_out w hw := (D.analytic_z _ ((D.mem_pair _).mp hw.1).2).comp (analytic_finish w)
theorem Transfer.arg_eq (R : D.Transfer Q) (S : Slots Q Z) (p : P) (e : Ends) :
    (R.graph S).arg p e = D.args R.coeff (p,e) := S.undo _
end Frame
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Frame
section -- module Hilbert16.Interior.Passage
namespace Hilbert16.Interior.Frame.Transfer
open Dulac Filter Set Function Assembly
open scoped Topology
noncomputable section
variable {P Q Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {D : Frame P} (R : D.Transfer Q) (S : Slots Q Z)
public def Consistent (p : P) (V : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ x y, Surface.Runs V U x y → D.args R.coeff (p,x,y) ∈ R.dom.U →
    ∀ q ∈ U, D.clock p (x,y) q ∈ Time →
      let a := (R.coeff (D.times (p,x,y)),D.clock p (x,y) q,D.state p q)
      D.length p (x,y) * fderiv ℝ (D.state p) q (V q) = R.F a * D.speed p V q ∧ AnalyticAt ℝ R.F a
variable {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}
theorem change (h : D.Regular p V U) (hc : R.Consistent p V U) (hr : Surface.Runs V U x y)
    (ha : D.args R.coeff (p,x,y) ∈ R.dom.U) :
    Nonempty (Change R.F (D.args R.coeff (p,x,y)) V U x y (D.state p y)) := by
  let L := D.length p (x,y)
  have hL : 0 < L := h.positive hr
  refine ⟨⟨D.clock p (x,y),D.state p,fun q => D.speed p V q/L,
    by simp [clock],div_self hL.ne',rfl,rfl,h.av,?_,?_,h.state.differentiableOn,
    fun q hq => (div_pos (h.inc q hq) hL).le,?_,?_⟩⟩
  · exact fun q hq => ((h.time q hq).sub analyticAt_const).div analyticAt_const hL.ne'
  · exact fun q hq => (h.speed q hq).div analyticAt_const hL.ne'
  · intro q hq
    have hd := (((h.time q hq).differentiableAt.hasFDerivAt.sub_const (D.time p x)).mul_const L⁻¹).fderiv
    change fderiv ℝ (fun w => (D.time p w-D.time p x)/L) q (V q) = _
    simp only [div_eq_mul_inv]
    rw [hd]
    simp [speed,mul_comm]
  intro q hq ht
  obtain ⟨he,hf⟩ := hc x y hr ha q hq ht
  refine ⟨?_,hf⟩
  change _ = R.F (R.coeff _,_,_) * (D.speed p V q / L)
  rw [← mul_div_assoc,eq_div_iff hL.ne',mul_comm]
  exact he
theorem transverse (h : D.Regular p V U) (hr : Surface.Runs V U x y) :
    ∃ v : Plane, fderiv ℝ ((R.graph S).arg p) (x,y) (0,v) = 0 ∧
      fderiv ℝ ((R.graph S).output p) (x,y) (0,v) ≠ 0 := by
  obtain ⟨v,ht,hz⟩ := h.transverse _ hr.stop
  let i := ContinuousLinearMap.fst ℝ Plane Plane
  let j := ContinuousLinearMap.snd ℝ Plane Plane
  have h₁ := (h.time x hr.start).differentiableAt.hasFDerivAt.comp (x,y) i.hasFDerivAt
  have h₂ := (h.time y hr.stop).differentiableAt.hasFDerivAt.comp (x,y) j.hasFDerivAt
  have z₁ := (h.state x hr.start).differentiableAt.hasFDerivAt.comp (x,y) i.hasFDerivAt
  have z₂ := (h.state y hr.stop).differentiableAt.hasFDerivAt.comp (x,y) j.hasFDerivAt
  have k := (hasFDerivAt_const (𝕜 := ℝ) p (x,y)).prodMk (h₁.prodMk h₂)
  have g := (R.analytic_coeff _ (h.base hr)).differentiableAt.hasFDerivAt.comp (x,y) k
  have he := (g.prodMk z₁).fderiv
  change fderiv ℝ (fun b => D.args R.coeff (p,b)) (x,y) = _ at he
  refine ⟨v,?_,?_⟩
  · rw [show (R.graph S).arg p = _ from funext (R.arg_eq S p),he]
    simp [i,j,ht,Prod.mk_zero_zero]
  change fderiv ℝ (D.state p ∘ j) (x,y) (0,v) ≠ 0
  rw [z₂.fderiv]
  exact hz
theorem physical [CompleteSpace Q] (h : D.Regular p V U)
    (hc : R.Consistent p V U) (hr : Surface.Runs V U x y)
    (ha : D.args R.coeff (p,x,y) ∈ R.dom.U) :
    Nonempty (Physical (R.graph S).rule p V (x,y) (S.put (D.args R.coeff (p,x,y)))) := by
  have hh : (R.graph S).admissible p (x,y) := ⟨h.base hr,by rwa [R.arg_eq]⟩
  obtain ⟨v,hv,ho⟩ := R.transverse S h hr
  apply (R.graph S).physical hh (0,v) hv ho h.open_U hr
  filter_upwards [(R.graph S).near_admissible hh] with e he hm
  have he' := he.2
  rw [R.arg_eq] at he' ⊢
  exact R.change h hc hm he'
end
end Hilbert16.Interior.Frame.Transfer
end -- module Hilbert16.Interior.Passage
section -- module Hilbert16.Interior.Confinement
namespace Hilbert16.Interior
open Dulac Set Filter Function Assembly
open scoped Topology
noncomputable section
theorem no_escape {u z : ℝ → ℝ} {T R : ℝ} (hT : 0 ≤ T)
    (hu : ContinuousOn u (Icc 0 T)) (hz : ∀ t ∈ Icc 0 T, |z t| < R) (hi : u 0 = z 0)
    (he : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, |u s| ≤ R) → u t = z t) : EqOn u z (Icc 0 T) := by
  have h₀ : |u 0| < R := hi ▸ hz 0 (left_mem_Icc.mpr hT)
  let S := Icc 0 T ∩ (fun s => |u s|) ⁻¹' {R}
  have hk : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hu.abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hit (t : ℝ) (ht : t ∈ Icc 0 T) (hg : R ≤ |u t|) : ∃ v ∈ S, v ≤ t := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc ht.1 (hu.abs.mono hsub) ⟨h₀.le,hg⟩
    exact ⟨v,⟨hsub hv,hv'⟩,hv.2⟩
  have hn : ¬ S.Nonempty := by
    intro h
    obtain ⟨v,⟨hv,heq⟩,hm⟩ := hk.exists_isLeast h
    change |u v| = R at heq
    have hd (s) (hs : s ∈ Icc 0 v) : |u s| ≤ R := by
      rcases hs.2.eq_or_lt with rfl | hlt
      · exact heq.le
      by_contra! hg
      obtain ⟨w,hw,hws⟩ := hit s ⟨hs.1,hs.2.trans hv.2⟩ hg.le
      exact (hws.trans_lt hlt).not_ge (hm hw)
    rw [he _ hv hd] at heq
    exact (hz _ hv).ne heq
  intro t ht
  apply he t ht
  intro s hs
  by_contra! hg
  obtain ⟨v,hv,_⟩ := hit s ⟨hs.1,hs.2.trans ht.2⟩ hg.le
  exact hn ⟨v,hv⟩
namespace Frame
variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {D : Frame P} {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}
  {F : Q × Plane → ℝ} {q : Q} {R : ℝ}
theorem Regular.exact_bounded (h : D.Regular p V U) (hr : Surface.Runs V U x y)
    (hv : (q,D.state p x) ∈ valid F)
    (hb : ∀ t ∈ Time, |solution F (q,D.state p x) t| < R)
    (he : ∀ u ∈ U, D.clock p (x,y) u ∈ Time → |D.state p u| ≤ R →
      let a := (q,D.clock p (x,y) u,D.state p u)
      D.length p (x,y) * fderiv ℝ (D.state p) u (V u) = F a * D.speed p V u ∧ AnalyticAt ℝ F a) :
    endpoint F (q,D.state p x) = D.state p y := by
  let L := D.length p (x,y)
  have hL : 0 < L := h.positive hr
  let k := D.clock p (x,y)
  let v := fun u => D.speed p V u/L
  have hk : AnalyticOnNhd ℝ k U := fun u hu => ((h.time u hu).sub analyticAt_const).div analyticAt_const hL.ne'
  have hvel : AnalyticOnNhd ℝ v U := fun u hu => (h.speed u hu).div analyticAt_const hL.ne'
  obtain ⟨T,γ,hT,hx,hy,hγ⟩ := hr
  let c := k ∘ γ
  let u := D.state p ∘ γ
  have h₀ : c 0 = 0 := by simp [c,k,clock,hx]
  have h₁ : c T = 1 := by
    change (D.time p (γ T)-D.time p x)/L = 1
    rw [hy]
    exact div_self hL.ne'
  have hd (t) (ht : t ∈ Icc 0 T) : HasDerivAt c (v (γ t)) t := by
    have hp := (h.time _ (hγ _ ht).2).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hγ _ ht).1
    exact (hp.sub_const (D.time p x)).div_const L
  have hs (t) (ht : t ∈ Icc 0 T) : HasDerivAt u (fderiv ℝ (D.state p) (γ t) (V (γ t))) t :=
    (h.state _ (hγ _ ht).2).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hγ _ ht).1
  have hm : StrictMonoOn c (Icc 0 T) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).deriv.symm ▸ div_pos (h.inc _ (hγ t (interior_subset ht)).2) hL)
  have hi (t) (ht : t ∈ Icc 0 T) : c t ∈ Time :=
    ⟨h₀ ▸ hm.monotoneOn (left_mem_Icc.mpr hT.le) ht ht.1,
      h₁ ▸ hm.monotoneOn ht (right_mem_Icc.mpr hT.le) ht.2⟩
  have hi' : u 0 = D.state p x := by simp [u,hx]
  have hz : EqOn u (solution F (q,D.state p x) ∘ c) (Icc 0 T) := by
    refine no_escape hT.le (fun t ht => (hs t ht).continuousAt.continuousWithinAt)
      (fun _ ht => hb _ (hi _ ht)) (by simp [hi',h₀,(solves hv).1]) ?_
    intro t ht ht'
    have hh : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    refine trace_prefix hv h.av hk hvel h₀ hi' (fun s hs => hγ s (hh hs)) (fun s ht => hd s (hh ht))
      (fun s hs => hi s (hh hs)) ?_ t (right_mem_Icc.mpr ht.1)
    intro s hs'
    obtain ⟨hE,hF⟩ := he _ (hγ s (hh hs')).2 (hi s (hh hs')) (ht' s hs')
    refine ⟨(hs s (hh hs')).congr_deriv ?_,hF⟩
    unfold v
    rw [← mul_div_assoc,eq_div_iff hL.ne',mul_comm]
    exact hE
  simpa [endpoint,u,hy,h₁] using (hz (right_mem_Icc.mpr hT.le)).symm
end Frame
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Confinement
section -- module Hilbert16.Interior.Anchored
namespace Hilbert16.Interior
open Dulac Filter Set Function Assembly
open scoped Topology
noncomputable section
variable {P Q Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
public def anchor (w : P × Ends) := ((w.1,w.2.1),w.2)
theorem analytic_anchor (w : P × Ends) : AnalyticAt ℝ anchor w :=
  (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod analyticAt_snd
public def Graph.anchored (G : Graph (P × Plane) Z Q) : Graph P Z Q where
  field := G.field
  dom := G.dom
  solves := G.solves
  base := G.base.pull anchor analytic_anchor
  value := G.value ∘ anchor
  read := G.read
  out := G.out ∘ anchor
  analytic_value w h := (G.analytic_value _ h).comp (analytic_anchor w)
  analytic_out w h := (G.analytic_out _ h).comp (analytic_anchor w)
variable {p : P} {x y : Plane}
theorem derivative_anchored {f : (P × Plane) × Ends → Q} (ha : AnalyticAt ℝ f ((p,x),x,y)) (v : Plane) :
    fderiv ℝ (fun e : Ends => f ((p,e.1),e)) (x,y) (0,v) =
      fderiv ℝ (fun e : Ends => f ((p,x),e)) (x,y) (0,v) := by
  have h := ha.differentiableAt.hasFDerivAt
  have hi := hasFDerivAt_id (𝕜 := ℝ) (x,y)
  have hu := ((hasFDerivAt_const (𝕜 := ℝ) p (x,y)).prodMk hi.fst).prodMk hi
  have hv := (hasFDerivAt_const (𝕜 := ℝ) (p,x) (x,y)).prodMk hi
  have h₁ := (h.comp (f := fun e : Ends => ((p,e.1),e)) (x,y) hu).fderiv
  have h₂ := (h.comp (x,y) hv).fderiv
  change fderiv ℝ (fun e : Ends => f ((p,e.1),e)) (x,y) = _ at h₁
  change fderiv ℝ (fun e : Ends => f ((p,x),e)) (x,y) = _ at h₂
  rw [h₁,h₂]
  rfl
namespace Frame.Transfer
variable {D : Frame (P × Plane)} (A : D.Transfer Q) (S : Slots Q Z)
  {V : Plane → Plane} {U : Set Plane}
public def Matches (p : P) (V : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ x y, Surface.Runs V U x y → D.args A.coeff ((p,x),x,y) ∈ A.dom.U →
    endpoint A.F (D.args A.coeff ((p,x),x,y)) = D.state (p,x) y
theorem anchored [CompleteSpace Q] (hr : Surface.Runs V U x y) (h : D.Regular (p,x) V U)
    (he : A.Matches p V U) (ha : D.args A.coeff ((p,x),x,y) ∈ A.dom.U) :
    ∃ z, Nonempty (Physical (A.graph S).anchored.rule p V (x,y) z) := by
  let G := A.graph S
  have hh : G.admissible (p,x) (x,y) := ⟨h.base hr,by rwa [A.arg_eq]⟩
  obtain ⟨v,hv,hu⟩ := A.transverse S h hr
  have hd : AnalyticAt ℝ (fun w => G.read (G.value w)) ((p,x),x,y) :=
    (G.read.analyticAt _).comp (G.analytic_value _ hh.1)
  refine ⟨_,G.anchored.physical_of_match hh (0,v) ((derivative_anchored hd v).trans hv)
    (fun h' => hu ((derivative_anchored (G.analytic_out _ hh.1) v).symm.trans h')) h.open_U hr ?_⟩
  apply Eventually.of_forall
  rintro ⟨u,v⟩ hh hrun
  have hv : G.arg (p,u) (u,v) ∈ A.dom.U := hh.2
  change endpoint A.F (G.arg (p,u) (u,v)) - D.state (p,u) v = 0
  rw [A.arg_eq] at hv ⊢
  exact sub_eq_zero.mpr (he _ _ hrun hv)
end Frame.Transfer
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Anchored
section -- module Hilbert16.Interior.Wave
namespace Hilbert16.Interior
open Dulac Filter Set Function
open scoped Topology
noncomputable section
public def peak (e : Bool) (u : Plane) := if e then u.1 else u.2
public def rate (e : Bool) (r : ℝ) := if e then -r else r
public def wave (e : Bool) (r t : ℝ) := Real.exp (rate e r*t)
public def primitive (e : Bool) (r t : ℝ) := if r = 0 then t else wave e r t / rate e r
public def charge (r L : ℝ) := if r = 0 then L else (1-Real.exp (-(r*L)))/r
theorem wave_zero (e : Bool) (t : ℝ) : wave e 0 t = 1 := by simp [wave,rate]
theorem wave_positive (e : Bool) (r t : ℝ) : 0 < wave e r t := Real.exp_pos _
theorem wave_layer (e : Bool) (r a L s : ℝ) :
    wave e r (a+L*s) = wave e r (peak e (a,a+L)) * layer e r L s := by
  unfold wave layer
  rw [← Real.exp_add]
  congr 1
  cases e <;> simp [peak,rate,side] <;> ring
theorem analytic_wave {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}
    (e : Bool) (r : ℝ) {t : P → ℝ} (h : AnalyticAt ℝ t x) :
    AnalyticAt ℝ (fun p => wave e r (t p)) x :=
  (analyticAt_const.mul h).rexp'
theorem analytic_peak (e : Bool) (z : Plane) : AnalyticAt ℝ (peak e) z := by
  cases e
  · exact analyticAt_snd
  exact analyticAt_fst
theorem primitive_deriv (e : Bool) (r t : ℝ) :
    HasDerivAt (primitive e r) (wave e r t) t := by
  by_cases he : r = 0
  · subst r
    unfold primitive
    simpa [wave_zero] using hasDerivAt_id' t
  have hn : rate e r ≠ 0 := by cases e <;> simp [rate,he]
  have h := (((hasDerivAt_id' t).const_mul (rate e r)).exp).div_const (rate e r)
  unfold primitive
  simpa [he,wave,hn] using h
theorem primitive_sub (e : Bool) (r a b : ℝ) :
    primitive e r b - primitive e r a = wave e r (peak e (a,b)) * charge r (b-a) := by
  by_cases he : r = 0
  · simp [he,primitive,charge,wave_zero]
  have ha := wave_layer e r a (b-a) 0
  have hb := wave_layer e r a (b-a) 1
  have h : a + (b-a) = b := by ring
  simp only [primitive,charge,if_neg he]
  simp only [mul_zero,add_zero,mul_one,h] at ha hb
  cases e
  · simp only [peak,Bool.false_eq_true,↓reduceIte,layer,side,sub_zero,mul_one] at ha
    simp only [peak,rate,Bool.false_eq_true,↓reduceIte,ha]
    ring
  simp only [peak,↓reduceIte,layer,side,mul_one] at hb
  simp only [peak,rate,↓reduceIte,hb]
  ring
theorem charge_mono (r : ℝ) (hr : 0 ≤ r) : Monotone (charge r) := by
  intro a b hab
  by_cases he : r = 0
  · simpa [he,charge]
  simp only [charge,if_neg he]
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hab hr))) _) hr
theorem charge_short {r L : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) (h₁ : L ≤ 1) :
    L * Real.exp (-r) ≤ charge r L := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [charge]
  rw [charge,if_neg hr.ne',le_div_iff₀ hr]
  have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_right hr.le h₁))
  have he' := mul_le_mul_of_nonneg_left he (mul_nonneg hr.le hL)
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r*L)) (Real.exp_pos (-(r*L))).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  linarith
theorem charge_bound {r L : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) :
    min L 1 * Real.exp (-r) ≤ charge r L :=
  (charge_short hr (le_min hL zero_le_one) (min_le_right _ _)).trans
    (charge_mono r hr (min_le_left _ _))
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Wave
section -- module Hilbert16.Interior.Action
namespace Hilbert16.Interior.Frame
open Dulac Filter Set Function Assembly
open scoped Topology
noncomputable section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Frame P}
  {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}
/-- The sign of the regular scalar velocity is fixed throughout
a nonvanishing box. No bound on the elapsed physical time
or the length in the logarithmic clock is needed. -/
theorem Regular.action (h : D.Regular p V U) (hrun : Surface.Runs V U x y)
    (e : Bool) (r m B σ : ℝ) (hs : |σ| = 1)
    (hbound : ∀ q ∈ U, (m*B*wave e r (D.time p q))*D.speed p V q ≤
        σ*fderiv ℝ (D.state p) q (V q)) :
    m*(B*wave e r (peak e (D.time p x,D.time p y)))*charge r (D.length p (x,y)) ≤
      |D.state p y-D.state p x| := by
  obtain ⟨T,γ,hT,hx,hy,hγ⟩ := hrun
  let f := fun t : ℝ => σ*D.state p (γ t) - m*B*primitive e r (D.time p (γ t))
  let u := fun q => σ*fderiv ℝ (D.state p) q (V q) -
    m*B*wave e r (D.time p q)*D.speed p V q
  have hd (s) (ht : s ∈ Icc 0 T) : HasDerivAt f (u (γ s)) s := by
    obtain ⟨h',hq⟩ := hγ s ht
    have h₁ := (h.state _ hq).differentiableAt.hasFDerivAt.comp_hasDerivAt s h'
    have h₂ := (h.time _ hq).differentiableAt.hasFDerivAt.comp_hasDerivAt s h'
    have h₃ := (primitive_deriv e r _).comp s h₂
    refine ((h₁.const_mul σ).sub (h₃.const_mul (m*B))).congr_deriv ?_
    simp [u,Frame.speed,mul_assoc]
  have hm : MonotoneOn f (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t (interior_subset ht)).deriv.symm ▸
        sub_nonneg.mpr (hbound _ (hγ t (interior_subset ht)).2))
  have hb := hm (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT.le
  dsimp only [f] at hb
  rw [hx,hy] at hb
  have ha : m*B*(primitive e r (D.time p y)-primitive e r (D.time p x)) ≤
      σ*(D.state p y-D.state p x) := by linarith
  rw [primitive_sub] at ha
  calc
    _ ≤ σ*(D.state p y-D.state p x) := by simpa [length,mul_assoc] using ha
    _ ≤ |D.state p y-D.state p x| := by simpa [abs_mul,hs] using le_abs_self (σ*(D.state p y-D.state p x))
/-- A common bin width gives strict slack for both the short
and the long rule. At weight zero the regulated full length
is bounded also on the long range. -/
theorem small_gains {b r L m δ : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hL : 0 ≤ L) (hm : 0 < m)
    (h : m*b*charge r L < m*Real.exp (-r)*δ) :
    (L ≤ 1 → L*b < δ) ∧ (1 ≤ L → b < δ) ∧ (r = 0 → L*b < δ) := by
  have hk := mul_le_mul_of_nonneg_left (charge_bound hr hL) (mul_nonneg hm.le hb)
  have hn : min L 1*b < δ := by
    apply lt_of_mul_lt_mul_left (a := m*Real.exp (-r)) _ (mul_nonneg hm.le (Real.exp_pos _).le)
    nlinarith only [hk,h]
  refine ⟨fun hl => by simpa [min_eq_left hl] using hn,
    fun hl => by simpa [min_eq_right hl] using hn,fun he => ?_⟩
  simp only [he,charge,↓reduceIte,neg_zero,Real.exp_zero,mul_one] at h
  exact lt_of_mul_lt_mul_left (by linarith : m*(L*b) < m*δ) hm.le
end
end Hilbert16.Interior.Frame
end -- module Hilbert16.Interior.Action
section -- module Hilbert16.Interior.Nonvanishing
namespace Hilbert16.Interior
open Dulac Filter Set Function Assembly
open scoped Topology
noncomputable section
public abbrev KernelArg (Q : Type) (n : ℕ) := Q × Amplitudes n × ℝ
public structure Box (Q : Type) (n : ℕ) where
  layers : Profile n
  weighted : Bool
  start : Bool
  lam : ℝ
  pos : 0 < lam
  f : KernelArg Q n → ℝ
namespace Box
variable {Q : Type} {n : ℕ} (B : Box Q n)
public def r := if B.weighted then B.lam else 0
theorem nonneg : 0 ≤ B.r := by cases h : B.weighted <;> simp [r,h,B.pos.le]
public def drop (v : Tensor Q n) : KernelArg Q n := (v.1,v.2.1,v.2.2.2)
public def model (long : Bool) : Model Q n where
  profiles := B.layers
  endAt := B.start
  lam := B.lam
  pos := B.pos
  base v := if B.weighted then (if long then 0 else v.2.2.1*B.f (drop v))
    else if long then B.f (drop (Model.reset v)) else B.f (drop v)
  gain v := if long && B.weighted then B.f (drop v) else 0
  diff v := if long && !B.weighted then B.f (drop v) else 0
  damp _ := 0
public abbrev Params (Q : Type) (n : ℕ) := Q × Amplitudes n × ℝ
public def X (p : Params Q n) (t : ℝ) (i : Fin n) :=
  p.2.1 i * wave (B.layers.endAt i) (B.layers.r i) t
public def gain (p : Params Q n) (t : ℝ) := p.2.2 * wave B.start B.r t
public def amplitudes (p : Params Q n) (t : Plane) (i : Fin n) := B.X p (peak (B.layers.endAt i) t) i
public def amount (p : Params Q n) (t : Plane) := B.gain p (peak B.start t)
public def weights (long : Bool) (L b : ℝ) : Fin 5 → ℝ :=
  ![L,if long && B.weighted then 0 else L*b, if long && B.weighted then b else 0,
    if long && !B.weighted then b else 0,1]
public def coeff (long : Bool) (q : Params Q n × Plane) : Args Q n :=
  (q.1.1,B.amplitudes q.1 q.2,B.weights long (q.2.2-q.2.1) (B.amount q.1 q.2))
theorem val_profile (p : Params Q n) (a b s : ℝ) :
    B.layers.val (B.amplitudes p (a,b)) (b-a) s = B.X p (a+(b-a)*s) := by
  funext i
  simp only [Profile.val,amplitudes,X,wave_layer,show a+(b-a) = b by ring,mul_assoc]
theorem val_gain (p : Params Q n) (a b s : ℝ) :
    B.gain p (a+(b-a)*s) = B.amount p (a,b) *
      (if B.weighted then layer B.start B.lam (b-a) s else 1) := by
  cases h : B.weighted
  · simp [gain,amount,r,h,wave_zero]
  simp [gain,amount,r,h,wave_layer,show a+(b-a) = b by ring,mul_assoc]
theorem val_field (p : Params Q n) (long : Bool) (a b s z : ℝ) :
    (B.model long).field (B.coeff long (p,a,b),s,z) =
      (b-a)*B.gain p (a+(b-a)*s)*B.f (p.1,B.X p (a+(b-a)*s),z) := by
  rw [B.val_gain,← B.val_profile]
  cases h : B.weighted <;> cases long <;>
    simp [Model.field,Model.tensor,Model.reset,model,coeff,weights,drop,h,mul_assoc]
  all_goals ring
theorem amplitudes_bound (p : Params Q n) (a b δ : ℝ)
    (ha : ‖B.X p a‖ < δ) (hb : ‖B.X p b‖ < δ) : ‖B.amplitudes p (a,b)‖ < δ := by
  refine (pi_norm_lt_iff ((norm_nonneg _).trans_lt ha)).mpr fun i => ?_
  unfold amplitudes peak
  split
  · exact (norm_le_pi_norm _ i).trans_lt ha
  exact (norm_le_pi_norm _ i).trans_lt hb
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
public def regular (K : Set Q) (ρ R : ℝ) :=
  AnalyticOnNhd ℝ B.f (K ×ˢ Metric.closedBall 0 ρ ×ˢ Icc (-R) R)
theorem model_regular {K : Set Q} {ρ R : ℝ} (h : B.regular K ρ R) (long : Bool) :
    (B.model long).Regular K ρ R := by
  have ha : AnalyticOnNhd ℝ (fun v => B.f (drop v)) (working K ρ R) := by
    intro v hv
    have hh := h (drop v) ⟨hv.1,hv.2.1,hv.2.2.2⟩
    exact hh.comp_of_eq (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
      (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))) rfl
  have hx (b : Bool) : AnalyticOnNhd ℝ (fun v => if b then B.f (drop v) else 0) (working K ρ R) := by
    cases b
    · exact fun _ _ => analyticAt_const
    exact ha
  refine ⟨fun v hv => ?_,hx _,hx _,fun _ _ => analyticAt_const,fun _ _ => le_rfl⟩
  have he : AnalyticAt ℝ (fun v : Tensor Q n => v.2.2.1) v :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  cases h' : B.weighted
  · cases long
    · simpa [model,h'] using ha v hv
    have hz : AnalyticAt ℝ Model.reset v :=
      analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd))
    simpa [model,h',comp_def] using (ha _ (Model.reset_mem hv)).comp hz
  cases long
  · simp only [model,h',Bool.false_eq_true,↓reduceIte]
    exact he.mul (ha v hv)
  simp only [model,h',↓reduceIte]
  exact analyticAt_const
theorem analytic_coeff (long : Bool) (q : Params Q n × Plane) : AnalyticAt ℝ (B.coeff long) q := by
  have hp : AnalyticAt ℝ (fun p : Params Q n × Plane => p.1.2) q := analyticAt_snd.comp analyticAt_fst
  have hA : AnalyticAt ℝ (fun p : Params Q n × Plane => B.amplitudes p.1 p.2) q :=
    analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp (analyticAt_fst.comp hp) i).mul
      (analytic_wave _ _ ((analytic_peak _ _).comp analyticAt_snd))
  have hb : AnalyticAt ℝ (fun p : Params Q n × Plane => B.amount p.1 p.2) q :=
    (analyticAt_snd.comp hp).mul (analytic_wave _ _ ((analytic_peak _ _).comp analyticAt_snd))
  have hL : AnalyticAt ℝ (fun p : Params Q n × Plane => p.2.2-p.2.1) q :=
    (analyticAt_snd.comp analyticAt_snd).sub (analyticAt_fst.comp analyticAt_snd)
  refine (analyticAt_fst.comp analyticAt_fst).prod (hA.prod (analyticAt_pi_iff.mpr ?_))
  intro i
  cases h : B.weighted <;> cases long <;> fin_cases i <;>
    simp [weights,h] <;> first | exact hL | exact hb | exact hL.mul hb | exact analyticAt_const
end Box
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Nonvanishing
section -- module Hilbert16.Interior.Kit
namespace Hilbert16.Interior
open Dulac Filter Set Function Assembly
open scoped Topology
noncomputable section
variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem corner_mono (K : Set Q) {a b : ℝ} (hab : a ≤ b) :
    Model.corner (n := n) K a ⊆ Model.corner K b := by
  rintro _ ⟨hK,ha,hL,hW,hc,hb,hB,hu⟩
  exact ⟨hK,ha.trans hab,hL,hW,hc,hb.trans hab,hB.trans hab,hu.trans hab⟩
namespace Box
variable (B : Box Q n) (E : Domain Q) (K : Set Q) (ρ R : ℝ)
public structure Kit where
  regular : B.regular K ρ R
  subset : E.U ⊆ K
  cap : ℝ
  pos : 0 < cap
  small : cap ≤ ρ
  one : cap ≤ 1
  solves : ∀ a, Model.corner K cap ⊆ valid (B.model a).field
  room : ∀ a, ∀ w ∈ Model.corner K cap, ∀ s ∈ Time, |solution (B.model a).field w s| < R
variable {K ρ R}
theorem kit [CompleteSpace Q] (hK : IsCompact K) (hE : E.U ⊆ K)
    (hρ : 0 < ρ) (hR : 0 < R) (he : B.regular K ρ R) : Nonempty (B.Kit E K ρ R) := by
  have hb (b) := (B.model b).box hK hρ hR (B.model_regular he b)
  obtain ⟨δ,hδ,h₁,ht⟩ := hb true
  obtain ⟨ε,hε,_,hf⟩ := hb false
  let d := min 1 (min δ ε)
  have h₂ : d ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : d ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨he,hE,d,lt_min zero_lt_one (lt_min hδ hε),h₂.trans h₁,min_le_left _ _,?_,?_⟩⟩
  · intro a u hu
    cases a
    · exact (hf _ (corner_mono K h₃ hu)).1
    exact (ht _ (corner_mono K h₂ hu)).1
  intro a u hu
  cases a
  · exact (hf _ (corner_mono K h₃ hu)).2.1
  exact (ht _ (corner_mono K h₂ hu)).2.1
variable {B E} (A : B.Kit E K ρ R) (D : Frame P) (g : P →L[ℝ] Params Q n)
public def gap (long : Bool) (L : ℝ) := if long then L-1/2 else 2-L
public def Kit.domain (long : Bool) : Domain (Model.Point Q n) :=
  (window (Model.domain E A.cap) (Model.slots 3) (Model.analytic_slots 3) A.cap).restrict
    (fun p => gap long (Model.slots 0 p)) (fun x _ => by
      cases long
      · exact analyticAt_const.sub (Model.analytic_slots 0 x)
      exact (Model.analytic_slots 0 x).sub analyticAt_const)
theorem Kit.mem_domain (long : Bool) (x : Model.Point Q n) :
    x ∈ (A.domain long).U ↔ x ∈ (Model.domain E A.cap).U ∧
      |Model.slots 3 x| < A.cap ∧ 0 < gap long (Model.slots 0 x) := by
  change (x ∈ (window _ _ _ _).U ∧ _) ↔ _
  rw [mem_window _ _ _ A.pos.le,and_assoc]
  rfl
public def Kit.rule (long : Bool) : D.Transfer (Args Q n) where
  coeff v := B.coeff long (g v.1,v.2)
  analytic_coeff _ _ := (B.analytic_coeff _ _).comp (((g.analyticAt _).comp analyticAt_fst).prod analyticAt_snd)
  F := (B.model long).field
  dom := A.domain long
  solves _ h := A.solves long (Model.domain_sub E A.subset A.pos h.1.1)
variable {D g} {p : P} {V : Plane → Plane} {U : Set Plane}
public def Relation (B : Box Q n) (D : Frame P) (g : P →L[ℝ] Params Q n)
    (p : P) (V : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ q ∈ U, fderiv ℝ (D.state p) q (V q) = B.gain (g p) (D.time p q) *
    B.f ((g p).1,B.X (g p) (D.time p q),D.state p q) * D.speed p V q
theorem Kit.consistent (h : D.Regular p V U) (he : B.Relation D g p V U)
    (hz : ∀ q ∈ U, |D.state p q| ≤ R) (long : Bool) :
    (A.rule D g long).Consistent p V U := by
  intro x y hr ha q hq ht
  let u := D.time p x
  let v := D.time p y
  let t := D.time p q
  let s := D.clock p (x,y) q
  let w := B.coeff long (g p,u,v)
  have hL : 0 < v-u := h.positive hr
  have hs : u+(v-u)*s = t := by
    change u+(v-u)*((t-u)/(v-u)) = t
    rw [mul_div_cancel₀ _ hL.ne']
    ring
  have ha' : (w,D.state p x) ∈ Model.corner K A.cap := Model.domain_sub E A.subset A.pos ha.1.1
  have hi : Model.Input K ρ w := ⟨ha'.1,ha'.2.1.trans A.small,ha'.2.2.1,ha'.2.2.2.1⟩
  refine ⟨?_,(B.model long).analytic_field (B.model_regular A.regular _) hi ⟨ht,abs_le.mp (hz _ hq)⟩⟩
  change (v-u)*_ = (B.model long).field (B.coeff long (g p,u,v),s,_) * _
  rw [B.val_field,hs,he q hq]
  dsimp only [t]
  ring
end Box
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Kit
section -- module Hilbert16.Interior.Damping
namespace Hilbert16.Interior
open Dulac Filter Set Function Assembly
open scoped Topology
noncomputable section
public structure Damped (Q : Type) (n : ℕ) extends Box Q n where
  unit : Q × Amplitudes n → ℝ
namespace Damped
variable {Q : Type} {n : ℕ} (D : Damped Q n)
public abbrev Independent (Q : Type) (n : ℕ) := Q × Amplitudes n × Plane
public def encode (w : Independent Q n) : Args Q n :=
  let L := w.2.2.1
  let W := w.2.2.2
  (w.1,w.2.1,![L,0,0,1,if D.weighted then L*W else W])
public def model : Model Q n where
  profiles := D.layers
  endAt := D.start
  lam := D.lam
  pos := D.pos
  base _ := 0
  gain _ := 0
  diff v := D.f (Box.drop v)
  damp v := if D.weighted then v.2.2.1 * D.unit (v.1,v.2.1) else 1
public def F (u : Independent Q n × Plane) := D.model.field (D.encode u.1,u.2)
public def coeff (w : Box.Params Q n × Plane) : Independent Q n :=
  let L := w.2.2-w.2.1
  let b := D.toBox.amount w.1 w.2
  (w.1.1,D.toBox.amplitudes w.1 w.2,L,if D.weighted then b else L*b)
public def velocity (p : Box.Params Q n) (t z : ℝ) :=
  let a := D.toBox.X p t
  let k := if D.weighted then D.unit (p.1,a) else 1
  D.f (p.1,a,z) - D.f (p.1,0,z) - D.toBox.gain p t*k*z
theorem val_field (p : Box.Params Q n) (a b s z : ℝ) :
    D.F (D.coeff (p,a,b),s,z) = (b-a)*D.velocity p (a+(b-a)*s) z := by
  unfold velocity
  rw [D.toBox.val_gain,← D.toBox.val_profile]
  cases h : D.weighted <;>
    simp [F,model,Model.field,Model.tensor,Model.reset,encode,coeff,Box.drop,h] <;> ring
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
public def Regular (K : Set Q) (ρ R : ℝ) : Prop :=
  D.toBox.regular K ρ R ∧ AnalyticOnNhd ℝ D.unit (K ×ˢ Metric.closedBall 0 ρ) ∧
    ∀ u ∈ K ×ˢ Metric.closedBall 0 ρ, 0 ≤ D.unit u
theorem regular {K : Set Q} {ρ R : ℝ} (h : D.Regular K ρ R) : D.model.Regular K ρ R := by
  have ha : AnalyticOnNhd ℝ (fun v => D.f (Box.drop v)) (working K ρ R) := by
    intro v hv
    have hh := h.1 (Box.drop v) ⟨hv.1,hv.2.1,hv.2.2.2⟩
    exact hh.comp_of_eq (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
      (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))) rfl
  refine ⟨fun _ _ => analyticAt_const,fun _ _ => analyticAt_const,ha,?_,?_⟩
  · intro v hv
    have he : AnalyticAt ℝ (fun v : Tensor Q n => v.2.2.1) v :=
      analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
    have hu := h.2.1 (v.1,v.2.1) ⟨hv.1,hv.2.1⟩
    cases hx : D.weighted
    · simp only [model,hx,Bool.false_eq_true,↓reduceIte]
      exact analyticAt_const
    simp only [model,hx,↓reduceIte]
    exact he.mul (hu.comp_of_eq (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)) rfl)
  intro v hv
  simp only [model]
  split
  · exact mul_nonneg hv.2.2.1.1 (h.2.2 _ ⟨hv.1,hv.2.1⟩)
  exact zero_le_one
theorem analytic_encode (q : Independent Q n) : AnalyticAt ℝ D.encode q := by
  have hL : AnalyticAt ℝ (fun u : Independent Q n => u.2.2.1) q :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hW : AnalyticAt ℝ (fun u : Independent Q n => u.2.2.2) q :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  refine analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod (analyticAt_pi_iff.mpr ?_))
  intro i
  cases D.weighted <;> fin_cases i <;> simp <;>
    first | exact analyticAt_const | exact hL | exact hW | exact hL.mul hW
theorem analytic_coeff (q : Box.Params Q n × Plane) : AnalyticAt ℝ D.coeff q := by
  have ha := D.toBox.analytic_coeff false q
  have hA : AnalyticAt ℝ (fun p : Box.Params Q n × Plane => D.toBox.amplitudes p.1 p.2) q :=
    analyticAt_fst.comp (analyticAt_snd.comp ha)
  have hp : AnalyticAt ℝ (fun p : Box.Params Q n × Plane => p.1.2.2) q :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hb : AnalyticAt ℝ (fun p : Box.Params Q n × Plane => D.toBox.amount p.1 p.2) q :=
    hp.mul (analytic_wave _ _ ((analytic_peak _ _).comp analyticAt_snd))
  have hL : AnalyticAt ℝ (fun p : Box.Params Q n × Plane => p.2.2-p.2.1) q :=
    (analyticAt_snd.comp analyticAt_snd).sub (analyticAt_fst.comp analyticAt_snd)
  refine (analyticAt_fst.comp analyticAt_fst).prod (hA.prod (hL.prod ?_))
  cases D.weighted <;> simp
  · exact hL.mul hb
  exact hb
theorem analytic_at {w : Independent Q n} {u : Plane}
    (h : AnalyticAt ℝ D.model.field (D.encode w,u)) : AnalyticAt ℝ D.F (w,u) :=
  h.comp_of_eq (((D.analytic_encode w).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl
theorem encoded_valid {w : Independent Q n} {u : ℝ} (h : (D.encode w,u) ∈ valid D.model.field) :
    (w,u) ∈ valid D.F := by
  obtain ⟨z,hz,hs⟩ := h
  exact ⟨z,hz,fun t ht => ⟨(hs _ ht).1,D.analytic_at (hs _ ht).2⟩⟩
end Damped
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Damping
section -- module Hilbert16.Interior.RootRules
namespace Hilbert16.Interior.Damped
open Dulac Filter Set Function Assembly
open scoped Topology
noncomputable section
variable {P Q Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}
variable (B : Damped Q n) (E : Domain Q) (K : Set Q) (ρ R : ℝ)
public structure Kit where
  regular : B.Regular K ρ R
  subset : E.U ⊆ K
  cap : ℝ
  pos : 0 < cap
  small : cap ≤ ρ
  solves : Model.corner K cap ⊆ valid B.model.field
variable {K ρ R}
theorem kit [CompleteSpace Q] (hK : IsCompact K) (hE : E.U ⊆ K)
    (hρ : 0 < ρ) (hR : 0 < R) (he : B.Regular K ρ R) : Nonempty (B.Kit E K ρ R) := by
  obtain ⟨δ,hδ,h₁,ht⟩ := B.model.box hK hρ hR (B.regular he)
  exact ⟨⟨he,hE,δ,hδ,h₁,fun _ h => (ht _ h).1⟩⟩
variable {B E} (A : B.Kit E K ρ R) (J : Domain Plane)
  (D : Frame P) (g : P →L[ℝ] Box.Params Q n)
public def Kit.domain : Domain (Independent Q n × ℝ) :=
  both ((Model.domain E A.cap).pull (fun w => (B.encode w.1,w.2))
    (fun _ => ((B.analytic_encode _).comp analyticAt_fst).prod analyticAt_snd))
    (J.pull (fun w => w.1.2.2) (fun _ => analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)))
theorem Kit.mem_domain (w : Independent Q n × ℝ) :
    w ∈ (A.domain J).U ↔ (B.encode w.1,w.2) ∈ (Model.domain E A.cap).U ∧ w.1.2.2 ∈ J.U :=
  mem_both _ _ _
public def Kit.rule : D.Transfer (Independent Q n) where
  coeff v := B.coeff (g v.1,v.2)
  analytic_coeff _ _ := (B.analytic_coeff _).comp (((g.analyticAt _).comp analyticAt_fst).prod analyticAt_snd)
  F := B.F
  dom := A.domain J
  solves _ h := B.encoded_valid (A.solves (Model.domain_sub E A.subset A.pos ((A.mem_domain J _).mp h).1))
variable {D g} {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}
public def Relation (B : Damped Q n) (D : Frame P) (g : P →L[ℝ] Box.Params Q n)
    (p : P) (V : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ q ∈ U, fderiv ℝ (D.state p) q (V q) =
    B.velocity (g p) (D.time p q) (D.state p q) * D.speed p V q
theorem Kit.consistent (h : D.Regular p V U) (he : B.Relation D g p V U)
    (hz : ∀ q ∈ U, |D.state p q| ≤ R) : (A.rule J D g).Consistent p V U := by
  intro x y hr ha q hq ht
  let u := D.time p x
  let v := D.time p y
  let t := D.time p q
  let s := D.clock p (x,y) q
  let w := B.coeff (g p,u,v)
  have hL : 0 < v-u := h.positive hr
  have hs : u+(v-u)*s = t := by
    change u+(v-u)*((t-u)/(v-u)) = t
    rw [mul_div_cancel₀ _ hL.ne']
    ring
  have ha' : (B.encode w,D.state p x) ∈ Model.corner K A.cap :=
    Model.domain_sub E A.subset A.pos ((A.mem_domain J _).mp ha).1
  have hi : Model.Input K ρ (B.encode w) := ⟨ha'.1,ha'.2.1.trans A.small,ha'.2.2.1,ha'.2.2.2.1⟩
  refine ⟨?_,B.analytic_at (B.model.analytic_field (B.regular A.regular) hi ⟨ht,abs_le.mp (hz _ hq)⟩)⟩
  change (v-u)*_ = B.F (B.coeff (g p,u,v),s,_) * _
  rw [B.val_field,hs,he q hq,mul_assoc]
theorem Kit.covers (h : D.Regular p V U) (hr : Surface.Runs V U x y)
    (hE : (g p).1 ∈ E.U) (hb : 0 < (g p).2.2)
    (ha : ‖B.toBox.X (g p) (D.time p x)‖ < A.cap) (hc : ‖B.toBox.X (g p) (D.time p y)‖ < A.cap)
    (hz : |D.state p x| < A.cap)
    (hJ : (B.coeff (g p,D.time p x,D.time p y)).2.2 ∈ J.U) :
    D.args (A.rule J D g).coeff (p,x,y) ∈ (A.rule J D g).dom.U := by
  have hL := h.positive hr
  have hb' : 0 < B.toBox.amount (g p) (D.time p x,D.time p y) :=
    mul_pos hb (wave_positive ..)
  refine (A.mem_domain _ _).mpr ⟨(Model.mem_domain _ A.pos _).mpr ?_,hJ⟩
  refine ⟨hE,B.toBox.amplitudes_bound _ _ _ _ ha hc,hL,?_,?_,?_,?_,hz⟩
  · change 0 < (if B.weighted then _ else _)
    cases hw : B.weighted <;> simpa [Kit.rule,Frame.args,Frame.times,coeff,hw,Frame.length] using mul_pos hL hb'
  · change |(1:ℝ)| < 2
    norm_num
  all_goals change |(0:ℝ)| < A.cap; simpa using A.pos
theorem Kit.serves [CompleteSpace Q] (S : Slots (Independent Q n) Z)
    (h : D.Regular p V U) (hr : Surface.Runs V U x y)
    (he : B.Relation D g p V U) (hz : ∀ q ∈ U, |D.state p q| ≤ R)
    (hE : (g p).1 ∈ E.U) (hb : 0 < (g p).2.2)
    (ha : ‖B.toBox.X (g p) (D.time p x)‖ < A.cap) (hc : ‖B.toBox.X (g p) (D.time p y)‖ < A.cap)
    (h₀ : |D.state p x| < A.cap)
    (hJ : (B.coeff (g p,D.time p x,D.time p y)).2.2 ∈ J.U) :
    ∃ z, Nonempty (Physical ((A.rule J D g).graph S).rule p V (x,y) z) := by
  have hh := A.covers J h hr hE hb ha hc h₀ hJ
  exact ⟨_,(A.rule J D g).physical S h (A.consistent J h he hz) hr hh⟩
end
end Hilbert16.Interior.Damped
end -- module Hilbert16.Interior.RootRules
section -- module Hilbert16.Interior.Additive
namespace Hilbert16.Interior.Additive
open Dulac Filter Set Function
open scoped Topology
noncomputable section
public def advance (d s : ℝ) := Real.exp s + d*s
public def branch := Ioi (Real.log (1/2:ℝ))
theorem zero_mem : (0:ℝ) ∈ branch := Real.log_neg (by norm_num) (by norm_num)
theorem deriv_advance (d s : ℝ) : HasDerivAt (advance d) (Real.exp s+d) s :=
  ((Real.hasDerivAt_exp s).add ((hasDerivAt_id' _).const_mul d)).congr_deriv (by rw [mul_one])
theorem velocity_pos {d s : ℝ} (hd : -(1/2:ℝ) < d) (hs : s ∈ branch) : 0 < Real.exp s+d := by
  have hu := Real.exp_lt_exp.mpr hs
  rw [Real.exp_log (by norm_num)] at hu
  linarith
theorem advance_mono {d : ℝ} (hd : -(1/2:ℝ) < d) : StrictMonoOn (advance d) branch :=
  strictMonoOn_of_deriv_pos (convex_Ioi _) (fun s _ => (deriv_advance _ s).continuousAt.continuousWithinAt)
    (fun s hs => (deriv_advance d s).deriv.symm ▸ velocity_pos hd (interior_subset hs))
theorem reachable {d y : ℝ} (hd : -(1/2:ℝ) < d) (hy : 1 ≤ y) :
    ∃ s ∈ branch, advance d s = y := by
  have h : 0 ≤ 2*y := by linarith
  have hk := mul_le_mul_of_nonneg_right hd.le h
  have hi : y ≤ advance d (2*y) := by unfold advance; linarith [Real.add_one_le_exp (2*y)]
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc h
    (show ContinuousOn (advance d) _ from fun s _ => (deriv_advance _ _).continuousAt.continuousWithinAt)
    ⟨by simpa [advance] using hy,hi⟩
  exact ⟨s,lt_of_lt_of_le zero_mem hs.1,he⟩
public def logSpan (v : Plane) := Classical.epsilon (fun s => s ∈ branch ∧ advance v.2 s = v.1)
theorem solved {v : Plane} (hd : -(1/2:ℝ) < v.2) (hy : 1 ≤ v.1) :
    logSpan v ∈ branch ∧ advance v.2 (logSpan v) = v.1 :=
  Classical.epsilon_spec (reachable hd hy)
theorem agrees {v : Plane} {s : ℝ} (hd : -(1/2:ℝ) < v.2) (hs : s ∈ branch)
    (he : advance v.2 s = v.1) : logSpan v = s := by
  have h : logSpan v ∈ branch ∧ advance v.2 (logSpan v) = v.1 :=
    Classical.epsilon_spec (show ∃ t, t ∈ branch ∧ advance v.2 t = v.1 from ⟨s,hs,he⟩)
  exact (advance_mono hd).injOn h.1 hs (h.2.trans he.symm)
theorem analytic_logSpan {v : Plane} (hd : -(1/2:ℝ) < v.2) (hy : 1 ≤ v.1) :
    AnalyticAt ℝ logSpan v := by
  let s := logSpan v
  obtain ⟨hs,he⟩ := solved hd hy
  let F := fun q : Plane × ℝ => advance q.1.2 q.2 - q.1.1
  have hf : AnalyticAt ℝ F (v,s) :=
    (analyticAt_snd.rexp'.add ((analyticAt_snd.comp analyticAt_fst).mul analyticAt_snd)).sub
      (analyticAt_fst.comp analyticAt_fst)
  have hv : deriv (fun t => F (v,t)) s ≠ 0 :=
    ((deriv_advance v.2 s).sub_const v.1).deriv.symm ▸ (velocity_pos hd hs).ne'
  obtain ⟨g,hg₀,hg,heq,_⟩ := Dulac.analytic_event hf hv
  apply hg.congr
  have h₀ : F (v,s) = 0 := sub_eq_zero.mpr he
  have hz : g v ∈ branch := hg₀.symm ▸ hs
  filter_upwards [heq,hg.continuousAt (isOpen_Ioi.mem_nhds hz),continuousAt_snd (Ioi_mem_nhds hd)]
    with w hw hg' hd'
  exact (agrees hd' hg' (sub_eq_zero.mp (hw.trans h₀))).symm
public abbrev Params := ℝ × ℝ × ℝ
public def lower (v : Params) := v.1
public def corrected (v : Params) := v.2.1
public def delta (v : Params) := v.2.2
public def span (v : Params) := logSpan (corrected v/lower v,delta v)
public def upper (v : Params) := lower v * Real.exp (span v)
public def clock (v : Params) (w : ℝ) := w + delta v * lower v * Real.log (w/lower v)
public structure Corner (v : Params) : Prop where
  pos : 0 < lower v
  order : lower v ≤ corrected v
  small : |delta v| < 1/2
variable {v : Params}
theorem Corner.span (h : Corner v) :
    0 ≤ span v ∧ advance (delta v) (span v) = corrected v/lower v := by
  have hd := (abs_lt.mp h.small).1
  have hy := (one_le_div h.pos).mpr h.order
  obtain ⟨ha,hb⟩ := solved (v := (corrected v/lower v,delta v)) hd hy
  exact ⟨((advance_mono hd).le_iff_le zero_mem ha).mp (by rw [hb]; simpa [advance] using hy),hb⟩
theorem Corner.analytic (h : Corner v) : AnalyticAt ℝ Additive.span v ∧ AnalyticAt ℝ upper v := by
  have ha := analytic_logSpan (v := (corrected v/lower v,delta v))
    (abs_lt.mp h.small).1 ((one_le_div h.pos).mpr h.order)
  have hs : AnalyticAt ℝ Additive.span v := ha.comp_of_eq
    (((analyticAt_fst.comp analyticAt_snd).div analyticAt_fst h.pos.ne').prod
      (analyticAt_snd.comp analyticAt_snd)) rfl
  exact ⟨hs,analyticAt_fst.mul hs.rexp'⟩
theorem Corner.correct (h : Corner v) :
    lower v ≤ upper v ∧ clock v (upper v) = corrected v := by
  refine ⟨le_mul_of_one_le_right h.pos.le (Real.one_le_exp h.span.1),?_⟩
  rw [clock,upper,mul_div_cancel_left₀ _ h.pos.ne',Real.log_exp]
  have hu := (eq_div_iff h.pos.ne').mp h.span.2
  unfold advance at hu
  linarith
end
end Hilbert16.Interior.Additive
end -- module Hilbert16.Interior.Additive
section -- module Hilbert16.Interior.AdditiveRange
namespace Hilbert16.Interior.Additive
open Dulac Filter Set Function
open scoped Topology
noncomputable section
variable {v : Params}
theorem clock_lower (h : 0 < lower v) : clock v (lower v) = lower v := by
  simp [clock,h.ne']
theorem clock_deriv (h : 0 < lower v) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (clock v) (1+delta v*lower v/w) w := by
  have hk := hasDerivAt_id' w
  refine (hk.add (((hk.div_const (lower v)).log (div_pos hw h).ne').const_mul
    (delta v*lower v))).congr_deriv ?_
  field_simp
theorem speed_bound {d q w : ℝ} (hq : 0 < q) (hw : q ≤ w) :
    |d*q/w| ≤ |d| := by
  rw [abs_div,abs_mul,abs_of_pos hq,abs_of_pos (hq.trans_le hw),div_le_iff₀ (hq.trans_le hw)]
  exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
theorem clock_mono (h : 0 < lower v) (hd : |delta v| < 1) :
    StrictMonoOn (clock v) (Ici (lower v)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun _ ht => (clock_deriv h (h.trans_le ht)
    ).continuousAt.continuousWithinAt)
  intro t ht
  have he : lower v ≤ t := interior_subset ht
  rw [(clock_deriv h (h.trans_le he)).deriv]
  linarith [(abs_lt.mp ((speed_bound h he).trans_lt hd)).1]
theorem Corner.mono (h : Corner v) : StrictMonoOn (clock v) (Ici (lower v)) :=
  clock_mono h.pos (h.small.trans (by norm_num))
theorem Corner.strict (h : Corner v) (h' : lower v < corrected v) : lower v < upper v := by
  apply (h.mono.lt_iff_lt (show lower v ∈ Ici (lower v) from mem_Ici.mpr le_rfl) h.correct.1).mp
  rwa [clock_lower h.pos,h.correct.2]
theorem Corner.unique (h : Corner v) {p : ℝ} (hp : lower v ≤ p) (he : clock v p = corrected v) :
    upper v = p := h.mono.injOn h.correct.1 hp (h.correct.2.trans he.symm)
theorem Corner.ratio (h : Corner v) :
    |corrected v/upper v - 1| ≤ |delta v| * Real.exp (-1) := by
  have hs := h.span.1
  have hw := (eq_div_iff h.pos.ne').mp h.span.2
  have hu : corrected v / upper v - 1 = delta v * (Additive.span v / Real.exp (Additive.span v)) := by
    rw [← hw,advance,upper]
    field_simp [h.pos.ne']
    ring
  rw [hu,abs_mul,abs_of_nonneg (div_nonneg hs (Real.exp_pos _).le)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [div_le_iff₀ (Real.exp_pos _),← Real.exp_add]
  linarith [Real.add_one_le_exp (-1 + Additive.span v)]
theorem Corner.log_bound (h : Corner v) : |Real.log (upper v/corrected v)| ≤ 1 := by
  have hp := h.pos.trans_le h.correct.1
  have hQ := h.pos.trans_le h.order
  have hu : |corrected v/upper v - 1| < 1/2 := h.ratio.trans_lt
    ((mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by norm_num))).trans_lt h.small)
  have hi := abs_lt.mp hu
  have hr : (1/2:ℝ)*upper v ≤ corrected v := (le_div_iff₀ hp).mp (by linarith [hi.1])
  have hj := Real.log_le_sub_one_of_pos (div_pos hp hQ)
  have hk := Real.log_le_sub_one_of_pos (div_pos hQ hp)
  rw [show corrected v/upper v = (upper v/corrected v)⁻¹ by simp,Real.log_inv] at hk
  rw [inv_div] at hk
  have hb : upper v/corrected v ≤ 2 := (div_le_iff₀ hQ).mpr (by linarith)
  rw [abs_le]
  constructor <;> linarith [hi.2]
public def domain (q d : ℝ) : Domain Params :=
  let D := Domain.whole.restrict (fun v : Params => lower v - q)
    (fun _ _ => analyticAt_fst.sub analyticAt_const)
  let D := D.restrict (fun v => corrected v-lower v)
    (fun _ _ => (analyticAt_fst.comp analyticAt_snd).sub analyticAt_fst)
  window D delta (fun _ => analyticAt_snd.comp analyticAt_snd) d
theorem mem_domain (q d : ℝ) (hd : 0 ≤ d) : v ∈ (domain q d).U ↔
    q < lower v ∧ lower v < corrected v ∧ |delta v| < d := by
  change (((v ∈ univ ∧ 0 < lower v-q) ∧ 0 < corrected v-lower v) ∧ 0 < d^2-(delta v)^2) ↔ _
  simp only [mem_univ,true_and,sub_pos,and_assoc]
  rw [← sq_abs (delta v),sq_lt_sq₀ (abs_nonneg _) hd]
theorem corner {q d : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d) (hd' : d ≤ 1/2) (h : v ∈ (domain q d).U) :
    Corner v := by
  obtain ⟨h₁,h₂,h₃⟩ := (mem_domain q d hd).mp h
  exact ⟨hq.trans_lt h₁,h₂.le,h₃.trans_le hd'⟩
end
end Hilbert16.Interior.Additive
end -- module Hilbert16.Interior.AdditiveRange
section -- module Hilbert16.Interior.Envelope
namespace Hilbert16.Interior
open Dulac Filter Set Function
open scoped Topology
noncomputable section
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
public structure Envelope (f : KernelArg Q n → ℝ) (K : Set Q) (ρ R : ℝ) (E : Profile n) where
  analytic : AnalyticOnNhd ℝ f (K ×ˢ Metric.closedBall 0 ρ ×ˢ Icc (-R) R)
  radius : 0 < R
  cap : ℝ
  pos : 0 < cap
  small : cap ≤ ρ
  C : ℝ
  nonneg : 0 ≤ C
  gain : cap + C * E.mass (fun _ => cap) < R
  bound : ∀ a ∈ K, ∀ v, ‖v‖ ≤ ρ → ∀ z, |z| ≤ R →
    |f (a,v,z)-f (a,0,z)| ≤ C*‖v‖
namespace Envelope
variable {f : KernelArg Q n → ℝ} {K : Set Q} {ρ R : ℝ} {E : Profile n}
theorem construct (E : Profile n) (hc : IsCompact K) (hρ : 0 < ρ) (hR : 0 < R)
    (hf : AnalyticOnNhd ℝ f (K ×ˢ Metric.closedBall 0 ρ ×ˢ Icc (-R) R)) :
    Nonempty (Envelope f K ρ R E) := by
  let B : Box Q n := ⟨E,false,true,1,zero_lt_one,f⟩
  let M := B.model true
  obtain ⟨C,hC,hb⟩ := M.bound hc (B.model_regular hf true)
  have ht : 0 < 1+C*M.weight := add_pos zero_lt_one (mul_pos hC M.weight_pos)
  let d := min ρ ((R/2)/(1+C*M.weight))
  have hd : 0 < d := lt_min hρ (div_pos (half_pos hR) ht)
  have h₁ : d*(1+C*M.weight) ≤ R/2 := (le_div_iff₀ ht).mp (min_le_right _ _)
  have h₂ : 0 ≤ ∑ i, 1/E.r i := Finset.sum_nonneg fun i _ => (one_div_pos.mpr (E.positive i)).le
  have h₃ : E.mass (fun _ => d) ≤ d*M.weight := by
    change ∑ i, |d|/E.r i ≤ d*(1+1/1+2*∑ i,1/E.r i)
    rw [abs_of_pos hd]
    simp only [div_eq_mul_inv,one_mul,← Finset.mul_sum]
    simp only [one_div] at h₂
    exact mul_le_mul_of_nonneg_left (by linarith) hd.le
  refine ⟨⟨hf,hR,d,hd,min_le_left _ _,C,hC.le,by linarith [mul_le_mul_of_nonneg_left h₃ hC.le],?_⟩⟩
  intro a ha v hv z hz
  exact (hb (a,v,0,z) ⟨ha,mem_closedBall_zero_iff.mpr hv,left_mem_Icc.mpr zero_le_one,
    abs_le.mp hz⟩).2.2
variable (G : Envelope f K ρ R E)
public def size (L t : ℝ) := ‖E.val (fun _ => G.cap) L t‖
theorem size_bound {L t : ℝ} (hL : 0 ≤ L) (ht : t ∈ Time) : G.size L t ≤ ρ :=
  ((E.norm_val_le _ hL ht).trans ((pi_norm_le_iff_of_nonneg G.pos.le).mpr
    (fun _ => le_of_eq (abs_of_pos G.pos)))).trans G.small
public def Covers (L : ℝ) (F : Plane → ℝ) : Prop :=
  ∀ t ∈ Time, ∀ z, |z| ≤ R → ∃ a ∈ K, ∃ u : Amplitudes n, ‖u‖ ≤ G.size L t ∧
    ∃ μ : ℝ, 0 ≤ μ ∧ |F (t,z)+μ*z| ≤ L*|f (a,u,z)-f (a,0,z)|
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
theorem solve {L : ℝ} (hL : 0 ≤ L) {F : P × Plane → ℝ} {w : P} {v : ℝ}
    (hv : |v| ≤ G.cap) (ha : ∀ u ∈ Strip R, AnalyticAt ℝ F (w,u))
    (hc : G.Covers L (fun u => F (w,u))) :
    (w,v) ∈ valid F ∧ ∀ t ∈ Time, |solution F (w,v) t| < R := by
  let A := (E.cost (fun _ => G.cap) hL).mul G.C G.nonneg
  let B := Cost.const 0 le_rfl
  have hd (t) (ht : t ∈ Time) (z) (hz : |z| ≤ R) :
      ∃ μ : ℝ, 0 ≤ μ ∧ |F (w,t,z)+μ*z| ≤ A.rate t := by
    obtain ⟨a,ha,u,hu,μ,hm,he⟩ := hc t ht z hz
    refine ⟨μ,hm,he.trans ?_⟩
    calc
      _ ≤ L*(G.C*‖u‖) := mul_le_mul_of_nonneg_left (G.bound a ha u (hu.trans (G.size_bound hL ht)) z hz) hL
      _ ≤ L*(G.C*G.size L t) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu G.nonneg) hL
      _ = G.C*(L*G.size L t) := mul_left_comm ..
      _ ≤ A.rate t := mul_le_mul_of_nonneg_left (E.cost_controls _ hL t) G.nonneg
  have hm : Majorizes (fun u => F (w,u)) R A B := by
    intro t ht z hz
    have hp : |z| ≤ R := by simpa [abs_of_nonneg hz.1] using hz.2
    obtain ⟨a,ha',h₁⟩ := hd t ht z hp
    obtain ⟨b,hb',h₂⟩ := hd t ht (-z) (by rwa [abs_neg])
    simp only [B,Cost.const,zero_mul,add_zero]
    constructor <;> linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1,mul_nonneg ha' hz.1,mul_nonneg hb' hz.1]
  apply controlled G.radius ha hm
  simp only [B,Cost.const,zero_mul,Real.exp_zero,mul_one]
  exact (add_le_add hv (mul_le_mul_of_nonneg_left (E.cost_bound _ hL) G.nonneg)).trans_lt G.gain
end Envelope
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Envelope
section -- module Hilbert16.Interior.Residual
namespace Hilbert16.Interior
open Dulac Filter Set Function
open scoped Topology
noncomputable section
public structure Residual (P Q : Type) (n : ℕ) where
  ordinary : P × Plane → Q
  fast : P × Plane → Amplitudes n
  factor : P × Plane → ℝ
  damping : P × Plane → ℝ
variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ} {f : KernelArg Q n → ℝ} {K : Set Q}
  {ρ R : ℝ} {E : Profile n} (G : Envelope f K ρ R E)
theorem Envelope.controls {v : Amplitudes n} {L t : ℝ}
    (h : ∀ i, |v i| ≤ G.cap*layer (E.endAt i) (E.r i) L t) : ‖v‖ ≤ G.size L t := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (h i).trans ?_
  have he := norm_le_pi_norm (E.val (fun _ => G.cap) L t) i
  simpa [Profile.val,Real.norm_eq_abs,abs_of_pos G.pos,abs_of_pos (layer_positive ..)] using he
namespace Residual
variable (A : Residual P Q n)
public def field (f : KernelArg Q n → ℝ) (u : P × Plane) :=
  A.factor u * (f (A.ordinary u,A.fast u,u.2.2)-f (A.ordinary u,0,u.2.2)) - A.damping u*u.2.2
public structure At (w : P) (L : ℝ) (u : Plane) : Prop where
  a : AnalyticAt ℝ A.ordinary (w,u)
  x : AnalyticAt ℝ A.fast (w,u)
  l : AnalyticAt ℝ A.factor (w,u)
  d : AnalyticAt ℝ A.damping (w,u)
  inside : A.ordinary (w,u) ∈ K
  bound : ‖A.fast (w,u)‖ ≤ G.size L u.1
  scale : |A.factor (w,u)| ≤ L
  damped : 0 ≤ A.damping (w,u)
variable {G A} {w : P} {L : ℝ} {u : Plane}
theorem At.analytic (h : At G A w L u) (hu : u ∈ Strip R) :
    AnalyticAt ℝ (A.field f) (w,u) := by
  have hL := (abs_nonneg _).trans h.scale
  have hx := h.bound.trans (G.size_bound hL hu.1)
  have h₁ := G.analytic (A.ordinary (w,u),A.fast (w,u),u.2)
    ⟨h.inside,mem_closedBall_zero_iff.mpr hx,hu.2⟩
  have h₂ := G.analytic (A.ordinary (w,u),0,u.2)
    ⟨h.inside,Metric.mem_closedBall_self (G.pos.le.trans G.small),hu.2⟩
  have hs : AnalyticAt ℝ (fun z : P × Plane => z.2.2) (w,u) := analyticAt_snd.comp analyticAt_snd
  exact (h.l.mul ((h₁.comp_of_eq (h.a.prod (h.x.prod hs)) rfl).sub
    (h₂.comp_of_eq (h.a.prod (analyticAt_const.prod hs)) rfl))).sub (h.d.mul hs)
theorem solve [CompleteSpace P] {v : ℝ} (hL : 0 ≤ L) (hv : |v| ≤ G.cap)
    (h : ∀ u ∈ Strip R, At G A w L u) :
    (w,v) ∈ valid (A.field f) ∧ (∀ t ∈ Time, |solution (A.field f) (w,v) t| < R) ∧
      AnalyticAt ℝ (endpoint (A.field f)) (w,v) := by
  have hc : G.Covers L (fun u => A.field f (w,u)) := by
    intro t ht z hz
    have hh := h (t,z) ⟨ht,abs_le.mp hz⟩
    refine ⟨_,hh.inside,_,hh.bound,_,hh.damped,?_⟩
    dsimp only [field]
    rw [sub_add_cancel,abs_mul]
    exact mul_le_mul_of_nonneg_right hh.scale (abs_nonneg _)
  obtain ⟨ha,hb⟩ := G.solve hL hv (fun u hu => (h u hu).analytic hu) hc
  exact ⟨ha,hb,analytic_endpoint ha⟩
end Residual
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Residual
section -- module Hilbert16.Interior.LargeRoot
namespace Hilbert16.Interior.Additive
open Dulac Filter Set Function
open scoped Topology
noncomputable section
public def endUnit (r : ℝ) (v : Params) := Real.exp (r*Real.log (upper v/corrected v))
public def point (up : Bool) (v : Params) (t : ℝ) :=
  lower v * Real.exp (span v * side up t)
variable {v : Params}
theorem Corner.endUnit_bound (h : Corner v) (r : ℝ) : endUnit r v ≤ Real.exp |r| := by
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) h.log_bound
theorem Corner.analytic_endUnit (h : Corner v) (r : ℝ) : AnalyticAt ℝ (endUnit r) v := by
  have hq := h.pos.trans_le h.order
  have hp := h.pos.trans_le h.correct.1
  have hg : AnalyticAt ℝ (fun u => upper u/corrected u) v :=
    h.analytic.2.div (analyticAt_fst.comp analyticAt_snd) hq.ne'
  exact (analyticAt_const.mul ((analyticAt_log (div_pos hp hq)).comp_of_eq hg rfl)).rexp'
theorem Corner.point_mem (h : Corner v) (up : Bool) {s : ℝ} (hs : s ∈ Time) :
    point up v s ∈ Icc (lower v) (upper v) := by
  have ht : side up s ∈ Time := by
    cases up
    · exact ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    exact hs
  refine ⟨le_mul_of_one_le_right h.pos.le (Real.one_le_exp (mul_nonneg h.span.1 ht.1)),?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_right h.span.1 ht.2)) h.pos.le
public abbrev Input (Q : Type) (n : ℕ) := Q × Amplitudes n × Params
variable {Q : Type} {n : ℕ} (E : Profile n) (up : Bool)
public def rescale (v : Params) (a : Amplitudes n) (i : Fin n) :=
  if E.endAt i = up then a i else a i * endUnit (E.r i) v
public def slope (L : ℝ) := if up then L else -L
public def kernel : Residual (Input Q n) Q n where
  ordinary u := u.1.1
  fast u := E.val (rescale E up u.1.2.2 u.1.2.1) (span u.1.2.2) u.2.1
  factor u := slope up (span u.1.2.2)
  damping u := span u.1.2.2 * (point up u.1.2.2 u.2.1 + delta u.1.2.2 * lower u.1.2.2)
public def cap (d : ℝ) := d / Real.exp ‖E.r‖
theorem rescale_bound (h : Corner v) {a : Amplitudes n} {d : ℝ} (ha : ‖a‖ ≤ cap E d) (i : Fin n) :
    |rescale E up v a i| ≤ d := by
  have hd : ‖a‖*Real.exp ‖E.r‖ ≤ d := (le_div_iff₀ (Real.exp_pos _)).mp ha
  have hi : |a i| ≤ ‖a‖ := norm_le_pi_norm a i
  unfold rescale
  split
  · exact hi.trans ((le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (norm_nonneg _))).trans hd)
  have hu : 0 < endUnit (E.r i) v := Real.exp_pos _
  rw [abs_mul,abs_of_pos hu]
  exact (mul_le_mul hi ((h.endUnit_bound _).trans (Real.exp_le_exp.mpr (norm_le_pi_norm E.r i)))
    hu.le (norm_nonneg _)).trans hd
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : KernelArg Q n → ℝ} {K : Set Q}
  {ρ R : ℝ} (G : Envelope f K ρ R E)
theorem valid_at {w : Input Q n} (h : Corner w.2.2) (hk : w.1 ∈ K) (ha : ‖w.2.1‖ ≤ cap E G.cap)
    {u : Plane} (hu : u ∈ Strip R) : Residual.At G (kernel E up) w (span w.2.2) u := by
  let x := (w,u)
  have hv : AnalyticAt ℝ (fun q : Input Q n × Plane => q.1.2.2) x :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hq : AnalyticAt ℝ (fun q : Input Q n × Plane => lower q.1.2.2) x := analyticAt_fst.comp hv
  have hL := h.analytic.1.comp_of_eq hv rfl
  have ht : AnalyticAt ℝ (fun q : Input Q n × Plane => q.2.1) x := analyticAt_fst.comp analyticAt_snd
  have hs : AnalyticAt ℝ (fun q : Input Q n × Plane => side up q.2.1) x := by
    cases up
    · exact analyticAt_const.sub ht
    exact ht
  have hr : AnalyticAt ℝ (fun q : Input Q n × Plane => rescale E up q.1.2.2 q.1.2.1) x := by
    have hh : AnalyticAt ℝ (fun q : Input Q n × Plane => q.1.2.1) x :=
      analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
    refine analyticAt_pi_iff.mpr fun i => ?_
    have hi := analyticAt_pi_iff.mp hh i
    unfold rescale
    split
    · exact hi
    exact hi.mul ((h.analytic_endUnit _).comp_of_eq hv rfl)
  refine ⟨analyticAt_fst.comp analyticAt_fst,E.analytic_val hr hL ht,?_,
    hL.mul ((hq.mul (hL.mul hs).rexp').add ((analyticAt_snd.comp (analyticAt_snd.comp hv)).mul hq)),
    hk,?_,?_,?_⟩
  · cases up
    · exact hL.neg
    exact hL
  · refine G.controls fun i => ?_
    simp only [kernel,Profile.val,abs_mul,abs_of_pos (layer_positive ..)]
    exact mul_le_mul_of_nonneg_right (rescale_bound E up h ha i) (layer_positive ..).le
  · cases up <;> simp [kernel,slope,abs_of_nonneg h.span.1]
  have hp := (h.point_mem up hu.1).1
  have he := mul_lt_mul_of_pos_right (abs_lt.mp h.small).1 h.pos
  exact mul_nonneg h.span.1 (by linarith [h.pos])
theorem solve [CompleteSpace Q] {w : Input Q n} {u : ℝ} (h : Corner w.2.2) (hk : w.1 ∈ K)
    (ha : ‖w.2.1‖ ≤ cap E G.cap) (hu : |u| ≤ G.cap) :
    (w,u) ∈ valid ((kernel E up).field f) ∧ (∀ t ∈ Time, |solution ((kernel E up).field f) (w,u) t| < R) ∧
      AnalyticAt ℝ (endpoint ((kernel E up).field f)) (w,u) :=
  Residual.solve h.span.1 hu (fun _ hx => valid_at E up G h hk ha hx)
end
end Hilbert16.Interior.Additive
end -- module Hilbert16.Interior.LargeRoot
section -- module Hilbert16.Interior.AdditiveGraph
namespace Hilbert16.Interior.Additive
open Dulac Filter Set Function
open scoped Topology
noncomputable section
variable (up : Bool)
public def action (t : ℝ) := Real.exp (slope up t)
public def q (t : Plane) := action up (peak up t)
public def length (t : Plane) := t.2-t.1
public def data (w : ℝ × Plane) : Params :=
  let k := q up w.2
  let L := length w.2
  (k,k*Real.exp L+w.1*L,w.1/k)
theorem q_pos (t : Plane) : 0 < q up t := Real.exp_pos _
theorem q_factor (t : Plane) (s : ℝ) :
    q up t * Real.exp (length t * side up s) = action up (t.1 + length t*s) := by
  simp only [q,action,← Real.exp_add]
  congr 1
  cases up <;> simp [slope,peak,side,length]
  ring
theorem analytic_action (t : ℝ) : AnalyticAt ℝ (action up) t := by
  cases up
  · exact analyticAt_id.neg.rexp'
  exact analyticAt_id.rexp'
theorem analytic_data (w : ℝ × Plane) : AnalyticAt ℝ (data up) w := by
  have hq : AnalyticAt ℝ (fun u : ℝ × Plane => q up u.2) w :=
    ((analytic_action _ _).comp (analytic_peak _ _)).comp analyticAt_snd
  have hL : AnalyticAt ℝ (fun u : ℝ × Plane => length u.2) w :=
    (analyticAt_snd.comp analyticAt_snd).sub (analyticAt_fst.comp analyticAt_snd)
  exact hq.prod (((hq.mul hL.rexp').add (analyticAt_fst.mul hL)).prod
    (analyticAt_fst.div hq (q_pos up _).ne'))
public def Valid (w : ℝ × Plane) := 0 < length w.2 ∧ |w.1/q up w.2| < 1/2
variable {up} {w : ℝ × Plane}
theorem Valid.equation (_h : Valid up w) :
    advance (delta (data up w)) (length w.2) = corrected (data up w) / lower (data up w) := by
  have hv := (q_pos up w.2).ne'
  unfold advance delta corrected lower data
  dsimp only
  field_simp
theorem Valid.lower_lt (h : Valid up w) : lower (data up w) < corrected (data up w) := by
  have hd : -(1/2:ℝ) < delta (data up w) := (abs_lt.mp h.2).1
  have he := advance_mono hd zero_mem (lt_trans zero_mem h.1) h.1
  rw [h.equation] at he
  exact (one_lt_div (show 0 < lower (data up w) from q_pos _ _)).mp (by simpa [advance] using he)
theorem Valid.corner (h : Valid up w) : Corner (data up w) :=
  ⟨q_pos _ _,h.lower_lt.le,h.2⟩
theorem Valid.span_eq (h : Valid up w) : span (data up w) = length w.2 :=
  agrees (abs_lt.mp h.2).1 (lt_trans zero_mem h.1) h.equation
theorem Valid.point_eq (h : Valid up w) (s : ℝ) :
    point up (data up w) s = action up (w.2.1+length w.2*s) := by
  rw [point,h.span_eq]
  exact q_factor ..
theorem delta_eq (up : Bool) (w : ℝ × Plane) : delta (data up w) * lower (data up w) = w.1 :=
  div_mul_cancel₀ _ (q_pos _ _).ne'
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
public def inputBox (D : Domain Q) (a b q d : ℝ) : Domain (Input Q n × ℝ) :=
  let D₁ := D.pull (fun p : Input Q n × ℝ => p.1.1) (fun _ => analyticAt_fst.comp analyticAt_fst)
  let D₂ := (ampBox a).pull (fun p : Input Q n × ℝ => p.1.2.1)
    (fun _ => analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst))
  let D₃ := (domain q d).pull (fun p : Input Q n × ℝ => p.1.2.2)
    (fun _ => analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
  window (both D₁ (both D₂ D₃)) Prod.snd (fun _ => analyticAt_snd) b
theorem mem_inputBox (D : Domain Q) {a b q d : ℝ} (ha : 0 < a) (hb : 0 < b) (v : Input Q n × ℝ) :
    v ∈ (inputBox D a b q d).U ↔
      v.1.1 ∈ D.U ∧ ‖v.1.2.1‖ < a ∧ v.1.2.2 ∈ (domain q d).U ∧ |v.2| < b := by
  unfold inputBox
  simp only [mem_window _ _ _ hb.le,mem_both,Domain.pull,mem_preimage,mem_ampBox ha,and_assoc]
end
end Hilbert16.Interior.Additive
end -- module Hilbert16.Interior.AdditiveGraph
section -- module Hilbert16.Interior.AdditiveCoefficients
namespace Hilbert16.Interior.Additive
open Dulac Filter Set Function
open scoped Topology
noncomputable section
variable {Q : Type} {n : ℕ} (E : Profile n) (up : Bool)
public def correctAmp (v : Params) (a : Amplitudes n) (i : Fin n) :=
  if E.endAt i = up then a i else a i * endUnit (-E.r i) v
theorem rescale_correct (v : Params) (a : Amplitudes n) : rescale E up v (correctAmp E up v a) = a := by
  funext i
  by_cases h : E.endAt i = up <;> simp [rescale,correctAmp,h,endUnit,Real.exp_neg]
theorem correct_bound {v : Params} (h : Corner v) {a : Amplitudes n} {d : ℝ}
    (ha : ‖a‖ < cap E d) : ‖correctAmp E up v a‖ < d := by
  have hd : ‖a‖*Real.exp ‖E.r‖ < d := (lt_div_iff₀ (Real.exp_pos _)).mp ha
  apply (pi_norm_lt_iff ((mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans_lt hd)).mpr
  intro i
  have hi : |a i| ≤ ‖a‖ := norm_le_pi_norm a i
  rw [Real.norm_eq_abs,correctAmp]
  split
  · exact hi.trans_lt ((le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (norm_nonneg _))).trans_lt hd)
  have hu : 0 < endUnit (-E.r i) v := Real.exp_pos _
  have he := h.endUnit_bound (-E.r i)
  rw [abs_neg] at he
  rw [abs_mul,abs_of_pos hu]
  exact (mul_le_mul hi (he.trans (Real.exp_le_exp.mpr (norm_le_pi_norm E.r i)))
    hu.le (norm_nonneg _)).trans_lt hd
variable (B : Box Q n)
public def coeff (w : Box.Params Q n × Plane) : Input Q n :=
  let v := data up (w.1.2.2,w.2)
  (w.1.1,correctAmp B.layers up v (B.amplitudes w.1 w.2),v)
public def velocity (w : Box.Params Q n) (t z : ℝ) :=
  slope up 1 * (B.f (w.1,B.X w t,z)-B.f (w.1,0,z)) - (action up t+w.2.2)*z
theorem slope_eq (L : ℝ) : slope up L = L*slope up 1 := by cases up <;> simp [slope]
theorem val_field {w : Box.Params Q n} {a b : ℝ} (h : Valid up (w.2.2,a,b)) (s z : ℝ) :
    (kernel B.layers up).field B.f (coeff up B (w,a,b),s,z) =
      (b-a)*velocity up B w (a+(b-a)*s) z := by
  simp only [kernel,Residual.field,coeff,rescale_correct,h.point_eq,h.span_eq,length,delta_eq,
    B.val_profile,velocity]
  rw [slope_eq up (b-a)]
  ring
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
theorem analytic_coeff {w : Box.Params Q n × Plane} (h : Valid up (w.1.2.2,w.2)) :
    AnalyticAt ℝ (coeff up B) w := by
  have hp : AnalyticAt ℝ (fun z : Box.Params Q n × Plane => (z.1.2.2,z.2)) w :=
    (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd
  have hv := (analytic_data up _).comp hp
  have ha := B.analytic_coeff false w
  have hA : AnalyticAt ℝ (fun z : Box.Params Q n × Plane => B.amplitudes z.1 z.2) w :=
    analyticAt_fst.comp (analyticAt_snd.comp ha)
  refine (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_pi_iff.mpr ?_).prod hv)
  intro i
  have hi := analyticAt_pi_iff.mp hA i
  unfold correctAmp
  split
  · exact hi
  exact hi.mul ((h.corner.analytic_endUnit _).comp_of_eq hv rfl)
end
end Hilbert16.Interior.Additive
end -- module Hilbert16.Interior.AdditiveCoefficients
section -- module Hilbert16.Interior.LargeRule
namespace Hilbert16.Interior.Additive
open Dulac Filter Set Function Assembly
open scoped Topology
noncomputable section
variable {P Q Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}
variable (D : Frame P) (up : Bool) (g : P →L[ℝ] Box.Params Q n)
public def detuning (z : P × Plane) := (g z.1).2.2 / action up (D.t z)
public def secure : Frame P where
  region := D.region.restrict (fun z => (1/2:ℝ)^2 - (detuning D up g z)^2) (fun z hz => by
    have hv := (g.analyticAt z.1).comp_of_eq (analyticAt_fst (p := z)) rfl
    have ht := (analytic_action up (D.t z)).comp (D.analytic_t z hz)
    have h : AnalyticAt ℝ (detuning D up g) z :=
      (analyticAt_snd.comp (analyticAt_snd.comp hv)).div ht (Real.exp_pos _).ne'
    exact analyticAt_const.sub (h.fun_pow 2))
  t := D.t
  z := D.z
  analytic_t _ h := D.analytic_t _ h.1
  analytic_z _ h := D.analytic_z _ h.1
theorem safe (w : P × Plane) : w ∈ (secure D up g).region.U ↔
    w ∈ D.region.U ∧ |detuning D up g w| < 1/2 := by
  change (_ ∧ 0 < (1/2:ℝ)^2-(detuning D up g w)^2) ↔ _
  rw [sub_pos,← sq_abs (detuning D up g w),sq_lt_sq₀ (abs_nonneg _) (by norm_num)]
theorem valid_ends {p : P} {x y : Plane} (h : (p,x,y) ∈ (secure D up g).base.U) :
    Valid up ((g p).2.2,D.time p x,D.time p y) := by
  obtain ⟨hx,hy,hl⟩ := ((secure D up g).mem_base _ _).mp h
  refine ⟨hl,?_⟩
  cases up
  · exact ((safe D _ g _).mp hy).2
  exact ((safe D _ g _).mp hx).2
variable {D up g} {B : Box Q n} {E : Domain Q} {K : Set Q} {ρ R : ℝ}
  {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}
theorem regular_secure (h : D.Regular p V U)
    (hs : ∀ u ∈ U, |detuning D up g (p,u)| < 1/2) : (secure D up g).Regular p V U :=
  ⟨h.open_U,fun u hu => (safe ..).mpr ⟨h.sub u hu,hs u hu⟩,h.av,h.inc,h.transverse⟩
public structure Kit (B : Box Q n) (E : Domain Q) (K : Set Q) (ρ R : ℝ) where
  G : Envelope B.f K ρ R B.layers
  subset : E.U ⊆ K
  low : ℝ
  width : ℝ
  nonneg : 0 ≤ low
  pos : 0 < width
  small : width ≤ 1/2
variable (A : Kit B E K ρ R)
public def Kit.amplitude := cap B.layers A.G.cap
theorem Kit.positive : 0 < A.amplitude := div_pos A.G.pos (Real.exp_pos _)
public def Kit.domain := inputBox (n := n) E A.amplitude A.G.cap A.low A.width
variable [CompleteSpace Q]
public def Kit.rule (D : Frame P) (up : Bool) (g : P →L[ℝ] Box.Params Q n) :
    (secure D up g).Transfer (Input Q n) where
  coeff v := coeff up B (g v.1,v.2)
  analytic_coeff v hv := (analytic_coeff up B (valid_ends D up g hv)).comp_of_eq
    (((g.analyticAt _).comp analyticAt_fst).prod analyticAt_snd) rfl
  F := (kernel B.layers up).field B.f
  dom := A.domain
  solves w hw := by
    obtain ⟨hK,ha,hc,hz⟩ := (mem_inputBox E A.positive A.G.pos w).mp hw
    exact (solve _ up A.G (corner A.nonneg A.pos.le A.small hc) (A.subset hK) ha.le hz.le).1
public def Relation (B : Box Q n) (D : Frame P) (up : Bool) (g : P →L[ℝ] Box.Params Q n)
    (p : P) (V : Plane → Plane) (U : Set Plane) :=
  ∀ u ∈ U, fderiv ℝ (D.state p) u (V u) =
    velocity up B (g p) (D.time p u) (D.state p u) * D.speed p V u
theorem Kit.consistent (h : (secure D up g).Regular p V U) (he : Relation B D up g p V U)
    (hz : ∀ u ∈ U, |D.state p u| ≤ R) : (A.rule D up g).Consistent p V U := by
  intro x y hr ha u hu ht
  let a := D.time p x
  let b := D.time p y
  let s := D.clock p (x,y) u
  let w := coeff up B (g p,a,b)
  have hL : 0 < b-a := h.positive hr
  have hs : a+(b-a)*s = D.time p u := by
    change a+(b-a)*((D.time p u-a)/(b-a)) = _
    rw [mul_div_cancel₀ _ hL.ne']
    ring
  have hi : Valid up ((g p).2.2,a,b) := valid_ends D up g (h.base hr)
  obtain ⟨hK,hh,_,_⟩ := (mem_inputBox E A.positive A.G.pos (w,D.state p x)).mp ha
  have hv : (s,D.state p u) ∈ Strip R := ⟨ht,abs_le.mp (hz _ hu)⟩
  refine ⟨?_,(valid_at _ up A.G (w := w) hi.corner (A.subset hK) hh.le hv).analytic hv⟩
  change (b-a)*fderiv ℝ (D.state p) u (V u) =
    (kernel B.layers up).field B.f (coeff up B (g p,a,b),s,D.state p u) * D.speed p V u
  rw [val_field up B hi,hs,he u hu,mul_assoc]
theorem Kit.serves (S : Slots (Input Q n) Z) (h : D.Regular p V U)
    (hs : ∀ u ∈ U, |detuning D up g (p,u)| < A.width)
    (hr : Surface.Runs V U x y) (he : Relation B D up g p V U)
    (hz : ∀ u ∈ U, |D.state p u| ≤ R) (hE : (g p).1 ∈ E.U)
    (ha : ‖B.X (g p) (D.time p x)‖ < cap B.layers A.amplitude)
    (hb : ‖B.X (g p) (D.time p y)‖ < cap B.layers A.amplitude)
    (h₀ : |D.state p x| < A.G.cap) (hq : A.low < q up (D.time p x,D.time p y)) :
    ∃ z, Nonempty (Physical ((A.rule D up g).graph S).rule p V (x,y) z) := by
  have H := regular_secure h (fun u hu => (hs u hu).trans_le A.small)
  have hi := valid_ends D up g (H.base hr)
  refine ⟨_,(A.rule D up g).physical S H (A.consistent H he hz) hr ?_⟩
  refine (mem_inputBox E A.positive A.G.pos _).mpr ⟨hE,?_,?_,h₀⟩
  · exact correct_bound _ _ hi.corner (B.amplitudes_bound _ _ _ _ ha hb)
  refine (mem_domain _ _ A.pos.le).mpr ⟨hq,hi.lower_lt,?_⟩
  cases up
  · exact hs _ hr.stop
  exact hs _ hr.start
end
end Hilbert16.Interior.Additive
end -- module Hilbert16.Interior.LargeRule
section -- module Hilbert16.Interior.Fast
namespace Hilbert16.Interior.Additive
open Set Filter Function
open scoped Topology
noncomputable section
variable {v : Params}
theorem log_increment {q x y : ℝ} (hq : 0 < q) (hx : q ≤ x) (hy : x ≤ y) :
    0 ≤ Real.log (y/x) ∧ q*Real.log (y/x) ≤ y-x := by
  have h := hq.trans_le hx
  have hl := Real.log_nonneg ((one_le_div h).mpr hy)
  refine ⟨hl,(mul_le_mul_of_nonneg_right hx hl).trans ?_⟩
  have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (h.trans_le hy) h)) h.le
  rwa [mul_sub,mul_div_cancel₀ _ h.ne',mul_one] at he
theorem Corner.clock_bound (h : Corner v) {x y : ℝ} (hx : lower v ≤ x) (hy : x ≤ y) :
    (y-x)/2 ≤ clock v y - clock v x := by
  obtain ⟨hl,hr⟩ := log_increment h.pos hx hy
  have hi := mul_le_mul_of_nonneg_right (abs_lt.mp h.small).1.le (mul_nonneg h.pos.le hl)
  have ha := (h.pos.trans_le hx).ne'
  have hb := ((h.pos.trans_le hx).trans_le hy).ne'
  rw [Real.log_div hb ha] at hi hr
  unfold clock
  rw [Real.log_div ha h.pos.ne',Real.log_div hb h.pos.ne']
  linarith
theorem Corner.fast_bound (h : Corner v) {x y r β : ℝ} (hx : lower v ≤ x) (hy : x ≤ y)
    (hr : 0 ≤ r) (hβ : β ≤ lower v*r) :
    β*Real.log (y/x) - 4*r*(clock v y-clock v x) ≤ -r*(y-x) := by
  obtain ⟨h₀,h₁⟩ := log_increment h.pos hx hy
  have hr' := mul_le_mul_of_nonneg_left (h.clock_bound hx hy) hr
  linarith [mul_le_mul_of_nonneg_right hβ h₀,mul_le_mul_of_nonneg_left h₁ hr]
public def width (v : Params) := upper v-lower v
public def line (v : Params) (t : ℝ) := lower v + width v*t
theorem Corner.width_nonneg (h : Corner v) : 0 ≤ width v := sub_nonneg.mpr h.correct.1
theorem Corner.line_mem (h : Corner v) {t : ℝ} (ht : t ∈ Time) :
    line v t ∈ Icc (lower v) (upper v) := by
  have hv := mul_le_of_le_one_right h.width_nonneg ht.2
  have hl := mul_nonneg h.width_nonneg ht.1
  unfold line width at *
  constructor <;> linarith
public def anchor (e : Bool) (v : Params) := if e then lower v else corrected v
/-- True means decay from q. The physical fast exponential
rate is four times the envelope rate. -/
public def exponent (e : Bool) (r β : ℝ) (v : Params) (w : ℝ) :=
  β*Real.log (w/anchor e v) + rate e (4*r)*(clock v w-anchor e v)
public def fast (e : Bool) (r β : ℝ) (v : Params) (w : ℝ) := Real.exp (exponent e r β v w)
theorem Corner.exponent_bound (h : Corner v) {w : ℝ} (hw : w ∈ Icc (lower v) (upper v))
    (e : Bool) {r β : ℝ} (hr : 0 ≤ r) (hβ : |β| ≤ lower v*r) :
    exponent e r β v w ≤ |β| - r*(if e then w-lower v else upper v-w) := by
  cases e
  · have ha := (h.pos.trans_le hw.1).ne'
    have hb := (h.pos.trans_le h.order).ne'
    have hc := (h.pos.trans_le h.correct.1).ne'
    have hd := h.fast_bound hw.1 hw.2 hr ((neg_le_abs β).trans hβ)
    have he : β*Real.log (upper v/corrected v) ≤ |β| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h.log_bound
    rw [Real.log_div hc ha,h.correct.2] at hd
    rw [Real.log_div hc hb] at he
    simp only [exponent,rate,anchor,Bool.false_eq_true,↓reduceIte,Real.log_div ha hb]
    linarith
  have hd := h.fast_bound le_rfl hw.1 hr ((le_abs_self β).trans hβ)
  rw [clock_lower h.pos] at hd
  simp only [exponent,rate,anchor,↓reduceIte]
  linarith [abs_nonneg β]
theorem Corner.envelope (h : Corner v) {t : ℝ} (ht : t ∈ Time) (e : Bool)
    {r β : ℝ} (hr : 0 ≤ r) (hβ : |β| ≤ lower v*r) :
    fast e r β v (line v t) ≤ Real.exp |β| * layer e r (width v) t := by
  have hd := h.exponent_bound (h.line_mem ht) e hr hβ
  have he : (if e then line v t-lower v else upper v-line v t) = width v*side e t := by
    cases e <;> simp [side,line,width]
    ring
  rw [he] at hd
  unfold fast layer
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith
theorem threshold {n : ℕ} (E : Profile n) (β : Amplitudes n) :
    ∃ q > 0, ∀ i, |β i| ≤ q*E.r i := by
  let q := 1 + ‖fun i => β i / E.r i‖
  refine ⟨q,by unfold q; positivity,fun i => (div_le_iff₀ (E.positive i)).mp ?_⟩
  have h := norm_le_pi_norm (fun i => β i / E.r i) i
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (E.positive i)] at h
  unfold q
  linarith
end
end Hilbert16.Interior.Additive
end -- module Hilbert16.Interior.Fast
section -- module Hilbert16.Interior.AdditiveLayers
namespace Hilbert16.Interior.Additive
open Set Filter Function
open scoped Topology
noncomputable section
variable {v : Params}
theorem Corner.analytic_width (h : Corner v) : AnalyticAt ℝ width v :=
  h.analytic.2.sub analyticAt_fst
theorem Corner.analytic_line (h : Corner v) (s : ℝ) :
    AnalyticAt ℝ (fun x : Params × ℝ => line x.1 x.2) (v,s) :=
  (analyticAt_fst.comp analyticAt_fst).add ((h.analytic_width.comp_of_eq analyticAt_fst rfl).mul analyticAt_snd)
theorem Corner.analytic_clock (h : Corner v) {w : ℝ} (hw : 0 < w) :
    AnalyticAt ℝ (fun x : Params × ℝ => clock x.1 x.2) (v,w) := by
  have hq : AnalyticAt ℝ (fun x : Params × ℝ => lower x.1) (v,w) := analyticAt_fst.comp analyticAt_fst
  have hd : AnalyticAt ℝ (fun x : Params × ℝ => delta x.1) (v,w) :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hu := (analyticAt_log (div_pos hw h.pos)).comp_of_eq (analyticAt_snd.div hq h.pos.ne') rfl
  exact analyticAt_snd.add ((hd.mul hq).mul hu)
theorem Corner.analytic_fast (h : Corner v) {w : ℝ} (hw : 0 < w) (e : Bool) (r β : ℝ) :
    AnalyticAt ℝ (fun x : Params × ℝ => fast e r β x.1 x.2) (v,w) := by
  have hA : AnalyticAt ℝ (fun x : Params × ℝ => anchor e x.1) (v,w) := by
    cases e
    · exact analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
    exact analyticAt_fst.comp analyticAt_fst
  have he : 0 < anchor e v := by
    cases e
    · exact h.pos.trans_le h.order
    exact h.pos
  have hg := (analyticAt_log (div_pos hw he)).comp_of_eq (analyticAt_snd.div hA he.ne') rfl
  exact ((analyticAt_const.mul hg).add (analyticAt_const.mul ((h.analytic_clock hw).sub hA))).rexp'
public def slow (e : Bool) (r : ℝ) (v : Params) (w : ℝ) := fast e 0 (rate e r) v w
theorem Corner.slow_bound (h : Corner v) {w : ℝ} (hw : w ∈ Icc (lower v) (upper v))
    (e : Bool) {r : ℝ} (hr : 0 ≤ r) : slow e r v w ≤ Real.exp r := by
  cases e
  · have hi := h.pos.trans_le h.order
    have he := Real.log_le_log (div_pos (h.pos.trans_le hw.1) hi) (div_le_div_of_nonneg_right hw.2 hi.le)
    have hl := he.trans (le_trans (le_abs_self _) h.log_bound)
    simp only [slow,fast,exponent,rate,anchor,Bool.false_eq_true,↓reduceIte,mul_zero,zero_mul,add_zero,
      Real.exp_le_exp]
    exact mul_le_of_le_one_right hr hl
  have hl := Real.log_nonneg ((one_le_div h.pos).mpr hw.1)
  simp only [slow,fast,exponent,rate,anchor,↓reduceIte,mul_zero,neg_zero,zero_mul,add_zero,Real.exp_le_exp]
  exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hl).trans hr
variable {n : ℕ} (E : Profile n) (β : Amplitudes n)
public def quick (a : Amplitudes n) (v : Params) (w : ℝ) (i : Fin n) :=
  a i * fast (E.endAt i) (E.r i) (β i) v w
public def powers (a : Amplitudes n) (v : Params) (w : ℝ) (i : Fin n) :=
  a i * slow (E.endAt i) (E.r i) v w
theorem Corner.quick_bound (h : Corner v) {s : ℝ} (hs : s ∈ Time)
    {a : Amplitudes n} {d : ℝ} (ha : ‖a‖*Real.exp ‖β‖ ≤ d)
    (hβ : ∀ i, |β i| ≤ lower v*E.r i) (i : Fin n) :
    |quick E β a v (line v s) i| ≤ d*layer (E.endAt i) (E.r i) (width v) s := by
  have hi : |a i| * Real.exp |β i| ≤ d :=
    (mul_le_mul (norm_le_pi_norm a i) (Real.exp_le_exp.mpr (norm_le_pi_norm β i))
      (Real.exp_pos _).le (norm_nonneg _)).trans ha
  have hp : 0 < fast (E.endAt i) (E.r i) (β i) v (line v s) := Real.exp_pos _
  rw [quick,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (h.envelope hs _ (E.positive i).le (hβ i)) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hi (layer_positive ..).le
theorem Corner.powers_bound (h : Corner v) {w : ℝ} (hw : w ∈ Icc (lower v) (upper v))
    {a : Amplitudes n} {d : ℝ} (ha : ‖a‖*Real.exp ‖E.r‖ ≤ d) : ‖powers E a v w‖ ≤ d := by
  have hd := (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans ha
  refine (pi_norm_le_iff_of_nonneg hd).mpr fun i => ?_
  have hp : 0 < slow (E.endAt i) (E.r i) v w := Real.exp_pos _
  rw [Real.norm_eq_abs,powers,abs_mul,abs_of_pos hp]
  have hi : E.r i ≤ ‖E.r‖ := (le_abs_self _).trans (norm_le_pi_norm E.r i)
  exact (mul_le_mul (norm_le_pi_norm a i) ((h.slow_bound hw _ (E.positive i).le).trans
    (Real.exp_le_exp.mpr hi)) hp.le (norm_nonneg _)).trans ha
end
end Hilbert16.Interior.Additive
end -- module Hilbert16.Interior.AdditiveLayers
section -- module Hilbert16.Interior.LargeAnnulus
namespace Hilbert16.Interior.Additive.Annulus
open Dulac Filter Set Function
open scoped Topology
noncomputable section
variable {Q : Type} {m n : ℕ} (S : Profile m) (E : Profile n) (β : Amplitudes n)
public abbrev Ordinary (Q : Type) (m : ℕ) := Q × Amplitudes m
public abbrev Arg (Q : Type) (m n : ℕ) := Input (Ordinary Q m) n
public def kernel : Residual (Arg Q m n) (Ordinary Q m) n where
  ordinary x := (x.1.1.1,powers S x.1.1.2 x.1.2.2 (line x.1.2.2 x.2.1))
  fast x := quick E β x.1.2.1 x.1.2.2 (line x.1.2.2 x.2.1)
  factor x := width x.1.2.2
  damping _ := 0
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : KernelArg (Ordinary Q m) n → ℝ}
  {K : Set Q} {ρ R d : ℝ}
public abbrev range (K : Set Q) (d : ℝ) : Set (Ordinary Q m) := K ×ˢ Metric.closedBall 0 d
variable (G : Envelope f (range K d) ρ R E)
public structure At (w : Arg Q m n) : Prop where
  corner : Corner w.2.2
  inside : w.1.1 ∈ K
  slow : ‖w.1.2‖*Real.exp ‖S.r‖ ≤ d
  fast : ‖w.2.1‖*Real.exp ‖β‖ ≤ G.cap
  slope : ∀ i, |β i| ≤ lower w.2.2*E.r i
variable {S E β G} {w : Arg Q m n}
theorem At.regular (h : At S E β G w) {u : Plane} (hu : u ∈ Strip R) :
    Residual.At G (kernel S E β) w (width w.2.2) u := by
  let x := (w,u)
  let y := fun v : Arg Q m n × Plane => v.1.2.2
  let s := fun v : Arg Q m n × Plane => v.2.1
  have hy : AnalyticAt ℝ y x := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hs : AnalyticAt ℝ s x := analyticAt_fst.comp analyticAt_snd
  have hl := (h.corner.analytic_line u.1).comp_of_eq (hy.prod hs) rfl
  have hW := h.corner.line_mem hu.1
  have ha (e r b) : AnalyticAt ℝ (fun v => Additive.fast e r b (y v) (line (y v) (s v))) x :=
    (h.corner.analytic_fast (h.corner.pos.trans_le hW.1) e r b).comp_of_eq (hy.prod hl) rfl
  have h₀ : AnalyticAt ℝ (fun v : Arg Q m n × Plane => v.1.1) x := analyticAt_fst.comp analyticAt_fst
  have h₁ : AnalyticAt ℝ (fun v : Arg Q m n × Plane => v.1.1.2) x := analyticAt_snd.comp h₀
  have h₂ : AnalyticAt ℝ (fun v : Arg Q m n × Plane => v.1.2.1) x :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  refine ⟨(analyticAt_fst.comp h₀).prod (analyticAt_pi_iff.mpr fun i =>
      (analyticAt_pi_iff.mp h₁ i).mul (ha _ _ _)),
    analyticAt_pi_iff.mpr (fun i => (analyticAt_pi_iff.mp h₂ i).mul (ha _ _ _)),
    h.corner.analytic_width.comp_of_eq hy rfl,analyticAt_const,?_,?_,?_,le_rfl⟩
  · exact ⟨h.inside,mem_closedBall_zero_iff.mpr (h.corner.powers_bound S hW h.slow)⟩
  · exact G.controls (h.corner.quick_bound E β hu.1 h.fast h.slope)
  exact le_of_eq (abs_of_nonneg h.corner.width_nonneg)
theorem At.solve [CompleteSpace Q] (h : At S E β G w) {v : ℝ} (hv : |v| ≤ G.cap) :
    (w,v) ∈ valid ((kernel S E β).field f) ∧
      (∀ t ∈ Time, |solution ((kernel S E β).field f) (w,v) t| < R) ∧
      AnalyticAt ℝ (endpoint ((kernel S E β).field f)) (w,v) :=
  Residual.solve h.corner.width_nonneg hv (fun _ hu => h.regular hu)
public structure Kit (f : KernelArg (Ordinary Q m) n → ℝ) (K : Set Q) (d ρ R : ℝ)
    (S : Profile m) (E : Profile n) (β : Amplitudes n) where
  G : Envelope f (range K d) ρ R E
  slowPos : 0 < d
  low : ℝ
  positive : 0 < low
  slope : ∀ i, |β i| ≤ low*E.r i
end
end Hilbert16.Interior.Additive.Annulus
end -- module Hilbert16.Interior.LargeAnnulus
section -- module Hilbert16.Interior.AffineData
namespace Hilbert16.Interior.Additive
open Dulac Filter Set Function
open scoped Topology
noncomputable section
public def affine (w : ℝ × Plane) := (w.2.1,w.2.2+w.1*Real.log (w.2.2/w.2.1),w.1/w.2.1)
public structure Positive (w : ℝ × Plane) : Prop where
  pos : 0 < w.2.1
  up : w.2.1 < w.2.2
  small : |w.1/w.2.1| < 1/2
variable {w : ℝ × Plane}
theorem Positive.analytic (h : Positive w) : AnalyticAt ℝ affine w := by
  have ha : AnalyticAt ℝ (fun x : ℝ × Plane => x.2.1) w := analyticAt_fst.comp analyticAt_snd
  have hb : AnalyticAt ℝ (fun x : ℝ × Plane => x.2.2) w := analyticAt_snd.comp analyticAt_snd
  have hc := (analyticAt_log (div_pos (h.pos.trans h.up) h.pos)).comp_of_eq (hb.div ha h.pos.ne') rfl
  exact ha.prod ((hb.add (analyticAt_fst.mul hc)).prod (analyticAt_fst.div ha h.pos.ne'))
theorem Positive.delta_eq (h : Positive w) : delta (affine w)*lower (affine w) = w.1 :=
  div_mul_cancel₀ _ h.pos.ne'
theorem Positive.clock_eq (h : Positive w) : clock (affine w) w.2.2 = corrected (affine w) := by
  rw [clock,h.delta_eq]
  rfl
theorem Positive.lower_lt (h : Positive w) : lower (affine w) < corrected (affine w) := by
  have hg : 0 < lower (affine w) := h.pos
  have hd : |delta (affine w)| < 1 := h.small.trans (by norm_num)
  rw [← h.clock_eq,← clock_lower hg]
  exact clock_mono hg hd (mem_Ici.mpr le_rfl) h.up.le h.up
theorem Positive.corner (h : Positive w) : Corner (affine w) := ⟨h.pos,h.lower_lt.le,h.small⟩
theorem Positive.endpoint (h : Positive w) : upper (affine w) = w.2.2 :=
  h.corner.unique h.up.le h.clock_eq
theorem Positive.width_eq (h : Positive w) : width (affine w) = w.2.2-w.2.1 := by
  rw [width,h.endpoint]
  rfl
theorem Positive.line_eq (h : Positive w) (t) : line (affine w) t = w.2.1 + (w.2.2-w.2.1)*t := by
  rw [line,h.width_eq]
  rfl
public def monomial (r β γ w : ℝ) := Real.exp (β*Real.log w + r*(w+γ*Real.log w))
public def normalize (e : Bool) (r β : ℝ) (v : Params) :=
  Real.exp (β*Real.log (anchor e v) + rate e (4*r)*(anchor e v+delta v*lower v*Real.log (lower v)))
variable {v : Params}
theorem Corner.anchor_pos (h : Corner v) (e : Bool) : 0 < anchor e v := by
  cases e
  · exact h.pos.trans_le h.order
  exact h.pos
theorem Corner.analytic_normalize (h : Corner v) (e : Bool) (r β : ℝ) :
    AnalyticAt ℝ (normalize e r β) v := by
  have ha : AnalyticAt ℝ (anchor e) v := by
    cases e
    · exact analyticAt_fst.comp analyticAt_snd
    exact analyticAt_fst
  have hb : AnalyticAt ℝ lower v := analyticAt_fst
  have hd : AnalyticAt ℝ delta v := analyticAt_snd.comp analyticAt_snd
  have hc := (analyticAt_log (h.anchor_pos e)).comp ha
  have hh := (analyticAt_log h.pos).comp hb
  exact ((analyticAt_const.mul hc).add (analyticAt_const.mul (ha.add ((hd.mul hb).mul hh)))).rexp'
theorem Corner.normalize_eq (h : Corner v) (e : Bool) (r β : ℝ) {t : ℝ} (ht : 0 < t) :
    normalize e r β v * fast e r β v t = monomial (rate e (4*r)) β (delta v*lower v) t := by
  unfold normalize fast exponent clock monomial
  rw [← Real.exp_add,Real.log_div ht.ne' (h.anchor_pos e).ne',Real.log_div ht.ne' h.pos.ne']
  congr 1
  ring
theorem Corner.normalize_bound (h : Corner v) (e : Bool) (r β : ℝ) :
    normalize e r β v ≤ Real.exp |β| *
      monomial (rate e (4*r)) β (delta v*lower v) (peak e (lower v,upper v)) := by
  cases e
  · rw [show peak false _ = upper v from rfl,← h.normalize_eq false r β (h.pos.trans_le h.correct.1)]
    have hb : -|β| ≤ β*Real.log (upper v/corrected v) := by
      apply (abs_le.mp ?_).1
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h.log_bound
    have he : 1 ≤ Real.exp |β| * fast false r β v (upper v) := by
      simp only [fast,exponent,anchor,Bool.false_eq_true,↓reduceIte,h.correct.2,sub_self,mul_zero,
        add_zero,← Real.exp_add,Real.one_le_exp_iff]
      linarith
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (Real.exp_pos _).le he
  change normalize true r β v ≤ Real.exp |β| * normalize true r β v
  exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (abs_nonneg _))
end
end Hilbert16.Interior.Additive
end -- module Hilbert16.Interior.AffineData
section -- module Hilbert16.Interior.Monomials
namespace Hilbert16.Interior.Additive
open Dulac Set Filter Function
open scoped Topology
noncomputable section
public structure ListData (n : ℕ) where
  left : Fin n → Bool
  r : Fin n → ℝ
  b : Fin n → ℝ
namespace ListData
variable {n : ℕ} (E : ListData n)
public def quick (e : Profile n) (β : Amplitudes n) : ListData n := ⟨e.endAt,e.r,β⟩
public def slow (e : Profile n) : ListData n := ⟨e.endAt,0,fun i => rate (e.endAt i) (e.r i)⟩
public def val (a : Amplitudes n) (γ w : ℝ) (i : Fin n) :=
  a i*monomial (rate (E.left i) (4*E.r i)) (E.b i) γ w
public def coeff (a : Amplitudes n) (v : Params) (i : Fin n) :=
  a i*normalize (E.left i) (E.r i) (E.b i) v
public def field (a : Amplitudes n) (v : Params) (w : ℝ) (i : Fin n) :=
  a i*fast (E.left i) (E.r i) (E.b i) v w
theorem identity {w : ℝ × Plane} (h : Positive w) (a : Amplitudes n) {t : ℝ} (ht : 0 < t) :
    E.field (E.coeff a (affine w)) (affine w) t = E.val a w.1 t := by
  funext i
  rw [field,coeff,mul_assoc,h.corner.normalize_eq _ _ _ ht,h.delta_eq]
  rfl
theorem analytic_coeff {v : Params} (h : Corner v) (a : Amplitudes n) :
    AnalyticAt ℝ (fun w : Amplitudes n × Params => E.coeff w.1 w.2) (a,v) :=
  analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp analyticAt_fst i).mul
    ((h.analytic_normalize _ _ _).comp_of_eq analyticAt_snd rfl)
public def cap (δ : ℝ) := δ/Real.exp ‖E.b‖
theorem positive {δ : ℝ} (hd : 0 < δ) : 0 < E.cap δ := div_pos hd (Real.exp_pos _)
theorem bound {w : ℝ × Plane} (h : Positive w) {a : Amplitudes n} {δ : ℝ} (hd : 0 < δ)
    (hx : ‖E.val a w.1 w.2.1‖ < E.cap δ) (hy : ‖E.val a w.1 w.2.2‖ < E.cap δ) :
    ‖E.coeff a (affine w)‖ < δ := by
  refine (pi_norm_lt_iff hd).mpr fun i => ?_
  let e := E.left i
  let t := peak e w.2
  have hc : |E.val a w.1 t i| < E.cap δ := by
    unfold t peak
    split
    · exact (norm_le_pi_norm _ i).trans_lt hx
    exact (norm_le_pi_norm _ i).trans_lt hy
  have he := h.corner.normalize_bound e (E.r i) (E.b i)
  rw [h.delta_eq,h.endpoint] at he
  change _ ≤ Real.exp |E.b i| * monomial _ _ _ t at he
  have hp : 0 < normalize (E.left i) (E.r i) (E.b i) (affine w) := Real.exp_pos _
  have hp' : 0 < monomial (rate (E.left i) (4*E.r i)) (E.b i) w.1 t := Real.exp_pos _
  calc
    _ ≤ |E.val a w.1 t i| * Real.exp |E.b i| := by
      simp only [Real.norm_eq_abs,coeff,val,abs_mul,abs_of_pos hp,abs_of_pos hp']
      have hmul := mul_le_mul_of_nonneg_left he (abs_nonneg (a i))
      dsimp only [e] at hmul
      linarith
    _ ≤ |E.val a w.1 t i| * Real.exp ‖E.b‖ :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (norm_le_pi_norm E.b i)) (abs_nonneg _)
    _ < δ := (lt_div_iff₀ (Real.exp_pos _)).mp hc
end ListData
end
end Hilbert16.Interior.Additive
end -- module Hilbert16.Interior.Monomials
section -- module Hilbert16.Interior.AnnulusData
namespace Hilbert16.Interior.Additive.Annulus
open Dulac Filter Set Function Assembly
open scoped Topology
noncomputable section
variable {Q : Type} {m n : ℕ}
public abbrev Info (Q : Type) (m n : ℕ) := Ordinary Q m × Amplitudes n × ℝ
variable (S : Profile m) (E : Profile n) (β : Amplitudes n)
public def coeff (w : Info Q m n × Plane) : Arg Q m n :=
  let v := affine (w.1.2.2,w.2)
  ((w.1.1.1,(ListData.slow S).coeff w.1.1.2 v),(ListData.quick E β).coeff w.1.2.1 v,v)
public def velocity (f : KernelArg (Ordinary Q m) n → ℝ) (a : Info Q m n) (t z : ℝ) :=
  let u := (a.1.1,(ListData.slow S).val a.1.2 a.2.2 t)
  f (u,(ListData.quick E β).val a.2.1 a.2.2 t,z) - f (u,0,z)
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : KernelArg (Ordinary Q m) n → ℝ}
theorem analytic_coeff {w : Info Q m n × Plane} (h : Positive (w.1.2.2,w.2)) :
    AnalyticAt ℝ (coeff S E β) w := by
  have hx : AnalyticAt ℝ (fun v : Info Q m n × Plane => v.1.1) w := analyticAt_fst.comp analyticAt_fst
  have hy : AnalyticAt ℝ (fun v : Info Q m n × Plane => v.1.2) w := analyticAt_snd.comp analyticAt_fst
  have hv := h.analytic.comp_of_eq ((analyticAt_snd.comp hy).prod analyticAt_snd) rfl
  have hs := ((ListData.slow S).analytic_coeff h.corner w.1.1.2).comp_of_eq
    ((analyticAt_snd.comp hx).prod hv) rfl
  have he := ((ListData.quick E β).analytic_coeff h.corner w.1.2.1).comp_of_eq
    ((analyticAt_fst.comp hy).prod hv) rfl
  exact ((analyticAt_fst.comp hx).prod hs).prod (he.prod hv)
omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem field_eq {a : Info Q m n} {u v : ℝ} (h : Positive (a.2.2,u,v)) {t : ℝ} (ht : t ∈ Time) (z : ℝ) :
    (kernel S E β).field f (coeff S E β (a,u,v),t,z) = (v-u)*velocity S E β f a (u+(v-u)*t) z := by
  let w := affine (a.2.2,u,v)
  have hi := h.corner.pos.trans_le (h.corner.line_mem ht).1
  have hs := (ListData.slow S).identity h a.1.2 hi
  have he := (ListData.quick E β).identity h a.2.1 hi
  change powers S _ w (line w t) = _ at hs
  change quick E β _ w (line w t) = _ at he
  simp only [Residual.field,kernel,coeff,zero_mul,sub_zero]
  dsimp only [w] at hs he
  rw [hs,he,h.width_eq,h.line_eq]
  rfl
variable {K : Set Q} {ρ R d : ℝ} {S E β} (A : Kit f K d ρ R S E β)
public def Kit.slowCap (_ : Kit f K d ρ R S E β) := d/Real.exp ‖S.r‖
public def Kit.fastCap := A.G.cap/Real.exp ‖β‖
theorem Kit.slow_pos : 0 < A.slowCap := div_pos A.slowPos (Real.exp_pos _)
theorem Kit.fast_pos : 0 < A.fastCap := div_pos A.G.pos (Real.exp_pos _)
variable (O : Domain Q) (δ : ℝ)
public def Kit.dom : Domain (Arg Q m n × ℝ) :=
  inputBox (both (O.pull Prod.fst (fun _ => analyticAt_fst))
    ((ampBox A.slowCap).pull Prod.snd (fun _ => analyticAt_snd))) A.fastCap A.G.cap A.low δ
theorem Kit.mem_dom (x : Arg Q m n × ℝ) : x ∈ (A.dom O δ).U ↔
    x.1.1.1 ∈ O.U ∧ ‖x.1.1.2‖ < A.slowCap ∧ ‖x.1.2.1‖ < A.fastCap ∧
    x.1.2.2 ∈ (domain A.low δ).U ∧ |x.2| < A.G.cap := by
  unfold dom
  rw [mem_inputBox _ A.fast_pos A.G.pos,mem_both]
  simp only [Domain.pull,mem_preimage,mem_ampBox A.slow_pos,and_assoc]
theorem Kit.admissible (hO : O.U ⊆ K) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    {x : Arg Q m n × ℝ} (hx : x ∈ (A.dom O δ).U) : At S E β A.G x.1 ∧ |x.2| < A.G.cap := by
  obtain ⟨ho,hs,he,hv,hz⟩ := (A.mem_dom O δ x).mp hx
  have hl := ((mem_domain _ _ hd).mp hv).1
  exact ⟨⟨corner A.positive.le hd hd' hv,hO ho,(le_div_iff₀ (Real.exp_pos _)).mp hs.le,
    (le_div_iff₀ (Real.exp_pos _)).mp he.le,fun i => (A.slope i).trans
    (mul_le_mul_of_nonneg_right hl.le (E.positive i).le)⟩,hz⟩
end
end Hilbert16.Interior.Additive.Annulus
end -- module Hilbert16.Interior.AnnulusData
section -- module Hilbert16.Interior.AnnulusRule
namespace Hilbert16.Interior.Additive.Annulus
open Dulac Filter Set Function Assembly
open scoped Topology
noncomputable section
variable {P Q Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {m n : ℕ}
public structure Label (P Q : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (m n : ℕ) where
  S : Profile m
  E : Profile n
  β : Amplitudes n
  f : KernelArg (Ordinary Q m) n → ℝ
  O : Domain Q
  K : Set Q
  sub : O.U ⊆ K
  d : ℝ
  ρ : ℝ
  R : ℝ
  A : Kit f K d ρ R S E β
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1/2
  D : Frame (P × Plane)
  g : P × Plane → Info Q m n
  analytic : ∀ z ∈ D.region.U, AnalyticAt ℝ g z.1
  positive : ∀ z ∈ D.region.U, 0 < D.t z
  detune : ∀ z ∈ D.region.U, |(g z.1).2.2 / D.t z| < 1/2
namespace Label
variable (L : Label P Q m n)
theorem ready {p : P × Plane} {x y : Plane} (h : (p,x,y) ∈ L.D.base.U) :
    Positive ((L.g p).2.2,L.D.time p x,L.D.time p y) := by
  obtain ⟨hx,_,hl⟩ := (L.D.mem_base _ _).mp h
  exact ⟨L.positive _ hx,sub_pos.mp hl,L.detune _ hx⟩
variable [CompleteSpace Q]
public def rule : L.D.Transfer (Arg Q m n) where
  coeff v := coeff L.S L.E L.β (L.g v.1,v.2)
  analytic_coeff v hv := by
    have hg := L.analytic _ ((L.D.mem_base _ _).mp hv).1
    have hc := analytic_coeff L.S L.E L.β (w := (L.g v.1,(L.D.times v).2)) (L.ready hv)
    exact hc.comp_of_eq ((hg.comp_of_eq (analyticAt_fst (p := L.D.times v)) rfl).prod analyticAt_snd) rfl
  F := (kernel L.S L.E L.β).field L.f
  dom := L.A.dom L.O L.δ
  solves _ h := by
    obtain ⟨ha,hz⟩ := L.A.admissible _ _ L.sub L.pos.le L.small h
    exact (ha.solve hz.le).1
public def Relation (p : P) (V : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ x ∈ U, L.D.Regular (p,x) V U ∧ ∀ u ∈ U, |L.D.state (p,x) u| ≤ L.R →
    fderiv ℝ (L.D.state (p,x)) u (V u) =
      velocity L.S L.E L.β L.f (L.g (p,x)) (L.D.time (p,x) u) (L.D.state (p,x) u)*L.D.speed (p,x) V u
variable {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}
theorem matching (he : L.Relation p V U) : L.rule.Matches p V U := by
  intro x y hr ha
  let D := L.D
  let q := L.g (p,x)
  obtain ⟨h,hh⟩ := he _ hr.start
  let a := D.time (p,x) x
  let b := D.time (p,x) y
  let c := coeff L.S L.E L.β (q,a,b)
  have hi : Positive (q.2.2,a,b) := L.ready (h.base hr)
  obtain ⟨hk,h₀⟩ := L.A.admissible _ _ L.sub L.pos.le L.small (x := (c,D.state (p,x) x)) ha
  obtain ⟨hval,hbound,_⟩ := hk.solve h₀.le
  refine h.exact_bounded hr hval hbound (fun u hu ht hz => ?_)
  let s := D.clock (p,x) (x,y) u
  have hs : a+(b-a)*s = D.time (p,x) u := by
    change a+(b-a)*((D.time (p,x) u-a)/(b-a)) = _
    rw [mul_div_cancel₀ _ (sub_pos.mpr hi.up).ne']
    ring
  have hv : (s,D.state (p,x) u) ∈ Strip L.R := ⟨ht,abs_le.mp hz⟩
  refine ⟨?_,(hk.regular hv).analytic hv⟩
  change (b-a)*fderiv ℝ (L.D.state (p,x)) u (V u) =
    (kernel L.S L.E L.β).field L.f (coeff L.S L.E L.β (q,a,b),s,_) * _
  rw [field_eq _ _ _ hi (show s ∈ Time from ht),hs,hh _ hu hz,mul_assoc]
public def Small (p : P) (x q : Plane) : Prop :=
  let a := L.g (p,x)
  let t := L.D.time (p,x) q
  ‖(ListData.slow L.S).val a.1.2 a.2.2 t‖ < (ListData.slow L.S).cap L.A.slowCap ∧
    ‖(ListData.quick L.E L.β).val a.2.1 a.2.2 t‖ < (ListData.quick L.E L.β).cap L.A.fastCap
/-- Endpoint smallness is for the pure factors of the already
centred equation. The full physical state need only be small
at the input, and can be centred there at zero. -/
theorem serves (S : Slots (Arg Q m n) Z) (hr : Surface.Runs V U x y)
    (he : L.Relation p V U) (hE : (L.g (p,x)).1.1 ∈ L.O.U)
    (hq : L.A.low < L.D.time (p,x) x) (hd : |(L.g (p,x)).2.2 / L.D.time (p,x) x| < L.δ)
    (hx : L.Small p x x) (hy : L.Small p x y) (hz : |L.D.state (p,x) x| < L.A.G.cap) :
    ∃ z, Nonempty (Physical (L.rule.graph S).anchored.rule p V (x,y) z) := by
  have h := (he _ hr.start).1
  have hi := L.ready (h.base hr)
  refine L.rule.anchored S hr h (L.matching he) ((L.A.mem_dom _ _ _).mpr ⟨hE,?_,?_,?_,hz⟩)
  · exact (ListData.slow L.S).bound hi L.A.slow_pos hx.1 hy.1
  · exact (ListData.quick L.E L.β).bound hi L.A.fast_pos hx.2 hy.2
  exact (mem_domain _ _ L.pos.le).mpr ⟨hq,hi.lower_lt,hd⟩
end Label
end
end Hilbert16.Interior.Additive.Annulus
end -- module Hilbert16.Interior.AnnulusRule
section -- module Hilbert16.Interior.Reverse
namespace Hilbert16.Assembly
open Dulac Filter Set Function
open scoped Topology
noncomputable section
variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
public def swap : Ends →L[ℝ] Ends :=
  (ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)
public def flipAux : Ends × Z →L[ℝ] Ends × Z :=
  (swap.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
public def flipAll : P × Ends × Z →L[ℝ] P × Ends × Z :=
  (ContinuousLinearMap.fst ℝ _ _).prod (flipAux.comp (ContinuousLinearMap.snd ℝ _ _))
public def flipRule (R : Rule P Z) : Rule P Z where
  dom := R.dom.pull flipAll (flipAll (P := P) (Z := Z)).analyticAt
  f := R.f ∘ flipAll
  analytic _ h := (R.analytic _ h).comp ((flipAll (P := P) (Z := Z)).analyticAt _)
variable {R : Rule P Z} {p : P} {u : Z} {V : Plane → Plane} {x y : Plane} {U : Set Plane}
theorem reverse_run (h : Surface.Runs V U x y) : Surface.Runs (-V) U y x := by
  obtain ⟨T,γ,hT,h₀,h₁,hd⟩ := h
  refine ⟨T,fun t => γ (T-t),hT,by simp [h₁],by simp [h₀],fun t ht => ?_⟩
  obtain ⟨hf,hm⟩ := hd (T-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  exact ⟨by simpa [comp_def] using hf.scomp t ((hasDerivAt_id' t).const_sub T),hm⟩
public def Physical.flip (h : Physical R p (-V) (y,x) u) : Physical (flipRule R) p V (x,y) u where
  inside := h.inside
  graph := h.graph
  regular := h.regular
  U := h.U
  open_U := h.open_U
  passage := by simpa using reverse_run h.passage
  residual := h.residual ∘ swap
  analytic := h.analytic.comp_of_eq (swap.analyticAt _) rfl
  nonzero := by
    intro he
    have hd := (h.analytic.differentiableAt.hasFDerivAt.comp (x,y) swap.hasFDerivAt).fderiv
    rw [hd] at he
    apply h.nonzero
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun he (swap v)
  reduced := by
    have hc : Tendsto flipAux (𝓝 ((x,y),u)) (𝓝 ((y,x),u)) := (flipAux (Z := Z)).continuous.continuousAt
    exact hc.eventually h.reduced
  vanishes := by
    have hc : Tendsto swap (𝓝 (x,y)) (𝓝 (y,x)) := swap.continuous.continuousAt
    filter_upwards [hc.eventually h.vanishes] with b hb hR
    exact hb (reverse_run hR)
end
end Hilbert16.Assembly
end -- module Hilbert16.Interior.Reverse
section -- module Hilbert16.Interior.BoxRules
namespace Hilbert16.Interior.Box
open Dulac Filter Set Function Assembly
open scoped Topology
noncomputable section
variable {Q : Type} {n : ℕ} (B : Box Q n)
theorem choose {L b δ m : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b) (hm : 0 < m)
    (hδ : 0 < δ) (h : m*b*charge B.r L < m*Real.exp (-B.r)*δ) :
    ∃ long, |B.weights long L b 1| < δ ∧ |B.weights long L b 2| < δ ∧
      |B.weights long L b 3| < δ ∧ 0 < gap long L := by
  obtain ⟨h₁,h₂,h₃⟩ := Frame.small_gains hb B.nonneg hL hm h
  rcases le_total L 1 with hlow | hhigh
  · refine ⟨false,?_⟩
    simp [weights,abs_of_nonneg (mul_nonneg hL hb),h₁ hlow,hδ,gap]; linarith
  have he := h₂ hhigh
  have hh : 0 < gap true L := by unfold gap; norm_num; linarith
  refine ⟨true,?_⟩
  cases hw : B.weighted
  · have hv := h₃ (by simp [r,hw])
    simp [weights,hw,abs_of_nonneg (mul_nonneg hL hb),hv,hδ,abs_of_nonneg hb,he,hh]
  simp [weights,hw,hδ,abs_of_nonneg hb,he,hh]
variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {B} {E : Domain Q} {K : Set Q} {ρ R : ℝ} (A : B.Kit E K ρ R)
  {D : Frame P} {g : P →L[ℝ] Params Q n}
  {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane} {m σ : ℝ}
/-- Unit with a fixed sign and a positive lower bound in physical coordinates. -/
public def Unit (B : Box Q n) (D : Frame P) (g : P →L[ℝ] Params Q n)
    (p : P) (U : Set Plane) (m σ : ℝ) : Prop :=
  ∀ q ∈ U, m ≤ σ*B.f ((g p).1,B.X (g p) (D.time p q),D.state p q)
theorem gain_bound (h : D.Regular p V U) (hr : Surface.Runs V U x y)
    (he : B.Relation D g p V U) (hb : 0 ≤ (g p).2.2)
    (hs : |σ| = 1) (hu : B.Unit D g p U m σ) :
    m*B.amount (g p) (D.time p x,D.time p y)*charge B.r (D.length p (x,y)) ≤
      |D.state p y-D.state p x| := by
  apply h.action hr B.start B.r m (g p).2.2 σ hs
  intro q hq
  have hf := mul_le_mul_of_nonneg_right (hu q hq)
    (mul_nonneg (mul_nonneg hb (wave_positive B.start B.r (D.time p q)).le) (h.inc q hq).le)
  rw [he q hq]
  unfold gain
  linarith
theorem Kit.covers (h : D.Regular p V U) (hr : Surface.Runs V U x y)
    (he : B.Relation D g p V U) (hE : (g p).1 ∈ E.U) (hb : 0 ≤ (g p).2.2)
    (hs : |σ| = 1) (hm : 0 < m) (hu : B.Unit D g p U m σ)
    (ha : ‖B.X (g p) (D.time p x)‖ < A.cap) (hc : ‖B.X (g p) (D.time p y)‖ < A.cap)
    (hz : |D.state p x| < A.cap)
    (hbin : |D.state p y-D.state p x| < m*Real.exp (-B.r)*A.cap) :
    ∃ l, D.args (A.rule D g l).coeff (p,x,y) ∈ (A.rule D g l).dom.U := by
  have hh := (gain_bound h hr he hb hs hu).trans_lt hbin
  have hb' : 0 ≤ B.amount (g p) (D.time p x,D.time p y) :=
    mul_nonneg hb (wave_positive ..).le
  obtain ⟨l,h₁,h₂,h₃,h₄⟩ := B.choose (h.positive hr).le hb' hm A.pos hh
  refine ⟨l,(A.mem_domain _ _).mpr ⟨(Model.mem_domain _ A.pos _).mpr ?_,h₃,h₄⟩⟩
  exact ⟨hE,B.amplitudes_bound _ _ _ _ ha hc,h.positive hr,zero_lt_one,
    h₃.trans (A.one.trans_lt (by norm_num)),h₁,h₂,hz⟩
/-- The rules depend on the box data and the clock regime alone. -/
theorem Kit.serves [CompleteSpace Q] (S : Slots (Args Q n) Z) (h : D.Regular p V U)
    (hr : Surface.Runs V U x y) (he : B.Relation D g p V U) (hz : ∀ q ∈ U, |D.state p q| ≤ R)
    (hE : (g p).1 ∈ E.U) (hb : 0 ≤ (g p).2.2) (hs : |σ| = 1) (hm : 0 < m)
    (hu : B.Unit D g p U m σ)
    (ha : ‖B.X (g p) (D.time p x)‖ < A.cap) (hc : ‖B.X (g p) (D.time p y)‖ < A.cap)
    (h₀ : |D.state p x| < A.cap)
    (hbin : |D.state p y-D.state p x| < m*Real.exp (-B.r)*A.cap) :
    ∃ l z, Nonempty (Physical ((A.rule D g l).graph S).rule p V (x,y) z) := by
  obtain ⟨l,hl⟩ := A.covers h hr he hE hb hs hm hu ha hc h₀ hbin
  exact ⟨l,_,(A.rule D g l).physical S h (A.consistent h he hz l) hr hl⟩
end
end Hilbert16.Interior.Box
end -- module Hilbert16.Interior.BoxRules
section -- module Hilbert16.Interior.SmallAction
namespace Hilbert16.Interior.Box
open Dulac Set Filter Function Assembly
open scoped Topology
noncomputable section
variable {Q : Type} {n : ℕ} (B : Box Q n)
public def Gains (L b δ : ℝ) : Prop :=
  (L ≤ 1 → L*|b| < δ) ∧ (1 ≤ L → |b| < δ) ∧ (B.weighted = false → L*|b| < δ)
theorem gains_of_charge {L b δ : ℝ} (hL : 0 ≤ L)
    (h : |b| * charge B.r L < Real.exp (-B.r)*δ) : B.Gains L b δ := by
  obtain ⟨h₁,h₂,h₃⟩ := Frame.small_gains (m := 1) (δ := δ) (abs_nonneg b) B.nonneg hL zero_lt_one
    (by simpa using h)
  exact ⟨h₁,h₂,fun he => h₃ (by simp [r,he])⟩
theorem gains_of_tiny {L b δ : ℝ} (hw : B.weighted = true) (h : |b| < δ) : B.Gains L b δ :=
  ⟨fun hL => (mul_le_of_le_one_left (abs_nonneg _) hL).trans_lt h,fun _ => h,by simp [hw]⟩
theorem gains_of_zero {L δ : ℝ} (hd : 0 < δ) : B.Gains L 0 δ := by simp [Gains,hd]
theorem signed_choose {L b δ : ℝ} (hL : 0 ≤ L) (hd : 0 < δ) (h : B.Gains L b δ) :
    ∃ long, |B.weights long L b 1| < δ ∧ |B.weights long L b 2| < δ ∧
      |B.weights long L b 3| < δ ∧ 0 < gap long L := by
  rcases le_total L 1 with hlow | hhigh
  · refine ⟨false,?_⟩
    simp [weights,abs_mul,abs_of_nonneg hL,h.1 hlow,hd,gap]
    linarith
  have he := h.2.1 hhigh
  have hh : 0 < gap true L := by unfold gap; norm_num; linarith
  refine ⟨true,?_⟩
  cases hw : B.weighted
  · simp [weights,hw,abs_mul,abs_of_nonneg hL,h.2.2 hw,hd,he,hh]
  simp [weights,hw,hd,he,hh]
variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
public structure Label (P Q : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (n : ℕ) where
  B : Box Q n
  O : Domain Q
  K : Set Q
  ρ : ℝ
  R : ℝ
  A : B.Kit O K ρ R
  D : Frame (P × Plane)
  g : P × Plane → Params Q n
  analytic : ∀ z ∈ D.region.U, AnalyticAt ℝ g z.1
namespace Label
variable (L : Label P Q n)
public def rule (long : Bool) : L.D.Transfer (Args Q n) where
  coeff v := L.B.coeff long (L.g v.1,v.2)
  analytic_coeff v hv := by
    have hg := L.analytic _ ((L.D.mem_base _ _).mp hv).1
    have hc := L.B.analytic_coeff long (L.g v.1,(L.D.times v).2)
    exact hc.comp_of_eq ((hg.comp_of_eq (analyticAt_fst (p := L.D.times v)) rfl).prod analyticAt_snd) rfl
  F := (L.B.model long).field
  dom := L.A.domain long
  solves _ h := L.A.solves _ (Model.domain_sub L.O L.A.subset L.A.pos h.1.1)
public def Relation (p : P) (V : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ x ∈ U, L.D.Regular (p,x) V U ∧ ∀ u ∈ U, |L.D.state (p,x) u| ≤ L.R →
    let a := L.g (p,x)
    let t := L.D.time (p,x) u
    fderiv ℝ (L.D.state (p,x)) u (V u) =
      L.B.gain a t * L.B.f (a.1,L.B.X a t,L.D.state (p,x) u) * L.D.speed (p,x) V u
variable {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}
theorem matching (long : Bool) (he : L.Relation p V U) : (L.rule long).Matches p V U := by
  intro x y hr ha
  let D := L.D
  let q := L.g (p,x)
  obtain ⟨h,hh⟩ := he _ hr.start
  let a := D.time (p,x) x
  let b := D.time (p,x) y
  let c := L.B.coeff long (q,a,b)
  have hi : 0 < b-a := h.positive hr
  have ha' : (c,D.state (p,x) x) ∈ Model.corner L.K L.A.cap :=
    Model.domain_sub L.O L.A.subset L.A.pos ha.1.1
  have hc : Model.Input L.K L.ρ c := ⟨ha'.1,ha'.2.1.trans L.A.small,ha'.2.2.1,ha'.2.2.2.1⟩
  refine h.exact_bounded hr (L.A.solves long ha') (L.A.room long _ ha') (fun u hu ht hz => ?_)
  let s := D.clock (p,x) (x,y) u
  have hs : a+(b-a)*s = D.time (p,x) u := by
    change a+(b-a)*((D.time (p,x) u-a)/(b-a)) = _
    rw [mul_div_cancel₀ _ hi.ne']
    ring
  refine ⟨?_,(L.B.model long).analytic_field (L.B.model_regular L.A.regular _) hc ⟨ht,abs_le.mp hz⟩⟩
  change (b-a)*fderiv ℝ (L.D.state (p,x)) u (V u) =
    (L.B.model long).field (L.B.coeff long (q,a,b),s,_) * _
  rw [L.B.val_field,hs,hh _ hu hz]
  dsimp only [D,q]
  ring
public def peakGain (p : P) (x y : Plane) :=
  L.B.amount (L.g (p,x)) (L.D.time (p,x) x,L.D.time (p,x) y)
theorem serves [CompleteSpace Q] (S : Slots (Args Q n) Z) (hr : Surface.Runs V U x y)
    (he : L.Relation p V U) (hE : (L.g (p,x)).1 ∈ L.O.U)
    (hc : L.B.Gains (L.D.length (p,x) (x,y)) (L.peakGain p x y) L.A.cap)
    (hx : ‖L.B.X (L.g (p,x)) (L.D.time (p,x) x)‖ < L.A.cap)
    (hy : ‖L.B.X (L.g (p,x)) (L.D.time (p,x) y)‖ < L.A.cap) (hz : |L.D.state (p,x) x| < L.A.cap) :
    ∃ l z, Nonempty (Physical ((L.rule l).graph S).anchored.rule p V (x,y) z) := by
  have h := (he _ hr.start).1
  obtain ⟨l,h₁,h₂,h₃,h₄⟩ := L.B.signed_choose (h.positive hr).le L.A.pos hc
  refine ⟨l,(L.rule l).anchored S hr h (L.matching l he)
    ((L.A.mem_domain _ _).mpr ⟨(Model.mem_domain _ L.A.pos _).mpr ?_,h₃,h₄⟩)⟩
  exact ⟨hE,L.B.amplitudes_bound _ _ _ _ hx hy,h.positive hr,zero_lt_one,
    h₃.trans (L.A.one.trans_lt (by norm_num)),h₁,h₂,hz⟩
end Label
end
end Hilbert16.Interior.Box
end -- module Hilbert16.Interior.SmallAction
section -- module Hilbert16.Interior.TwoClock
namespace Hilbert16.Interior.TwoClock
open Dulac Set Filter Function
open scoped Topology
noncomputable section
public structure Rates (n : ℕ) where
  left : Fin n → Bool
  α : Fin n → ℝ
  β : Fin n → ℝ
namespace Rates
variable {n : ℕ} (T : Rates n)
public def speed (v : Plane) (i : Fin n) := T.α i*v.1 + T.β i*v.2
public def val (a : Amplitudes n) (v : Plane) (t : ℝ) (i : Fin n) :=
  a i * layer (T.left i) 1 (T.speed v i) t
public def physical (a : Amplitudes n) (k t : ℝ) (i : Fin n) :=
  a i * wave (T.left i) (T.α i+T.β i*k) t
public def coeff (a : Amplitudes n) (k : ℝ) (v : Plane) (i : Fin n) :=
  T.physical a k (peak (T.left i) v) i
theorem identity (a : Amplitudes n) (k x y s : ℝ) :
    T.val (T.coeff a k (x,y)) (y-x,k*(y-x)) s = T.physical a k (x+(y-x)*s) := by
  funext i
  have he : T.speed (y-x,k*(y-x)) i = (T.α i+T.β i*k)*(y-x) := by unfold speed; ring
  simp only [val,coeff,physical,wave_layer,show x+(y-x) = y by ring,he,layer,one_mul,mul_assoc]
theorem coeff_bound {a : Amplitudes n} {k x y d : ℝ}
    (hx : ‖T.physical a k x‖ < d) (hy : ‖T.physical a k y‖ < d) : ‖T.coeff a k (x,y)‖ < d := by
  refine (pi_norm_lt_iff ((norm_nonneg _).trans_lt hx)).mpr fun i => ?_
  unfold coeff peak
  split
  · exact (norm_le_pi_norm _ i).trans_lt hx
  exact (norm_le_pi_norm _ i).trans_lt hy
theorem norm_bound {a : Amplitudes n} {v : Plane} {t : ℝ} (ht : t ∈ Time)
    (h : ∀ i, 0 ≤ T.speed v i) : ‖T.val a v t‖ ≤ ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs,val,abs_mul,abs_of_pos (layer_positive ..)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (layer_le_one _ zero_le_one (h i) ht)).trans
    (norm_le_pi_norm a i)
theorem fast_bound {a : Amplitudes n} {v : Plane} {t d r : ℝ} (ht : t ∈ Time)
    (ha : ‖a‖ ≤ d) (i : Fin n) (h : r*v.1 ≤ T.speed v i) :
    |T.val a v t i| ≤ d*layer (T.left i) r v.1 t := by
  have hside : 0 ≤ side (T.left i) t := by cases T.left i <;> simp [side,ht.1,ht.2]
  have hgap : layer (T.left i) 1 (T.speed v i) t ≤ layer (T.left i) r v.1 t :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by simpa using neg_le_neg h) hside)
  rw [val,abs_mul,abs_of_pos (layer_positive ..)]
  exact mul_le_mul ((norm_le_pi_norm a i).trans ha) hgap (layer_positive ..).le ((norm_nonneg _).trans ha)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
theorem analytic_speed (v : Plane) (i : Fin n) : AnalyticAt ℝ (fun x => T.speed x i) v :=
  (analyticAt_const.mul analyticAt_fst).add (analyticAt_const.mul analyticAt_snd)
theorem analytic_val {a : P → Amplitudes n} {v : P → Plane} {t : P → ℝ}
    (ha : AnalyticAt ℝ a p) (hv : AnalyticAt ℝ v p) (ht : AnalyticAt ℝ t p) :
    AnalyticAt ℝ (fun w => T.val (a w) (v w) (t w)) p :=
  analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp ha i).mul
    (analytic_layer _ _ ((T.analytic_speed _ i).comp hv) ht)
theorem analytic_coeff {a : P → Amplitudes n} {v : P → Plane} {k : P → ℝ}
    (ha : AnalyticAt ℝ a p) (hv : AnalyticAt ℝ v p) (hk : AnalyticAt ℝ k p) :
    AnalyticAt ℝ (fun w => T.coeff (a w) (k w) (v w)) p := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  have hr : AnalyticAt ℝ (fun w => T.α i+T.β i*k w) p := analyticAt_const.add (analyticAt_const.mul hk)
  have ht : AnalyticAt ℝ (fun w => rate (T.left i) (T.α i+T.β i*k w)) p := by
    cases T.left i
    · exact hr
    exact hr.neg
  exact (analyticAt_pi_iff.mp ha i).mul (ht.mul ((analytic_peak _ _).comp hv)).rexp'
end Rates
end
end Hilbert16.Interior.TwoClock
end -- module Hilbert16.Interior.TwoClock
section -- module Hilbert16.Interior.Cone
namespace Hilbert16.Interior.TwoClock
open Dulac Set Filter Function
open scoped Topology
noncomputable section
variable {m n : ℕ}
public structure Cone (m n : ℕ) where
  slow : Rates m
  fast : Rates n
  minimum : Fin n → ℝ
  positive : ∀ i, 0 < minimum i
  low : ℝ
  high : ℝ
  nonneg : 0 ≤ low
namespace Cone
variable (D : Cone m n)
public def envelope : Profile n := ⟨D.fast.left,D.minimum,D.positive⟩
public def slopes (t : ℝ) : Prop :=
  D.low < t ∧ t < D.high ∧ (∀ i, 0 < D.slow.α i+D.slow.β i*t) ∧
    ∀ i, D.minimum i < D.fast.α i+D.fast.β i*t
public def closed (p : Plane) : Prop :=
  0 ≤ p.1 ∧ D.low*p.1 ≤ p.2 ∧ p.2 ≤ D.high*p.1 ∧ (∀ i, 0 ≤ D.slow.speed p i) ∧
    ∀ i, D.minimum i*p.1 ≤ D.fast.speed p i
public def region : Domain Plane :=
  let O := Domain.whole.restrict (fun p : Plane => p.1) (fun _ _ => analyticAt_fst)
  let O := O.restrict (fun p => p.2-D.low*p.1) (fun _ _ => analyticAt_snd.sub (analyticAt_const.mul analyticAt_fst))
  let O := O.restrict (fun p => D.high*p.1-p.2) (fun _ _ => (analyticAt_const.mul analyticAt_fst).sub analyticAt_snd)
  let A := Domain.all fun i => Domain.whole.restrict (fun p : Plane => D.slow.speed p i)
    (fun x _ => D.slow.analytic_speed x i)
  let B := Domain.all fun i => Domain.whole.restrict (fun p : Plane => D.fast.speed p i-D.minimum i*p.1)
    (fun x _ => (D.fast.analytic_speed x i).sub (analyticAt_const.mul analyticAt_fst))
  both O (both A B)
theorem mem_region (p : Plane) : p ∈ D.region.U ↔
    0 < p.1 ∧ D.low*p.1 < p.2 ∧ p.2 < D.high*p.1 ∧ (∀ i, 0 < D.slow.speed p i) ∧
      ∀ i, D.minimum i*p.1 < D.fast.speed p i := by
  unfold region
  simp only [mem_both,Domain.mem_all,Domain.whole,Domain.restrict,mem_inter_iff,mem_preimage,mem_Ioi,
    mem_univ,true_and,sub_pos,and_assoc]
theorem corner {p : Plane} (h : p ∈ D.region.U) : D.closed p := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (D.mem_region _).mp h
  exact ⟨h₁.le,h₂.le,h₃.le,fun i => (h₄ i).le,fun i => (h₅ i).le⟩
theorem on_graph {t L : ℝ} (hL : 0 < L) (ht : D.slopes t) : (L,t*L) ∈ D.region.U := by
  refine (D.mem_region _).mpr ⟨hL,mul_lt_mul_of_pos_right ht.1 hL,
    mul_lt_mul_of_pos_right ht.2.1 hL,fun i => ?_,fun i => ?_⟩
  · simpa [Rates.speed,add_mul,mul_assoc] using mul_pos (ht.2.2.1 i) hL
  simpa [Rates.speed,add_mul,mul_assoc] using mul_lt_mul_of_pos_right (ht.2.2.2 i) hL
end Cone
end
end Hilbert16.Interior.TwoClock
end -- module Hilbert16.Interior.Cone
section -- module Hilbert16.Interior.TwoRates
namespace Hilbert16.Interior.TwoClock
open Dulac Set Filter Function
open scoped Topology
noncomputable section
public abbrev Ordinary (Q : Type) (m : ℕ) := Q × Amplitudes m
public abbrev Input (Q : Type) (m n : ℕ) := Ordinary Q m × Amplitudes n × Plane
variable {m n : ℕ} {Q : Type} (D : Cone m n)
public def Cone.kernel : Residual (Input Q m n) (Ordinary Q m) n where
  ordinary x := (x.1.1.1,D.slow.val x.1.1.2 x.1.2.2 x.2.1)
  fast x := D.fast.val x.1.2.1 x.1.2.2 x.2.1
  factor x := x.1.2.2.1
  damping _ := 0
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : KernelArg (Ordinary Q m) n → ℝ}
  {K : Set Q} {d ρ R : ℝ}
public abbrev working (K : Set Q) (d : ℝ) : Set (Ordinary Q m) := K ×ˢ Metric.closedBall 0 d
variable (G : Envelope f (working K d) ρ R D.envelope)
public structure At (w : Input Q m n) : Prop where
  cone : D.closed w.2.2
  inside : w.1.1 ∈ K
  slow : ‖w.1.2‖ ≤ d
  fast : ‖w.2.1‖ ≤ G.cap
variable {D G} {w : Input Q m n}
theorem At.regular (h : At D G w) {u : Plane} (hu : u ∈ Strip R) :
    Residual.At G D.kernel w w.2.2.1 u := by
  have h₀ : AnalyticAt ℝ (fun v : Input Q m n × Plane => v.1.1) (w,u) := analyticAt_fst.comp analyticAt_fst
  have h₁ : AnalyticAt ℝ (fun v : Input Q m n × Plane => v.1.2) (w,u) := analyticAt_snd.comp analyticAt_fst
  have hv := analyticAt_snd.comp h₁
  have ht : AnalyticAt ℝ (fun v : Input Q m n × Plane => v.2.1) (w,u) := analyticAt_fst.comp analyticAt_snd
  refine ⟨(analyticAt_fst.comp h₀).prod (D.slow.analytic_val (analyticAt_snd.comp h₀) hv ht),
    D.fast.analytic_val (analyticAt_fst.comp h₁) hv ht, analyticAt_fst.comp hv,analyticAt_const,
    ⟨h.inside,mem_closedBall_zero_iff.mpr ((D.slow.norm_bound hu.1 h.cone.2.2.2.1).trans h.slow)⟩,
    G.controls (fun i => D.fast.fast_bound hu.1 h.fast i (h.cone.2.2.2.2 i)),
    le_of_eq (abs_of_nonneg h.cone.1),le_rfl⟩
theorem At.solve [CompleteSpace Q] (h : At D G w) {v : ℝ} (hv : |v| ≤ G.cap) :
    (w,v) ∈ valid (D.kernel.field f) ∧
      (∀ t ∈ Time, |solution (D.kernel.field f) (w,v) t| < R) ∧
      AnalyticAt ℝ (endpoint (D.kernel.field f)) (w,v) :=
  Residual.solve h.cone.1 hv (fun _ hu => h.regular hu)
variable (D) (O : Domain Q)
public def product {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : Domain X) (B : Domain Y) : Domain (X × Y) :=
  both (A.pull Prod.fst (fun _ => analyticAt_fst)) (B.pull Prod.snd (fun _ => analyticAt_snd))
theorem mem_product {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : Domain X) (B : Domain Y) (x : X × Y) :
    x ∈ (product A B).U ↔ x.1 ∈ A.U ∧ x.2 ∈ B.U := mem_both ..
public def Cone.domain (d δ : ℝ) : Domain (Input Q m n × ℝ) :=
  product (product (product O (ampBox d)) (product (ampBox δ) D.region))
    (window Domain.whole id (fun _ => analyticAt_id) δ)
theorem Cone.mem_domain {δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (v : Input Q m n × ℝ) :
    v ∈ (D.domain O d δ).U ↔ v.1.1.1 ∈ O.U ∧ ‖v.1.1.2‖ < d ∧ ‖v.1.2.1‖ < δ ∧
      v.1.2.2 ∈ D.region.U ∧ |v.2| < δ := by
  simp only [domain,mem_product,mem_ampBox hd,mem_ampBox hδ,mem_window _ _ _ hδ.le,
    Domain.whole,mem_univ,true_and,id_eq,and_assoc]
theorem Cone.admits (G : Envelope f (working K d) ρ R D.envelope) (hO : O.U ⊆ K) (hd : 0 < d)
    {v : Input Q m n × ℝ} (hv : v ∈ (D.domain O d G.cap).U) : At D G v.1 ∧ |v.2| ≤ G.cap := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (D.mem_domain O hd G.pos v).mp hv
  exact ⟨⟨D.corner h₄,hO h₁,h₂.le,h₃.le⟩,h₅.le⟩
end
end Hilbert16.Interior.TwoClock
end -- module Hilbert16.Interior.TwoRates
section -- module Hilbert16.Interior.TwoGraphs
namespace Hilbert16.Interior.TwoClock
open Dulac Set Filter Function Assembly
open scoped Topology
noncomputable section
public abbrev Info (Q : Type) (m n : ℕ) := Ordinary Q m × Amplitudes n × ℝ
namespace Cone
variable {m n : ℕ} {Q : Type} (C : Cone m n) (f : KernelArg (Ordinary Q m) n → ℝ)
public def coeff (w : Info Q m n × Plane) : Input Q m n :=
  let a := w.1
  let k := a.2.2
  let L := w.2.2-w.2.1
  ((a.1.1,C.slow.coeff a.1.2 k w.2),C.fast.coeff a.2.1 k w.2,L,k*L)
public def velocity (a : Info Q m n) (t z : ℝ) :=
  let u := (a.1.1,C.slow.physical a.1.2 a.2.2 t)
  f (u,C.fast.physical a.2.1 a.2.2 t,z)-f (u,0,z)
theorem field_eq (a : Info Q m n) (u v s z : ℝ) :
    C.kernel.field f (C.coeff (a,u,v),s,z) = (v-u)*C.velocity f a (u+(v-u)*s) z := by
  simp only [Residual.field,kernel,coeff,velocity,Rates.identity,zero_mul,sub_zero]
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
theorem analytic_coeff (w : Info Q m n × Plane) : AnalyticAt ℝ C.coeff w := by
  have hx : AnalyticAt ℝ (fun q : Info Q m n × Plane => q.1.1) w := analyticAt_fst.comp analyticAt_fst
  have hy : AnalyticAt ℝ (fun q : Info Q m n × Plane => q.1.2) w := analyticAt_snd.comp analyticAt_fst
  have hk := analyticAt_snd.comp hy
  have hL : AnalyticAt ℝ (fun q : Info Q m n × Plane => q.2.2-q.2.1) w :=
    (analyticAt_snd.comp analyticAt_snd).sub (analyticAt_fst.comp analyticAt_snd)
  have ha := C.slow.analytic_coeff (analyticAt_snd.comp hx) analyticAt_snd hk
  have hb := C.fast.analytic_coeff (analyticAt_fst.comp hy) analyticAt_snd hk
  exact ((analyticAt_fst.comp hx).prod ha).prod (hb.prod (hL.prod (hk.mul hL)))
end Cone
end
end Hilbert16.Interior.TwoClock
end -- module Hilbert16.Interior.TwoGraphs
section -- module Hilbert16.Interior.TwoRule
namespace Hilbert16.Interior.TwoClock
open Dulac Filter Set Function Assembly
open scoped Topology
noncomputable section
variable {P Q Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {m n : ℕ}
public structure Label (P Q : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (m n : ℕ) where
  C : Cone m n
  f : KernelArg (Ordinary Q m) n → ℝ
  O : Domain Q
  K : Set Q
  sub : O.U ⊆ K
  d : ℝ
  ρ : ℝ
  R : ℝ
  G : Envelope f (working K d) ρ R C.envelope
  pos : 0 < d
  D : Frame (P × Plane)
  g : P × Plane → Info Q m n
  analytic : ∀ z ∈ D.region.U, AnalyticAt ℝ g z.1
namespace Label
variable (L : Label P Q m n)
variable [CompleteSpace Q]
public def rule : L.D.Transfer (Input Q m n) where
  coeff v := L.C.coeff (L.g v.1,v.2)
  analytic_coeff v hv := by
    have hg := L.analytic _ ((L.D.mem_base _ _).mp hv).1
    have hc := L.C.analytic_coeff (L.g v.1,(L.D.times v).2)
    exact hc.comp_of_eq ((hg.comp_of_eq (analyticAt_fst (p := L.D.times v)) rfl).prod analyticAt_snd) rfl
  F := L.C.kernel.field L.f
  dom := L.C.domain L.O L.d L.G.cap
  solves _ h := by
    obtain ⟨ha,hz⟩ := L.C.admits L.O L.G L.sub L.pos h
    exact (ha.solve hz).1
public def Relation (p : P) (V : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ x ∈ U, L.D.Regular (p,x) V U ∧ ∀ u ∈ U, |L.D.state (p,x) u| ≤ L.R →
    fderiv ℝ (L.D.state (p,x)) u (V u) =
      L.C.velocity L.f (L.g (p,x)) (L.D.time (p,x) u) (L.D.state (p,x) u)*L.D.speed (p,x) V u
variable {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}
theorem matching (he : L.Relation p V U) : L.rule.Matches p V U := by
  intro x y hr ha
  let D := L.D
  let q := L.g (p,x)
  obtain ⟨h,hh⟩ := he _ hr.start
  let a := D.time (p,x) x
  let b := D.time (p,x) y
  let c := L.C.coeff (q,a,b)
  have hi : 0 < b-a := h.positive hr
  obtain ⟨hk,h₀⟩ := L.C.admits L.O L.G L.sub L.pos (v := (c,D.state (p,x) x)) ha
  obtain ⟨hval,hbound,_⟩ := hk.solve h₀
  refine h.exact_bounded hr hval hbound (fun u hu ht hz => ?_)
  let s := D.clock (p,x) (x,y) u
  have hs : a+(b-a)*s = D.time (p,x) u := by
    change a+(b-a)*((D.time (p,x) u-a)/(b-a)) = _
    rw [mul_div_cancel₀ _ hi.ne']
    ring
  have hv : (s,D.state (p,x) u) ∈ Strip L.R := ⟨ht,abs_le.mp hz⟩
  refine ⟨?_,(hk.regular hv).analytic hv⟩
  change (b-a)*fderiv ℝ (L.D.state (p,x)) u (V u) =
    L.C.kernel.field L.f (L.C.coeff (q,a,b),s,_) * _
  rw [L.C.field_eq,hs,hh _ hu hz,mul_assoc]
public def Small (p : P) (x q : Plane) : Prop :=
  let a := L.g (p,x)
  let t := L.D.time (p,x) q
  ‖L.C.slow.physical a.1.2 a.2.2 t‖ < L.d ∧ ‖L.C.fast.physical a.2.1 a.2.2 t‖ < L.G.cap
theorem serves (S : Slots (Input Q m n) Z) (hr : Surface.Runs V U x y)
    (he : L.Relation p V U) (hE : (L.g (p,x)).1.1 ∈ L.O.U)
    (hc : L.C.slopes (L.g (p,x)).2.2) (hx : L.Small p x x) (hy : L.Small p x y)
    (hz : |L.D.state (p,x) x| < L.G.cap) :
    ∃ z, Nonempty (Physical (L.rule.graph S).anchored.rule p V (x,y) z) := by
  have h := (he _ hr.start).1
  refine L.rule.anchored S hr h (L.matching he)
    ((L.C.mem_domain L.O L.pos L.G.pos _).mpr ⟨hE,?_,?_,?_,hz⟩)
  · exact L.C.slow.coeff_bound hx.1 hy.1
  · exact L.C.fast.coeff_bound hx.2 hy.2
  exact L.C.on_graph (h.positive hr) hc
end Label
end
end Hilbert16.Interior.TwoClock
end -- module Hilbert16.Interior.TwoRule
section -- module Hilbert16.Interior.Library
namespace Hilbert16.Interior
open Dulac Set Function Assembly
noncomputable section
variable (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
public structure FiniteSpace where
  X : Type
  [group : NormedAddCommGroup X]
  [space : NormedSpace ℝ X]
  [dim : FiniteDimensional ℝ X]
public instance (F : FiniteSpace) : NormedAddCommGroup F.X := F.group
public instance (F : FiniteSpace) : NormedSpace ℝ F.X := F.space
public instance (F : FiniteSpace) : FiniteDimensional ℝ F.X := F.dim
public def pack [FiniteDimensional ℝ P] : FiniteSpace := {X := P}
public structure Entry where
  input : FiniteSpace
  rule : ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z], Slots input.X Z → Bool → Rule P Z
  test : P → (Plane → Plane) → Set Plane → Plane → Plane → Prop
  serves : ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (S : Slots input.X Z)
    (p : P) (V : Plane → Plane) (U : Set Plane) (x y : Plane),
    Surface.Runs V U x y → test p V U x y → ∃ b z, Nonempty (Physical (rule Z S b) p V (x,y) z)
variable {P} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] {m n : ℕ}
namespace Entry
public def small (L : Box.Label P Q n) : Entry P where
  input := pack (Args Q n)
  rule _ _ _ S b := ((L.rule b).graph S).anchored.rule
  test p V U x y :=
    L.Relation p V U ∧ (L.g (p,x)).1 ∈ L.O.U ∧
    L.B.Gains (L.D.length (p,x) (x,y)) (L.peakGain p x y) L.A.cap ∧
    ‖L.B.X (L.g (p,x)) (L.D.time (p,x) x)‖ < L.A.cap ∧
    ‖L.B.X (L.g (p,x)) (L.D.time (p,x) y)‖ < L.A.cap ∧ |L.D.state (p,x) x| < L.A.cap
  serves := by
    rintro _ _ _ S p V U x y hr ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact L.serves S hr h₁ h₂ h₃ h₄ h₅ h₆
public def box {B : Box Q n} {O : Domain Q} {K : Set Q} {ρ R : ℝ}
    (A : B.Kit O K ρ R) (D : Frame P) (g : P →L[ℝ] Box.Params Q n) : Entry P where
  input := pack (Args Q n)
  rule _ _ _ S b := ((A.rule D g b).graph S).rule
  test p V U x y :=
    D.Regular p V U ∧ B.Relation D g p V U ∧ (∀ q ∈ U, |D.state p q| ≤ R) ∧
    (g p).1 ∈ O.U ∧ 0 ≤ (g p).2.2 ∧ ‖B.X (g p) (D.time p x)‖ < A.cap ∧
    ‖B.X (g p) (D.time p y)‖ < A.cap ∧ |D.state p x| < A.cap ∧
    ∃ m σ, |σ| = 1 ∧ 0 < m ∧ B.Unit D g p U m σ ∧
      |D.state p y-D.state p x| < m*Real.exp (-B.r)*A.cap
  serves := by
    rintro _ _ _ S p V U x y hr ⟨h,hE,hR,hO,hb,hx,hy,h₀,m,σ,hs,hm,hu,hg⟩
    exact A.serves S h hr hE hR hO hb hs hm hu hx hy h₀ hg
public def root {B : Damped Q n} {O : Domain Q} {K : Set Q} {ρ R : ℝ}
    (A : B.Kit O K ρ R) (J : Domain Plane) (D : Frame P) (g : P →L[ℝ] Box.Params Q n) : Entry P where
  input := pack (Damped.Independent Q n)
  rule _ _ _ S _ := ((A.rule J D g).graph S).rule
  test p V U x y :=
    D.Regular p V U ∧ B.Relation D g p V U ∧ (∀ q ∈ U, |D.state p q| ≤ R) ∧
    (g p).1 ∈ O.U ∧ 0 < (g p).2.2 ∧ ‖B.toBox.X (g p) (D.time p x)‖ < A.cap ∧
    ‖B.toBox.X (g p) (D.time p y)‖ < A.cap ∧ |D.state p x| < A.cap ∧
    (B.coeff (g p,D.time p x,D.time p y)).2.2 ∈ J.U
  serves := by
    rintro _ _ _ S p V U x y hr ⟨h,hE,hR,hO,hb,hx,hy,h₀,hJ⟩
    exact ⟨true,A.serves J S h hr hE hR hO hb hx hy h₀ hJ⟩
public def large {B : Box Q n} {O : Domain Q} {K : Set Q} {ρ R : ℝ}
    (A : Additive.Kit B O K ρ R) (D : Frame P) (up : Bool) (g : P →L[ℝ] Box.Params Q n) : Entry P where
  input := pack (Additive.Input Q n)
  rule _ _ _ S _ := ((A.rule D up g).graph S).rule
  test p V U x y :=
    D.Regular p V U ∧ (∀ u ∈ U, |Additive.detuning D up g (p,u)| < A.width) ∧
    Additive.Relation B D up g p V U ∧ (∀ q ∈ U, |D.state p q| ≤ R) ∧ (g p).1 ∈ O.U ∧
    ‖B.X (g p) (D.time p x)‖ < Additive.cap B.layers A.amplitude ∧
    ‖B.X (g p) (D.time p y)‖ < Additive.cap B.layers A.amplitude ∧
    |D.state p x| < A.G.cap ∧ A.low < Additive.q up (D.time p x,D.time p y)
  serves := by
    rintro _ _ _ S p V U x y hr ⟨h,hs,hE,hR,hO,hx,hy,h₀,hq⟩
    exact ⟨true,A.serves S h hs hr hE hR hO hx hy h₀ hq⟩
public def annulus (L : Additive.Annulus.Label P Q m n) : Entry P where
  input := pack (Additive.Annulus.Arg Q m n)
  rule _ _ _ S _ := (L.rule.graph S).anchored.rule
  test p V U x y :=
    L.Relation p V U ∧ (L.g (p,x)).1.1 ∈ L.O.U ∧
    L.A.low < L.D.time (p,x) x ∧ |(L.g (p,x)).2.2 / L.D.time (p,x) x| < L.δ ∧
    L.Small p x x ∧ L.Small p x y ∧ |L.D.state (p,x) x| < L.A.G.cap
  serves := by
    rintro _ _ _ S p V U x y hr ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
    exact ⟨true,L.serves S hr h₁ h₂ h₃ h₄ h₅ h₆ h₇⟩
public def two (L : TwoClock.Label P Q m n) : Entry P where
  input := pack (TwoClock.Input Q m n)
  rule _ _ _ S _ := (L.rule.graph S).anchored.rule
  test p V U x y :=
    L.Relation p V U ∧ (L.g (p,x)).1.1 ∈ L.O.U ∧ L.C.slopes (L.g (p,x)).2.2 ∧
    L.Small p x x ∧ L.Small p x y ∧ |L.D.state (p,x) x| < L.G.cap
  serves := by
    rintro _ _ _ S p V U x y hr ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨true,L.serves S hr h₁ h₂ h₃ h₄ h₅ h₆⟩
end Entry
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Library
section -- module Hilbert16.Interior.Terminal
namespace Hilbert16.Interior
open Dulac Set Function Assembly
noncomputable section
variable (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
/-- Closed list of the six real normal forms. A form cannot
supply an unrelated endpoint function or matching relation. -/
public inductive Terminal where
  | small (Q : FiniteSpace) (n : ℕ) (L : Box.Label P Q.X n)
  | box (Q : FiniteSpace) (n : ℕ) (B : Box Q.X n) (O : Domain Q.X)
      (K : Set Q.X) (ρ R : ℝ) (A : B.Kit O K ρ R) (D : Frame P) (g : P →L[ℝ] Box.Params Q.X n)
  | root (Q : FiniteSpace) (n : ℕ) (B : Damped Q.X n) (O : Domain Q.X) (K : Set Q.X)
      (ρ R : ℝ) (A : B.Kit O K ρ R) (J : Domain Plane) (D : Frame P) (g : P →L[ℝ] Box.Params Q.X n)
  | large (Q : FiniteSpace) (n : ℕ) (B : Box Q.X n) (O : Domain Q.X) (K : Set Q.X)
      (ρ R : ℝ) (A : Additive.Kit B O K ρ R) (D : Frame P) (up : Bool) (g : P →L[ℝ] Box.Params Q.X n)
  | annulus (Q : FiniteSpace) (m n : ℕ) (L : Additive.Annulus.Label P Q.X m n)
  | two (Q : FiniteSpace) (m n : ℕ) (L : TwoClock.Label P Q.X m n)
variable {P}
public def Terminal.entry : Terminal P → Entry P
  | .small _ _ L => Entry.small L
  | .box _ _ _ _ _ _ _ A D g => Entry.box A D g
  | .root _ _ _ _ _ _ _ A J D g => Entry.root A J D g
  | .large _ _ _ _ _ _ _ A D b g => Entry.large A D b g
  | .annulus _ _ _ L => Entry.annulus L
  | .two _ _ _ L => Entry.two L
variable {k : ℕ} (D : Fin k → Terminal P)
public abbrev Store := ∀ i : Fin k, (D i).entry.input.X × ℝ
public def slots (d : ℕ) (i : Fin k) : Slots (D i).entry.input.X (Aux d (Store D)) where
  put := (ContinuousLinearMap.inr ℝ _ _).comp ((ContinuousLinearMap.inr ℝ _ _).comp
    (ContinuousLinearMap.single ℝ (fun j : Fin k => (D j).entry.input.X × ℝ) i))
  get := (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    (ContinuousLinearMap.snd ℝ _ _))
  undo := by intro v; simp
public abbrev Choice (k : ℕ) := Fin k × Bool × Bool
public def rules (d : ℕ) (a : Choice k) : Assembly.Rule P (Aux d (Store D)) :=
  let r := (D a.1).entry.rule _ (slots D d a.1) a.2.1
  if a.2.2 then r else flipRule r
public def Fits (p : P) (V : Plane → Plane) (U : Set Plane) (x y : Plane) : Prop :=
  ∃ i, (D i).entry.test p V U x y ∨ (D i).entry.test p (-V) U y x
theorem serves (d : ℕ) {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}
    (h : Fits D p V U x y) (hr : Surface.Runs V U x y) :
    ∃ b z, Nonempty (Physical (rules D d b) p V (x,y) z) := by
  obtain ⟨i,h|h⟩ := h
  · obtain ⟨b,z,hz⟩ := (D i).entry.serves _ (slots D d i) p V U x y hr h
    exact ⟨(i,b,true),z,hz⟩
  obtain ⟨b,z,⟨hz⟩⟩ := (D i).entry.serves _ (slots D d i) p (-V) U y x (reverse_run hr) h
  exact ⟨(i,b,false),z,⟨hz.flip⟩⟩
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Terminal
section -- module Hilbert16.Interior.Atlas
namespace Hilbert16.Interior
open Dulac Set Function Assembly
noncomputable section
public abbrev Ambient (d : ℕ) (P : Type) := (Connector.Label → Connector.Data d) × P
public def data (d : ℕ) (A B : Poly) :=
  Classical.epsilon (fun v : Connector.Data d => Connector.system v = field A B)
theorem data_correct {d : ℕ} {A B : Poly} (ha : A.totalDegree ≤ d) (hb : B.totalDegree ≤ d) :
    Connector.system (data d A B) = field A B :=
  Classical.epsilon_spec (Connector.polynomial_system ha hb)
variable (d : ℕ) (P α : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
public def project (l : Connector.Label) : Ambient d P →L[ℝ] Connector.Data d :=
  (ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℝ _ _)
public def param (f : Poly → Poly → P) (A B : Poly) : Ambient d P :=
  (fun l => Connector.orient l (data d A B),f A B)
public structure Atlas where
  count : ℕ
  exceptions : ℕ
  size : ℕ
  ordinary : Poly → Poly → P
  chart : Fin size → Terminal (Ambient d P)
  cells : ∀ A B : Poly, A.totalDegree ≤ d → B.totalDegree ≤ d → A ≠ 0 →
    Geometry.Subdivision (Metric.ball 0 1) α count exceptions (field A B)
  fits : ∀ (A B : Poly) (hA : A.totalDegree ≤ d) (hB : B.totalDegree ≤ d) (hn : A ≠ 0)
    (i : α) (x y : Plane), Surface.Runs (field A B) ((cells A B hA hB hn).cell i) x y →
    ∃ U, ((cells A B hA hB hn).cell i) ⊆ U ∧ Fits chart (param d P ordinary A B) (field A B) U x y
variable {d P α} (A : Atlas d P α)
public def Atlas.prepared : Prepared d (Ambient d P) (Store A.chart) α (Choice A.size) where
  n := A.count
  m := A.exceptions
  param := param d P A.ordinary
  project := project d P
  fieldData P Q hP hQ := ⟨data d P Q,data_correct hP hQ,fun _ => rfl⟩
  cells := A.cells
  interior := rules A.chart d
  serves P Q hP hQ hn i _ _ x _ y _ hr := by
    obtain ⟨U,hu,hfit⟩ := A.fits P Q hP hQ hn i x y hr
    apply serves A.chart d hfit
    obtain ⟨T,γ,ht,hx,hy,h⟩ := hr
    exact ⟨T,γ,ht,hx,hy,fun t ht => ⟨(h t ht).1,hu (h t ht).2⟩⟩
theorem Atlas.systems [FiniteDimensional ℝ P] (B : Connector.Transfer d)
    (hf : ∀ w : A.prepared.Words, (system (A.prepared.rules B w)).HF) : PreparedSystems d :=
  ⟨Ambient d P,Store A.chart,α,Choice A.size,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,A.prepared,B,hf⟩
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Atlas
section -- module Hilbert16.Elimination
noncomputable section
namespace Hilbert16
public def AtlasElimination (d : ℕ) : Prop :=
  ∃ (P α : Type)
    (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P)
    (A : Interior.Atlas d P α) (B : Connector.Transfer d),
      ∀ w : A.prepared.Words, Continuation.Eliminable (Assembly.system (A.prepared.rules B w))
theorem AtlasElimination.systems {d : ℕ} (h : AtlasElimination d) : Assembly.PreparedSystems d := by
  obtain ⟨P,α,_,_,_,A,B,h⟩ := h
  exact A.systems B (fun w => Continuation.Eliminable.hereditary (h w))
theorem theoremA_of_elimination (h : ∀ d : ℕ, 1 ≤ d → AtlasElimination d) : TheoremA :=
  Assembly.theoremA_of_prepared fun d hd => (h d hd).systems
end Hilbert16
end
end -- module Hilbert16.Elimination
section -- module Hilbert16.Realization.Test
noncomputable section
namespace Hilbert16.Flags.Layout
open Filter Set Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {M A B U p : ℝ} {N : ℕ}
/-- The defect supports allowed on a working scale. The parameter
r is both a lower bound on the angular margins and a rate of decay. -/
public inductive Damped (A B U r : ℝ) (i : Fin (n+1)) (z : ℂ) : ℂ → Prop
  | zero : Damped A B U r i z 0
  | junction (k : Fin (n+1)) (inner : i < k) (sector : L.FirstSector a b B 2 k z)
      (collar : L.rate a b k z.re * L.cosine a b k z ≤ 1)
      {v} (bound : ‖v‖ ≤ Real.exp (-r * L.junctionWeight a b k z.re)) : Damped A B U r i z v
  | cutoff (k j : Fin (n+1)) (s : Option (Fin (n+1))) (inner : i ≤ k)
      (sector : L.FirstSector a b B 2 k z)
      (dep : L.dep j) (order : k < j) (lead : L.child j ≤ k) (secondary : ∀ h ∈ s, h ≤ k)
      (buffer : ∃ t ∈ Icc 2 U, 0 ≤ (L.sideFn a b k A t z).re)
      (margin : i < k → r ≤ L.rate a b k z.re * L.cosine a b k z)
      {v} (bound : ‖v‖ ≤ Real.exp (-r * L.cutoffWeight a b j s z)) : Damped A B U r i z v
/-- Geometry when the original backgrounds are holomorphic. -/
public structure Still (M A B p : ℝ) (P Q : CauchyGreen.Band) (i : Fin (n+1)) : Prop where
  geo : L.Geometry a b i B 2 A p 1
  inner : P.D = P.O
  zero : P.δ = 0
  slab : L.SlabData a b i Q.O (L.path a b i) (-B) (extent M)
  deriv : ∀ z ∈ L.angularStrip a b i B 2, ‖deriv (L.path a b i) z‖ ≤ 2 * L.rate a b i z.re
/-- Geometry and defects for a smooth background. The large-slope proxy
can be chosen independently of the adjusted side and scale. -/
public structure MotionData (M A B U p : ℝ) (P Q : CauchyGreen.Band) (i : Fin (n+1)) (r : ℝ) : Prop where
  shape : L.ShapeGeometry a b i B 2 A p 1
  sectorial : ∀ z ∈ P.W, L.FirstSector a b B 2 i z
  wide : ∃ ψ, L.SlabData a b i Q.O ψ (-B) (extent M)
  derivative : ∀ z ∈ L.angularStrip a b i B 2, ∀ w : ℂ, ‖w‖ = 1 →
    ‖fderiv ℝ (L.path a b i) z w‖ ≤ 2 * L.rate a b i z.re
  buffer : ∀ z ∈ P.W, ∃ t ∈ Icc 2 U, 0 ≤ (L.sideFn a b i A t z).re
  damping : r ∈ Icc (0:ℝ) 1
  defect : 0 < r → ∀ z ∈ P.W, ∀ j ≤ i, L.Damped a b A B U r i z (CauchyGreen.dbar (L.path a b j) z)
/-- The side exponent p specifies the working domain. The interval
[2,U] also covers the exponents occurring in the cutoff defects. -/
public structure TestPath (A B U p : ℝ) (drift : Option ℝ := none) where
  M : ℝ
  N : ℕ
  fixed : L.Fixed M
  leading : M ≤ A
  exponent : p ∈ Icc 2 U
  order : U+1 < (N:ℝ)
  rates : ∀ i u, -B ≤ u → PointRate (L.realPath a b i) u
  gaps : ∀ i j, j < i → ∀ u, -B ≤ u → PointRate (L.realPath a b i - L.realPath a b j) u
  along : ∀ i, i ≠ 0 → L.Along a b M A B 2 U 1 N i 0
  ray : ∀ i (u : ℝ), -B ≤ u → L.path a b i u = L.realPath a b i u
  band : Fin (n+1) → CauchyGreen.Band
  log : ∀ i, (band i).f = L.path a b i
  side : ∀ i, (band i).L = L.sideFn a b i A p
  outer : ∀ i, (band i).O = envelope (-B) (L.rate a b i)
  left : ∀ i, (band i).b = -B
  level : ∀ i, (band i).v = L.sideLevel a b i A p
  strip : ∀ i z, L.FirstSector a b B 2 i z → L.Strip M U 1 N i z.im
    (fun k => L.realPath a b k z.re) (fun k => L.rate a b k z.re)
    (fun k => L.path a b k z) (fun k e => (L.sideFn a b k A e z).re)
  status : ∀ i, match drift with
    | none => L.Still a b M A B p (band i) (band (prev i)) i
    | some r => L.MotionData a b M A B U p (band i) (band (prev i)) i r
/-- With zero rate the path supplies the geometry only. In that
case a regular exponential normalization must be supplied separately. -/
public class Driven (drift : Option ℝ) : Prop where
  pos : 0 < drift.getD 1
public instance : Driven none := ⟨one_pos⟩
public abbrev Dynamic (A B U p r : ℝ) := L.TestPath a b A B U p (some r)
namespace TestPath
variable {L a b} (D : L.TestPath a b A B U p) (i : Fin (n+1))
include D in
lemma geo : L.Geometry a b i B 2 A p 1 := (D.status i).geo
lemma inner : (D.band i).D = (D.band i).O := (D.status i).inner
lemma zero : (D.band i).δ = 0 := (D.status i).zero
lemma slab : L.SlabData a b i (D.band (prev i)).O (L.path a b i) (-B) (extent D.M) := (D.status i).slab
include D in
lemma deriv : ∀ z ∈ L.angularStrip a b i B 2, ‖_root_.deriv (L.path a b i) z‖ ≤ 2 * L.rate a b i z.re :=
  (D.status i).deriv
lemma motion {drift : Option ℝ} (T : L.TestPath a b A B U p drift) (j) :
    L.MotionData a b T.M A B U p (T.band j) (T.band (prev j)) j (drift.getD 1) := by
  cases drift with
  | some r => exact T.status j
  | none =>
    have hs (z : ℂ) (hz : z ∈ (T.band j).W) : z ∈ closedRegion B (L.sideLevel a b j A p) := by
      unfold CauchyGreen.Band.W CauchyGreen.widened at hz
      simp only [T.level,T.left,T.zero,zero_div,add_zero] at hz
      exact hz
    have hg (z : ℂ) (hz : z ∈ L.angularStrip a b j B 2) : DifferentiableAt ℂ (L.path a b j) z := by
      have h := ((T.geo j).strip z.re (by linarith [hz.1]) z.im hz.2).2 j le_rfl
      rw [point_re_im] at h
      exact h.differentiableAt
    refine ⟨(T.geo j).shape,?_,⟨_,T.slab j⟩,?_,?_,⟨zero_le_one,le_rfl⟩,?_⟩
    · intro z hz
      obtain ⟨hh,hp,_⟩ := (T.geo j).closed_sector (hs z hz)
      exact ⟨hh.1,(le_div_iff₀ ((T.geo j).at_height hh.1).turn.rate).mp hh.2,hp.le⟩
    · intro z hz w hw
      rw [((hg z hz).hasFDerivAt.restrictScalars ℝ).fderiv]
      change ‖fderiv ℂ (L.path a b j) z w‖ ≤ _
      rw [fderiv_eq_deriv_mul,norm_mul,hw,mul_one]
      exact T.deriv j z hz
    · exact fun z hz => ⟨p,T.exponent,((T.geo j).closed_sector (hs z hz)).2.2⟩
    intro _ z hz k hk
    have ht := ((T.geo j).closed_sector (hs z hz)).1
    have he := ((T.geo j).strip z.re (by linarith [ht.1]) z.im ht.2).2 k hk
    rw [point_re_im] at he
    rw [CauchyGreen.dbar_eq_zero he.differentiableAt]
    exact .zero
lemma shape {drift : Option ℝ} (T : L.TestPath a b A B U p drift) (j) :
    L.ShapeGeometry a b j B 2 A p 1 := (T.motion j).shape
end TestPath
variable {L a b}
lemma Holo.on_smaller {B' Y : ℝ} (h : L.Holo B Y b) (hB : B' ≤ B) : L.Holo B' Y b := by
  have hs : window B' ⊆ window B := fun _ hz => ⟨by linarith [hz.1],hz.2⟩
  exact ⟨fun _ hz => h.analytic _ (hs hz),fun _ hz => h.symmetric _ (hs hz),
    fun _ hz => h.bounded _ (hs hz),fun _ hz => h.rate _ (hs hz)⟩
lemma forward_deriv [l.NeBot] (L : Layout f l n) (B Y : ℝ) (i : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Holo B Y b → ∀ z ∈ L.angularStrip a b i B 2,
      ‖deriv (L.path a b i) z‖ ≤ 2 * L.rate a b i z.re := by
  obtain ⟨_,_,he⟩ := L.forward_estimate B Y 2 1 (show i ≤ i from le_rfl)
  filter_upwards [he 1 one_pos] with a h b hb z hz
  have ht := h b hb z hz
  have hd : 0 ≤ L.rate a b i z.re := by linarith [ht.speed,ht.large]
  have hh := norm_sub_norm_le (deriv (L.path a b i) z) (L.rate a b i z.re : ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg hd] at hh
  linarith [ht.derivative]
/-- One anchor works for every scale and every allowed working exponent. -/
theorem Fixed.testPath_common [l.NeBot] (H : L.Fixed M) (ha : M ≤ A) (B U Y : ℝ) (hN : U+1 < (N:ℝ)) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) Y b → ∀ p ∈ Icc 2 U, ∃ D : L.TestPath a b A B U p,
      D.M = M ∧ D.N = N := by
  classical
  have hA := H.pos.le.trans ha
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  have ht : ∀ᶠ a in l, ∀ i : Fin (n+1), i ≠ 0 → ∀ b, L.Holo B Y b → L.Along a b M A B 2 U 1 N i 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    exact (H.along hi ha hN one_pos).mono fun _ hh _ => hh
  filter_upwards [ht,L.forward_rates B Y,eventually_all.mpr (L.forward_deriv B Y),
    eventually_all.mpr (fun i => L.holomorphic_geometry i B Y U hc hA one_pos),
    eventually_all.mpr (fun i => L.holomorphic_band i B Y U hA 1 le_rfl),
    eventually_all.mpr (fun i => L.forward_slab B Y i (extent_pos M)),
    eventually_all.mpr (H.forward_strip (B := B) (Y := Y) (C := 2) ha hN one_pos)]
    with a ht hr hd hg hP hw hs b hb p hp
  have hb' := hb.on_smaller (show B ≤ B+1 by linarith)
  choose P hf hL ho hD horder hleft hzero hv hm hsector using fun i => hP i b hb p hp
  refine ⟨⟨M,N,H,ha,hp,hN,fun i u hu => (hr b hb' u hu i).1,
    fun i j hj u hu => (hr b hb' u hu i).2 _ hj,fun i hi => ht i hi b hb',
    fun i u hu => L.path_real _ (hb'.real (real_mem_window hu)) i,
    P,hf,hL,ho,hleft,hv,?_,fun i => ⟨hg i b hb p hp,hD i,hzero i,(ho _).symm ▸ hw i b hb,hd i b hb'⟩⟩,rfl,rfl⟩
  intro i z hz
  have hp := (hg i b hb p hp).at_height hz.1
  have he := hs i b hb' _ hz.1 _ ((le_div_iff₀ hp.turn.rate).mpr hz.2.1) (by
    simpa only [phase,point_re_im] using hz.2.2)
  simpa only [sideRe,point_re_im] using he
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Realization.Test
section -- module Hilbert16.Realization.Ordering
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Defects Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {M A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {u ε δ : ℝ}
public def sector (_D : L.TestPath a b A B U p drift) (i : Fin (n+1)) := {z | L.FirstSector a b B 2 i z}
public def margin (_D : L.TestPath a b A B U p drift) (i : Fin (n+1)) (z : ℂ) :=
  L.rate a b i z.re * L.cosine a b i z
public def logRate (i : Fin (n+1)) := rateOf (S := Ici (-B)) (L.realPath a b i) (D.rates i)
public def gapRate (h : j < i) := rateOf (S := Ici (-B)) (L.realPath a b i-L.realPath a b j) (D.gaps _ _ h)
lemma rate_eq (hj : j < i) (hu : -B ≤ u) :
    (D.gapRate hj).speed u = L.rate a b i u - L.rate a b j u :=
  ((D.rates _ _ hu).first.sub (D.rates _ _ hu).first).deriv
include D
lemma rate_pos (i) (hu : -B ≤ u) : 0 < L.rate a b i u := (D.logRate i).speed_pos hu
lemma rate_lt (hj : j < i) (hu : -B ≤ u) : L.rate a b j u < L.rate a b i u := by
  have h := (D.gapRate hj).speed_pos hu
  rw [D.rate_eq hj hu] at h
  exact sub_pos.mp h
lemma sector_mono (hj : j ≤ i) : D.sector i ⊆ D.sector j := by
  rcases hj.eq_or_lt with rfl | hj
  · exact Subset.rfl
  intro z hz
  exact ⟨hz.1,(mul_le_mul_of_nonneg_left (D.rate_lt hj hz.1).le (abs_nonneg _)).trans hz.2.1,
    ((D.strip i z hz).phases j hj).le.trans hz.2.2⟩
lemma nonneg (hz : z ∈ D.sector i) : 0 ≤ L.reScale a b i z := by
  rw [reScale,Complex.exp_re]
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp hz.2.2))
lemma order_cost_of (hj : j < i) (he : 0 < ε) (hd : 0 < δ) (hz : z ∈ D.sector i)
    (hm : ε ≤ D.margin i z)
    (hf : 32*(1+1/ε)/δ * (D.gapRate hj).val z.re ^ 2 ≤ Real.exp (1 * (D.gapRate hj).val z.re)) :
    L.reScale a b j z ≤ δ * L.reScale a b i z := by
  let F := D.gapRate hj
  have hp := D.strip i z hz
  have hq := D.strip j z (D.sector_mono hj.le hz)
  have h := (hp.phases _ hj).ratio he (D.rate_pos i hz.1) (D.rate_lt hj hz.1).le hm
  have hc : 0 ≤ L.cosine a b i z := Real.cos_nonneg_of_mem_Icc (abs_le.mp hz.2.2)
  change _ * F.val z.re ^ 2 ≤ Real.exp (1 * F.val z.re) at hf
  rw [one_mul,div_mul_eq_mul_div,div_le_iff₀ hd] at hf
  have h₁ : 1 + (L.rate a b i z.re - L.rate a b j z.re) / ε ≤ (1+1/ε)*F.val z.re^2 := by
    rw [← D.rate_eq hj hz.1]
    change 1 + F.speed z.re / ε ≤ _
    have hs := div_le_div_of_nonneg_right (F.upper_sq hz.1) he.le
    have hl : 1 ≤ F.val z.re ^ 2 := one_le_pow₀ (by linarith [F.large _ hz.1])
    rw [add_mul,one_mul,one_div_mul_eq_div]
    exact add_le_add hl hs
  let Z := Real.exp (L.realPath a b j z.re)
  have hz' : 0 < Z := Real.exp_pos _
  have heq : Real.exp (F.val z.re) * Z = Real.exp (L.realPath a b i z.re) := by
    change Real.exp (L.realPath a b i z.re - L.realPath a b j z.re) * Real.exp _ = _
    rw [← Real.exp_add,sub_add_cancel]
  calc
    _ ≤ 2 * Z * L.cosine a b j z := hq.amplitude.2
    _ ≤ 2 * Z * (8 * (1 + (L.rate a b i z.re - L.rate a b j z.re)/ε) * L.cosine a b i z) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 2 * Z * (8 * ((1+1/ε) * F.val z.re ^ 2) * L.cosine a b i z) := by gcongr
    _ ≤ δ * (Real.exp (L.realPath a b i z.re) / 2 * L.cosine a b i z) := by
      rw [← heq]
      linarith only [mul_le_mul_of_nonneg_right hf (mul_nonneg hz'.le hc)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp.amplitude.1 hd.le
lemma order_cost (hj : j < i) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ z in far (D.sector i), ε ≤ D.margin i z → L.reScale a b j z ≤ δ * L.reScale a b i z := by
  have ht := (PointRate.grows (D.gaps i j hj)).eventually (poly_exp (32*(1+1/ε)/δ) 2 one_pos)
  obtain ⟨R,hR⟩ := eventually_atTop.mp ht
  exact eventually_far.mpr ⟨R,fun z hz hr hm => D.order_cost_of hj he hd hz hm (hR _ hr)⟩
lemma correction_cost_of (i : Fin (n+1)) (he : 0 < ε) (hd : 0 < δ) (hz : z ∈ D.sector i)
    (hm : ε ≤ D.margin i z) (e : ℝ) (he' : 2 ≤ e)
    (hh : 4/(ε*δ) * L.realPath a b i z.re ^ (9/8:ℝ) ≤ L.realPath a b i z.re ^ (2:ℝ)) :
    ‖correction e (L.path a b i z)‖ ≤ δ * L.reScale a b i z := by
  let x := L.realPath a b i z.re
  let w := L.path a b i z
  have hx : 16 ≤ x := (D.rates _ _ hz.1).large
  have hpos : 0 < L.cosine a b i z := pos_of_mul_pos_right (he.trans_le hm) (D.rate_pos _ hz.1).le
  rw [Real.rpow_two,div_mul_eq_mul_div,div_le_iff₀ (mul_pos he hd)] at hh
  have hh' : 4 * L.rate a b i z.re ≤ x ^ 2 * (ε * δ) := by
    exact (mul_le_mul_of_nonneg_left (D.rates i _ hz.1).upper (by norm_num)).trans hh
  have hl : x/2 ≤ ‖w‖ := by
    have := (abs_le.mp (D.strip i z hz).real_error).1
    change -1 ≤ w.re - x at this
    linarith [Complex.abs_re_le_norm w,le_abs_self w.re]
  have hn : (x/2)^2 ≤ ‖w‖^e := by
    refine (pow_le_pow_left₀ (by linarith) hl 2).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) he'
  have hu : 1 ≤ δ * L.cosine a b i z * (x/2)^2 := by
    apply le_of_mul_le_mul_left _ he
    unfold margin at hm
    linarith [mul_le_mul_of_nonneg_right hh' hpos.le]
  have hn' := hu.trans (mul_le_mul_of_nonneg_left hn (mul_pos hd hpos).le)
  change ‖correction e w‖ ≤ δ * (Complex.exp w).re
  have hw : 0 < ‖w‖ := by linarith
  rw [norm_correction e hw,div_le_iff₀ (Real.rpow_pos_of_pos hw _),Complex.exp_re,Complex.norm_exp]
  change 1 ≤ δ * Real.cos w.im * ‖w‖ ^ e at hn'
  linarith only [mul_le_mul_of_nonneg_left hn' (Real.exp_pos w.re).le]
lemma correction_cost (i : Fin (n+1)) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ z in far (D.sector i), ε ≤ D.margin i z → ∀ e ≥ (2:ℝ),
      ‖correction e (L.path a b i z)‖ ≤ δ * L.reScale a b i z := by
  have ht := (PointRate.grows (D.rates i)).eventually
    (rpow_major (4/(ε*δ)) (by norm_num : (9/8:ℝ)<2))
  obtain ⟨R,hR⟩ := eventually_atTop.mp ht
  exact eventually_far.mpr ⟨R,fun z hz hr hm e he' => D.correction_cost_of i he hd hz hm e he' (hR _ hr)⟩
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Realization.Ordering
section -- module Hilbert16.Realization.Margins
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Defects Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}
lemma side_lower_of (hz : z ∈ D.sector i) (e : ℝ)
    (ht : ∀ j ∈ Finset.Iio i, L.reScale a b j z ≤
      1 / (4 * A * ((Finset.Iio i).card + 1)) * L.reScale a b i z)
    (hc : ‖correction e (L.path a b i z)‖ ≤ 1/4 * L.reScale a b i z) :
    L.reScale a b i z / 2 ≤ (L.sideFn a b i A e z).re := by
  let s := Finset.Iio i
  let δ := 1 / (4 * A * (s.card + 1))
  have ha := D.fixed.pos.trans_le D.leading
  have hh := (Complex.abs_re_le_norm _).trans hc
  have hsum : ∑ j ∈ s, L.reScale a b j z ≤ s.card * (δ * L.reScale a b i z) := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using (Finset.sum_le_sum ht)
  have h₁ : A * s.card * δ ≤ 1/4 := by unfold δ; field_simp; linarith
  have h₂ : A * (∑ j ∈ s, L.reScale a b j z) ≤ 1/4 * L.reScale a b i z := by
    linarith only [mul_le_mul_of_nonneg_left hsum ha.le,mul_le_mul_of_nonneg_right h₁ (D.nonneg hz)]
  have heq : (L.sideFn a b i A e z).re = L.reScale a b i z -
      A * (∑ j ∈ s, L.reScale a b j z) - (correction e (L.path a b i z)).re := by
    simp [sideFn,reScale,s]
  rw [heq]
  linarith only [h₂,le_of_abs_le hh]
lemma side_lower (i : Fin (n+1)) (he : 0 < ε) :
    ∀ᶠ z in far (D.sector i), ε ≤ D.margin i z → ∀ e ≥ (2:ℝ),
      L.reScale a b i z / 2 ≤ (L.sideFn a b i A e z).re := by
  let s := Finset.Iio i
  let δ := 1 / (4 * A * (s.card + 1))
  have ha := D.fixed.pos.trans_le D.leading
  have hd : 0 < δ := by unfold δ; positivity
  have ht : ∀ᶠ z in far (D.sector i), ∀ j ∈ s, ε ≤ D.margin i z →
      L.reScale a b j z ≤ δ * L.reScale a b i z :=
    (eventually_all_finset s).mpr fun j hj => D.order_cost (Finset.mem_Iio.mp hj) he hd
  have hc := D.correction_cost i he (by norm_num : (0:ℝ)<1/4)
  filter_upwards [ht,hc,(eventually_mem_principal (D.sector i)).filter_mono inf_le_right]
    with z ht hc hz hm e hE
  exact D.side_lower_of hz e (fun j hj => ht j hj hm) (hc hm e hE)
lemma request (he : 0 < ε) (J : ℝ) : ∃ K, Request D.M 2 U ε J K D.N := by
  have ht := D.exponent.1.trans D.exponent.2
  obtain ⟨K,_,h⟩ := exists_request D.M 2 U ε J ht he
  refine ⟨K,{h with polynomial := D.order, order := ?_}⟩
  exact_mod_cast (show (2:ℝ) ≤ D.N by linarith [D.order])
/-- Any smaller positive margin is admissible after a finite shift. -/
theorem adjusted (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) 1) :
    ∃ B' ≤ B, L.Along a b D.M A B' 2 U ε D.N i 0 := by
  have ht : ∀ᶠ u : ℝ in atTop, ∀ j, ∀ z ∈ D.sector j, u ≤ z.re → ε ≤ D.margin j z →
      ∀ e ≥ (2:ℝ), L.reScale a b j z / 2 ≤ (L.sideFn a b j A e z).re := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨d,hd⟩ := eventually_far.mp (D.side_lower j he.1)
    exact (eventually_ge_atTop d).mono fun _ hu z hz hr => hd z hz (hu.trans hr)
  obtain ⟨u,hu,h₀⟩ := ((eventually_ge_atTop (-B)).and ht).exists
  let H := D.along i hi
  have h (v) (hv : - -u ≤ v) : -B ≤ v := by linarith
  refine ⟨-u,by linarith,?_,fun v hv => H.floor _ (h _ hv),fun v hv => H.large _ (h _ hv),
    fun r hr v hv => H.dep r hr _ (h _ hv),?_⟩
  · exact ⟨convex_Ici _,hi,H.track.fixed,fun j v hv => D.rates j v (h _ hv),
      fun j k hk v hv => D.gaps j k hk v (h _ hv),fun v hv => H.track.adjacent _ (h _ hv)⟩
  intro j z hz
  have hz' : z ∈ D.sector j := ⟨h _ hz.1,hz.2⟩
  let K := D.strip _ _ hz'
  refine { K with nest := ?_, lower := ?_ }
  · intro k hk
    exact (max_le_max_left _ he.2).trans (K.nest k hk)
  exact fun e hE hη => h₀ j z hz' (by linarith [hz.1]) hη e hE.1
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Realization.Margins
section -- module Hilbert16.Realization.Zones
noncomputable section
open Set Filter Topology
namespace Hilbert16.Gluing
lemma far_re (O : Set ℂ) : Tendsto Complex.re (far O) atTop :=
  tendsto_comap.mono_left inf_le_left
lemma far_mem (O : Set ℂ) : ∀ᶠ z in far O, z ∈ O :=
  (eventually_mem_principal _).filter_mono inf_le_right
lemma far_le {O W : Set ℂ} (h : ∀ᶠ z in far O, z ∈ W) : far O ≤ far W :=
  le_inf inf_le_left (le_principal_iff.mpr h)
lemma far_mono {O W : Set ℂ} (h : O ⊆ W) : far O ≤ far W := far_le ((far_mem O).mono h)
end Hilbert16.Gluing
namespace Hilbert16.Flags.Layout.TestPath
open Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}
public def zone (i : Fin (n+1)) := (D.band i).W
public def core (_D : L.TestPath a b A B U p drift) (i : Fin (n+1)) (ε : ℝ) :=
  CauchyGreen.closedTube (-B) (L.innerLevel a b i B ε)
lemma zone_eq (D : L.TestPath a b A B U p) (i) : D.zone i = closedRegion B (L.sideLevel a b i A p) := by
  unfold zone CauchyGreen.Band.W CauchyGreen.widened
  simp only [D.level,D.left,D.zero,zero_div,add_zero]
  rfl
lemma zone_sector (i) : D.zone i ⊆ D.sector i := (D.motion i).sectorial
lemma zone_buffer (D : L.TestPath a b A B U p) (hz : z ∈ D.zone i) : 0 ≤ (L.sideFn a b i A p z).re :=
  ((D.shape i).closed_sector (D.zone_eq i ▸ hz)).2.2
lemma zone_of (hz : z ∈ D.sector i) (ht : 0 ≤ (L.sideFn a b i A p z).re) : z ∈ D.zone i := by
  have hm := (le_div_iff₀ (D.rate_pos _ hz.1)).mpr hz.2.1
  have hh := ((D.shape i).sign hz.1 (v := z.im) (by simpa only [min_self] using hm)).2
  rw [sideRe,point_re_im] at hh
  have hv := le_of_not_gt fun hr => ht.not_gt (hh.mpr hr)
  have hu : (D.band i).b ≤ z.re := (D.left i).trans_le hz.1
  have hf := (D.band i).δ_nonneg
  exact ⟨hu,le_trans ((D.level i).symm ▸ hv)
    (le_add_of_nonneg_right (div_nonneg hf (hf.trans ((D.band i).margin _ hu).1.le)))⟩
lemma zone_iff (D : L.TestPath a b A B U p) (hz : z ∈ D.sector i) :
    z ∈ D.zone i ↔ 0 ≤ (L.sideFn a b i A p z).re := ⟨D.zone_buffer,D.zone_of hz⟩
include D in
lemma levels (i) (he : ε ∈ Ioc (0:ℝ) 1) :
    L.GoodLevels a b i B ε (L.innerLevel a b i B ε) := (D.shape i).good_levels he.1 he.2
lemma core_sector (i) (he : ε ∈ Ioc (0:ℝ) 1) : D.core i ε ⊆ D.sector i :=
  fun z hz => ⟨hz.1,((D.levels i he).short z hz).le,(D.levels i he).sector z hz⟩
lemma core_iff (he : ε ∈ Ioc (0:ℝ) 1) :
    z ∈ D.core i ε ↔ z ∈ D.sector i ∧ ε ≤ D.margin i z := by
  refine ⟨fun hz => ⟨D.core_sector i he hz,(D.levels i he).margin z hz⟩,?_⟩
  rintro ⟨hz,hc⟩
  have hm := (D.shape i).at_height hz.1
  have hr := D.rate_pos i hz.1
  have hh := (le_div_iff₀ hr).mpr hz.2.1
  have he' : 4*ε ≤ L.rate a b i z.re := by linarith [hm.large,he.2]
  have ha := goodAngle_mem he.1 he'
  have ht := (hm.turn.compare ha ⟨abs_nonneg _,hh⟩).1
  rw [(D.shape i).phase_even hz.1 hh,phase,point_re_im] at ht
  refine ⟨hz.1,?_⟩
  rw [innerLevel,max_eq_right hz.1]
  refine ht.mp (le_of_not_gt fun h => ?_)
  have hi := Real.cos_lt_cos_of_nonneg_of_le_pi ha.1.le (hz.2.2.trans (half_le_self Real.pi_pos.le)) h
  rw [Real.cos_abs] at hi
  exact hc.not_gt ((mul_lt_mul_of_pos_left hi hr).trans_eq (goodAngle_bounds he.1 he').2.2)
lemma core_edge (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∈ D.core i ε)
    (hh : |z.im| = L.innerLevel a b i B ε z.re) : D.margin i z = ε := by
  have hg := (D.shape i).at_height hz.1
  have he' : 4*ε ≤ L.rate a b i z.re := by linarith [hg.large,he.2]
  have ht := (hg.turn.hit (goodAngle_mem he.1 he')).2
  have hu := (le_div_iff₀ (D.rate_pos _ hz.1)).mpr (D.core_sector _ he hz).2.1
  have ha := (D.shape i).phase_even hz.1 hu
  rw [hh,innerLevel,max_eq_right hz.1] at ha
  change L.phase a b i z.re (L.goodLevel a b i ε z.re) = _ at ht
  rw [ht,phase,point_re_im] at ha
  unfold margin cosine
  rw [← Real.cos_abs,← ha]
  exact (goodAngle_bounds he.1 he').2.2
lemma core_nested (hj : j < i) : D.sector i ⊆ D.core j 1 :=
  fun z hz => (D.core_iff ⟨one_pos,le_rfl⟩).mpr ⟨D.sector_mono hj.le hz,
    (le_max_left _ _).trans ((D.strip i z hz).nest _ hj)⟩
lemma core_zone (i) (he : ε ∈ Ioc (0:ℝ) 1) : far (D.core i ε) ≤ far (D.zone i) := by
  refine far_le ?_
  filter_upwards [far_mem _,(D.side_lower i he.1).filter_mono (far_mono (D.core_sector i he))]
    with z hz hl
  obtain ⟨hs,hm⟩ := (D.core_iff he).mp hz
  exact D.zone_of hs ((div_nonneg (D.nonneg hs) two_pos.le).trans (hl hm p D.exponent.1))
lemma innerBand (i) (he : ε ∈ Ioc (0:ℝ) 1) :
    (D.band i).InnerBand (-B) (L.innerLevel a b i B ε) ε := by
  have h := D.levels i he
  exact h.inner_band (D.log i)
    (((far_mem _).filter_mono (D.core_zone _ he)).mono (D.band i).W_inner) (junction_tendsto (D.rates i))
    (fun z hz => (D.strip i z (D.core_sector i he hz)).amplitude.1)
include D in
lemma collarData (i) : L.CollarData a b i := by
  intro ε _
  refine eventually_far.mpr ⟨-B,fun z hz hu => ?_⟩
  have hh := (D.strip i z ⟨hu,hz.1,hz.2.1⟩).amplitude
  exact collar_estimate (D.rate_pos _ hu) hz hh.1 hh.2
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Realization.Zones
section -- module Hilbert16.Realization.Blend
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
open Complex
open Real (smoothTransition)
lemma strip_mem (h : z ∈ D.sector i) : z ∈ L.angularStrip a b i B 2 :=
  ⟨h.1,(le_div_iff₀ (D.rate_pos i h.1)).mpr h.2.1⟩
lemma hol (D : L.TestPath a b A B U p) (h : z ∈ D.sector i) : AnalyticAt ℂ (L.path a b i) z := by
  have ht := ((D.geo i).strip z.re (by linarith [h.1]) z.im (D.strip_mem h).2).2 i le_rfl
  rwa [point_re_im] at ht
lemma smooth (h : z ∈ D.sector i) : ContDiffAt ℝ 1 (L.path a b i) z := by
  have ht := ((D.shape i).strip z.re (by linarith [h.1]) z.im (D.strip_mem h).2).2 i le_rfl
  rwa [point_re_im] at ht
lemma margin_smooth (h : z ∈ D.sector i) : ContDiffAt ℝ 1 (D.margin i) z := by
  have hd := ((D.shape i).rate _ h.1).comp z reCLM.contDiff.contDiffAt
  have hi := imCLM.contDiff.contDiffAt.comp z (D.smooth h)
  exact hd.mul hi.cos
lemma core_near (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∈ D.core i ε) (hu : -B < z.re) :
    ∀ᶠ w in 𝓝 z, w ∈ D.sector i := by
  obtain ⟨hs,hm⟩ := (D.core_iff he).mp hz
  have hh := (D.levels i he).short z hz
  have hi : |(L.path a b i z).im| < Real.pi/2 := by
    refine lt_of_le_of_ne hs.2.2 fun h => ?_
    rw [margin,cosine,← Real.cos_abs,h,Real.cos_pi_div_two,mul_zero] at hm
    exact he.1.not_ge hm
  have hc := continuous_im.abs.continuousAt.mul
    (((D.shape i).rate _ hu.le).continuousAt.comp continuous_re.continuousAt)
  have ha := continuous_im.abs.continuousAt.comp (D.smooth hs).continuousAt
  filter_upwards [continuous_re.continuousAt.eventually (eventually_gt_nhds hu),
    hc.eventually (eventually_lt_nhds hh),ha.eventually (eventually_lt_nhds hi)]
    with w h₁ h₂ h₃ using ⟨h₁.le,h₂.le,h₃.le⟩
public def ramp (ε x : ℝ) : ℝ := smoothTransition ((x-ε)/(ε/4))
lemma ramp_smooth (ε : ℝ) : ContDiff ℝ 1 (ramp ε) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
lemma ramp_zero (he : 0 < ε) {x : ℝ} (hx : x ≤ ε) : ramp ε x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity))
lemma ramp_one (he : 0 < ε) {x : ℝ} (hx : 5*ε/4 ≤ x) : ramp ε x = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).mpr (by linarith))
public def blend (i : Fin (n+1)) (ε : ℝ) : ℂ → ℂ :=
  (D.core i ε).indicator (fun z => (ramp ε (D.margin i z) : ℂ))
lemma blend_bounds (i) (ε z) : ‖D.blend i ε z‖ ≤ 1 ∧ ‖1-D.blend i ε z‖ ≤ 1 := by
  unfold blend
  by_cases hz : z ∈ D.core i ε
  · rw [indicator_of_mem hz,← ofReal_one,← ofReal_sub,norm_real,norm_real]
    have hl : 0 ≤ ramp ε (D.margin i z) := smoothTransition.nonneg _
    have hr : ramp ε (D.margin i z) ≤ 1 := smoothTransition.le_one _
    rw [Real.norm_of_nonneg hl,Real.norm_of_nonneg (sub_nonneg.mpr hr)]
    exact ⟨hr,by linarith⟩
  simp only [indicator_of_notMem hz,norm_zero,sub_zero,norm_one,zero_le_one,le_refl,and_self]
lemma blend_zero (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∉ D.core i ε) : D.blend i ε =ᶠ[𝓝 z] 0 := by
  filter_upwards [(CauchyGreen.closedTube_isClosed (D.levels i he).continuous).isOpen_compl.mem_nhds hz]
    with w hw using indicator_of_notMem hw _
lemma blend_formula (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∈ D.core i ε) (hu : -B < z.re) :
    D.blend i ε =ᶠ[𝓝 z] fun w => (ramp ε (D.margin i w) : ℂ) := by
  filter_upwards [D.core_near he hz hu] with w hw
  by_cases hh : w ∈ D.core i ε
  · exact indicator_of_mem hh _
  have hl : D.margin i w ≤ ε := le_of_not_gt fun h => hh ((D.core_iff he).mpr ⟨hw,h.le⟩)
  simp only [blend,indicator_of_notMem hh,ramp_zero he.1 hl,ofReal_zero]
lemma blend_one (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∈ D.sector i) (hu : -B < z.re)
    (hm : 5*ε/4 < D.margin i z) : D.blend i ε =ᶠ[𝓝 z] 1 := by
  have hc := (D.core_iff he).mpr ⟨hz,show ε ≤ D.margin i z by linarith [he.1]⟩
  filter_upwards [D.blend_formula he hc hu,
    (D.margin_smooth hz).continuousAt.eventually (eventually_gt_nhds hm)] with w hw hm
  simp only [hw,ramp_one he.1 hm.le,ofReal_one,Pi.one_apply]
lemma blend_smooth (he : ε ∈ Ioc (0:ℝ) 1) (hu : -B < z.re) : ContDiffAt ℝ 1 (D.blend i ε) z := by
  by_cases hz : z ∈ D.core i ε
  · have h := (ramp_smooth ε).contDiffAt.comp z (D.margin_smooth (D.core_sector i he hz))
    exact (ofRealCLM.contDiff.contDiffAt.comp z h).congr_of_eventuallyEq (D.blend_formula he hz hu)
  exact contDiffAt_const.congr_of_eventuallyEq (D.blend_zero he hz)
lemma blend_edge (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∈ D.core i ε)
    (hh : |z.im| = L.innerLevel a b i B ε z.re) : D.blend i ε z = 0 := by
  rw [blend,indicator_of_mem hz,ramp_zero he.1 (D.core_edge he hz hh).le,ofReal_zero]
lemma blend_active (he : ε ∈ Ioc (0:ℝ) 1) (hu : -B < z.re)
    (hz : z ∉ L.goodCollar a b i ε) : CauchyGreen.dbar (D.blend i ε) z = 0 := by
  by_cases hh : z ∈ D.core i ε
  · obtain ⟨hs,hm⟩ := (D.core_iff he).mp hh
    have ht : 5*ε/4 < D.margin i z := by
      refine lt_of_not_ge fun h => hz ⟨hs.2.1,hs.2.2,?_,?_⟩ <;> unfold margin at hm h <;>
        linarith [he.1]
    rw [dbar_congr (D.blend_one he hs hu ht)]
    exact CauchyGreen.dbar_eq_zero (differentiableAt_const _)
  rw [dbar_congr (D.blend_zero he hh)]
  exact CauchyGreen.dbar_eq_zero (differentiableAt_const _)
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Realization.Blend
section -- module Hilbert16.Realization.Derivative
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
open Complex CauchyGreen
lemma margin_deriv (hz : z ∈ D.sector i) (w : ℂ) :
    fderiv ℝ (D.margin i) z w =
      L.rate a b i z.re * (-Real.sin (L.path a b i z).im * (fderiv ℝ (L.path a b i) z w).im) +
      L.cosine a b i z * (_root_.deriv (L.rate a b i) z.re * w.re) := by
  have hd := (((D.shape i).rate _ hz.1).differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt z reCLM.hasFDerivAt
  have ht := imCLM.hasFDerivAt.comp z ((D.smooth hz).differentiableAt one_ne_zero).hasFDerivAt
  have h := (hd.mul ht.cos).fderiv
  change fderiv ℝ (D.margin i) z = _ at h
  rw [h]
  rfl
lemma margin_deriv_le (hz : z ∈ D.sector i) {w : ℂ} (hw : ‖w‖ = 1) :
    |fderiv ℝ (D.margin i) z w| ≤ 3 * L.realPath a b i z.re^4 := by
  let x := L.realPath a b i z.re
  let d := L.rate a b i z.re
  have hx : 1 ≤ x := le_trans (by norm_num) (D.rates _ _ hz.1).large
  have hd : 0 < d := D.rate_pos _ hz.1
  have hu : d ≤ x^2 := (D.logRate i).upper_sq hz.1
  have ha : |_root_.deriv (L.rate a b i) z.re| ≤ x^2 := by
    refine ((D.rates i _ hz.1).acceleration).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have he : |(fderiv ℝ (L.path a b i) z w).im| ≤ 2 * d := by
    refine (abs_im_le_norm _).trans ?_
    exact (D.motion _).derivative _ (D.strip_mem hz) _ hw
  rw [D.margin_deriv hz]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (D.rate_pos _ hz.1)]
  have hs := Real.abs_sin_le_one (L.path a b i z).im
  have hc : |L.cosine a b i z| ≤ 1 := Real.abs_cos_le_one _
  have hr := (abs_re_le_norm w).trans_eq hw
  calc
    _ ≤ x^2 * (1 * (2*x^2)) + 1 * (x^2 * 1) := by
      have := he.trans (mul_le_mul_of_nonneg_left hu two_pos.le)
      gcongr
    _ ≤ 3*x^4 := by nlinarith only [one_le_pow₀ hx (n := 2),sq_nonneg (x^2-1)]
lemma blend_deriv (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∈ D.core i ε) (hu : -B < z.re) (w : ℂ) :
    fderiv ℝ (D.blend i ε) z w =
      (_root_.deriv (ramp ε) (D.margin i z) * fderiv ℝ (D.margin i) z w : ℝ) := by
  have hm := (D.margin_smooth (D.core_sector i he hz)).differentiableAt one_ne_zero
  have hr := (ramp_smooth ε).differentiable one_ne_zero (D.margin i z)
  have h := (ofRealCLM.hasFDerivAt.comp z (hr.hasDerivAt.comp_hasFDerivAt z hm.hasFDerivAt)).fderiv
  change fderiv ℝ (fun w => (ramp ε (D.margin i w):ℂ)) z = _ at h
  rw [(D.blend_formula he hz hu).fderiv_eq,h]
  rfl
lemma blend_deriv_of (i) (he : ε ∈ Ioc (0:ℝ) 1) {R : ℝ}
    (hR : R ∈ upperBounds ((fun x => |_root_.deriv (ramp ε) x|) '' Icc 0 2))
    (hz : z ∈ L.goodCollar a b i ε) (hu : -B < z.re) :
    ‖dbar (D.blend i ε) z‖ ≤ max 0 R * 3 * L.realPath a b i z.re ^ 4 := by
  let C := max 0 R * 3
  have hC : 0 ≤ C := by unfold C; positivity
  change _ ≤ C * _
  by_cases hm : z ∈ D.core i ε
  swap
  · rw [dbar_congr (D.blend_zero he hm),show dbar 0 z = 0 from dbar_eq_zero (differentiableAt_const _),norm_zero]
    positivity
  have ht : D.margin i z ∈ Icc (0:ℝ) 2 := by
    unfold margin
    constructor <;> linarith [hz.2.2.1,hz.2.2.2,he.1,he.2]
  have hi := (hR (mem_image_of_mem _ ht)).trans (le_max_right 0 R)
  have hd (w : ℂ) (hw : ‖w‖ = 1) : ‖fderiv ℝ (D.blend i ε) z w‖ ≤ C * L.realPath a b i z.re ^ 4 := by
    rw [D.blend_deriv he hm hu,norm_real,Real.norm_eq_abs,abs_mul]
    change _ ≤ max 0 R * 3 * _
    rw [mul_assoc]
    exact mul_le_mul hi (D.margin_deriv_le (D.core_sector i he hm) hw) (abs_nonneg _) (le_max_left _ _)
  have hh := norm_add_le (fderiv ℝ (D.blend i ε) z 1) (I * fderiv ℝ (D.blend i ε) z I)
  rw [norm_mul,norm_I,one_mul] at hh
  unfold dbar
  rw [norm_div,norm_ofNat]
  linarith [hd _ norm_one,hd _ norm_I]
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Realization.Derivative
section -- module Hilbert16.Realization.Lists
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
variable {O O' : Set ℂ} {S T : Terms ℂ} {F G : ℂ → ℂ} {W : ℝ}
public inductive Allowed (i : Fin (n+1)) (ε : ℝ) (z : ℂ) : ℝ → Prop
  | junction (k) (inner : i < k) (sector : z ∈ D.sector k) (collar : D.margin k z ≤ 1) :
      Allowed i ε z (L.junctionWeight a b k z.re)
  | cutoff (k r : Fin (n+1)) (s : Option (Fin (n+1))) (inner : i ≤ k) (sector : z ∈ D.sector k)
      (dep : L.dep r) (order : k < r) (lead : L.child r ≤ k) (secondary : ∀ m ∈ s, m ≤ k)
      (buffer : ∃ t ∈ Icc 2 U, 0 ≤ (L.sideFn a b k A t z).re)
      (margin : i < k → ε ≤ D.margin k z) :
      Allowed i ε z (L.cutoffWeight a b r s z)
public def Shape (i : Fin (n+1)) (ε : ℝ) (O : Set ℂ) (S : Terms ℂ) : Prop :=
  ∀ᶠ z in far O, ∀ t ∈ S, z ∈ t.support → D.Allowed i ε z (t.cost z)
variable {D}
lemma Allowed.shift (h : D.Allowed i ε z W) (hj : j ≤ i) (he : δ ≤ ε)
    (hm : j < i → δ ≤ D.margin i z) : D.Allowed j δ z W := by
  cases h with
  | junction k hk hs hc => exact .junction k (hj.trans_lt hk) hs hc
  | cutoff k r s hk hs hd ho hl hr hb hh =>
    refine .cutoff k r s (hj.trans hk) hs hd ho hl hr hb fun ht => ?_
    rcases hk.eq_or_lt with rfl | hk
    · exact hm ht
    · exact he.trans (hh hk)
lemma Allowed.form (hi : i ≠ 0) (h : D.Allowed (prev i) ε z W) :
    ∃ k X, prev i ≤ k ∧ z ∈ D.sector k ∧ L.DefectForm a b A U ε 1 i k z X W := by
  cases h with
  | junction k hk hs hc =>
    exact ⟨k,_,hk.le,hs,.junction (le_of_not_gt fun h => hk.not_ge (le_prev h)) hc⟩
  | cutoff k r s hk hs hd ho hl hr hb hh =>
    exact ⟨k,_,hk,hs,.cutoff r s hd ho hl hr hb (fun h => hh ((prev_lt hi).trans_le h))⟩
lemma Allowed.last (h : D.Allowed (Fin.last n) ε z W) : False := by
  cases h with
  | junction k hk => exact hk.not_ge (Fin.le_last _)
  | cutoff k r s hk _ _ ho => exact (hk.trans_lt ho).not_ge (Fin.le_last _)
lemma Shape.list (h : D.Shape (prev i) ε O S) (hi : i ≠ 0) (B' : ℝ) :
    L.DefectList a b A B' 2 U ε 1 i O S := by
  intro t ht
  refine eventually_inf_principal.mpr ?_
  filter_upwards [h,(far_re O).eventually_ge_atTop (-B')] with z hz hu hs
  obtain ⟨k,X,hk,hz,hf⟩ := Allowed.form hi (hz _ ht hs)
  exact ⟨k,X,hk,⟨hu,hz.2⟩,hf⟩
lemma exists_prev (hi : i ≠ Fin.last n) : ∃ j ≠ 0, prev j = i := by
  have ht := lt_of_le_of_ne (Fin.le_last i) hi
  change i.val < n at ht
  exact ⟨⟨i.val+1,by omega⟩,by simp,Fin.ext (by simp [prev])⟩
lemma Shape.exponential (h : D.Shape i ε O S) (he : ε ∈ Ioc (0:ℝ) 1) :
    Exponential O S (1/2) 1 := by
  by_cases ht : i = Fin.last n
  · subst i
    exact fun t hT => eventually_inf_principal.mpr (h.mono fun z hz hs => (hz _ hT hs).last.elim)
  obtain ⟨j,hj,rfl⟩ := exists_prev ht
  obtain ⟨B',_,H⟩ := D.adjusted hj he
  obtain ⟨K,Q⟩ := D.request he.1 1
  exact (h.list hj B').exponential H Q
lemma Shape.grows (h : D.Shape i ε O S) (he : ε ∈ Ioc (0:ℝ) 1) : Grows (far O) S :=
  (h.exponential he).grows (by norm_num) one_pos
lemma Shape.cofactor (h : D.Shape i ε O S) (he : ε ∈ Ioc (0:ℝ) 1) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ᶠ z in far O, ‖G z‖ ≤ Real.exp (C * L.reScale a b i z)) : Cofactor (far O) S G := by
  by_cases ht : i = Fin.last n
  · subst i
    exact fun t hT _ _ => ⟨0,eventually_inf_principal.mpr (h.mono fun z hz hs => (hz _ hT hs).last.elim)⟩
  obtain ⟨j,hj,rfl⟩ := exists_prev ht
  obtain ⟨B',_,H⟩ := D.adjusted hj he
  obtain ⟨K,Q⟩ := D.request he.1 1
  refine (h.list hj B').cofactor H Q hc fun t _ => ?_
  refine eventually_inf_principal.mpr ?_
  filter_upwards [hb,(far_re O).eventually_ge_atTop (-B)] with z hz hu _
  exact hz.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
    linarith [(D.rates (prev j) _ hu).large]) hc))
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Realization.Lists
section -- module Hilbert16.Realization.Support
noncomputable section
namespace Hilbert16.Gluing
open Set Filter Topology
variable {O V : Set ℂ} {S : Terms ℂ} {F : ℂ → ℂ}
lemma far_on {p : ℂ → Prop} (h : ∀ᶠ z in far O, p z) (V : Set ℂ) :
    ∀ᶠ z in far V, z ∈ O → p z :=
  (eventually_inf_principal.mp h).filter_mono inf_le_left
lemma Control.restrict (h : Control (far O) S F) (hv : far V ≤ far O) : Control (far V) S F :=
  let ⟨c,hc,he⟩ := h
  ⟨c,hc,he.filter_mono hv⟩
public def Term.trim (O : Set ℂ) (t : Term ℂ) : Term ℂ := ⟨O ∩ t.support,t.cost⟩
public def restrictTerms (O : Set ℂ) (S : Terms ℂ) : Terms ℂ := by
  classical
  exact S.image (Term.trim O)
end Hilbert16.Gluing
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
variable {O V : Set ℂ} {S T : Terms ℂ} {F G : ℂ → ℂ}
public def Listed (i : Fin (n+1)) (O : Set ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ ε ∈ Ioc (0:ℝ) 1, ∃ S, D.Shape i ε O S ∧ Control (far O) S F
variable {D}
lemma Shape.relax (h : D.Shape i ε O S) (he : δ ≤ ε) : D.Shape i δ O S :=
  h.mono fun _ hz t ht hs => (hz t ht hs).shift le_rfl he fun h => h.false.elim
lemma Listed.restrict (h : D.Listed i O F) (hv : far V ≤ far O) : D.Listed i V F :=
  let ⟨ε,he,S,hs,hc⟩ := h
  ⟨ε,he,S,hs.filter_mono hv,hc.restrict hv⟩
lemma Listed.congr (h : D.Listed i O F) (heq : F =ᶠ[far O] G) : D.Listed i O G :=
  let ⟨ε,he,S,hs,hc⟩ := h
  ⟨ε,he,S,hs,hc.congr heq⟩
lemma Listed.zero (h : F =ᶠ[far O] 0) : D.Listed i O F :=
  ⟨1,⟨one_pos,le_rfl⟩,∅,Eventually.of_forall (by simp),Control.zero h⟩
lemma Listed.mul (h : D.Listed i O F) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ᶠ z in far O, ‖G z‖ ≤ Real.exp (C * L.reScale a b i z)) : D.Listed i O (G*F) :=
  let ⟨ε,he,S,hs,hF⟩ := h
  ⟨ε,he,S,hs,hF.mul (hs.cofactor he hc hb) (hs.grows he)⟩
lemma Listed.add (h : D.Listed i O F) (hg : D.Listed i O G) : D.Listed i O (F+G) := by
  classical
  obtain ⟨ε,he,S,hs,hf⟩ := h
  obtain ⟨δ,hd,T,ht,hg⟩ := hg
  have hm : min ε δ ∈ Ioc (0:ℝ) 1 := ⟨lt_min he.1 hd.1,(min_le_left _ _).trans he.2⟩
  have hu : D.Shape i (min ε δ) O (S ∪ T) := by
    filter_upwards [hs.relax (min_le_left ε δ),ht.relax (min_le_right ε δ)] with z h₁ h₂ t ht
    exact (Finset.mem_union.mp ht).elim (h₁ _) (h₂ _)
  exact ⟨_,hm,_,hu,(hf.mono Finset.subset_union_left).add (hg.mono Finset.subset_union_right)
    (hu.grows hm)⟩
lemma Listed.exponential (h : D.Listed i O F) :
    ∃ (S : Terms ℂ) (c k : ℝ), 0 < c ∧ 0 < k ∧ Exponential O S c k ∧ Control (far O) S F :=
  let ⟨ε,he,S,hs,hc⟩ := h
  ⟨S,1/2,1,by norm_num,one_pos,hs.exponential he,hc⟩
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Realization.Support
section -- module Hilbert16.Realization.Regular
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
open CauchyGreen Expansion
variable {u t C : ℝ} {O V : Set ℂ} {G : ℂ → ℂ} {H : Level}
public def Z (_D : L.TestPath a b A B U p drift) (i : Fin (n+1)) (z : ℂ) := Complex.exp (L.path a b i z)
public def scale (_D : L.TestPath a b A B U p drift) (i : Fin (n+1)) (u : ℝ) := Real.exp (L.realPath a b i u)
public def phase (i : Fin (n+1)) (t : ℝ) (z : ℂ) := (t:ℂ) * D.Z i z
lemma phase_re (i) (t z) : (D.phase i t z).re = t * L.reScale a b i z := by
  simp [phase,Z,reScale]
lemma phase_bound (t) (hz : z ∈ D.sector i) :
    ‖Complex.exp (D.phase i t z)‖ ≤ Real.exp (|t| * L.reScale a b i z) := by
  rw [Complex.norm_exp,D.phase_re,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (D.nonneg hz)
lemma ray_sector (i) (hu : -B ≤ u) : (u:ℂ) ∈ D.sector i :=
  ⟨hu,by simp,by simp [D.ray i u hu]; positivity⟩
lemma ray_margin (i) (hu : -B ≤ u) : 1 ≤ D.margin i u := by
  rw [margin,cosine,D.ray i u hu,Complex.ofReal_im,Real.cos_zero,mul_one]
  exact (D.logRate i).fast hu
lemma scale_ray (i) (hu : -B ≤ u) : D.Z i u = D.scale i u := by
  simp only [Z,scale,D.ray i u hu,Complex.ofReal_exp]
lemma ray_bounds (i) (hu : -B ≤ u) :
    D.scale i u / 2 ≤ ((D.band i).L u).re ∧ ((D.band i).L u).re ≤ D.scale i u := by
  have h := D.strip i u (D.ray_sector i hu)
  have hs := D.scale_ray i hu
  change Complex.exp (L.path a b i u) = _ at hs
  rw [D.side]
  simpa only [hs,Complex.ofReal_re] using
    And.intro (h.lower p D.exponent (D.ray_margin i hu)) (h.upper p D.exponent)
lemma weight_ray (i) (t) (hu : -B ≤ u) :
    weight (D.Z i) t u = Real.exp (t * D.scale i u) := by
  rw [weight,D.scale_ray i hu,Complex.ofReal_exp,Complex.ofReal_mul]
public def Growth (_D : L.TestPath a b A B U p drift) (i : Fin (n+1)) (O : Set ℂ) (G : ℂ → ℂ) :=
  ∃ C ≥ 0, ∃ K ≥ 0, ∀ᶠ z in far O, ‖G z‖ ≤ Real.exp (C * L.reScale a b i z + K)
public structure Regular (i : Fin (n+1)) (O : Set ℂ) (G : ℂ → ℂ) : Prop where
  smooth : ∀ᶠ z in far O, ContDiffAt ℝ 1 G z
  growth : D.Growth i O G
  defects : D.Listed i O (dbar G)
lemma damped_iff {r : ℝ} {v : ℂ} : L.Damped a b A B U r i z v ↔
    v = 0 ∨ ∃ W, D.Allowed i r z W ∧ ‖v‖ ≤ Real.exp (-r*W) := by
  constructor
  · intro h
    cases h with
    | zero => exact .inl rfl
    | junction k hk hs hc hh => exact .inr ⟨_,.junction k hk hs hc,hh⟩
    | cutoff k j s hk hs hd ho hl hr hb hm hh => exact .inr ⟨_,.cutoff k j s hk hs hd ho hl hr hb hm,hh⟩
  rintro (rfl|⟨W,hw,hh⟩)
  · exact .zero
  cases hw with
  | junction k hk hs hc => exact .junction k hk hs hc hh
  | cutoff k j s hk hs hd ho hl hr hb hm => exact .cutoff k j s hk hs hd ho hl hr hb hm hh
lemma path_cost [Driven drift] (hj : j ≤ i) (hz : z ∈ D.zone i) : dbar (L.path a b j) z = 0 ∨
    ∃ W, D.Allowed i (drift.getD 1) z W ∧ ‖dbar (L.path a b j) z‖ ≤ Real.exp (-(drift.getD 1)*W) :=
  D.damped_iff.mp ((D.motion i).defect (Driven.pos (drift:=drift)) z hz j hj)
lemma path_listed [Driven drift] (i) : D.Listed i (D.zone i) (dbar (L.path a b i)) := by
  let F := dbar (L.path a b i)
  let r := drift.getD 1
  let t : Term ℂ := ⟨{z | F z ≠ 0},
    fun z => Classical.epsilon fun W => D.Allowed i r z W ∧ ‖F z‖ ≤ Real.exp (-r*W)⟩
  have h (z) (hz : z ∈ D.zone i) (hn : z ∈ t.support) :
      D.Allowed i r z (t.cost z) ∧ ‖F z‖ ≤ Real.exp (-r*t.cost z) :=
    Classical.epsilon_spec ((D.path_cost le_rfl hz).resolve_left hn)
  refine ⟨r,⟨Driven.pos (drift:=drift),(D.motion i).damping.2⟩,{t},?_,r,Driven.pos (drift:=drift),?_⟩
  · filter_upwards [far_mem _] with z hz u hu hm
    rw [Finset.mem_singleton] at hu
    subst u
    exact (h z hz hm).1
  filter_upwards [far_mem _] with z hz
  change ‖F z‖ ≤ _
  rw [Gluing.envelope,Finset.sum_singleton,Term.bound]
  by_cases hn : z ∈ t.support
  · rw [indicator_of_mem hn]; exact (h z hz hn).2
  rw [indicator_of_notMem hn,show F z = 0 from not_ne_iff.mp hn,norm_zero]
lemma weight_gradient (t : ℝ) (hz : z ∈ D.sector i) :
    dbar (weight (D.Z i) t) z = weight (D.Z i) t z * (t:ℂ) * D.Z i z * dbar (L.path a b i) z := by
  have h := (D.smooth hz).differentiableAt one_ne_zero
  have hc : DifferentiableAt ℝ (fun _ : ℂ => (t:ℂ)) z := differentiableAt_const _
  unfold weight Z
  have he : DifferentiableAt ℝ (fun w => (t:ℂ) * Complex.exp (L.path a b i w)) z := hc.mul h.cexp
  rw [dbar_exp he,dbar_mul hc h.cexp,dbar_exp h,dbar_eq_zero (differentiableAt_const _)]
  ring
lemma gradient_bound (t : ℝ) (hz : z ∈ D.sector i) :
    ‖weight (D.Z i) t z * (t:ℂ) * D.Z i z‖ ≤
      Real.exp ((|t|+1)*(1+L.reScale a b i z+L.realPath a b i z.re)) := by
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have ht : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
  have hw : ‖weight (D.Z i) t z‖ ≤ Real.exp (|t| * L.reScale a b i z) := D.phase_bound t hz
  have h₁ : ‖D.Z i z‖ ≤ Real.exp (L.realPath a b i z.re+1) := by
    rw [Z,Complex.norm_exp,Real.exp_le_exp]
    linarith [(abs_le.mp (D.strip i z hz).real_error).2]
  refine (mul_le_mul (mul_le_mul hw ht (abs_nonneg _) (Real.exp_pos _).le) h₁ (norm_nonneg _) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hh := (D.rates i _ hz.1).large
  linarith [D.nonneg hz,mul_nonneg (abs_nonneg t) (show 0 ≤ L.realPath a b i z.re by linarith)]
variable {D}
lemma Listed.mul_log {F : ℂ → ℂ} (h : D.Listed i O F) (hc : 0 ≤ C)
    (hb : ∀ᶠ z in far O, ‖G z‖ ≤ Real.exp (C*(1+L.reScale a b i z+L.realPath a b i z.re))) :
    D.Listed i O (G*F) := by
  obtain ⟨ε,he,S,hs,hf⟩ := h
  refine ⟨ε,he,S,hs,hf.mul ?_ (hs.grows he)⟩
  by_cases ht : i = Fin.last n
  · subst i
    exact fun t hT _ _ => ⟨0,eventually_inf_principal.mpr (hs.mono fun z hz hs => (hz _ hT hs).last.elim)⟩
  obtain ⟨j,hj,rfl⟩ := exists_prev ht
  obtain ⟨B',_,H⟩ := D.adjusted hj he
  obtain ⟨K,Q⟩ := D.request he.1 1
  exact (hs.list hj B').cofactor H Q hc fun _ _ => hb.filter_mono inf_le_left
lemma weight_regular [Driven drift] (D : L.TestPath a b A B U p drift) (i) (t : ℝ) :
    D.Regular i (D.zone i) (weight (D.Z i) t) := by
  have hs := (far_mem _).mono (D.zone_sector i)
  refine ⟨hs.mono (fun _ hz => (contDiffAt_const.mul (D.smooth hz).cexp).cexp),
    ⟨|t|,abs_nonneg _,0,le_rfl,hs.mono fun _ hz => by rw [add_zero]; exact D.phase_bound t hz⟩,?_⟩
  exact ((D.path_listed i).mul_log (by positivity) (hs.mono fun _ hz => D.gradient_bound t hz)).congr
    (hs.mono fun _ hz => (D.weight_gradient t hz).symm)
lemma Growth.restrict (h : D.Growth i O G) (hv : far V ≤ far O) : D.Growth i V G :=
  let ⟨C,hC,K,hK,h⟩ := h
  ⟨C,hC,K,hK,h.filter_mono hv⟩
lemma Regular.restrict (h : D.Regular i O G) (hv : far V ≤ far O) : D.Regular i V G :=
  ⟨h.smooth.filter_mono hv,h.growth.restrict hv,h.defects.restrict hv⟩
lemma Regular.of_hol (h : ∀ᶠ z in far O, AnalyticAt ℂ G z) (hg : D.Growth i O G) :
    D.Regular i O G :=
  ⟨h.mono fun _ hz => (hz.restrictScalars (𝕜 := ℝ)).contDiffAt,hg,
    Listed.zero (h.mono fun _ hz => dbar_eq_zero hz.differentiableAt)⟩
lemma Regular.normalize [Driven drift] (h : D.Regular i O G) (hs : far O ≤ far (D.zone i)) (t : ℝ) :
    D.Regular i O (weight (D.Z i) t * G) := by
  let F := weight (D.Z i) t
  have hh := (D.weight_regular i t).restrict hs
  have h₀ := ((far_mem _).mono (D.zone_sector i)).filter_mono hs
  have hw : ∀ᶠ z in far O, ‖F z‖ ≤ Real.exp (|t| * L.reScale a b i z) :=
    h₀.mono fun _ hz => D.phase_bound t hz
  obtain ⟨C,hc,K,hk,hg⟩ := h.growth
  have hb : ∀ᶠ z in far O, ‖G z‖ ≤ Real.exp ((C+K)*(1+L.reScale a b i z+L.realPath a b i z.re)) := by
    filter_upwards [h₀,hg] with z hz hg
    have hv : 0 ≤ L.realPath a b i z.re := le_trans (by norm_num) (D.rates i _ hz.1).large
    exact hg.trans (Real.exp_le_exp.mpr (by
      linarith [mul_nonneg hk (D.nonneg hz),mul_nonneg (add_nonneg hc hk) hv]))
  refine ⟨?_,⟨|t|+C,by positivity,K,hk,?_⟩,
    ((h.defects.mul (abs_nonneg t) hw).add (hh.defects.mul_log (add_nonneg hc hk) hb)).congr ?_⟩
  · filter_upwards [hh.smooth,h.smooth] with z ha hg using ha.mul hg
  · filter_upwards [hw,hg] with z hz hg
    rw [Pi.mul_apply,norm_mul,add_mul,add_assoc,Real.exp_add]
    exact mul_le_mul hz hg (norm_nonneg _) (Real.exp_pos _).le
  filter_upwards [hh.smooth,h.smooth] with z ha hg
  exact (dbar_mul (ha.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)).symm
theorem Regular.targets (h : D.Regular (prev i) (D.zone (prev i)) H.G)
    (hi : i ≠ 0) (hs : H.scale = D.scale (prev i)) : H.Targets (D.collarData i).collars := by
  obtain ⟨ε,he,S,hS,hcontrol⟩ := h.defects
  obtain ⟨B',hB,F⟩ := D.adjusted hi he
  obtain ⟨K,Q⟩ := D.request he.1 1
  let P := D.band (prev i)
  have hb : P.b ≤ -B' := by rw [D.left]; exact neg_le_neg hB
  let P' := P.cut (-B') hb
  have hw : P'.W ⊆ D.zone (prev i) := P.narrowed _ hb
  have hu := far_mono hw
  have hg : GlueBounds P' H S := by
    refine ⟨h.smooth.filter_mono hu,hcontrol.restrict hu,?_,?_⟩
    · obtain ⟨C,hc,Y,_,hy⟩ := h.growth.restrict hu
      change ∃ C ≥ 0, ∃ Y, ∀ᶠ z in far P'.W, ‖H.G z‖ ≤ Real.exp (C * (Complex.exp (P.f z)).re + Y)
      rw [D.log]
      exact ⟨C,hc,Y,hy⟩
    rw [hs]
    exact (eventually_ge_atTop (-B)).mono fun u hu => (D.ray_bounds _ hu).2
  obtain ⟨ψ,hψ⟩ := (D.motion i).wide
  exact F.targets Q he.1 le_rfl D.exponent (P := P') (D.log _) (D.side _)
    (fun z hz => ⟨hz.1,(D.zone_sector _ (hw hz)).2⟩)
    hψ ((hS.list hi B').mono hw) hg (D.collarData i)
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Realization.Regular
section -- module Hilbert16.Realization.Patch
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
open Expansion CauchyGreen
variable {G F : ℂ → ℂ}
lemma full (he : ε ∈ Ioc (0:ℝ) (1/4)) : ε ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.trans (by norm_num)⟩
lemma small_parameters (he : 0 < ε) : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioc 0 ε := by
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds]
    with δ hd hd' using ⟨hd,hd'.le⟩
public def rim (i : Fin (n+1)) := D.zone (prev i) \ D.core i 1
public def patch (i : Fin (n+1)) (ε : ℝ) (G F : ℂ → ℂ) :=
  glue (D.blend i ε) 0 G F
lemma patch_inner (h : D.blend i ε z = 1) : D.patch i ε G F z = G z := by
  simp [patch,glue,h]
lemma patch_outer (h : D.blend i ε z = 0) : D.patch i ε G F z = F z := glue_outer h
lemma blend_unit (he : ε ∈ Ioc (0:ℝ) (1/4)) (hu : -B < z.re) (hz : z ∈ D.core i 1) :
    D.blend i ε =ᶠ[𝓝 z] 1 := by
  obtain ⟨hs,hm⟩ := (D.core_iff ⟨one_pos,le_rfl⟩).mp hz
  exact D.blend_one (full he) hs hu (by linarith [he.2])
lemma patch_ray (he : ε ∈ Ioc (0:ℝ) (1/4)) :
    ∀ᶠ u : ℝ in atTop, D.patch i ε G F u = G u := by
  filter_upwards [eventually_gt_atTop (-B)] with u hu
  have hz := (D.core_iff ⟨one_pos,le_rfl⟩).mpr ⟨D.ray_sector i hu.le,D.ray_margin i hu.le⟩
  exact D.patch_inner (D.blend_unit he hu hz).eq_of_nhds
lemma collar_outside (hj : j ≤ i) (he : ε ∈ Ioc (0:ℝ) 1) (hd : δ ≤ ε/2)
    (hz : z ∈ L.goodCollar a b j δ) : z ∉ D.core i ε := by
  intro hh
  have hs := (D.core_iff he).mp hh
  have hm : ε ≤ D.margin j z := by
    rcases hj.eq_or_lt with rfl | hj
    · exact hs.2
    exact he.2.trans ((D.core_iff ⟨one_pos,le_rfl⟩).mp (D.core_nested hj hs.1)).2
  unfold margin at hm
  linarith [hz.2.2.2,he.1]
lemma patch_match (hj : j ≤ i) (he : ε ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ δ in 𝓝[>] 0, D.patch i ε G F =ᶠ[far (L.goodCollar a b j δ)] F := by
  filter_upwards [small_parameters (half_pos he.1)] with δ hd
  filter_upwards [far_mem _] with z hz
  exact D.patch_outer (D.blend_zero he (D.collar_outside hj he hd.2 hz)).eq_of_nhds
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Realization.Patch
section -- module Hilbert16.Realization.Propagation
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
open Expansion CauchyGreen
variable {G F : ℂ → ℂ}
lemma two_exp (x : ℝ) : Real.exp x + Real.exp x ≤ Real.exp (x+1) := by
  rw [Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos x).le]
lemma patch_norm (i) (ε) (G F : ℂ → ℂ) (z : ℂ) :
    ‖D.patch i ε G F z‖ ≤ ‖G z‖ + ‖F z‖ := by
  unfold patch glue
  simp only [Pi.zero_apply,Complex.exp_zero,mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h := D.blend_bounds i ε z
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) h.1) (mul_le_of_le_one_left (norm_nonneg _) h.2)
lemma junction_bounds (he : ε ∈ Ioc (0:ℝ) 1) {W : ℂ → ℂ}
    (hg : ∀ᶠ z in far (D.core i ε), ContDiffAt ℝ 1 G z)
    (hl : D.Listed j (D.core i ε) (dbar G)) (hG : D.Growth i (D.core i ε) G)
    (hw : ∀ z ∈ D.core i ε, DifferentiableAt ℂ W z ∧ 0 ≤ (W z).re)
    (hb : ∃ C ≥ 0, ∀ᶠ z in far (L.goodCollar a b i ε),
      |z.im| = L.innerLevel a b i B ε z.re → ‖G z‖ ≤ Real.exp ((W z).re + C)) :
    (D.band i).JunctionBounds G W W (-B) (L.innerLevel a b i B ε) := by
  refine ⟨hg,(far_mem _).mono hw,⟨0,le_rfl,Eventually.of_forall (by simp)⟩,hl.exponential,?_,?_⟩
  · rw [D.log]; exact hG
  obtain ⟨C,hc,hb⟩ := hb
  refine ⟨C,hc,?_⟩
  filter_upwards [far_on hb _,far_mem _] with z hb hz hh
  exact hb ((D.levels i he).edge _ hz hh) hh
public def proxyPhase (i : Fin (n+1)) (t : ℝ) (z : ℂ) := (t:ℂ) * (D.band i).scale.func z
lemma phase_error (i t z) : |(D.proxyPhase i t z).re - (D.phase i t z).re| ≤ |t| := by
  have h := (D.band i).scale.re_error z
  change |((D.band i).scale.func z).re - (Complex.exp ((D.band i).f z)).re| ≤ _ at h
  rw [congrFun (D.log i) z] at h
  simp only [proxyPhase,phase,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← mul_sub,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h.trans (by linarith [(D.band i).δ_small]))
lemma phase_proxy_hol (t : ℝ) (hz : z ∈ D.zone i) : AnalyticAt ℂ (D.proxyPhase i t) z :=
  analyticAt_const.mul ((D.band i).scale.hol.analyticAt ((D.band i).innerOpen.mem_nhds ((D.band i).W_inner hz)))
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Realization.Propagation
section -- module Hilbert16.Realization.Terminal
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
open Expansion CauchyGreen Maximum
variable {G F : ℂ → ℂ}
public def BoundedOnCollars (i : Fin (n+1)) (F : ℂ → ℂ) :=
  ∀ᶠ ε in 𝓝[>] 0, ∃ X, ∀ᶠ z in (D.collarData i).collars.points ε, ‖F z‖ ≤ Real.exp X
lemma bounded_child (h : D.BoundedOnCollars i F) :
    ∀ᶠ ε in 𝓝[>] 0, Subexponential ((D.collarData i).collars.points ε) (D.collarData i).collars.V F := by
  filter_upwards [h,(D.collarData i).collars.bounds] with ε hh hv c hc
  obtain ⟨X,hX⟩ := hh
  refine ⟨X,?_⟩
  filter_upwards [hX,hv] with z hX hv
  exact hX.trans (Real.exp_le_exp.mpr (by linarith [mul_nonneg hc.le hv.1]))
theorem finish (he : ε ∈ Ioc (0:ℝ) 1) (hg : D.Regular i (D.core i ε) G)
    (hf : ∃ X, ∀ᶠ z in far (L.goodCollar a b i ε), ‖F z‖ ≤ Real.exp X)
    (hs : Decays (far (L.goodCollar a b i ε)) (fun z => L.junctionWeight a b i z.re) (G-F)) :
    ∃ J : Inner G, ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ J.Ω := by
  obtain ⟨X,hX⟩ := hf
  obtain ⟨c,hc,hs⟩ := hs
  let V := L.goodCollar a b i ε
  have hv := (junction_tendsto (D.rates i)).comp (far_re V)
  have hB : ∀ᶠ z in far V, ‖G z‖ ≤ Real.exp (max 0 X + 1) := by
    filter_upwards [hX,hs.absorb hv hc] with z hx hs
    simp only [Pi.sub_apply,neg_zero,zero_mul,Real.exp_zero] at hs
    have ht := norm_add_le (G z-F z) (F z)
    rw [sub_add_cancel] at ht
    exact ht.trans ((add_le_add (hs.trans (Real.one_le_exp (le_max_left _ _)))
      (hx.trans (Real.exp_le_exp.mpr (le_max_right _ _)))).trans (two_exp _))
  have H := D.junction_bounds (W := 0) he hg.smooth hg.defects hg.growth
    (fun _ _ => ⟨differentiableAt_const _,le_rfl⟩) ⟨max 0 X + 1,by positivity,
      hB.mono fun z hz _ => by simpa using hz⟩
  obtain ⟨c,hc,J,hJ⟩ := (D.innerBand i he).junction H
  have hzero : multiplyExp (-(0:ℂ → ℂ)) G = G := by ext; simp [multiplyExp]
  rw [← hzero]
  refine ⟨J.normalized,(eventually_gt_atTop c).mono fun u hu => ?_⟩
  change (u:ℂ) ∈ J.Ω
  rw [hJ]
  exact ⟨hu,by simpa using (D.levels i he).pos u (hc.trans hu.le)⟩
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Realization.Terminal
section -- module Hilbert16.Realization.Chart
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
open Expansion
variable {Y : Type} [Zero Y]
public structure Bands (Y : Type) where
  band : List ℝ → ℂ → ℂ
  array : List ℝ → Y
  admissible : List ℝ → Prop := fun _ => True
variable (R : Bands Y)
public def Bands.child (w : List ℝ) (t : ℝ) := R.band (w ++ [t])
/-- The two estimates needed from an incoming coefficient. -/
public structure Patchable (i : Fin (n+1)) (F : ℂ → ℂ) : Prop where
  growth : ∀ᶠ ε in 𝓝[>] 0, Subexponential ((D.collarData i).collars.points ε) (D.collarData i).collars.V F
  extend : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {G : ℂ → ℂ}, ε ∈ Ioc (0:ℝ) (1/4) → D.Regular i (D.core i ε) G →
    Decays (far (L.goodCollar a b i ε)) (fun z => L.junctionWeight a b i z.re) (G-F) →
    D.Regular (prev i) (D.zone (prev i)) (D.patch i ε G F)
/-- A coefficient extends the normalization or is a bounded terminal germ. -/
public structure Incoming (i : Fin (n+1)) (w : List ℝ) (t : ℝ) : Prop where
  next : i ≠ 0 → R.admissible (w ++ [t]) ∧ D.Patchable i (R.child w t)
  bounded : i = 0 → D.BoundedOnCollars i (R.child w t)
  zero : i = 0 → R.array (w ++ [t]) = 0 → ∀ᶠ ε in 𝓝[>] 0,
    (fun _ => (0:ℂ)) =ᶠ[(D.collarData i).collars.points ε] R.child w t
/-- Finite expansion on good collars, before normalization. -/
public structure RawBudget (i : Fin (n+1)) (w : List ℝ) (t M : ℝ) (I : Finset ℝ) : Prop where
  mem : t ∈ I
  order : t < M
  remainder : ∀ᶠ ε in 𝓝[>] 0, Expansion.Estimate (far (L.goodCollar a b i ε)) (L.reScale a b i)
    ((D.collarData i).collars.remainder (R.band w) (R.child w) I) M
  children : ∀ s ∈ I, D.Incoming R i w s
/-- Raw all-order hypotheses for formally vanishing subtrees. -/
public def Expands : Prop :=
  ∀ i w, w.length + i.val = n → R.admissible w → (∀ e, R.array (w ++ e) = 0) →
    ∀ N > (0:ℝ), ∃ t M I, N ≤ t ∧ D.RawBudget R i w t M I
public structure Node : Type where
  index : Fin (n+1)
  word : List ℝ
  length : word.length + index.val = n
  valid : R.admissible word
  G : ℂ → ℂ
  regular : D.Regular index (D.zone index) G
  agrees : ∀ᶠ ε in 𝓝[>] 0, G =ᶠ[far (L.goodCollar a b index ε)] R.band word
public def chart : Chart (D.Node R) Y where
  level h := ⟨h.G,D.scale h.index,Eventually.of_forall fun _ => (Real.exp_pos _).le,
    (D.collarData h.index).collars,R.band h.word,R.child h.word⟩
  depth h := h.index.val
  array h e := R.array (h.word ++ e)
public def root (hv : R.admissible []) (hg : D.Regular (Fin.last n) (D.zone (Fin.last n)) (R.band [])) :
    D.Node R := ⟨Fin.last n,[],by simp,hv,_,hg,Eventually.of_forall fun _ => .rfl⟩
variable {D R} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
lemma RawBudget.transition (h : D.RawBudget R i w t M I) :
    (D.collarData i).collars.transition (R.band w) (R.child w) I M := by
  refine ⟨h.remainder,fun s hs => ?_⟩
  by_cases hi : i = 0
  · exact D.bounded_child ((h.children s hs).bounded hi)
  · exact ((h.children s hs).next hi).2.growth
namespace Node
variable (H : D.Node R)
public def weighted (t : ℝ) := weight (D.Z H.index) t * H.G
omit [Zero Y] in
lemma weighted_ray (t : ℝ) : ((D.chart R).level H).Normalizes t (H.weighted t) := by
  filter_upwards [eventually_ge_atTop (-B)] with u hu
  rw [weighted,Pi.mul_apply,D.weight_ray H.index t hu]
  rfl
omit [Zero Y] in
lemma weighted_regular [Driven drift] (t) (he : ε ∈ Ioc (0:ℝ) 1) :
    D.Regular H.index (D.core H.index ε) (H.weighted t) :=
  (H.regular.restrict (D.core_zone H.index he)).normalize (D.core_zone _ he) t
omit [Zero Y] in
lemma weighted_isolate (h : (D.collarData H.index).collars.isolates (R.band H.word) (R.child H.word) t) :
    ∀ᶠ ε in 𝓝[>] 0, Decays (far (L.goodCollar a b H.index ε)) (fun z => L.junctionWeight a b H.index z.re)
      (H.weighted t - R.child H.word t) := by
  filter_upwards [h,H.agrees] with ε h he
  obtain ⟨c,hc,X,hX⟩ := h
  refine ⟨c,hc,X,?_⟩
  filter_upwards [hX,he] with z hX he
  rw [Pi.sub_apply,weighted,Pi.mul_apply,he]
  exact hX
theorem advance [Driven drift] (h : D.Incoming R H.index H.word t)
    (hs : (D.collarData H.index).collars.isolates (R.band H.word) (R.child H.word) t) :
    (D.chart R).Terminal H t ∨ ∃ H', (D.chart R).Next H t H' := by
  have hh := (small_parameters (by norm_num : (0:ℝ)<1/4)).and (H.weighted_isolate hs)
  by_cases hi : H.index = 0
  · obtain ⟨ε,⟨he,hs⟩,hb⟩ := (hh.and (h.bounded hi)).exists
    obtain ⟨J,hJ⟩ := D.finish (full he) (H.weighted_regular t (full he)) hb hs
    exact .inl ⟨congrArg Fin.val hi,h.zero hi,_,J,H.weighted_ray _,hJ⟩
  obtain ⟨hv,hF⟩ := h.next hi
  obtain ⟨ε,⟨he,hs⟩,hε⟩ := (hh.and hF.extend).exists
  have hj := prev_lt hi
  have hl : (H.word ++ [t]).length + (prev H.index).val = n := by
    have h := H.length
    change H.index.val-1 < H.index.val at hj
    simp only [List.length_append,List.length_singleton,prev]
    omega
  let H' : D.Node R := ⟨prev H.index,H.word ++ [t],hl,hv,_,hε he
    (H.weighted_regular t (full he)) hs,D.patch_match hj.le (full he)⟩
  refine .inr ⟨H',hj,?_,?_,D.patch_match le_rfl (full he),?_⟩
  · intro e
    change R.array ((H.word ++ [t]) ++ e) = _
    rw [List.append_assoc]
    rfl
  · exact (D.patch_ray (i := H.index) (G := H.weighted t) (F := R.child H.word t) he).and
      (H.weighted_ray t) |>.mono fun _ h => h.1.trans h.2
  · exact H'.regular.targets hi rfl
theorem budget [Driven drift] (h : D.RawBudget R H.index H.word t M I) : (D.chart R).Budget H t M I :=
  ⟨h.mem,h.order,h.transition,fun s hs _ he => H.advance (h.children s hs) he⟩
end Node
/-- No estimates on glued nodes are assumed. -/
theorem Expands.allOrders [Driven drift] (h : D.Expands R) : (D.chart R).AllOrders := by
  intro H hH N hN
  obtain ⟨t,M,I,ht,hb⟩ := h H.index H.word H.length H.valid hH N hN
  exact ⟨t,M,I,ht,H.budget hb⟩
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Realization.Chart
section -- module Hilbert16.Realization.Shift
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
open Maximum CauchyGreen
variable {u v d H K C : ℝ} {G : ℂ → ℂ}
include D in
lemma advance_log_nine (i) (hu : -B ≤ u) (hv : u+9 ≤ v) :
    11/2 * L.realPath a b i u ≤ L.realPath a b i v := by
  let g := D.logRate i
  have hm := g.mono (convex_Ici _)
  have hd (x : ℝ) (hx : x ∈ Ici u) := g.first x (hu.trans hx)
  have h := (convex_Ici u).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (C := g.val u / 2) (fun x hx => by
      have hh : u ≤ x := interior_subset hx
      rw [(hd x hh).deriv]
      linarith [hm hu (hu.trans hh) hh,g.lower x (hu.trans hh)])
    u (mem_Ici.mpr le_rfl) v (mem_Ici.mpr (by linarith)) (by linarith)
  change 11/2*g.val u ≤ g.val v
  linarith [mul_le_mul_of_nonneg_left (show 9 ≤ v-u by linarith) (half_pos (g.pos hu)).le]
include D in
lemma advance_log (i) (hu : -B ≤ u) (hv : u+10 ≤ v) :
    6 * L.realPath a b i u ≤ L.realPath a b i v := by
  have he := D.advance_log_nine i hu (show u+9 ≤ v-1 by linarith)
  let g := D.logRate i
  have hm := g.mono (convex_Ici _)
  have hh := Defects.difference_le (f := fun t => (g.val u/2)*t) (g := g.val)
    (C := 1) (show v-1 ≤ v by linarith) (fun t _ => (hasDerivAt_id t).const_mul _)
    (fun t ht => g.first t (by change -B ≤ t; linarith [ht.1])) (fun t ht => by
      have h : u ≤ t := by linarith [ht.1]
      linarith [hm hu (hu.trans h) h,g.lower t (hu.trans h)])
  change 11/2*g.val u ≤ g.val (v-1) at he
  change 6*g.val u ≤ g.val v
  linarith
public def shiftLoss (B : ℝ) := 2*Real.log (1+correctionConstant*Real.exp B*5)+1
lemma shiftLoss_nonneg (B : ℝ) : 0 ≤ shiftLoss B := by
  have := correctionConstant_nonneg
  have h := Real.log_nonneg (show (1:ℝ) ≤ 1+correctionConstant*Real.exp B*5 from
    le_add_of_nonneg_right (by positivity))
  unfold shiftLoss
  linarith
/-- The additive error is independent of the interior growth.
This pointwise form works on a receding family of paths. -/
theorem shifted_proxy (he : ε ∈ Ioc (0:ℝ) 1) (hd : -B ≤ d) (hH : 0 ≤ H) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hh : (H+K)/Real.cos (Real.pi/4) ≤ Real.exp (L.realPath a b i d+1))
    (hs : ∀ z ∈ D.core i ε, d ≤ z.re → ContDiffAt ℝ 1 G z)
    (hb : ∀ z ∈ D.core i ε, d ≤ z.re → ‖dbar G z‖ ≤ Real.exp (-z.re))
    (hg : ∀ z ∈ D.core i ε, d ≤ z.re → ‖G z‖ ≤ Real.exp (H * L.reScale a b i z + K))
    (hf : ∀ z ∈ D.core i ε, d ≤ z.re → |z.im| = L.innerLevel a b i B ε z.re → ‖G z‖ ≤ Real.exp C)
    (hin : ∀ z ∈ D.core i ε, d ≤ z.re → z ∈ (D.band i).D)
    (hang : ∀ z ∈ D.core i ε, d ≤ z.re → |(ε/8)*z.im| ≤ (Real.pi/2- |((D.band i).ψ z).im|)/2)
    (hz : z ∈ D.core i ε) (hr : d+9 ≤ z.re) : ‖G z‖ ≤ Real.exp (C+shiftLoss B) := by
  let v := L.innerLevel a b i B ε
  let X := L.realPath a b i d+1+1/8
  have hx : 16 ≤ L.realPath a b i d := (D.rates i _ hd).large
  have ht := D.levels i he
  have hp (u) (hu : d ≤ u) := ht.pos u (hd.trans hu)
  have hcl : closure (tube d v) = closedTube d v := closure_tube ht.continuous hp
  have ho : tube d v ⊆ closedTube d v := fun _ hz => ⟨hz.1.le,hz.2.le⟩
  have hl : closedTube d v ⊆ D.core i ε := fun _ hz => ⟨hd.trans hz.1,hz.2⟩
  let P := D.band i
  have hdom (z) (hz : z ∈ closedTube d v) : z ∈ P.D := hin z (hl hz) hz.1
  have hout (z) (hz : z ∈ closedTube d v) := P.inner (hdom z hz)
  have hhi (z) (hz : z ∈ closedTube d v) := P.log_smooth.2.analyticAt (P.innerOpen.mem_nhds (hdom z hz))
  have herr (z) (hz : z ∈ closedTube d v) : |(P.ψ z).re - (L.path a b i z).re| ≤ 1/8 := by
    rw [← D.log i,← Complex.sub_re]
    exact ((Complex.abs_re_le_norm _).trans (P.log_error (hout z hz))).trans (by norm_num)
  have hsm (z) (hz : z ∈ closedTube d v) := hs z (hl hz) hz.1
  let J : Inner G := {
    Ω := tube d v
    b := d
    w := 4
    hw := by norm_num
    ho := tube_isOpen ht.continuous
    strip := by
      intro z hz
      have hh := ht.short z (hl (ho hz))
      have hm : 1 ≤ L.rate a b i z.re := (D.logRate i).fast (hd.trans hz.1.le)
      exact ⟨hz.1,by linarith [le_mul_of_one_le_right (abs_nonneg z.im) hm]⟩
    hF := fun _ hz => (hsm _ (ho hz)).contDiffWithinAt
    cont := fun _ hz => (hsm _ (hcl ▸ hz)).continuousAt.continuousWithinAt
    M := 1
    hM := one_pos.le
    envelope := fun z hz => by simpa using hb z (hl (ho hz)) hz.1.le
    ψ := P.ψ
    hψ := ⟨fun _ hz => (hhi _ (ho hz)).differentiableAt.differentiableWithinAt,
      fun _ hz => (hhi _ (hcl ▸ hz)).continuousAt.continuousWithinAt⟩
    escape := P.scale_escapes (fun z hz => hout z (ho hz)) ((D.innerBand i he).escape.mono (ho.trans hl))
    a := ε/8
    ha := div_pos he.1 (by norm_num)
    angle := fun _ hz => hang _ (hl (hcl ▸ hz)) (hcl ▸ hz).1
    A := H
    B := K+H
    hA := hH
    hB := add_nonneg hK hH
    growth := by
      intro z hz
      have ht := (abs_le.mp (P.scale.re_error z)).1
      change -P.δ ≤ (P.scale.func z).re - (Complex.exp (P.f z)).re at ht
      rw [show P.f z = _ from congrFun (D.log i) z] at ht
      rw [P.exp_ψ (hout z (ho hz))]
      refine (hg z (hl (ho hz)) hz.1.le).trans (Real.exp_le_exp.mpr ?_)
      have ht' : L.reScale a b i z ≤ (P.scale.func z).re+1 := by unfold reScale; linarith [P.δ_small]
      linarith [mul_le_mul_of_nonneg_left ht' hH]
    C := C
    hC := hC
    X := X
    L := (H+K)*Real.exp X
    hL := by positivity
    boundary := by
      intro z hz
      rw [frontier_tube ht.continuous hp] at hz
      obtain ⟨hz,ht'⟩ := hz
      rcases ht' with hleft | hright
      · have hh := (abs_le.mp (D.strip i z (D.core_sector _ he (hl hz))).real_error).2
        change (L.path a b i z).re - L.realPath a b i z.re ≤ 1 at hh
        rw [hleft] at hh
        have hp : (L.path a b i z).re ≤ X := by unfold X; linarith
        have hv := (le_abs_self _).trans (Complex.abs_re_le_norm (Complex.exp (L.path a b i z)))
        rw [Complex.norm_exp] at hv
        have h₁ := mul_le_mul_of_nonneg_left (hv.trans (Real.exp_le_exp.mpr hp)) hH
        have h₂ := le_mul_of_one_le_right hK (Real.one_le_exp (show 0 ≤ X by unfold X; linarith))
        exact .inr ⟨by unfold X; linarith [(abs_le.mp (herr z hz)).2],(hg z (hl hz) hz.1).trans (Real.exp_le_exp.mpr (by unfold reScale; linarith))⟩
      exact .inl (hf z (hl hz) hz.1 hright) }
  rcases hz.2.eq_or_lt with hv | hv
  · exact (hf z hz (by linarith) hv).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (shiftLoss_nonneg _)))
  have ht : 5*X ≤ (P.ψ z).re := by
    have ht := (abs_le.mp (D.strip i z (D.core_sector _ he hz)).real_error).1
    unfold X
    linarith [D.advance_log_nine i hd hr,(abs_le.mp (herr z ⟨by linarith,hz.2⟩)).1]
  have hh := hh.trans (Real.exp_le_exp.mpr (show L.realPath a b i d+1 ≤ X by unfold X; linarith))
  have hleft : J.left z ≤ 1 := by
    change (H+K)*Real.exp X/Real.cos (Real.pi/4)*Real.exp ((X-(P.ψ z).re)/2) ≤ 1
    rw [mul_div_right_comm]
    calc
      _ ≤ Real.exp X * Real.exp X * Real.exp ((X-(P.ψ z).re)/2) := by gcongr
      _ ≤ 1 := by rw [← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]; linarith
  have hcost : J.loss ≤ Real.log (1+correctionConstant*Real.exp B*5) := by
    have := correctionConstant_nonneg
    change Real.log (1+correctionConstant*1*Real.exp (-d)*(1+4)) ≤ _
    rw [mul_one,show (1:ℝ)+4 = 5 by norm_num]
    gcongr
    linarith
  exact (J.growth_bound ⟨by linarith,hv⟩).trans (Real.exp_le_exp.mpr (by
    change C+2*J.loss+J.left z ≤ C+shiftLoss B
    unfold shiftLoss
    linarith))
lemma proxy_angle (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∈ D.core i ε) (ho : z ∈ (D.band i).O)
    (hh : 1 ≤ L.reScale a b i z) : |(ε/8)*z.im| ≤ (Real.pi/2- |((D.band i).ψ z).im|)/2 := by
  let P := D.band i
  have hm := (D.innerBand i he).margin z hz
  have hs := (D.innerBand i he).sector z hz
  apply P.inner_angle ho
  unfold reScale at hh
  rw [← D.log i,Complex.exp_re] at hh
  have ht : Real.exp (-(P.f z).re) ≤ Real.cos (P.f z).im := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact hh
  have ha := (cos_right_angle (abs_nonneg _) hs).2
  rw [Real.cos_abs] at ha
  rw [abs_mul,abs_of_pos (div_pos he.1 (by norm_num))]
  dsimp only [P] at *
  linarith [Real.exp_pos (-((D.band i).f z).re),
    mul_le_mul_of_nonneg_right (D.band i).δ_small (Real.exp_pos (-((D.band i).f z).re)).le]
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Realization.Shift
section -- module Hilbert16.Realization.Moving.Family
noncomputable section
namespace Hilbert16.Flags.Layout
open Set Filter Topology
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ}
public structure Moving (L : Layout f l n) (m : Filter β) (A B U p : ℝ) (drift : Option ℝ := none) where
  a : β → α
  b : β → Fin (n+1) → ℂ → ℂ
  D : ∀ x, L.TestPath (a x) (b x) A B U p drift
  M : ℝ
  N : ℕ
  common : ∀ x, (D x).M = M ∧ (D x).N = N
  d : β → ℝ
  start : ∀ x, -B < d x
  large : ∀ i, Tendsto (fun x => L.realPath (a x) (b x) i (d x)) m atTop
  gaps : ∀ i j, j < i → Tendsto (fun x => (L.realPath (a x) (b x) i - L.realPath (a x) (b x) j) (d x))
    m atTop
public abbrev Roaming (L : Layout f l n) (m : Filter β) (A B U p r : ℝ) := L.Moving m A B U p (some r)
public def TestPath.moving {a : α} {b : Fin (n+1) → ℂ → ℂ} (D : L.TestPath a b A B U p drift) :
    L.Moving (atTop : Filter ℝ) A B U p drift where
  a _ := a
  b _ := b
  D _ := D
  M := D.M
  N := D.N
  common _ := ⟨rfl,rfl⟩
  d u := max (-B+1) u
  start _ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  large i := (PointRate.grows (D.rates i)).comp (tendsto_atTop_mono (le_max_right _) tendsto_id)
  gaps i j hj := (PointRate.grows (D.gaps i j hj)).comp (tendsto_atTop_mono (le_max_right _) tendsto_id)
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
public def stage (k : ℕ) (x : β) := T.d x + 10*k
lemma stage_start (k x) : T.d x ≤ T.stage k x := le_add_of_nonneg_right (by positivity)
lemma back (k x) : -B < T.stage k x := (T.start x).trans_le (T.stage_start _ _)
lemma stage_mono (hh : k ≤ h) (x) : T.stage k x ≤ T.stage h x := by unfold stage; gcongr
lemma shift (k x) : T.stage (k+1) x = T.stage k x + 10 := by simp [stage]; ring
public def area (k : ℕ) (O : β → Set ℂ) : Set (β × ℂ) :=
  {x | x.2 ∈ O x.1 ∧ T.stage k x.1 ≤ x.2.re}
public def points (k : ℕ) (O : β → Set ℂ) : Filter (β × ℂ) := comap Prod.fst m ⊓ 𝓟 (T.area k O)
lemma every {P : β × ℂ → Prop} :
    (∀ᶠ x in T.points k O, P x) ↔ ∀ᶠ x in m, ∀ z ∈ O x, T.stage k x ≤ z.re → P (x,z) := by
  rw [points,eventually_inf_principal,eventually_comap]
  constructor
  · exact fun h => h.mono fun x h z hz hu => h (x,z) rfl ⟨hz,hu⟩
  intro h
  filter_upwards [h] with x h w hw hz
  obtain ⟨y,z⟩ := w
  change y = x at hw
  subst y
  exact h z hz.1 hz.2
lemma anchor (k O) : Tendsto Prod.fst (T.points k O) m := tendsto_comap.mono_left inf_le_left
lemma here (k O) : ∀ᶠ x in T.points k O, x ∈ T.area k O :=
  (eventually_mem_principal _).filter_mono inf_le_right
lemma points_le (hh : k ≤ h) (ho : ∀ᶠ x in T.points h P, x.2 ∈ O x.1) :
    T.points h P ≤ T.points k O := by
  refine le_inf inf_le_left (le_principal_iff.mpr ?_)
  filter_upwards [ho,T.here h P] with x ho hx using ⟨ho,(T.stage_mono hh _).trans hx.2⟩
lemma later (hh : k ≤ h) : T.points h O ≤ T.points k O :=
  T.points_le hh ((T.here h O).mono fun _ hx => hx.1)
lemma points_on {g : β × ℂ → Prop} (hg : ∀ᶠ x in T.points k O, g x) (P : β → Set ℂ) :
    ∀ᶠ x in T.points k P, x.2 ∈ O x.1 → g x :=
  T.every.mpr ((T.every.mp hg).mono fun _ h z _ hu hz => h z hz hu)
public def sector (i : Fin (n+1)) (x : β) := (T.D x).sector i
public def zone (i : Fin (n+1)) (x : β) := (T.D x).zone i
public def core (i : Fin (n+1)) (ε : ℝ) (x : β) := (T.D x).core i ε
public def rim (i : Fin (n+1)) (x : β) := (T.D x).rim i
public def collar (i : Fin (n+1)) (ε : ℝ) (x : β) := L.goodCollar (T.a x) (T.b x) i ε
public def Z (i : Fin (n+1)) (x : β × ℂ) := (T.D x.1).Z i x.2
public def V (i : Fin (n+1)) (x : β × ℂ) := L.junctionWeight (T.a x.1) (T.b x.1) i x.2.re
public def val (i : Fin (n+1)) (x : β × ℂ) := L.realPath (T.a x.1) (T.b x.1) i x.2.re
public def sectionAt (x : β) (G : β × ℂ → ℂ) := fun z => G (x,z)
public def delta (G : β × ℂ → ℂ) (x : β × ℂ) := CauchyGreen.dbar (sectionAt x.1 G) x.2
lemma val_large (i k O) : Tendsto (T.val i) (T.points k O) atTop := by
  refine tendsto_atTop_mono' _ ?_ ((T.large i).comp (T.anchor k O))
  filter_upwards [T.here k O] with x hx
  have hu := (T.stage_start k _).trans hx.2
  have hb := (T.start x.1).le
  exact ((T.D _).logRate i).mono (convex_Ici _) hb (hb.trans hu) hu
lemma gap_large (hj : j < i) (k O) : Tendsto (T.val i - T.val j) (T.points k O) atTop := by
  refine tendsto_atTop_mono' _ ?_ ((T.gaps _ _ hj).comp (T.anchor k O))
  filter_upwards [T.here k O] with x hx
  have hu := (T.stage_start k _).trans hx.2
  have hb := (T.start x.1).le
  exact ((T.D _).gapRate hj).mono (convex_Ici _) hb (hb.trans hu) hu
lemma stage_large (i k) :
    Tendsto (fun x => L.realPath (T.a x) (T.b x) i (T.stage k x)) m atTop :=
  tendsto_atTop_mono (fun x => ((T.D x).logRate i).mono (convex_Ici _)
    (T.start x).le (T.back k x).le (T.stage_start k x)) (T.large i)
lemma v_large (i k O) : Tendsto (T.V i) (T.points k O) atTop := by
  have h := (Real.tendsto_exp_atTop.comp ((T.val_large i k O).atTop_div_const two_pos)).atTop_div_const
    (by norm_num : (0:ℝ)<16)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [T.here k O] with x hx
  exact (div_le_iff₀ (by norm_num)).mpr ((((T.D _).logRate i).exp_weight
    ((T.back _ _).le.trans hx.2)).trans_eq (mul_comm _ _))
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Realization.Moving.Family
section -- module Hilbert16.Realization.Moving.Prepare
noncomputable section
namespace Hilbert16.Flags.Layout
open Set Filter Topology
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p M Y : ℝ}
theorem Ray.prepared [l.NeBot] [m.NeBot] {N : ℕ}
    (R : L.Ray m) (hu : ∀ x, -B < R.height x) (hg : ∀ᶠ x in m, ∃ D : L.TestPath (R.anchor x) (R.test x) A B U p, D.M = M ∧ D.N = N) :
    ∃ T : L.Moving m A B U p, T.M = M ∧ T.d = R.height ∧
      ∀ᶠ x in m, T.a x = R.anchor x ∧ T.b x = R.test x := by
  classical
  let good := fun x => ∃ D : L.TestPath (R.anchor x) (R.test x) A B U p, D.M = M ∧ D.N = N
  change ∀ᶠ x in m,good x at hg
  obtain ⟨t,ht⟩ := hg.exists
  let π := fun x => if good x then x else t
  have hπ : ∀ᶠ x in m, π x = x := hg.mono fun _ hx => if_pos hx
  have hs (x) : good (π x) := by
    by_cases hx : good x
    · rwa [show π x = x from if_pos hx]
    · rwa [show π x = t from if_neg hx]
  choose D hM hN using hs
  let T : L.Moving m A B U p := {
    a := R.anchor ∘ π
    b := R.test ∘ π
    D := D
    M := M
    N := N
    common := fun x => ⟨hM x,hN x⟩
    d := R.height
    start := hu
    large := fun i => (R.grows i).1.congr' (hπ.mono fun x hx => by simp [Ray.F,hx])
    gaps := fun i j hj => ((R.grows i).2.1 _ hj).congr' (hπ.mono fun x hx => by simp [Ray.F,hx]) }
  exact ⟨T,rfl,rfl,hπ.mono fun _ hx => ⟨congrArg R.anchor hx,congrArg R.test hx⟩⟩
theorem Fixed.moving [l.NeBot] [m.NeBot] (H : L.Fixed M) (hA : M ≤ A) (hp : p ∈ Icc 2 U)
    (R : L.Ray m) (hu : ∀ x, -B < R.height x) (ha : Tendsto R.anchor m l) (hh : ∀ᶠ x in m, L.Holo (B+1) Y (R.test x)) :
    ∃ T : L.Moving m A B U p, T.M = M ∧ T.d = R.height ∧
      ∀ᶠ x in m, T.a x = R.anchor x ∧ T.b x = R.test x := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (U+1)
  refine R.prepared (N := N) hu ?_
  filter_upwards [ha.eventually (H.testPath_common hA B U Y hN),hh] with x hd hh using hd _ hh p hp
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Realization.Moving.Prepare
section -- module Hilbert16.Realization.Moving.Active
noncomputable section
namespace Hilbert16.Flags.Layout.Passage
open Filter Set Topology Defects
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {i : Fin (n+1)} {G : Expansion.Level} (H : L.Passage a b i G)
  (D : L.TestPath a b A B U p drift) {ψ : ℂ → ℂ} {u : ℝ}
public structure Receding (H : L.Passage a b i G) : Prop where
  forward : -H.B ≤ H.P.b
  left : 32768 ≤ Real.exp (L.realPath a b (prev i) H.P.b)
  large : ∀ u ≥ H.P.b, 64 ≤ L.realPath a b i u
  margin : ∀ u ≥ H.P.b, 32*H.ε ≤ L.realPath a b (prev i) u
  slope : ∀ u ≥ H.P.b, 100*(H.bounds.C+1) ≤ H.multiple H.steep * L.targetWeight a b i u
  center : ∀ u ≥ H.P.b, 100*(H.bounds.C+1) ≤ Real.exp (exponent H.M (1/64) (1/8)*L.gapAt a b i u)
  gain : ∀ u ≥ H.P.b, 1024 ≤ Real.exp (fixedExponent H.M*L.realPath a b i u)
  costs : ∀ w ∈ H.P.W, ∀ k, w ∈ H.bounds.E.support k →
    ∃ X W, H.bounds.E.cost k w = H.rate*W ∧
      L.CostBounds a b H.M H.K H.B (1/64) (1/8) H.steep H.rate 0 i w X W
namespace Receding
variable {H} (h : H.Receding) (hb : -B ≤ H.P.b)
include D h hb
lemma active (hu : H.P.b+10 ≤ u) : H.Active H.steep u := by
  have h₀ : H.P.b ≤ u := by linarith
  have hv := h.forward.trans h₀
  let F := L.realPath a b (prev i)
  have ha : 6*F H.P.b ≤ F u := D.advance_log _ hb hu
  have he : 32768 * Real.exp (F H.P.b) ≤ Real.exp (F u/2) := by
    refine (mul_le_mul_of_nonneg_right h.left (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have hx : 16 ≤ F H.P.b := (D.rates _ _ hb).large
    change F H.P.b+F H.P.b ≤ _
    linarith
  have hh : Real.exp (F u/2) ≤ 16*L.junctionWeight a b (prev i) u :=
    (H.along.track.log _).exp_weight hv
  have hs := (H.along.side_size hv).1
  have hz : 2*Real.exp (F H.P.b) ≤ L.collarSize a b i u/8 := by linarith
  have ht : 32768 ≤ Real.exp (F H.P.b) := h.left
  refine ⟨by linarith,hv,h.margin _ h₀,by linarith,h.slope _ h₀,h.center _ h₀,h.gain _ h₀,?_,?_⟩
  · intro w hw hleft
    rw [H.side_eq]
    exact (H.along.side_bounded H.hp (H.sector _ hw) hleft.le).trans hz
  intro k w hw hk _
  obtain ⟨X,W,heq,hX⟩ := h.costs _ hw k hk
  exact ⟨X,W,H.B,hv,heq,hX⟩
lemma operate (hw : H.Wide ψ (H.P.b+10)) (hK : 2*H.span ≤ H.K) : H.Operating ψ (H.P.b+10) := by
  have hu : -H.B ≤ H.P.b+10 := by linarith [h.forward]
  refine ⟨hw,hu,fun _ hv => active D h hb hv,fun _ hv => h.large _ (by linarith),?_⟩
  intro z hz k hk
  obtain ⟨ho,ht⟩ := hw.outer z hz
  have hm := (active D h hb hz.1).mem_band ho (.inl ht)
  obtain ⟨X,W,hW,hX⟩ := h.costs _ hm k hk
  have hv := hX.tube (by have := hz.2.1; unfold height at this; linarith) (H.window_slope hu hz)
  rw [hW]
  refine (mul_le_mul_of_nonneg_left hv (mul_nonneg H.small_pos.le (Real.exp_pos _).le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right H.small_bounds.2.2 ((Real.exp_pos _).le.trans hX.envelope)
lemma bound (hC : 2 ≤ H.C) (hK : 2*H.span ≤ H.K)
    (hS : L.SlabData a b i H.P.O ψ (-B) H.span) (hg : G.Flat)
    {z : ℂ} (hz : H.P.b+20 ≤ z.re) (hs : z ∈ D.sector i) :
    ‖G.G z‖ ≤ Real.exp (H.prefactor - H.decayRate*L.junctionWeight a b i z.re) := by
  have hw := H.wide hC hS
  have hv : H.closedWindow (H.P.b+10) ⊆ H.closedWindow (max (-B) (-H.B)) := fun w h₁ =>
    ⟨(max_le hb h.forward).trans (by linarith [h₁.1]),h₁.2⟩
  have hO := operate D h hb ⟨fun _ hz => hw.outer _ (hv hz),fun _ hz => hw.hol _ (hv hz),
    fun _ hz => hw.real_error _ (hv hz),fun _ hz => hw.imag_error _ (hv hz)⟩ hK
  have hu : -H.B ≤ z.re := by linarith [h.forward]
  have hb' : -B ≤ H.P.b+10 := by linarith
  have hh := D.advance_log i hb' (show H.P.b+10+10 ≤ z.re by linarith)
  have hm := h.large (H.P.b+10) (by linarith)
  have hd := H.atPoint hO (z := z) (by linarith) (by linarith)
    (H.short_outer hS hs.1 hu hs.2.1) ⟨hu,hs.2.1.trans hC,hs.2.2⟩ (hs.2.1.trans (by norm_num))
  rcases hd with ⟨⟨h₁⟩⟩ | ⟨⟨h₁⟩⟩
  · exact h₁.bound hg
  · exact h₁.bound hg
end Receding
end Hilbert16.Flags.Layout.Passage
end
end -- module Hilbert16.Realization.Moving.Active
section -- module Hilbert16.Realization.Moving.Passage
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
open Defects CauchyGreen
variable {M K C X r d e : ℝ} {N : ℕ} {G : ℂ → ℂ}
public def narrow (i : Fin (n+1)) : CauchyGreen.Band :=
  { D.band i with
    w := 4
    width := by norm_num
    strip := by
      intro z hz
      rw [D.outer] at hz
      have hs := (D.shape i).segment z.re (by linarith [hz.1])
      exact hz.2.trans_le ((div_le_iff₀ hs.turn.rate).mpr (by linarith [hs.large])) }
public def steep (M : ℝ) := 8 * extent M
public def multiple (M K r : ℝ) := r / collarFactor K (steep M) (1/64) (1/8)
public def smallRate (M K r : ℝ) := min 1 (min (multiple M K r / 1024) (r / (factor K + 1))) / Real.exp 6
public def decayRate (M K r : ℝ) :=
  min (smallRate M K r * (Real.sinh (Passage.fixedExponent M / 2) * Real.cos 1)) (multiple M K r / 1024)
lemma multiple_pos (M K : ℝ) (hr : 0 < r) : 0 < multiple M K r :=
  div_pos hr (collarFactor_pos _ _ _ _)
public def budget (B C X r : ℝ) := Real.exp (X+2*C) + 2*(Maximum.correctionConstant *
  (Real.exp C * 1 * Real.exp (costShift (1/2) r)) * Real.exp B * (1+4))
public def prefactor (B C X r : ℝ) := max (budget B C X r) (Real.exp (budget B C X r) + 2 *
  (Maximum.correctionConstant * (1 * Real.exp (costShift (1/2) r)) * Real.exp B * (1+4)))
public structure Size (M K r C ε : ℝ) (i : Fin (n+1)) (d : ℝ) : Prop where
  left : 32768 ≤ Real.exp (L.realPath a b (prev i) d)
  large : ∀ u ≥ d, 64 ≤ L.realPath a b i u
  margin : ∀ u ≥ d, 32*ε ≤ L.realPath a b (prev i) u
  slope : ∀ u ≥ d, 100*(C+1) ≤ multiple M K r * L.targetWeight a b i u
  center : ∀ u ≥ d, 100*(C+1) ≤ Real.exp (Defects.exponent M (1/64) (1/8)*L.gapAt a b i u)
  gain : ∀ u ≥ d, 1024 ≤ Real.exp (Passage.fixedExponent M*L.realPath a b i u)
theorem uniform_decay (hi : i ≠ 0) (hM : D.M = M) (he : -B ≤ e) (hd : e ≤ d)
    (Q : Request M 2 U ε 1 K N) (hK : 2*extent M ≤ K) (H : L.Along a b M A (-e) 2 U ε N i 0)
    (hc : 0 ≤ C) (hr : 0 < r) (t : Term ℂ) (hF : Maximum.FlatRay G (D.scale (prev i)))
    (hsize : Size (L := L) (a := a) (b := b) M K r C ε i d)
    (hg : ∀ z ∈ D.zone (prev i), d ≤ z.re →
      ContDiffAt ℝ 1 G z ∧ ‖G z‖ ≤ Real.exp (C * L.reScale a b (prev i) z + X) ∧
      ‖dbar G z‖ ≤ t.bound (2*r) z ∧ (z ∈ t.support → D.Allowed (prev i) ε z (t.cost z)))
    (hw : ∀ z : ℂ, e ≤ z.re → ∀ W, D.Allowed (prev i) ε z W →
      ∃ Y, L.CostBounds a b M K (-e) (1/64) (1/8) (steep M) r 0 i z Y W) :
    0 < decayRate M K r ∧ ∀ z ∈ D.sector i, d+20 ≤ z.re →
      ‖G z‖ ≤ Real.exp (prefactor B C X r - decayRate M K r * L.junctionWeight a b i z.re) := by
  classical
  have hb : (D.narrow (prev i)).b ≤ d := by
    change (D.band (prev i)).b ≤ d
    rw [D.left]
    exact he.trans hd
  let P := (D.narrow (prev i)).cut d hb
  have hzone : P.W ⊆ D.zone (prev i) := (D.narrow (prev i)).narrowed d hb
  have hh (z) (hz : z ∈ P.W) := hg z (hzone hz) hz.1
  have hcost (z) (hz : z ∈ P.W) (ht : z ∈ t.support) := hw z (hd.trans hz.1) _ ((hh z hz).2.2.2 ht)
  have hshape : D.Shape (prev i) ε P.W {t} := by
    filter_upwards [far_mem _] with z hz u hu
    rw [Finset.mem_singleton] at hu
    subst u
    exact (hh z hz).2.2.2
  have hlist := hshape.list hi (-e)
  let E : CauchyGreen.Defects P.W G := {
    q := 1
    support := fun _ => t.support
    cost := fun _ z => r*t.cost z
    c := 1/2
    k := r
    hc := by norm_num
    hk := hr
    exponential := by
      intro _ z hz ht
      obtain ⟨Y,hY⟩ := hcost z hz ht
      rw [one_div_mul_eq_div]
      exact mul_le_mul_of_nonneg_left hY.exponential hr.le
    defect := by
      intro z hz
      simpa only [Fin.sum_univ_one,Term.bound,neg_mul,mul_assoc] using (hh z hz).2.2.1 }
  have hrep : Represents {t} r E := ⟨by simp [E],fun _ => ⟨t,Finset.mem_singleton_self _,rfl,rfl⟩⟩
  have hlog : P.f = L.path a b (prev i) := D.log _
  have hside : P.L = L.sideFn a b (prev i) A p := D.side _
  let J : P.Bounds G := {
    smooth := fun z hz => (hh z hz).1.contDiffWithinAt
    C := C
    C_nonneg := hc
    Bg := X
    Bfront := X
    growth := by
      intro z hz
      rw [hlog]
      have h := (le_abs_self _).trans (Complex.abs_re_le_norm (D.Z (prev i) z))
      rw [Z,Complex.norm_exp] at h
      exact (hh z hz).2.1.trans (Real.exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_left h hc) _))
    boundary := by rw [hlog]; exact fun z hz _ => (hh z hz).2.1
    E := E
    dominates := by rw [hside]; exact hlist.dominates H Q D.exponent hr hrep Subset.rfl }
  let F : Expansion.Level := ⟨G,D.scale (prev i),Eventually.of_forall fun _ => (Real.exp_pos _).le,
    (D.collarData (prev i)).collars,G,0⟩
  let S : L.Passage a b i F := ⟨M,K,A,-e,2,U,ε,1,N,0,H,Q,p,D.exponent,P,hlog,hside,J,
    fun z hz => ⟨by rw [neg_neg]; exact hd.trans hz.1,(D.zone_sector _ (hzone hz)).2⟩,
    (eventually_ge_atTop (-B)).mono fun _ hu => (D.ray_bounds _ hu).2,{t},hlist,r,hr,hrep⟩
  have hS : S.Receding := by
    refine ⟨show - -e ≤ d by simpa only [neg_neg],hsize.left,hsize.large,hsize.margin,hsize.slope,
      hsize.center,hsize.gain,fun z hz _ ht => ?_⟩
    obtain ⟨Y,hY⟩ := hcost z hz ht
    exact ⟨Y,t.cost z,rfl,hY⟩
  have hJ : S.bounds.budget ≤ budget B C X r := by
    have h := J.prefactor_bound (b := -B) (w := 4) (he.trans hd) le_rfl
    change S.bounds.budget ≤ Real.exp (X+2*C) + 2*(Maximum.correctionConstant *
      (Real.exp C * (1:ℕ) * Real.exp (costShift (1/2) r)) * Real.exp (- -B) * (1+4)) at h
    simpa only [budget,neg_neg,Nat.cast_one] using h
  have hP : S.prefactor ≤ prefactor B C X r := by
    refine max_le_max hJ ?_
    change Real.exp S.bounds.budget + 2*(Maximum.correctionConstant *
      ((1:ℕ) * Real.exp (costShift (1/2) r)) * Real.exp (-d) * (1+4)) ≤ _
    rw [Nat.cast_one]
    have := Maximum.correctionConstant_nonneg
    gcongr
    linarith
  obtain ⟨ψ,hs⟩ := (D.motion i).wide
  rw [hM] at hs
  refine ⟨S.decay_pos,fun z hz hu => ?_⟩
  exact (hS.bound D (he.trans hd) le_rfl hK hs hF hu hz).trans
    (Real.exp_le_exp.mpr (sub_le_sub_right hP _))
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Realization.Moving.Passage
section -- module Hilbert16.Maximum.Window
noncomputable section
open Set Filter Complex Bornology Topology
namespace Hilbert16.Maximum
/-- The bounds refer to the frontier in the original domain. -/
public structure Window (F : ℂ → ℂ) (z : ℂ) (R a : ℝ) where
  Ω : Set ℂ
  hb : IsBounded Ω
  center : z ∈ closure Ω
  ψ : ℂ → ℂ
  hol : DiffContOnCl ℂ ψ Ω
  analytic : DiffContOnCl ℂ F Ω
  axis : (ψ z).re = 0
  angle : ∀ y ∈ frontier Ω, |(ψ y).im| ≤ a
variable {F : ℂ → ℂ} {z : ℂ} {R a B p t d k σ m : ℝ}
theorem Window.interior (D : Window F z R a)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a < Real.pi/2) (hR : t ≤ Real.cosh R * Real.cos a)
    (h : ∀ u ∈ frontier D.Ω, ‖F u‖ ≤ Real.exp B ∨
      (|(D.ψ u).re| = R ∧ ‖F u‖ ≤ Real.exp (B+t))) : ‖F z‖ ≤ Real.exp (B+1) := by
  have hh := window D.hb D.analytic D.hol ht ha ha' D.angle h D.center
  rw [D.axis, Real.cosh_zero, mul_one] at hh
  have hpos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ha'⟩
  exact hh.trans (Real.exp_le_exp.mpr (add_le_add_right
    ((div_le_one (mul_pos (Real.cosh_pos R) hpos)).mpr hR) B))
/-- A vertical tilt gains on the opposite side and leaves the
modulus at the real target unchanged. -/
public def tilt (ψ : ℂ → ℂ) (b : ℝ) (z : ℂ) : ℂ := (-I * b) * ψ z
@[simp] theorem tilt_re (ψ : ℂ → ℂ) (b : ℝ) (z : ℂ) :
    (tilt ψ b z).re = b * (ψ z).im := by simp [tilt,mul_re,mul_im]
theorem Window.one_side (D : Window F z R a) (ha : 0 ≤ a) (ha' : a < Real.pi/2)
    (hσ : |σ| ≤ 1) (hm : 0 ≤ m) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (hgain : B+p+1 ≤ m*d) (hk : p+1+m*a ≤ k) (hR : B+p+1+m*a ≤ Real.cosh R * Real.cos a)
    (hz : (D.ψ z).im = 0)
    (hb : ∀ y ∈ frontier D.Ω, ‖F y‖ ≤ Real.exp B)
    (hbd : ∀ y ∈ frontier D.Ω, |(D.ψ y).re| = R ∨ σ * (D.ψ y).im ≤ -d ∨
      ‖F y‖ ≤ Real.exp (-k)) :
    ‖F z‖ ≤ Real.exp (-p) := by
  let W := tilt D.ψ (m*σ)
  have hW : DiffContOnCl ℂ W D.Ω :=
    ⟨D.hol.differentiableOn.const_mul _,continuousOn_const.mul D.hol.continuousOn⟩
  let E : Window (multiplyExp W F) z R a :=
    ⟨D.Ω,D.hb,D.center,D.ψ,D.hol,diff_multiplyExp hW D.analytic,D.axis,D.angle⟩
  have hh : ‖multiplyExp W F z‖ ≤ Real.exp ((-p-1)+1) := by
    refine E.interior (by positivity) ha ha' hR ?_
    intro y hy
    have ht : σ * (D.ψ y).im ≤ a := calc
      _ ≤ |σ * (D.ψ y).im| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (D.angle _ hy)
    have hl := mul_le_mul_of_nonneg_left ht hm
    have he {r s : ℝ} (hu : ‖F y‖ ≤ Real.exp r)
        (hu' : m * (σ * (D.ψ y).im) + r ≤ s) : ‖multiplyExp W F y‖ ≤ Real.exp s := by
      rw [norm_multiplyExp,show W = tilt D.ψ (m*σ) from rfl,tilt_re,mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)
      rwa [← Real.exp_add,Real.exp_le_exp]
    rcases hbd _ hy with hend | hop | hside
    · exact Or.inr ⟨hend,he (hb _ hy) (by linarith)⟩
    · exact Or.inl (he (hb _ hy) (by linarith [mul_le_mul_of_nonneg_left hop hm]))
    · exact Or.inl (he hside (by linarith))
  simpa [norm_multiplyExp,W,hz] using hh
/-- Indices can include the test, anchor and target, to express
uniformity with a single filter. -/
theorem norm_tendsto_of_orders {X : Type} {l : Filter X} {f : X → ℂ}
    (h : ∀ p : ℝ, 0 ≤ p → ∀ᶠ x in l, ‖f x‖ ≤ Real.exp (-p)) :
    Tendsto f l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h (|Real.log ε|+1) (by positivity)] with x hx
  rw [dist_zero_right]
  apply hx.trans_lt
  rw [← Real.exp_log hε,Real.exp_lt_exp,Real.log_exp]
  linarith [neg_abs_le (Real.log ε)]
variable {X : Type} {l : Filter X} {f : X → ℂ → ℂ} {u : X → ℂ}
public def Lateral (l : Filter X) (f : X → ℂ → ℂ) (u : X → ℂ) (σ d a B : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ k : ℝ, ∀ᶠ x in l, ∃ D : Window (f x) (u x) R a,
    (D.ψ (u x)).im = 0 ∧ (∀ y ∈ frontier D.Ω, ‖f x y‖ ≤ Real.exp B) ∧
      ∀ y ∈ frontier D.Ω, |(D.ψ y).re| = R ∨ σ * (D.ψ y).im ≤ -d ∨ ‖f x y‖ ≤ Real.exp (-k)
end Hilbert16.Maximum
end
end -- module Hilbert16.Maximum.Window
section -- module Hilbert16.Realization.Moving.Order
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Defects
lemma order_margin (hj : j < i) (he : 0 < ε) (hd : 0 < δ) (k) :
    ∀ᶠ x in T.points k (T.sector i), ε ≤ (T.D x.1).margin i x.2 →
      (T.Z j x).re ≤ δ * (T.Z i x).re := by
  have h := (T.gap_large hj k (T.sector i)).eventually (poly_exp (32*(1+1/ε)/δ) 2 one_pos)
  filter_upwards [T.here _ _,h] with x hx h hm
  exact (T.D x.1).order_cost_of hj he hd hx.1 hm h
lemma core_sector (i k) (he : ε ∈ Ioc (0:ℝ) 1) : T.points k (T.core i ε) ≤ T.points k (T.sector i) :=
  T.points_le le_rfl ((T.here _ _).mono fun x h => (T.D x.1).core_sector _ he h.1)
lemma core_order (hj : j < i) (he : ε ∈ Ioc (0:ℝ) 1) (hd : 0 < δ) (k) :
    ∀ᶠ x in T.points k (T.core i ε), (T.Z j x).re ≤ δ * (T.Z i x).re := by
  filter_upwards [(T.order_margin hj he.1 hd k).filter_mono (T.core_sector i k he),T.here _ _]
    with x h hx using h (((T.D x.1).core_iff he).mp hx.1).2
lemma collar_core (i k) (he : ε ∈ Ioc (0:ℝ) 1) :
    T.points k (T.collar i ε) ≤ T.points k (T.core i (ε/2)) := by
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _] with x hx
  exact ((T.D x.1).core_iff ⟨half_pos he.1,by linarith [he.2]⟩).mpr
    ⟨⟨(T.back _ _).le.trans hx.2,hx.1.1,hx.1.2.1⟩,le_trans (by linarith [he.1]) hx.1.2.2.1⟩
lemma collar_size (i k ε) : ∀ᶠ x in T.points k (T.collar i ε),
    0 ≤ T.V i x ∧ ε/3 * T.V i x ≤ (T.Z i x).re ∧ (T.Z i x).re ≤ 3*ε * T.V i x := by
  filter_upwards [T.here _ _] with x hx
  have hu := (T.back _ _).le.trans hx.2
  have hh := ((T.D x.1).strip i x.2 ⟨hu,hx.1.1,hx.1.2.1⟩).amplitude
  exact collar_estimate ((T.D x.1).rate_pos i hu) hx.1 hh.1 hh.2
public def collars (i : Fin (n+1)) (k : ℕ) : Expansion.Collars (β × ℂ) :=
  ⟨T.V i,T.Z i,fun ε => T.points k (T.collar i ε),Eventually.of_forall (T.collar_size i k)⟩
variable [m.NeBot]
lemma side_lower (i k) (he : 0 < ε) :
    ∀ᶠ x in T.points k (T.sector i), ε ≤ (T.D x.1).margin i x.2 → ∀ e ≥ (2:ℝ),
      (T.Z i x).re / 2 ≤ (L.sideFn (T.a x.1) (T.b x.1) i A e x.2).re := by
  obtain ⟨x,_⟩ := (eventually_true (f := m)).exists
  let s := Finset.Iio i
  let δ := 1 / (4 * A * (s.card + 1))
  have ha := (T.D x).fixed.pos.trans_le (T.D x).leading
  have hd : 0 < δ := by unfold δ; positivity
  have ht : ∀ᶠ x in T.points k (T.sector i), ∀ j ∈ s, ε ≤ (T.D x.1).margin i x.2 →
      (T.Z j x).re ≤ δ * (T.Z i x).re :=
    (eventually_all_finset s).mpr fun j hj => T.order_margin (Finset.mem_Iio.mp hj) he hd k
  have hc := (T.val_large i k (T.sector i)).eventually
    (rpow_major (4/(ε*(1/4))) (by norm_num : (9/8:ℝ)<2))
  filter_upwards [ht,hc,T.here _ _] with x ht hc hx hm e hE
  exact (T.D x.1).side_lower_of hx.1 e (fun j hj => ht j hj hm)
    ((T.D x.1).correction_cost_of i he (by norm_num) hx.1 hm e hE hc)
lemma core_zone (i k) (he : ε ∈ Ioc (0:ℝ) 1) : T.points k (T.core i ε) ≤ T.points k (T.zone i) := by
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _,(T.side_lower i k he.1).filter_mono (T.core_sector i k he)] with x hx h
  let D := T.D x.1
  obtain ⟨hz,hm⟩ := (D.core_iff he).mp hx.1
  exact D.zone_of hz ((div_nonneg (D.nonneg hz) two_pos.le).trans (h hm p D.exponent.1))
lemma nested_sector (hj : j < i) (k) : T.points k (T.sector i) ≤ T.points k (T.zone j) :=
  (T.points_le le_rfl ((T.here _ _).mono fun x h => (T.D x.1).core_nested hj h.1)).trans
    (T.core_zone j k ⟨one_pos,le_rfl⟩)
lemma nested (hj : j < i) (k) (he : ε ∈ Ioc (0:ℝ) 1) :
    T.points k (T.core i ε) ≤ T.points k (T.zone j) :=
  (T.core_sector i k he).trans (T.nested_sector hj k)
lemma collar_rim (hi : i ≠ 0) (k) (he : ε ∈ Ioc (0:ℝ) (1/4)) :
    T.points k (T.collar i ε) ≤ T.points k (T.rim i) := by
  have h := (T.collar_core i k (TestPath.full he)).trans
    (T.nested (prev_lt hi) k ⟨half_pos he.1,by linarith [he.2]⟩)
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _,(T.here _ _).filter_mono h] with x hx h
  exact ⟨h.1,(T.D x.1).collar_outside le_rfl ⟨one_pos,le_rfl⟩ (by linarith [he.2]) hx.1⟩
lemma adjusted (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) 1) (R : ℝ) :
    ∀ᶠ x in m, L.Along (T.a x) (T.b x) T.M A (-T.stage 0 x) 2 U ε T.N i R := by
  filter_upwards [(T.large (prev i)).eventually_ge_atTop R,
    (T.gaps i (prev i) (prev_lt hi)).eventually_ge_atTop R,
    eventually_all.mpr (fun j => T.every.mp (T.side_lower j 0 he.1))] with x hf hg h
  rw [← (T.common x).1,← (T.common x).2]
  let D := T.D x
  let H := D.along i hi
  have hv (v : ℝ) (h : - -T.stage 0 x ≤ v) : -B ≤ v := by linarith [T.back 0 x]
  refine ⟨?_,fun u hu => H.floor u (hv _ hu),?_,
    fun r hr u hu => H.dep r hr u (hv _ hu),?_⟩
  · exact ⟨convex_Ici _,hi,H.track.fixed,fun j u hu => D.rates j u (hv _ hu),
      fun j k hk u hu => D.gaps j k hk u (hv _ hu),fun u hu => H.track.adjacent _ (hv _ hu)⟩
  · intro u hu
    have h' := (T.stage_start 0 x).trans (neg_neg (T.stage 0 x) ▸ hu)
    exact ⟨hf.trans ((D.logRate _).mono (convex_Ici _) (T.start x).le (hv _ hu) h'),
      hg.trans ((D.gapRate (prev_lt hi)).mono (convex_Ici _) (T.start x).le (hv _ hu) h')⟩
  intro j z hz
  have hz' : z ∈ D.sector j := ⟨hv _ hz.1,hz.2⟩
  let K := D.strip j z hz'
  refine { K with nest := ?_, lower := ?_ }
  · intro k hk
    exact (max_le_max_left _ he.2).trans (K.nest k hk)
  exact fun e hE hη => h j z hz' (neg_neg (T.stage 0 x) ▸ hz.1) hη e hE.1
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Realization.Moving.Order
section -- module Hilbert16.Realization.Moving.Amplify
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open CauchyGreen
variable {C : ℝ} {c : ℂ}
public def edge (i : Fin (n+1)) (ε : ℝ) (x : β) : Set ℂ :=
  {z ∈ T.core i ε x | |z.im| = L.innerLevel (T.a x) (T.b x) i B ε z.re}
lemma edge_core (k i ε) : T.points k (T.edge i ε) ≤ T.points k (T.core i ε) :=
  T.points_le le_rfl ((T.here _ _).mono fun _ h => h.1.1)
lemma edge_collar (k i) (he : ε ∈ Ioc (0:ℝ) 1) : T.points k (T.edge i ε) ≤ T.points k (T.collar i ε) :=
  T.points_le le_rfl ((T.here _ _).mono fun x h => ((T.D x.1).levels i he).edge _ h.1.1 h.1.2)
public def Growth (i : Fin (n+1)) (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) : Prop :=
  ∃ H ≥ 0, ∃ K ≥ 0, ∀ᶠ x in T.points k O, ‖G x‖ ≤ Real.exp (H * (T.Z i x).re + K)
public def Smooth (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) : Prop :=
  ∀ᶠ x in T.points k O, ContDiffAt ℝ 1 (sectionAt x.1 G) x.2
public def Envelope (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) : Prop :=
  ∀ R : ℝ, ∀ᶠ x in T.points k O, ‖delta G x‖ ≤ Real.exp (-R-x.2.re)
public structure Estimate (i : Fin (n+1)) (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) : Prop where
  smooth : T.Smooth k O G
  growth : T.Growth i k O G
  envelope : T.Envelope k O G
lemma core_high (he : ε ∈ Ioc (0:ℝ) 1) : ∀ᶠ x in T.points k (T.core i ε), 1 ≤ (T.Z i x).re := by
  filter_upwards [T.here _ _,((T.v_large i k (T.core i ε)).const_mul_atTop (half_pos he.1)).eventually_ge_atTop 1]
    with x hx ht
  let D := T.D x.1
  have hs := D.core_sector i he hx.1
  have hm := ((D.core_iff he).mp hx.1).2
  refine ht.trans (le_trans ?_ (D.strip _ _ hs).amplitude.1)
  change ε/2 * L.junctionWeight (T.a _) (T.b _) _ _ ≤ _
  rw [junctionWeight,← mul_div_assoc,div_le_iff₀ (D.rate_pos _ hs.1)]
  exact (by unfold TestPath.margin cosine at hm
            linarith [mul_le_mul_of_nonneg_left hm (Real.exp_pos (L.realPath (T.a x.1) (T.b x.1) i x.2.re)).le])
lemma Estimate.before [m.NeBot] {T : L.Moving m A B U p drift} (h : T.Estimate i k (T.core i ε) G)
    (he : ε ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C) (hb : ∀ᶠ x in T.points k (T.edge i ε), ‖G x‖ ≤ Real.exp C) :
    ∀ᶠ x in m, ∀ z ∈ T.core i ε x, T.stage k x+9 ≤ z.re → ‖G (x,z)‖ ≤ Real.exp (C + TestPath.shiftLoss B) := by
  obtain ⟨H,hH,K,hK,hg⟩ := h.growth
  have ht := (T.stage_large i k).eventually_ge_atTop ((H+K)/Real.cos (Real.pi/4))
  have hv := T.every.mp ((T.here k (T.zone i)).filter_mono (T.core_zone i k he))
  filter_upwards [hv,T.every.mp (T.core_high (i := i) (k := k) he),ht,T.every.mp h.smooth,T.every.mp (h.envelope 0),T.every.mp hg,T.every.mp hb]
    with x hv hh ht hs hd hg hb z hz hu
  have ho (z) (hz : z ∈ T.core i ε x) (hu : T.stage k x ≤ z.re) := ((T.D x).band i).W_inner (hv z hz hu).1
  exact (T.D x).shifted_proxy (G := sectionAt x G) he (T.back k x).le hH hK hC
    (ht.trans (by linarith [Real.add_one_le_exp (L.realPath (T.a x) (T.b x) i (T.stage k x)+1)]))
    hs (fun z hz hu => by simpa [delta] using hd z hz hu) hg (fun z hz hu he => hb z ⟨hz,he⟩ hu)
    ho (fun z hz hu => (T.D x).proxy_angle he hz (((T.D x).band i).inner (ho z hz hu)) (hh z hz hu)) hz hu
lemma Estimate.shift [m.NeBot] {T : L.Moving m A B U p drift} (h : T.Estimate i k (T.core i ε) G)
    (he : ε ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C) (hb : ∀ᶠ x in T.points k (T.edge i ε), ‖G x‖ ≤ Real.exp C) :
    ∀ᶠ x in T.points (k+1) (T.core i ε), ‖G x‖ ≤ Real.exp (C + TestPath.shiftLoss B) := by
  refine T.every.mpr ((h.before he hC hb).mono fun x hx z hz hu => hx z hz ?_)
  rw [T.shift] at hu
  linarith
lemma Estimate.subtract {T : L.Moving m A B U p drift} (h : T.Estimate i k O G)
    (hs : ∀ᶠ x in T.points k O, 0 ≤ (T.Z i x).re) (c : ℂ) :
    T.Estimate i k O (fun x => G x - c) := by
  refine ⟨h.smooth.mono (fun _ hg => hg.sub contDiffAt_const),?_,fun R => ?_⟩
  · obtain ⟨H,hH,K,hK,hg⟩ := h.growth
    refine ⟨H,hH,K+‖c‖+1,by positivity,?_⟩
    filter_upwards [hg,hs] with x hg hs
    let y := H*(T.Z i x).re+(K+‖c‖)
    have h₁ : ‖G x‖ ≤ Real.exp y := hg.trans (Real.exp_le_exp.mpr (by unfold y; linarith [norm_nonneg c]))
    have h₂ : ‖c‖ ≤ Real.exp y := by
      have hh := Real.add_one_le_exp y
      unfold y at hh ⊢
      linarith [mul_nonneg hH hs]
    rw [← add_assoc]
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans (TestPath.two_exp y))
  filter_upwards [h.smooth,h.envelope R] with x hg hd
  change ‖dbar (fun z => sectionAt x.1 G z - c) x.2‖ ≤ _
  have hh := ((hg.differentiableAt one_ne_zero).hasFDerivAt.sub_const c).fderiv
  unfold dbar
  rw [hh]
  exact hd
lemma Estimate.multiply {T : L.Moving m A B U p drift} (h : T.Estimate i k O G)
    (hf : ∀ᶠ x in T.points k O, AnalyticAt ℂ (sectionAt x.1 F) x.2)
    (hb : ∀ᶠ x in T.points k O, ‖F x‖ ≤ Real.exp C) : T.Estimate i k O (F*G) := by
  refine ⟨?_,?_,fun R => ?_⟩
  · filter_upwards [hf,h.smooth] with x hf hg
    exact (hf.restrictScalars (𝕜 := ℝ)).contDiffAt.mul hg
  · obtain ⟨H,hH,K,hK,hg⟩ := h.growth
    refine ⟨H,hH,K+|C|,by positivity,?_⟩
    filter_upwards [hb,hg] with x hb hg
    rw [Pi.mul_apply,norm_mul]
    refine (mul_le_mul hb hg (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [le_abs_self C]
  filter_upwards [hf,h.smooth,hb,h.envelope (R+C)] with x hf hg hb hd
  change ‖dbar (fun z => sectionAt x.1 F z * sectionAt x.1 G z) x.2‖ ≤ _
  rw [dbar_mul (hf.differentiableAt.restrictScalars ℝ) (hg.differentiableAt one_ne_zero),
    dbar_eq_zero hf.differentiableAt,mul_zero,add_zero,norm_mul]
  refine (mul_le_mul hb hd (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring
public def angle (i : Fin (n+1)) (x : β × ℂ) := (L.path (T.a x.1) (T.b x.1) i x.2).im
public def proxyAngle (i : Fin (n+1)) (x : β × ℂ) := (((T.D x.1).band i).ψ x.2).im
lemma angle_error {x : β × ℂ} (hx : x.2 ∈ T.zone i x.1) :
    |T.proxyAngle i x - T.angle i x| ≤ 1/8 := by
  let P := (T.D x.1).band i
  unfold proxyAngle angle
  rw [← (T.D x.1).log i,← Complex.sub_im]
  exact ((Complex.abs_im_le_norm _).trans (P.log_error (P.W_outer hx))).trans (by norm_num)
public def multiplier (i : Fin (n+1)) (u v : ℝ) (x : β × ℂ) :=
  Complex.exp (u - (v:ℂ)*Complex.I * ((T.D x.1).band i).ψ x.2)
lemma norm_multiplier (i u v x) : ‖T.multiplier i u v x‖ = Real.exp (u + v * T.proxyAngle i x) := by
  simp [multiplier,Complex.norm_exp,Complex.mul_re,Complex.mul_im,proxyAngle]
lemma multiplier_le (u v : ℝ) {x : β × ℂ} (hx : x.2 ∈ T.zone i x.1) :
    ‖T.multiplier i u v x‖ ≤ Real.exp (u + 3*|v|) := by
  rw [T.norm_multiplier,Real.exp_le_exp]
  have hs := (T.D x.1).zone_sector i hx
  have hh : |T.angle i x| ≤ 2 := le_trans hs.2.2 (by linarith [Real.pi_lt_four])
  have hp : |T.proxyAngle i x| ≤ 3 := by
    linarith [T.angle_error hx,abs_sub_abs_le_abs_sub (T.proxyAngle i x) (T.angle i x)]
  have h := mul_le_mul_of_nonneg_left hp (abs_nonneg v)
  rw [← abs_mul] at h
  linarith [le_abs_self (v*T.proxyAngle i x)]
lemma Estimate.amplify [m.NeBot] {T : L.Moving m A B U p drift} (h : T.Estimate i k (T.core i ε) G)
    (he : ε ∈ Ioc (0:ℝ) 1) (u v : ℝ) (c : ℂ) :
    T.Estimate i k (T.core i ε) (T.multiplier i u v * fun x => G x - c) := by
  have hs := (T.here k (T.zone i)).filter_mono (T.core_zone i k he)
  refine (h.subtract (hs.mono fun x hx => (T.D x.1).nonneg ((T.D x.1).zone_sector i hx.1)) c).multiply ?_
    (hs.mono fun _ hx => T.multiplier_le u v hx.1)
  filter_upwards [hs] with x hx
  let P := (T.D x.1).band i
  exact (analyticAt_const.sub (analyticAt_const.mul
    (P.log_smooth.2.analyticAt (P.innerOpen.mem_nhds (P.W_inner hx.1))))).cexp
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Realization.Moving.Amplify
section -- module Hilbert16.Realization.Moving.Costs
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
variable [m.NeBot] {K c ρ R r Y W : ℝ} {x : β × ℂ}
lemma request (he : 0 < ε) (K' : ℝ) : ∃ K ≥ K', Request T.M 2 U ε 1 K T.N := by
  obtain ⟨x,_⟩ := (eventually_true (f := m)).exists
  obtain ⟨K,h⟩ := (T.D x).request he 1
  rw [(T.common x).1,(T.common x).2] at h
  exact ⟨max K K',le_max_right _ _,h.larger he (le_max_left _ _)⟩
lemma compare (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) 1) (hK : Request T.M 2 U ε 1 K T.N)
    (hc : 0 < c) (hρ : 0 < ρ) (hR : 0 ≤ R) (hr : 0 < r) (hY : 0 ≤ Y) :
    ∀ᶠ x in m, ∀ z : ℂ, T.stage 0 x ≤ z.re → ∀ W, (T.D x).Allowed (prev i) ε z W →
      ∃ X, L.CostBounds (T.a x) (T.b x) T.M K (-T.stage 0 x) c ρ R r Y i z X W := by
  obtain ⟨x,_⟩ := (eventually_true (f := m)).exists
  have hM : 0 < T.M := (T.common x).1 ▸ (T.D x).fixed.pos
  obtain ⟨t,_,ht⟩ := hK.comparisons (L := L) (A := A) hM hc hρ hR hr hY
  filter_upwards [T.adjusted hi he t] with x hx z hz W hw
  obtain ⟨j,X,hj,hs,hf⟩ := TestPath.Allowed.form hi hw
  exact ⟨X,ht hx j hj z ⟨by simpa using hz,hs.2⟩ _ _ hf⟩
lemma cost (i k O) (he : ε ∈ Ioc (0:ℝ) 1) (hr : 0 < r) (hY : 0 ≤ Y) :
    ∀ᶠ x in T.points k O, ∀ W, (T.D x.1).Allowed i ε x.2 W →
      0 < W ∧ 0 ≤ (T.Z i x).re ∧ x.2.re ≤ T.val i x ∧
      Y*(1+(T.Z i x).re+T.val i x) ≤ r*W := by
  by_cases hi : i = Fin.last n
  · subst i
    exact Eventually.of_forall fun _ _ h => h.last.elim
  obtain ⟨j,hj,rfl⟩ := TestPath.exists_prev hi
  obtain ⟨K,_,hK⟩ := T.request he.1 0
  have h := T.compare hj he hK one_pos one_pos (le_refl 0) hr hY
  filter_upwards [(T.anchor k O).eventually h,T.here k O] with x h hx W hw
  obtain ⟨X,H⟩ := h _ ((T.stage_mono (Nat.zero_le k) _).trans hx.2) _ hw
  obtain ⟨v,_,hv,hs,_⟩ := TestPath.Allowed.form hj hw
  let D := T.D x.1
  have hh := (D.along j hj).floor x.2.re hs.1
  exact ⟨(Real.exp_pos _).trans_le H.envelope,D.nonneg (D.sector_mono hv hs),
    le_trans (by linarith [Real.add_one_le_exp x.2.re]) hh,H.growth⟩
public def LocalCost (i : Fin (n+1)) (ε r : ℝ) (x : β × ℂ) (v : ℂ) :=
  v = 0 ∨ ∃ W, (T.D x.1).Allowed i ε x.2 W ∧ ‖v‖ ≤ Real.exp (-r*W)
public def Costs (i : Fin (n+1)) (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) : Prop :=
  ∃ ε ∈ Ioc (0:ℝ) 1, ∃ r > 0, ∀ᶠ x in T.points k O, T.LocalCost i ε r x (G x)
variable {T}
omit [m.NeBot] in
lemma Costs.zero (h : G =ᶠ[T.points k O] 0) : T.Costs i k O G :=
  ⟨1,⟨one_pos,le_rfl⟩,1,one_pos,h.mono fun _ he => .inl he⟩
omit [m.NeBot] in
lemma Costs.congr (h : T.Costs i k O G) (heq : G =ᶠ[T.points k O] F) : T.Costs i k O F := by
  obtain ⟨ε,he,r,hr,h⟩ := h
  refine ⟨ε,he,r,hr,?_⟩
  filter_upwards [h,heq] with x h heq
  rwa [← heq]
omit [m.NeBot] in
lemma Costs.restrict (hg : T.Costs i k O G) (hv : T.points h P ≤ T.points k O) : T.Costs i h P G :=
  let ⟨ε,he,r,hr,hg⟩ := hg
  ⟨ε,he,r,hr,hg.filter_mono hv⟩
omit [m.NeBot] in
lemma Costs.extend (hg : T.Costs i k O G) (hz : ∀ᶠ x in T.points k P, x.2 ∉ O x.1 → G x = 0) :
    T.Costs i k P G := by
  obtain ⟨ε,he,r,hr,hg⟩ := hg
  refine ⟨ε,he,r,hr,?_⟩
  filter_upwards [T.points_on hg P,hz] with x hh hz
  by_cases h : x.2 ∈ O x.1
  · exact hh h
  · exact .inl (hz h)
omit [m.NeBot] in
lemma Costs.lower (h : T.Costs i k (T.core i δ) G) (hd : δ ∈ Ioc (0:ℝ) 1) (hj : j ≤ i) :
    T.Costs j k (T.core i δ) G := by
  obtain ⟨ε,he,r,hr,h⟩ := h
  refine ⟨min ε δ,⟨lt_min he.1 hd.1,(min_le_left _ _).trans he.2⟩,r,hr,?_⟩
  filter_upwards [h,T.here _ _] with x h hx
  rcases h with h | ⟨W,hW,hh⟩
  · exact .inl h
  exact .inr ⟨W,hW.shift hj (min_le_left _ _) (fun _ =>
    (min_le_right _ _).trans (((T.D x.1).core_iff hd).mp hx.1).2),hh⟩
lemma Costs.envelope (h : T.Costs i k O (delta G)) : T.Envelope k O G := by
  obtain ⟨ε,he,r,hr,h⟩ := h
  intro R
  filter_upwards [h,T.cost i k O he hr (show 0 ≤ |R|+1 by positivity),
    (T.val_large i k O).eventually_ge_atTop 0] with x h h₁ hv
  rcases h with hz | ⟨W,hW,hh⟩
  · rw [hz,norm_zero]; exact (Real.exp_pos _).le
  obtain ⟨_,hz,hu,h₁⟩ := h₁ W hW
  exact hh.trans (Real.exp_le_exp.mpr (by linarith [le_abs_self R,mul_nonneg (abs_nonneg R) (add_nonneg hz hv)]))
lemma Costs.mul (hg : T.Costs i k O G) (hf : T.Growth i k O F) : T.Costs i k O (F*G) := by
  obtain ⟨ε,he,r,hr,hg⟩ := hg
  obtain ⟨C,hc,K,hk,hf⟩ := hf
  refine ⟨ε,he,r/2,half_pos hr,?_⟩
  filter_upwards [hg,hf,T.cost i k O he (half_pos hr) (add_nonneg hc hk),
    (T.val_large i k O).eventually_ge_atTop 0] with x hg hf ht hv
  rcases hg with hz | ⟨W,hW,hh⟩
  · exact .inl (by simp [hz])
  obtain ⟨_,hz,_,ht⟩ := ht W hW
  refine .inr ⟨W,hW,?_⟩
  rw [Pi.mul_apply,norm_mul]
  refine (mul_le_mul hf hh (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_nonneg hk hz,mul_nonneg (add_nonneg hc hk) hv]
lemma LocalCost.double (he : ε ∈ Ioc (0:ℝ) 1) (hd : δ ≤ ε) (hr : c < r) (i k O) :
    ∀ᶠ x in T.points k O, ∀ v w : ℂ, T.LocalCost i ε r x v → ‖w‖ ≤ ‖v‖+‖v‖ → T.LocalCost i δ c x w := by
  filter_upwards [T.cost i k O he (sub_pos.mpr hr) (zero_le_one : (0:ℝ) ≤ 1),
    (T.val_large i k O).eventually_ge_atTop 0] with x hh hv v w h hw
  rcases h with rfl | ⟨W,hW,h⟩
  · exact .inl (by simpa using hw)
  obtain ⟨_,hz,_,hh⟩ := hh W hW
  refine .inr ⟨W,hW.shift le_rfl hd (fun h => h.false.elim),?_⟩
  exact hw.trans ((add_le_add h h).trans ((TestPath.two_exp _).trans (Real.exp_le_exp.mpr (by linarith))))
lemma Costs.add (hg : T.Costs i k O G) (hf : T.Costs i k O F) : T.Costs i k O (G+F) := by
  obtain ⟨ε,he,r,hr,hg⟩ := hg
  obtain ⟨δ,hd,s,hs,hf⟩ := hf
  have hc := half_lt_self (lt_min hr hs)
  refine ⟨min ε δ,⟨lt_min he.1 hd.1,(min_le_left _ _).trans he.2⟩,min r s/2,half_pos (lt_min hr hs),?_⟩
  filter_upwards [hg,hf,LocalCost.double (T := T) he (min_le_left ε δ) (hc.trans_le (min_le_left _ _)) i k O,
    LocalCost.double (T := T) hd (min_le_right ε δ) (hc.trans_le (min_le_right _ _)) i k O] with x hg hf h₁ h₂
  have ht := norm_add_le (G x) (F x)
  rcases le_total ‖G x‖ ‖F x‖ with h | h
  · exact h₂ _ _ hf (ht.trans (add_le_add_left h _))
  · exact h₁ _ _ hg (ht.trans (add_le_add_right h _))
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Realization.Moving.Costs
section -- module Hilbert16.Realization.Moving.Regular
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Expansion CauchyGreen
variable {r : ℝ}
public def term (i : Fin (n+1)) (ε r : ℝ) (G : β × ℂ → ℂ) (x : β) : Term ℂ where
  support := {z | G (x,z) ≠ 0}
  cost z := Classical.epsilon (fun W => (T.D x).Allowed i ε z W ∧ ‖G (x,z)‖ ≤ Real.exp (-r*W))
lemma term_mem {z : ℂ} {x : β} (h : T.LocalCost i ε r (x,z) (G (x,z)))
    (hz : z ∈ (T.term i ε r G x).support) :
    (T.D x).Allowed i ε z ((T.term i ε r G x).cost z) ∧
      ‖G (x,z)‖ ≤ Real.exp (-r*(T.term i ε r G x).cost z) :=
  Classical.epsilon_spec (h.resolve_left hz)
lemma term_bound {z : ℂ} {x : β} (h : T.LocalCost i ε r (x,z) (G (x,z))) :
    ‖G (x,z)‖ ≤ (T.term i ε r G x).bound r z := by
  unfold Term.bound
  by_cases hz : z ∈ (T.term i ε r G x).support
  · rw [indicator_of_mem hz]
    exact (T.term_mem h hz).2
  rw [indicator_of_notMem hz,show G (x,z)=0 from not_ne_iff.mp hz,norm_zero]
public structure Regular (i : Fin (n+1)) (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) : Prop where
  smooth : T.Smooth k O G
  growth : T.Growth i k O G
  costs : T.Costs i k O (delta G)
lemma sectors (k i) : T.points k (T.zone i) ≤ T.points k (T.sector i) :=
  T.points_le le_rfl ((T.here _ _).mono fun x hx => (T.D x.1).zone_sector _ hx.1)
lemma nonneg (k i) : ∀ᶠ x in T.points k (T.sector i), 0 ≤ (T.Z i x).re :=
  (T.here _ _).mono fun x hx => (T.D x.1).nonneg hx.1
lemma weight_growth (k i) (t : ℝ) : T.Growth i k (T.sector i) (weight (T.Z i) t) := by
  refine ⟨|t|,abs_nonneg _,0,le_rfl,?_⟩
  filter_upwards [T.here _ _] with x hx
  rw [add_zero]
  exact (T.D x.1).phase_bound t hx.1
lemma fixed {P : β × ℂ → Prop} (h : ∀ᶠ x in T.points k O, P x) :
    ∀ᶠ x in m, ∀ᶠ z in far (O x), P (x,z) :=
  (T.every.mp h).mono fun _ h => eventually_far.mpr ⟨_,h⟩
variable {T}
lemma Growth.restrict (hG : T.Growth i k O G) (hv : T.points h P ≤ T.points k O) : T.Growth i h P G :=
  let ⟨H,hH,K,hK,hG⟩ := hG
  ⟨H,hH,K,hK,hG.filter_mono hv⟩
lemma Growth.mul (hG : T.Growth i k O G) (hF : T.Growth i k O F) : T.Growth i k O (F*G) := by
  obtain ⟨H,hH,K,hK,hG⟩ := hG
  obtain ⟨J,hJ,M,hM,hF⟩ := hF
  refine ⟨J+H,by positivity,M+K,by positivity,?_⟩
  filter_upwards [hG,hF] with x hg hf
  rw [Pi.mul_apply,norm_mul]
  refine (mul_le_mul hf hg (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring
lemma Growth.one (h : ∀ᶠ x in T.points k O, ‖G x‖ ≤ 1) : T.Growth i k O G :=
  ⟨0,le_rfl,0,le_rfl,by simpa using h⟩
lemma Regular.restrict (hg : T.Regular i k O G) (hv : T.points h P ≤ T.points k O) :
    T.Regular i h P G := ⟨hg.smooth.filter_mono hv,hg.growth.restrict hv,hg.costs.restrict hv⟩
lemma Regular.of_hol (hf : ∀ᶠ x in T.points k O, AnalyticAt ℂ (sectionAt x.1 G) x.2)
    (hg : T.Growth i k O G) : T.Regular i k O G :=
  ⟨hf.mono fun _ hz => (hz.restrictScalars (𝕜 := ℝ)).contDiffAt,hg,
    Costs.zero (hf.mono fun _ hz => dbar_eq_zero hz.differentiableAt)⟩
lemma Costs.fixed (h : T.Costs i k O G) :
    ∀ᶠ x in m, (T.D x).Listed i (O x) (sectionAt x G) := by
  obtain ⟨ε,he,r,hr,h⟩ := h
  filter_upwards [T.fixed h] with x hx
  let t := T.term i ε r G x
  refine ⟨ε,he,{t},?_,r,hr,?_⟩
  · filter_upwards [hx] with z hz u hu hh
    rw [Finset.mem_singleton] at hu
    subst u
    exact (T.term_mem hz hh).1
  filter_upwards [hx] with z hz
  rw [Gluing.envelope,Finset.sum_singleton]
  exact T.term_bound hz
lemma Regular.fixed (h : T.Regular i k O G) :
    ∀ᶠ x in m, (T.D x).Regular i (O x) (sectionAt x G) := by
  obtain ⟨C,hC,K,hK,hg⟩ := h.growth
  filter_upwards [T.fixed h.smooth,T.fixed hg,h.costs.fixed] with x hs hg hc
  exact ⟨hs,⟨C,hC,K,hK,hg⟩,hc⟩
variable [m.NeBot]
lemma Regular.estimate (h : T.Regular i k O G) : T.Estimate i k O G :=
  ⟨h.smooth,h.growth,h.costs.envelope⟩
lemma Regular.multiply (h : T.Regular i k O G)
    (hf : ∀ᶠ x in T.points k O, AnalyticAt ℂ (sectionAt x.1 F) x.2) (hb : T.Growth i k O F) :
    T.Regular i k O (F*G) := by
  refine ⟨?_,h.growth.mul hb,(h.costs.mul hb).congr ?_⟩
  · filter_upwards [hf,h.smooth] with x hf hg
    exact (hf.restrictScalars (𝕜 := ℝ)).contDiffAt.mul hg
  filter_upwards [hf,h.smooth] with x hf hg
  change F x * delta G x = dbar (fun z => sectionAt x.1 F z * sectionAt x.1 G z) x.2
  rw [dbar_mul (hf.differentiableAt.restrictScalars ℝ) (hg.differentiableAt one_ne_zero),
    dbar_eq_zero hf.differentiableAt,mul_zero,add_zero]
  rfl
lemma Costs.mul_log (hg : T.Costs i k O G) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ᶠ x in T.points k O, ‖F x‖ ≤ Real.exp (C*(1+(T.Z i x).re+T.val i x))) :
    T.Costs i k O (F*G) := by
  obtain ⟨ε,he,r,hr,hg⟩ := hg
  refine ⟨ε,he,r/2,half_pos hr,?_⟩
  filter_upwards [hg,hf,T.cost i k O he (half_pos hr) hc] with x hg hf ht
  rcases hg with hz | ⟨W,hW,hh⟩
  · exact .inl (by simp [hz])
  refine .inr ⟨W,hW,?_⟩
  rw [Pi.mul_apply,norm_mul]
  refine (mul_le_mul hf hh (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [(ht W hW).2.2.2]
lemma path_costs [Driven drift] (T : L.Moving m A B U p drift) (hj : j ≤ i) (k) :
    T.Costs i k (T.zone i) (fun x => dbar (L.path (T.a x.1) (T.b x.1) j) x.2) := by
  obtain ⟨x,_⟩ := (eventually_true (f := m)).exists
  have hr : drift.getD 1 ∈ Ioc (0:ℝ) 1 := ⟨Driven.pos (drift:=drift),((T.D x).motion i).damping.2⟩
  exact ⟨_,hr,_,hr.1,(T.here _ _).mono fun x hx => (T.D x.1).path_cost hj hx.1⟩
lemma weight_regular [Driven drift] (T : L.Moving m A B U p drift) (k i) (t : ℝ) :
    T.Regular i k (T.zone i) (weight (T.Z i) t) := by
  have hs := (T.here k (T.sector i)).filter_mono (T.sectors k i)
  refine ⟨hs.mono (fun x hx => (contDiffAt_const.mul ((T.D x.1).smooth hx.1).cexp).cexp),
    (T.weight_growth k i t).restrict (T.sectors k i),?_⟩
  let F := fun x => weight (T.Z i) t x * (t:ℂ) * T.Z i x
  have hb : ∀ᶠ x in T.points k (T.zone i), ‖F x‖ ≤ Real.exp ((|t|+1)*(1+(T.Z i x).re+T.val i x)) :=
    hs.mono fun x hx => (T.D x.1).gradient_bound t hx.1
  exact ((T.path_costs (le_refl i) k).mul_log (by positivity) hb).congr
    (hs.mono fun x hx => ((T.D x.1).weight_gradient t hx.1).symm)
lemma Regular.normalize [Driven drift] (h : T.Regular i k O G) (hs : T.points k O ≤ T.points k (T.zone i)) (t : ℝ) :
    T.Regular i k O (weight (T.Z i) t * G) := by
  have hf := (T.weight_regular k i t).restrict hs
  refine ⟨?_,h.growth.mul hf.growth,((h.costs.mul hf.growth).add (hf.costs.mul h.growth)).congr ?_⟩
  · filter_upwards [hf.smooth,h.smooth] with x hf hg using hf.mul hg
  filter_upwards [hf.smooth,h.smooth] with x hf hg
  exact (dbar_mul (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)).symm
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Realization.Moving.Regular
section -- module Hilbert16.Realization.Moving.Flat
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Defects
lemma target_large (hi : i ≠ 0) (k O) :
    Tendsto (fun x : β × ℂ => L.targetWeight (T.a x.1) (T.b x.1) i x.2.re) (T.points k O) atTop := by
  have h := (Real.tendsto_exp_atTop.comp ((T.gap_large (prev_lt hi) k O).atTop_div_const two_pos)).atTop_div_const
    (by norm_num : (0:ℝ)<16)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [T.here k O] with x hx
  let D := (T.D x.1).along i hi
  have hu := (T.back _ _).le.trans hx.2
  have hh := D.track.g.exp_weight hu
  rw [Rate.weight,D.track.speed hu] at hh
  exact (div_le_iff₀ (by norm_num)).mpr (hh.trans_eq (mul_comm _ _))
lemma size (hi : i ≠ 0) (k) (K C ε : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in m, TestPath.Size (L := L) (a := T.a x) (b := T.b x) T.M K r C ε i (T.stage k x) := by
  let V : β → Set ℂ := fun _ => univ
  let F := 100*(C+1)
  have h₀ := (Real.tendsto_exp_atTop.comp (T.stage_large (prev i) k)).eventually_ge_atTop 32768
  have h₁ := T.every.mp ((T.val_large i k V).eventually_ge_atTop 64)
  have h₂ := T.every.mp ((T.val_large (prev i) k V).eventually_ge_atTop (32*ε))
  have h₃ := T.every.mp (((T.target_large hi k V).const_mul_atTop (TestPath.multiple_pos T.M K hr)).eventually_ge_atTop F)
  have h₄ := T.every.mp ((Real.tendsto_exp_atTop.comp ((T.gap_large (prev_lt hi) k V).const_mul_atTop
    (exponent_pos T.M (1/64) (1/8)))).eventually_ge_atTop F)
  have h₅ := T.every.mp ((Real.tendsto_exp_atTop.comp ((T.val_large i k V).const_mul_atTop
    (Passage.fixed_pos T.M))).eventually_ge_atTop 1024)
  filter_upwards [h₀,h₁,h₂,h₃,h₄,h₅] with x h₀ h₁ h₂ h₃ h₄ h₅
  exact ⟨h₀,fun u hu => h₁ u (mem_univ _) hu,fun u hu => h₂ u (mem_univ _) hu,
    fun u hu => h₃ u (mem_univ _) hu,fun u hu => h₄ u (mem_univ _) hu,fun u hu => h₅ u (mem_univ _) hu⟩
public def Flat (i : Fin (n+1)) (G : β × ℂ → ℂ) :=
  ∀ᶠ x in m, Maximum.FlatRay (sectionAt x G) ((T.D x).scale i)
variable {T} [m.NeBot]
theorem Regular.decays (hg : T.Regular (prev i) k (T.zone (prev i)) G) (hi : i ≠ 0) (hf : T.Flat (prev i) G) :
    Expansion.Decays (T.points (k+2) (T.sector i)) (T.V i) G := by
  obtain ⟨C,hC,X,_,hG⟩ := hg.growth
  obtain ⟨ε,he,s,hs,ht⟩ := hg.costs
  let r := s/2
  have hr : 0 < r := half_pos hs
  obtain ⟨K,hK,Q⟩ := T.request he.1 (2*extent T.M)
  have hcomp := T.compare hi he Q (by norm_num : (0:ℝ)<1/64) (by norm_num : (0:ℝ)<1/8)
    (show 0 ≤ TestPath.steep T.M from (mul_pos (by norm_num) (extent_pos _)).le) hr (le_refl 0)
  let R := TestPath.decayRate T.M K r
  let W := TestPath.prefactor B C X r
  have h₀ : ∀ᶠ x in m, 0 < R ∧ ∀ z ∈ T.sector i x, T.stage (k+2) x ≤ z.re →
      ‖G (x,z)‖ ≤ Real.exp (W - R*T.V i (x,z)) := by
    filter_upwards [T.adjusted hi he 0,T.size hi k K C ε hr,hcomp,hf,T.every.mp hg.smooth,
      T.every.mp hG,T.every.mp ht] with x ha hsize hcomp hf hm hG ht
    let t := T.term (prev i) ε s (delta G) x
    have hbound (z) (hz : z ∈ T.zone (prev i) x) (hu : T.stage k x ≤ z.re) :
        ContDiffAt ℝ 1 (sectionAt x G) z ∧ ‖G (x,z)‖ ≤ Real.exp (C*(T.Z (prev i) (x,z)).re+X) ∧
          ‖delta G (x,z)‖ ≤ t.bound (2*r) z ∧ (z ∈ t.support → (T.D x).Allowed (prev i) ε z (t.cost z)) := by
      have hh := ht z hz hu
      rw [show 2*r=s by unfold r; ring]
      exact ⟨hm z hz hu,hG z hz hu,T.term_bound hh,fun h => (T.term_mem hh h).1⟩
    obtain ⟨h₁,h₂⟩ := (T.D x).uniform_decay hi (T.common x).1 (T.back 0 x).le (T.stage_mono (Nat.zero_le k) x)
      Q hK ha hC hr t hf hsize hbound hcomp
    refine ⟨h₁,fun z hz hu => h₂ z hz ?_⟩
    rw [show k+2=(k+1)+1 by omega,T.shift,T.shift] at hu
    linarith
  obtain ⟨_,hr,_⟩ := h₀.exists
  exact ⟨R,hr,W,T.every.mpr (h₀.mono fun _ h => h.2)⟩
theorem Regular.small (hg : T.Regular (prev i) k (T.zone (prev i)) G) (hi : i ≠ 0) (hf : T.Flat (prev i) G) :
    (T.collars i (k+2)).small G := by
  obtain ⟨c,hc,K,h⟩ := hg.decays hi hf
  refine ⟨c,hc,Eventually.of_forall fun ε => ⟨K,h.filter_mono (T.points_le le_rfl ?_)⟩⟩
  filter_upwards [T.here _ _] with x hx
  exact ⟨(T.back _ _).le.trans hx.2,hx.1.1,hx.1.2.1⟩
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Realization.Moving.Flat
section -- module Hilbert16.Realization.Moving.Patch
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
lemma triple_margin (he : ε ∈ Ioc (0:ℝ) (1/4)) : 3*ε ∈ Ioc (0:ℝ) 1 := by
  constructor <;> linarith [he.1,he.2]
lemma blend_fringe (he : ε ∈ Ioc (0:ℝ) (1/4)) (hu : -B < z.re) (hz : z ∈ D.core i (3*ε)) :
    D.blend i ε =ᶠ[𝓝 z] 1 := by
  obtain ⟨hs,hm⟩ := (D.core_iff (triple_margin he)).mp hz
  exact D.blend_one (full he) hs hu (by linarith [he.1])
lemma core_antitone (hd : δ ∈ Ioc (0:ℝ) 1) (he : ε ∈ Ioc (0:ℝ) 1) (h : ε ≤ δ) :
    D.core i δ ⊆ D.core i ε := by
  intro z hz
  obtain ⟨hs,hm⟩ := (D.core_iff hd).mp hz
  exact (D.core_iff he).mpr ⟨hs,h.trans hm⟩
end Hilbert16.Flags.Layout.TestPath
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Expansion CauchyGreen
public def blend (i : Fin (n+1)) (ε : ℝ) (x : β × ℂ) := (T.D x.1).blend i ε x.2
public def patch (i : Fin (n+1)) (ε : ℝ) (G F : β × ℂ → ℂ) (x : β × ℂ) :=
  (T.D x.1).patch i ε (sectionAt x.1 G) (sectionAt x.1 F) x.2
lemma patch_inner {x : β × ℂ} (h : T.blend i ε x = 1) : T.patch i ε G F x = G x :=
  (T.D x.1).patch_inner h
lemma patch_outer {x : β × ℂ} (h : T.blend i ε x = 0) : T.patch i ε G F x = F x :=
  (T.D x.1).patch_outer h
lemma patch_match (hj : j ≤ i) (he : ε ∈ Ioc (0:ℝ) 1) (k) :
    ∀ᶠ δ in 𝓝[>] 0, T.patch i ε G F =ᶠ[T.points k (T.collar j δ)] F := by
  filter_upwards [TestPath.small_parameters (half_pos he.1)] with δ hd
  filter_upwards [T.here _ _] with x hx
  let D := T.D x.1
  exact T.patch_outer (D.blend_zero he (D.collar_outside hj he hd.2 hx.1)).eq_of_nhds
lemma blend_cost (i k) (he : ε ∈ Ioc (0:ℝ) 1) :
    Subexponential (T.points k (T.collar i ε)) (T.V i) (delta (T.blend i ε)) := by
  have h := ((TestPath.ramp_smooth ε).continuous_deriv le_rfl).abs
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).bddAbove_image h.continuousOn
  let C := max 0 R * 3
  have hC : 0 ≤ C := by unfold C; positivity
  let O := T.collar i ε
  have h₁ := (T.val_large i k O).eventually (Defects.poly_exp C 6 one_pos)
  intro c hc
  have h₂ := (T.v_large i k O).eventually (Defects.poly_exp 1 1 hc)
  refine ⟨0,?_⟩
  filter_upwards [h₁,h₂,T.here _ _] with x h₁ h₂ hx
  simp only [one_mul,pow_one] at h₁ h₂
  simp only [neg_mul,sub_neg_eq_add,zero_add]
  let D := T.D x.1
  have hu := (T.back _ _).trans_le hx.2
  have hD : ‖delta (T.blend i ε) x‖ ≤ C * T.val i x ^ 4 := D.blend_deriv_of i he hR hx.1 hu
  refine hD.trans (le_trans ?_ h₂)
  unfold V junctionWeight
  rw [le_div_iff₀ (D.rate_pos _ hu.le)]
  calc
    _ ≤ C * T.val i x^4 * T.val i x^2 := mul_le_mul_of_nonneg_left ((D.logRate i).upper_sq hu.le) (by positivity)
    _ = C * T.val i x^6 := by ring
    _ ≤ _ := h₁
/-- A child needs regularity only outside the inner contour used in gluing. -/
public def fringe (i : Fin (n+1)) (ε : ℝ) (x : β) := T.zone (prev i) x \ T.core i ε x
lemma fringe_mono (i k) (hd : δ ∈ Ioc (0:ℝ) 1) (he : ε ∈ Ioc (0:ℝ) 1) (h : ε ≤ δ) :
    T.points k (T.fringe i ε) ≤ T.points k (T.fringe i δ) :=
  T.points_le le_rfl ((T.here _ _).mono fun x hx => ⟨hx.1.1,fun hu => hx.1.2 ((T.D x.1).core_antitone hd he h hu)⟩)
lemma fringe_rim (i k) (he : ε ∈ Ioc (0:ℝ) 1) : T.points k (T.fringe i ε) ≤ T.points k (T.rim i) :=
  T.fringe_mono i k ⟨one_pos,le_rfl⟩ he he.2
lemma collar_fringe [m.NeBot] (hi : i ≠ 0) (k) (he : ε ∈ Ioc (0:ℝ) (1/4)) :
    T.points k (T.collar i ε) ≤ T.points k (T.fringe i (3*ε)) := by
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _,(T.here _ _).filter_mono (T.collar_rim hi k he)] with x hx hu
  exact ⟨hu.1.1,(T.D x.1).collar_outside le_rfl (TestPath.triple_margin he) (by linarith [he.1]) hx.1⟩
lemma patch_at_fringe (he : ε ∈ Ioc (0:ℝ) (1/4)) (hg : T.Smooth k (T.core i ε) G) (hf : T.Smooth k (T.fringe i (3*ε)) F) :
    ∀ᶠ x in T.points k (T.zone (prev i)),
      JunctionAt ((T.D x.1).blend i ε) 0 (sectionAt x.1 G) (sectionAt x.1 F) x.2 := by
  filter_upwards [T.here _ _,T.points_on hg _,T.points_on hf _] with x hx hg hf
  let D := T.D x.1
  have hu := (T.back _ _).trans_le hx.2
  refine ⟨D.blend_smooth (TestPath.full he) hu,?_,?_⟩
  · by_cases hm : x.2 ∈ D.core i ε
    · exact .inr ⟨contDiffAt_const,hg hm⟩
    · exact .inl (D.blend_zero (TestPath.full he) hm)
  by_cases hm : x.2 ∈ D.core i (3*ε)
  · exact .inl (D.blend_fringe he hu hm)
  · exact .inr (hf ⟨hx.1,hm⟩)
lemma patch_costs_fringe [m.NeBot] (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hg : T.Regular i k (T.core i ε) G) (hf : T.Smooth k (T.fringe i (3*ε)) F)
    (hd : T.Costs (prev i) k (T.fringe i (3*ε)) (delta F))
    (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F)) :
    T.Costs (prev i) k (T.zone (prev i)) (delta (T.patch i ε G F)) := by
  let χ := T.blend i ε
  let Q := T.zone (prev i)
  have h₁ : T.Costs (prev i) k Q (χ * delta G) := by
    have hb := hg.costs.mul (F := χ) (Growth.one (Eventually.of_forall
      fun x => ((T.D x.1).blend_bounds i ε x.2).1))
    refine (hb.lower (TestPath.full he) (prev_lt hi).le).extend (Eventually.of_forall fun x hx => ?_)
    have h : χ x = 0 := ((T.D x.1).blend_zero (TestPath.full he) hx).eq_of_nhds
    simp [h]
  have h₂ : T.Costs (prev i) k Q ((1-χ) * delta F) := by
    have hb := hd.mul (F := 1-χ) (Growth.one (Eventually.of_forall
      fun x => ((T.D x.1).blend_bounds i ε x.2).2))
    refine hb.extend ?_
    filter_upwards [T.here _ _] with x hx hz
    have hm : x.2 ∈ (T.D x.1).core i (3*ε) := by by_contra h; exact hz ⟨hx.1,h⟩
    have h : χ x = 1 := ((T.D x.1).blend_fringe he ((T.back _ _).trans_le hx.2) hm).eq_of_nhds
    simp [h]
  have h₃ : T.Costs (prev i) k Q ((G-F) * delta χ) := by
    obtain ⟨c,hc,h⟩ := hs.mul_subexponential (T.blend_cost i k (TestPath.full he))
    have hh := h.absorb (T.v_large i k _) (half_lt_self hc)
    refine ⟨1,⟨one_pos,le_rfl⟩,c/2,half_pos hc,?_⟩
    filter_upwards [T.points_on hh _,T.here _ _] with x hh hx
    have hu := (T.back _ _).trans_le hx.2
    by_cases hz : x.2 ∈ T.collar i ε x.1
    · exact .inr ⟨_,.junction i (prev_lt hi) ⟨hu.le,hz.1,hz.2.1⟩
        (by unfold TestPath.margin; linarith [hz.2.2.2,he.2]),hh hz⟩
    have h : delta χ x = 0 := (T.D x.1).blend_active (TestPath.full he) hu hz
    exact .inl (by simp [h])
  refine ((h₁.add h₂).add h₃).congr ?_
  filter_upwards [T.patch_at_fringe he hg.smooth hf] with x hj
  have hz : dbar 0 x.2 = 0 := dbar_eq_zero (differentiableAt_const _)
  change _ = dbar (glue ((T.D x.1).blend i ε) 0 (sectionAt x.1 G) (sectionAt x.1 F)) x.2
  rw [hj.formula.2,hz]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,Pi.zero_apply,Complex.exp_zero,mul_one,
    one_mul,mul_zero,add_zero,χ,blend,delta,sectionAt,mul_comm (dbar _ _)]
  rfl
lemma patch_at (he : ε ∈ Ioc (0:ℝ) (1/4)) (hg : T.Smooth k (T.core i ε) G) (hf : T.Smooth k (T.rim i) F) :
    ∀ᶠ x in T.points k (T.zone (prev i)),
      JunctionAt ((T.D x.1).blend i ε) 0 (sectionAt x.1 G) (sectionAt x.1 F) x.2 :=
  T.patch_at_fringe he hg (hf.filter_mono (T.fringe_rim _ _ (TestPath.triple_margin he)))
lemma patch_costs_of [m.NeBot] (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hg : T.Regular i k (T.core i ε) G) (hf : T.Smooth k (T.rim i) F)
    (hd : T.Costs (prev i) k (T.rim i) (delta F))
    (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F)) :
    T.Costs (prev i) k (T.zone (prev i)) (delta (T.patch i ε G F)) :=
  T.patch_costs_fringe hi he hg (hf.filter_mono (T.fringe_rim _ _ (TestPath.triple_margin he)))
    (hd.restrict (T.fringe_rim _ _ (TestPath.triple_margin he))) hs
lemma patch_costs [m.NeBot] (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hg : T.Regular i k (T.core i ε) G) (hf : T.Regular (prev i) k (T.rim i) F)
    (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F)) :
    T.Costs (prev i) k (T.zone (prev i)) (delta (T.patch i ε G F)) := by
  exact T.patch_costs_of hi he hg hf.smooth hf.costs hs
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Realization.Moving.Patch
section -- module Hilbert16.Realization.Moving.Propagation
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Expansion
variable [m.NeBot]
lemma patch_growth (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4)) (hg : T.Growth i k (T.core i ε) G)
    (hf : T.Growth (prev i) k (T.rim i) F) : T.Growth i k (T.core i ε) (T.patch i ε G F) := by
  obtain ⟨C,hc,K,hk,hG⟩ := hg
  obtain ⟨E,hE,N,hN,hF⟩ := hf
  have ht := T.nested (prev_lt hi) k (TestPath.full he)
  refine ⟨C+E,by positivity,K+N+1,by positivity,?_⟩
  filter_upwards [T.here _ _,(T.here _ _).filter_mono ht,hG,T.points_on hF _,
    T.core_order (prev_lt hi) (TestPath.full he) one_pos k] with x hz hv hg hf hh
  let D := T.D x.1
  let X := (T.Z i x).re
  let Y := (C+E)*X+(K+N)
  have hx : 0 ≤ X := D.nonneg (D.core_sector _ (TestPath.full he) hz.1)
  have h₁ : ‖G x‖ ≤ Real.exp Y := hg.trans (Real.exp_le_exp.mpr (by
    have h := mul_nonneg hE hx
    unfold X at h
    unfold Y X
    linarith))
  rw [← add_assoc]
  refine le_trans ?_ (TestPath.two_exp Y)
  by_cases h : x.2 ∈ D.core i 1
  · have heq : T.blend i ε x = 1 := (D.blend_unit he ((T.back _ _).trans_le hz.2) h).eq_of_nhds
    rw [T.patch_inner heq]
    exact h₁.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  have h₂ : ‖F x‖ ≤ Real.exp Y := (hf ⟨hv.1,h⟩).trans (Real.exp_le_exp.mpr (by
    have h := mul_nonneg hc hx
    unfold X at h
    unfold Y X
    linarith [mul_le_mul_of_nonneg_left hh hE]))
  exact (D.patch_norm i ε (sectionAt _ G) (sectionAt _ F) _).trans (add_le_add h₁ h₂)
lemma propagate_before (hj : j < i) (he : ε ∈ Ioc (0:ℝ) 1) {C K : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K)
    (h : T.Estimate i k (T.core i ε) G)
    (hb : ∀ᶠ x in T.points k (T.edge i ε), ‖G x‖ ≤ Real.exp (C * (T.Z j x).re + K)) :
    ∀ᶠ x in m, ∀ z ∈ T.core i ε x, T.stage k x+9 ≤ z.re →
      ‖G (x,z)‖ ≤ Real.exp (C * (T.Z j (x,z)).re + (K+2*C+TestPath.shiftLoss B)) := by
  let Z := fun x : β × ℂ => (T.D x.1).proxyPhase j C x.2
  let W := fun x => Complex.exp (-Z x)
  have ht := (T.here k (T.zone j)).filter_mono (T.nested hj k he)
  have ha (x : β × ℂ) : |(Z x).re - C*(T.Z j x).re| ≤ C := by
    have h := (T.D x.1).phase_error j C x.2
    rw [TestPath.phase_re,abs_of_nonneg hc] at h
    exact h
  have hhol : ∀ᶠ x in T.points k (T.core i ε), AnalyticAt ℂ (sectionAt x.1 W) x.2 :=
    ht.mono fun x hx => ((T.D x.1).phase_proxy_hol C hx.1).neg.cexp
  have hw : ∀ᶠ x in T.points k (T.core i ε), ‖W x‖ ≤ Real.exp C := by
    filter_upwards [ht] with x hx
    have hh : 0 ≤ (T.Z j x).re := (T.D x.1).nonneg ((T.D x.1).zone_sector j hx.1)
    rw [show W x = Complex.exp (-Z x) from rfl,Complex.norm_exp,Complex.neg_re,Real.exp_le_exp]
    linarith [(abs_le.mp (ha x)).1,mul_nonneg hc hh]
  have hw' (x : β × ℂ) (t : ℝ) : ‖(W*G) x‖ ≤ Real.exp t ↔ ‖G x‖ ≤ Real.exp ((Z x).re+t) := by
    rw [Pi.mul_apply,norm_mul,show W x = Complex.exp (-Z x) from rfl,Complex.norm_exp,Complex.neg_re,Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _),Real.exp_add]
  have hs := (h.multiply hhol hw).before he (add_nonneg hk hc) (hb.mono fun x hx =>
    (hw' x (K+C)).mpr (hx.trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (ha x)).1]))))
  filter_upwards [hs] with x hx z hz hu
  exact ((hw' (x,z) _).mp (hx _ hz hu)).trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (ha (x,z))).2]))
lemma propagate (hj : j < i) (he : ε ∈ Ioc (0:ℝ) 1) {C K : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K)
    (h : T.Estimate i k (T.core i ε) G)
    (hb : ∀ᶠ x in T.points k (T.edge i ε), ‖G x‖ ≤ Real.exp (C * (T.Z j x).re + K)) :
    ∀ᶠ x in T.points (k+1) (T.core i ε),
      ‖G x‖ ≤ Real.exp (C * (T.Z j x).re + (K+2*C+TestPath.shiftLoss B)) := by
  refine T.every.mpr ((T.propagate_before hj he hc hk h hb).mono fun x hx z hz hu => hx z hz ?_)
  rw [T.shift] at hu
  linarith
theorem patch_regular (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hg : T.Regular i k (T.core i ε) G) (hf : T.Regular (prev i) k (T.rim i) F)
    (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F)) :
    T.Regular (prev i) (k+1) (T.zone (prev i)) (T.patch i ε G F) := by
  let g := T.patch i ε G F
  let V := T.zone (prev i)
  have ha : T.Smooth k V g := (T.patch_at he hg.smooth hf.smooth).mono fun _ hz => hz.formula.1
  have hd := T.patch_costs hi he hg hf hs
  have hl := T.later (O := V) (Nat.le_succ k)
  refine ⟨ha.filter_mono hl,?_,hd.restrict hl⟩
  have hu := T.nested (prev_lt hi) k (TestPath.full he)
  obtain ⟨C,hc,K,hk,hF⟩ := hf.growth
  have hv := (T.edge_collar k i (TestPath.full he)).trans (T.collar_rim hi k he)
  have hb : ∀ᶠ x in T.points k (T.edge i ε), ‖g x‖ ≤ Real.exp (C * (T.Z (prev i) x).re + K) := by
    filter_upwards [hF.filter_mono hv,T.here _ _] with x hF hx
    have hh : T.blend i ε x = 0 := (T.D x.1).blend_edge (TestPath.full he) hx.1.1 hx.1.2
    unfold g
    rwa [T.patch_outer hh]
  have H : T.Estimate i k (T.core i ε) g := ⟨ha.filter_mono hu,T.patch_growth hi he hg.growth hf.growth,
    (hd.restrict hu).envelope⟩
  have hR := T.propagate (prev_lt hi) (TestPath.full he) hc hk H hb
  have hb := TestPath.shiftLoss_nonneg B
  refine ⟨C,hc,K+2*C+TestPath.shiftLoss B,by positivity,?_⟩
  filter_upwards [T.points_on hR _,(T.points_on hF V).filter_mono hl,T.here _ _] with x hR hf hx
  let D := T.D x.1
  by_cases hh : x.2 ∈ D.core i ε
  · exact hR hh
  have hn : x.2 ∉ D.core i 1 := fun h => hh ((D.core_iff (TestPath.full he)).mpr
    ⟨D.core_sector _ ⟨one_pos,le_rfl⟩ h,(TestPath.full he).2.trans ((D.core_iff ⟨one_pos,le_rfl⟩).mp h).2⟩)
  have hz : T.blend i ε x = 0 := (D.blend_zero (TestPath.full he) hh).eq_of_nhds
  rw [T.patch_outer hz]
  exact (hf ⟨hx.1,hn⟩).trans (Real.exp_le_exp.mpr (by linarith))
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Realization.Moving.Propagation
section -- module Hilbert16.Realization.Moving.Budget
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Expansion
variable {Y : Type} [Zero Y] (R : β → TestPath.Bands Y) {t M : ℝ} {I : Finset ℝ} {w : List ℝ}
public def raw (R : β → TestPath.Bands Y) (w : List ℝ) (x : β × ℂ) := (R x.1).band w x.2
public def child (R : β → TestPath.Bands Y) (w : List ℝ) (t : ℝ) := raw R (w ++ [t])
public def Expands := ∀ᶠ x in m, (T.D x).Expands (R x)
public def ZeroAt (w : List ℝ) := ∀ᶠ x in m, ∀ e, (R x).array (w ++ e) = 0
/-- Uniform subexponential transition and patch estimates,
including the fixed forward shift after normalization. -/
public structure Patchable (i : Fin (n+1)) (F : β × ℂ → ℂ) : Prop where
  growth : ∀ k, ∀ᶠ ε in 𝓝[>] 0, Subexponential (T.points k (T.collar i ε)) (T.V i) F
  extend : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {k : ℕ} {G : β × ℂ → ℂ}, ε ∈ Ioc (0:ℝ) (1/4) → T.Regular i k (T.core i ε) G →
    Decays (T.points k (T.collar i ε)) (T.V i) (G-F) →
    T.Regular (prev i) (k+1) (T.zone (prev i)) (T.patch i ε G F)
/-- The remainder, incoming estimates and earlier zero arrays
for the one transition support fixed across this family. -/
public structure Budget (i : Fin (n+1)) (w : List ℝ) (t : ℝ) (I : Finset ℝ) : Prop where
  mem : t ∈ I
  remainder : ∃ M > t, ∀ᶠ ε in 𝓝[>] 0, Expansion.Estimate (T.points 0 (T.collar i ε))
    (fun x => (T.Z i x).re) ((T.collars i 0).remainder (raw R w) (child R w) I) M
  next : i ≠ 0 → ∀ s ∈ I, (∀ᶠ x in m, (R x).admissible (w ++ [s])) ∧
    T.Patchable i (child R w s)
  earlier : i ≠ 0 → ∀ s ∈ I, s < t → ZeroAt (m := m) R (w ++ [s])
  bounded : i = 0 → ∀ s ∈ I, ∀ᶠ ε in 𝓝[>] 0, ∃ X, ∀ᶠ x in T.points 0 (T.collar i ε),
    ‖child R w s x‖ ≤ Real.exp X
  zero : i = 0 → ∀ s ∈ I, s < t → ∀ᶠ ε in 𝓝[>] 0,
    (fun _ => (0:ℂ)) =ᶠ[T.points 0 (T.collar i ε)] child R w s
lemma small_later (hl : k ≤ h) (hG : (T.collars i k).small G) : (T.collars i h).small G := by
  obtain ⟨c,hc,hG⟩ := hG
  refine ⟨c,hc,?_⟩
  filter_upwards [hG] with ε hG
  obtain ⟨K,hK⟩ := hG
  exact ⟨K,hK.filter_mono (T.later hl)⟩
lemma isolates_later (hl : k ≤ h) {F : ℝ → β × ℂ → ℂ} (hG : (T.collars i k).isolates G F t) :
    (T.collars i h).isolates G F t := by
  filter_upwards [hG] with ε hG
  obtain ⟨c,hc,K,hK⟩ := hG
  exact ⟨c,hc,K,hK.filter_mono (T.later hl)⟩
lemma subexponential [m.NeBot] (hi : i ≠ 0) (hG : T.Growth (prev i) k (T.rim i) G) :
    ∀ᶠ ε in 𝓝[>] 0, Subexponential (T.points k (T.collar i ε)) (T.V i) G := by
  obtain ⟨C,hC,K,_,hG⟩ := hG
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)] with ε he c hc
  have hh : ε/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos he.1,by linarith [he.2]⟩
  let δ := c/(C+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : C*δ ≤ c := by unfold δ; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  have ht := (T.core_order (prev_lt hi) hh hd k).filter_mono (T.collar_core i k (TestPath.full he))
  refine ⟨K,?_⟩
  filter_upwards [hG.filter_mono (T.collar_rim hi k he),T.collar_size i k ε,ht] with x hg hv ht
  have hv' := hv.2.2.trans (mul_le_of_le_one_left hv.1 (by linarith [he.2]))
  refine hg.trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left ht hC,mul_le_mul_of_nonneg_left hv' (mul_nonneg hC hd.le),
    mul_le_mul_of_nonneg_right hδ hv.1]
lemma patchable [m.NeBot] (hi : i ≠ 0) (h : T.Regular (prev i) 0 (T.rim i) F) : T.Patchable i F :=
  ⟨fun k => T.subexponential hi (h.growth.restrict (T.later (Nat.zero_le k))),
    .of_forall fun _ _ _ he hg hs => T.patch_regular hi he hg (h.restrict (T.later (Nat.zero_le _))) hs⟩
variable {R T}
lemma Budget.transition (h : T.Budget R i w t I) (k : ℕ) :
    ∃ M > t, (T.collars i k).transition (raw R w) (child R w) I M := by
  obtain ⟨M,hM,hR⟩ := h.remainder
  refine ⟨M,hM,?_,fun b hb => ?_⟩
  · filter_upwards [hR] with ε hR
    obtain ⟨X,hX⟩ := hR
    exact ⟨X,hX.filter_mono (T.later (Nat.zero_le k))⟩
  by_cases hi : i = 0
  · filter_upwards [h.bounded hi _ hb] with ε hh c hc
    obtain ⟨X,hX⟩ := hh
    refine ⟨X,?_⟩
    filter_upwards [hX.filter_mono (T.later (Nat.zero_le k)),T.collar_size i k ε] with x hX hv
    change ‖_‖ ≤ Real.exp (X - -c * T.V i x)
    exact hX.trans (Real.exp_le_exp.mpr (by linarith [mul_nonneg hc.le hv.1]))
  exact (h.next hi _ hb).2.growth k
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Realization.Moving.Budget
section -- module Hilbert16.Realization.Moving.Branch
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Expansion
variable {Y : Type} [Zero Y] (R : β → TestPath.Bands Y) {t M : ℝ} {I : Finset ℝ} {w : List ℝ}
public def Same (i : Fin (n+1)) (G F : β × ℂ → ℂ) :=
  ∀ᶠ ε in 𝓝[>] 0, ∀ x z, z ∈ T.collar i ε x → G (x,z) = F (x,z)
lemma patch_same (hj : j ≤ i) (he : ε ∈ Ioc (0:ℝ) 1) : T.Same j (T.patch i ε G F) F := by
  filter_upwards [TestPath.small_parameters (half_pos he.1)] with δ hd x z hz
  exact T.patch_outer ((T.D x).blend_zero he ((T.D x).collar_outside hj he hd.2 hz)).eq_of_nhds
public structure Passable (i : Fin (n+1)) (k : ℕ) (w : List ℝ) (G : β × ℂ → ℂ) : Prop where
  length : w.length + i.val = n
  valid : ∀ᶠ x in m, (R x).admissible w
  regular : T.Regular i k (T.zone i) G
  agrees : T.Same i G (raw R w)
variable {R T}
lemma Same.moving (h : T.Same i G F) (k) : ∀ᶠ ε in 𝓝[>] 0, G =ᶠ[T.points k (T.collar i ε)] F :=
  h.mono fun _ hh => (T.here _ _).mono fun x hx => hh x.1 x.2 hx.1
omit [Zero Y] in
lemma Passable.later (hb : T.Passable R i k w G) (hl : k ≤ h) : T.Passable R i h w G :=
  ⟨hb.length,hb.valid,hb.regular.restrict (T.later hl),hb.agrees⟩
lemma Passable.flat [Driven drift] (hb : T.Passable R i k w G) (h : T.Expands R) (hz : ZeroAt (m := m) R w) :
    T.Flat i G := by
  filter_upwards [hb.valid,hb.regular.fixed,h,hz] with x hv hr he hz
  let H : (T.D x).Node (R x) := ⟨i,w,hb.length,hv,sectionAt x G,hr,
    hb.agrees.mono fun _ hh => (far_mem _).mono fun z hz => hh x z hz⟩
  exact ((T.D x).chart (R x)).flat he.allOrders (i := H) hz
omit [Zero Y] in
lemma Passable.isolation (hb : T.Passable R i k w G)
    (hi : (T.collars i k).isolates (raw R w) (child R w) t) :
    ∀ᶠ ε in 𝓝[>] 0, Decays (T.points k (T.collar i ε)) (T.V i) (weight (T.Z i) t * G-child R w t) := by
  filter_upwards [hi,hb.agrees.moving k] with ε he hG
  obtain ⟨c,hc,X,hX⟩ := he
  refine ⟨c,hc,X,?_⟩
  filter_upwards [hX,hG] with x hX hG
  rw [Pi.sub_apply,Pi.mul_apply,hG]
  exact hX
variable [m.NeBot]
omit [Zero Y] in
lemma Passable.normalize [Driven drift] (hb : T.Passable R i k w G) (he : ε ∈ Ioc (0:ℝ) 1) (t) :
    T.Regular i k (T.core i ε) (weight (T.Z i) t * G) :=
  (hb.regular.restrict (T.core_zone _ _ he)).normalize (T.core_zone _ _ he) t
lemma Passable.advance [Driven drift] (hb : T.Passable R i k w G) (hi : i ≠ 0) (ha : T.Budget R i w t I)
    {s : ℝ} (hs : s ∈ I) (he : (T.collars i k).isolates (raw R w) (child R w) s) :
    ∃ ε ∈ Ioc (0:ℝ) (1/4),
      T.Passable R (prev i) (k+1) (w ++ [s]) (T.patch i ε (weight (T.Z i) s * G) (child R w s)) := by
  obtain ⟨hv,hF⟩ := ha.next hi s hs
  obtain ⟨ε,⟨hε,he⟩,h'⟩ := (((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and (hb.isolation he)).and hF.extend).exists
  have hh := prev_lt hi
  refine ⟨ε,hε,?_,hv,h' hε (hb.normalize (TestPath.full hε) s)
    he,T.patch_same hh.le (TestPath.full hε)⟩
  have hl := hb.length
  simp only [List.length_append,List.length_singleton,prev]
  change i.val - 1 < i.val at hh
  omega
lemma Passable.earlier [Driven drift] (hb : T.Passable R i k w G) (ha : T.Budget R i w t I) (h : T.Expands R)
    {s : ℝ} (hs : s ∈ I) (hst : s < t) (he : (T.collars i k).isolates (raw R w) (child R w) s) :
    (T.collars i (k+3)).small (child R w s) := by
  by_cases hi : i = 0
  · exact T.small_later (Nat.zero_le _) (Collars.small_congr (T.collars i 0).small_zero (ha.zero hi s hs hst))
  obtain ⟨ε,hε,hG⟩ := hb.advance hi ha hs he
  have hf := hG.flat h (ha.earlier hi s hs hst)
  have hh := hG.regular.small hi hf
  exact Collars.small_congr hh (T.patch_match le_rfl (TestPath.full hε) _)
/-- At most three stages are consumed per earlier child. The
bound does not depend on its chosen junction. -/
theorem Passable.isolate [Driven drift] (hb : T.Passable R i k w G) (ha : T.Budget R i w t I) (h : T.Expands R) :
    (T.collars i (k+3*I.card)).isolates (raw R w) (child R w) t := by
  classical
  let J := fun a : ℝ => I.filter (fun b => b < a)
  let d := fun a => k+3*(J a).card
  have hmono {a b : ℝ} (hb : b ∈ I) (h : b < a) : d b + 3 ≤ d a := by
    have hs : J b ⊆ J a := by
      intro s hs
      obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hs,ht.trans h⟩
    have h₁ : b ∈ J a := Finset.mem_filter.mpr ⟨hb,h⟩
    have h₂ : b ∉ J b := by simp [J]
    have hc := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hs,fun e => h₂ (e.symm ▸ h₁)⟩)
    unfold d
    omega
  have h₀ : d t ≤ k+3*I.card := by
    unfold d
    gcongr
    exact Finset.filter_subset _ _
  refine T.isolates_later h₀ ?_
  let S := (I : Set ℝ) ∩ Iic t
  have hw : S.WellFoundedOn (· < ·) := (I.finite_toSet.subset inter_subset_left).wellFoundedOn
  refine hw.induction (P := fun a => (T.collars i (d a)).isolates (raw R w) (child R w) a) ⟨ha.mem,le_refl t⟩ ?_
  intro a ha' ih
  obtain ⟨M,hM,htr⟩ := ha.transition (d a)
  refine Collars.isolate htr ha'.1 (lt_of_le_of_lt ha'.2 hM) fun b hb' hba => ?_
  have ht := hba.trans_le ha'.2
  exact T.small_later (hmono hb' hba)
    ((hb.later (show k ≤ d b by unfold d; omega)).earlier ha h hb' ht (ih b ⟨hb',ht.le⟩ hba))
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Realization.Moving.Branch
section -- module Hilbert16.Realization.Moving.Lateral
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
variable {c c' : ℂ} {σ : ℝ}
public def half (k : ℕ) (O : β → Set ℂ) (i : Fin (n+1)) (σ : ℝ) :=
  T.points k O ⊓ 𝓟 {x | 0 ≤ σ * T.angle i x}
lemma unite {P : β × ℂ → Prop} (h₁ : ∀ᶠ x in T.half k O i 1, P x)
    (h₂ : ∀ᶠ x in T.half k O i (-1), P x) : ∀ᶠ x in T.points k O, P x := by
  filter_upwards [eventually_inf_principal.mp h₁,eventually_inf_principal.mp h₂] with x h₁ h₂
  rcases le_total 0 (T.angle i x) with h | h
  · exact h₁ (by simpa using h)
  · exact h₂ (by simpa using h)
lemma ray_half (k i σ) (he : ε ∈ Ioc (0:ℝ) 1) (u : β → ℝ) (hu : ∀ᶠ x in m, T.stage k x ≤ u x) :
    Tendsto (fun x => (x,(u x:ℂ))) m (T.half k (T.core i ε) i σ) := by
  intro S hS
  change ∀ᶠ x in m, (x,(u x:ℂ)) ∈ S
  filter_upwards [T.every.mp (eventually_inf_principal.mp hS),hu] with x hs hu
  have hb := (T.back k x).le.trans hu
  apply hs _ (((T.D x).core_iff he).mpr ⟨(T.D x).ray_sector i hb,he.2.trans ((T.D x).ray_margin i hb)⟩) hu
  simp [angle,(T.D x).ray i _ hb]
lemma edge_far (he : ε ∈ Ioc (0:ℝ) 1) {x : β × ℂ} (hx : x.2 ∈ T.edge i ε x.1) :
    1/2 ≤ |T.angle i x| := by
  let D := T.D x.1
  have hs := D.core_sector _ he hx.1
  have hm := D.core_edge he hx.1 hx.2
  have hh := (cos_right_angle (abs_nonneg _) hs.2.2).1
  rw [Real.cos_abs] at hh
  change (Real.pi/2 - |T.angle i x|)/2 ≤ Real.cos (T.angle i x) at hh
  have hd := (D.shape i).at_height hs.1
  change L.rate _ _ i x.2.re * Real.cos (T.angle i x) = ε at hm
  by_contra! h
  have hc : 1/2 ≤ Real.cos (T.angle i x) := by linarith [Real.pi_gt_three]
  linarith [mul_le_mul_of_nonneg_right hd.large (le_trans (by norm_num) hc),he.2]
variable {T}
theorem Estimate.lateral [m.NeBot] (h : T.Estimate i k (T.core i ε) G) (he : ε ∈ Ioc (0:ℝ) 1)
    (hσ : |σ| = 1) (hb : ∃ K ≥ 0, ∀ᶠ x in T.points k (T.edge i ε), ‖G x-c‖ ≤ Real.exp K)
    (hl : Tendsto G (T.half k (T.edge i ε) i σ) (𝓝 c)) :
    Tendsto G (T.half (k+1) (T.core i ε) i σ) (𝓝 c) := by
  obtain ⟨K,hK,hb⟩ := hb
  suffices ht : Tendsto (fun x => G x-c) (T.half (k+1) (T.core i ε) i σ) (𝓝 0) by
    simpa using ht.add_const c
  refine Maximum.norm_tendsto_of_orders fun r hr => ?_
  let w := r+TestPath.shiftLoss B
  have hw : 0 ≤ w := add_nonneg hr (TestPath.shiftLoss_nonneg B)
  let t := 4*(w+K)
  have ht : 0 ≤ t := by unfold t; positivity
  let u := w+t/8
  let v := t*σ
  have hzone (k : ℕ) := (T.here k (T.zone i)).filter_mono (T.core_zone i k he)
  have heq (x : β × ℂ) (hx : x.2 ∈ T.zone i x.1) : |v*T.proxyAngle i x - v*T.angle i x| ≤ t/8 := by
    rw [← mul_sub,abs_mul,show |v| = t by rw [show v = t*σ from rfl,abs_mul,hσ,abs_of_nonneg ht,mul_one]]
    linarith [mul_le_mul_of_nonneg_left (T.angle_error hx) ht]
  let g := T.multiplier i u v * (fun x => G x-c)
  have hh : ∀ᶠ x in T.points k (T.edge i ε), ‖g x‖ ≤ Real.exp 0 := by
    have ha := (Metric.tendsto_nhds.mp hl) (Real.exp (-(u+3*|v|))) (Real.exp_pos _)
    filter_upwards [T.here _ _,(hzone k).filter_mono (T.edge_core _ _ _),hb,eventually_inf_principal.mp ha] with x hx hz hb ha
    rw [show g x = _ * (G x-c) from rfl,norm_mul]
    by_cases hd : 0 ≤ σ * T.angle i x
    · specialize ha hd
      rw [dist_eq_norm] at ha
      have hh := T.multiplier_le u v hz.1
      exact (mul_le_mul hh ha.le (norm_nonneg _) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add,add_neg_cancel])
    have hs := T.edge_far he hx.1
    have hm : σ*T.angle i x ≤ -1/2 := by
      have heq : |σ*T.angle i x| = |T.angle i x| := by rw [abs_mul,hσ,one_mul]
      rw [abs_of_neg (lt_of_not_ge hd)] at heq
      linarith
    rw [T.norm_multiplier]
    refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hm ht
    have hh := (abs_le.mp (heq x hz.1)).2
    unfold v u t at *
    linarith
  have hs := (h.amplify he u v c).shift he le_rfl hh
  refine eventually_inf_principal.mpr ?_
  filter_upwards [hs,hzone (k+1)] with x hs hz hx
  rw [Pi.mul_apply,norm_mul,T.norm_multiplier,zero_add] at hs
  have hv : 0 ≤ v*T.angle i x := by unfold v; rw [mul_assoc]; exact mul_nonneg ht hx
  apply le_of_mul_le_mul_left _ (Real.exp_pos (u+v*T.proxyAngle i x))
  rw [← Real.exp_add]
  exact hs.trans (Real.exp_le_exp.mpr (by unfold u w; linarith [(abs_le.mp (heq x hz.1)).1]))
/-- Identification on the ray and uniform convergence even at
targets tending to either lateral boundary. -/
theorem Estimate.limit [m.NeBot] (h : T.Estimate i k (T.core i ε) G) (he : ε ∈ Ioc (0:ℝ) 1)
    (h₁ : Tendsto G (T.half k (T.edge i ε) i 1) (𝓝 c))
    (h₂ : Tendsto G (T.half k (T.edge i ε) i (-1)) (𝓝 c')) :
    c = c' ∧ Tendsto G (T.points (k+1) (T.core i ε)) (𝓝 c) := by
  have hb (v : ℂ) : ∃ K ≥ 0, ∀ᶠ x in T.points k (T.edge i ε), ‖G x-v‖ ≤ Real.exp K := by
    let K := max ‖c-v‖ ‖c'-v‖
    refine ⟨K,(norm_nonneg _).trans (le_max_left _ _),T.unite (i := i) ?_ ?_⟩
    · exact (h₁.sub_const v).norm.eventually (eventually_le_nhds (lt_of_le_of_lt
        (le_max_left _ _) (show K < Real.exp K by linarith [Real.add_one_le_exp K])))
    · exact (h₂.sub_const v).norm.eventually (eventually_le_nhds (lt_of_le_of_lt
        (le_max_right _ _) (show K < Real.exp K by linarith [Real.add_one_le_exp K])))
  have h₃ := h.lateral he (by simp) (hb c) h₁
  have h₄ := h.lateral he (by simp) (hb c') h₂
  have ht (σ : ℝ) := T.ray_half (k+1) i σ he (T.stage (k+1)) (Eventually.of_forall fun _ => le_rfl)
  have heq := tendsto_nhds_unique (h₃.comp (ht _)) (h₄.comp (ht _))
  subst c'
  exact ⟨rfl,fun _ hs => T.unite (h₃.eventually hs) (h₄.eventually hs)⟩
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Realization.Moving.Lateral
section -- module Hilbert16.Realization.Moving.Leaf
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Expansion
variable {Y : Type} [Zero Y] (R : β → TestPath.Bands Y) {t M : ℝ} {I : Finset ℝ} {w : List ℝ}
variable (μ : Fin (n+1) → ℝ) (c c' : ℂ)
/-- Lateral limits on small fixed collars. Ordinary variables
may vary provided they approach the chosen ordinary target. -/
public def Lateral (G : β × ℂ → ℂ) (σ : ℝ) (c : ℂ) :=
  ∀ᶠ ε in 𝓝[>] 0, Tendsto G (T.half 0 (T.collar 0 ε) 0 σ) (𝓝 c)
public inductive Leaf : Fin (n+1) → List ℝ → ℕ → Prop
  | terminal (w : List ℝ) (I : Finset ℝ) (hb : T.Budget R 0 w (μ 0) I)
      (left : T.Lateral (child R w (μ 0)) 1 c) (right : T.Lateral (child R w (μ 0)) (-1) c') :
      Leaf 0 w (3*I.card+1)
  | step (i : Fin (n+1)) (w : List ℝ) (I : Finset ℝ) (hi : i ≠ 0) (hb : T.Budget R i w (μ i) I) (d)
      (tail : Leaf (prev i) (w ++ [μ i]) d) : Leaf i w (3*I.card+1+d)
public def factors (i : Fin (n+1)) (x : β × ℂ) :=
  ∏ j ∈ Finset.Iic i, weight (T.Z j) (μ j) x
lemma factors_zero : T.factors μ 0 = weight (T.Z 0) (μ 0) := by
  have h : Finset.Iic (0 : Fin (n+1)) = {0} := by ext; simp
  ext x
  simp [factors,h]
lemma factors_next (hi : i ≠ 0) :
    T.factors μ i = T.factors μ (prev i) * weight (T.Z i) (μ i) := by
  have h : Finset.Iic i = insert i (Finset.Iic (prev i)) := by
    ext z
    simp only [Finset.mem_Iic,Finset.mem_insert]
    exact ⟨fun h => h.eq_or_lt.imp_right le_prev,fun h => h.elim Eq.le (fun hz => hz.trans (prev_lt hi).le)⟩
  have hn : i ∉ Finset.Iic (prev i) := by simp [(prev_lt hi).not_ge]
  ext x
  simp only [factors,h,Finset.prod_insert hn,Pi.mul_apply]
  rw [mul_comm]
lemma cores (i k) (he : ε ∈ Ioc (0:ℝ) 1) : T.points k (T.core i 1) ≤ T.points k (T.core i ε) := by
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _] with x hx
  obtain ⟨hs,hm⟩ := ((T.D x.1).core_iff ⟨one_pos,le_rfl⟩).mp hx.1
  exact ((T.D x.1).core_iff he).mpr ⟨hs,he.2.trans hm⟩
lemma inner (hi : i ≠ 0) (k) : T.points k (T.core i 1) ≤ T.points k (T.core (prev i) 1) := by
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _] with x hx
  exact (T.D x.1).core_nested (prev_lt hi) ((T.D x.1).core_sector _ ⟨one_pos,le_rfl⟩ hx.1)
lemma transfer_edge (he : ε ∈ Ioc (0:ℝ) 1) (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F))
    (σ : ℝ) (h : Tendsto F (T.half 0 (T.collar i ε) i σ) (𝓝 c)) :
    Tendsto G (T.half k (T.edge i ε) i σ) (𝓝 c) := by
  have ha := T.edge_collar k i he
  have ht : T.half k (T.edge i ε) i σ ≤ T.points k (T.collar i ε) := inf_le_left.trans ha
  have hu : T.half k (T.edge i ε) i σ ≤ T.half 0 (T.collar i ε) i σ :=
    inf_le_inf_right _ (ha.trans (T.later (Nat.zero_le k)))
  have hv := (hs.tendsto (T.v_large _ _ _)).mono_left ht
  simpa only [Pi.sub_apply,sub_add_cancel,zero_add] using hv.add (h.mono_left hu)
variable {T R μ c c'} [m.NeBot] {d : ℕ}
theorem Leaf.normalized [Driven drift] (hl : T.Leaf R μ c c' i w d) (h : T.Expands R) (hg : T.Passable R i k w G) :
    c = c' ∧ Tendsto (T.factors μ i * G) (T.points (k+d) (T.core i 1)) (𝓝 c) := by
  induction hl generalizing k G with
  | terminal w I hb hc hc' =>
    let s := k+3*I.card
    have hh := hg.later (show k ≤ s by unfold s; omega)
    have hi := hh.isolation (hg.isolate hb h)
    obtain ⟨ε,he,hi,h₁,h₂⟩ := ((TestPath.small_parameters one_pos).and (hi.and (hc.and hc'))).exists
    have hm := (hh.normalize he (μ 0)).estimate.limit he (T.transfer_edge c he hi 1 h₁)
      (T.transfer_edge c' he hi (-1) h₂)
    rw [T.factors_zero,← Nat.add_assoc]
    exact ⟨hm.1,hm.2.mono_left (T.cores 0 (s+1) he)⟩
  | step i w I hi hb d ht ih =>
    let s := k+3*I.card
    have hh := hg.later (show k ≤ s by unfold s; omega)
    obtain ⟨ε,he,hg'⟩ := hh.advance hi hb hb.mem (hg.isolate hb h)
    obtain ⟨h₁,h₂⟩ := ih hg'
    have hs : k+(3*I.card+1+d)=s+1+d := by unfold s; omega
    rw [hs,T.factors_next μ hi,mul_assoc]
    refine ⟨h₁,(h₂.mono_left (T.inner hi _)).congr' ?_⟩
    filter_upwards [T.here _ _] with x hx
    have hB : T.blend i ε x = 1 := ((T.D x.1).blend_unit he ((T.back _ _).trans_le hx.2) hx.1).eq_of_nhds
    simp only [Pi.mul_apply,T.patch_inner hB]
theorem Leaf.limit [Driven drift] (hl : T.Leaf R μ c c' (Fin.last n) [] d) (h : T.Expands R)
    (hv : ∀ᶠ x in m, (R x).admissible []) (hg : T.Regular (Fin.last n) 0 (T.zone (Fin.last n)) (raw R []))
    (u : β → ℝ) (hu : ∀ᶠ x in m, T.stage d x ≤ u x) :
    c = c' ∧ Tendsto (fun x => T.factors μ (Fin.last n) (x,u x) * (R x).band [] (u x)) m (𝓝 c) := by
  have hb : T.Passable R (Fin.last n) 0 [] (raw R []) :=
    ⟨by simp,hv,hg,Eventually.of_forall fun _ _ _ _ => rfl⟩
  obtain ⟨h₁,h₂⟩ := hl.normalized h hb
  rw [zero_add] at h₂
  have ht := T.ray_half d (Fin.last n) 1 ⟨one_pos,le_rfl⟩ u hu
  exact ⟨h₁,h₂.comp (ht.mono_right inf_le_left)⟩
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Realization.Moving.Leaf
section -- module Hilbert16.Realization.Moving.Targets
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Elimination
variable {X : Box} (S : Scales X (n+1)) (v : Exponent (n+1)) {x : β} {u : ℝ} {q : X.X × X.Y}
public def coefficients (v : Exponent (n+1)) (i : Fin (n+1)) := ofLex v i.rev
lemma factors_match (hu : -B ≤ u) (hs : ∀ i, (T.D x).scale i u = S.Z i.rev q) :
    T.factors (coefficients v) (Fin.last n) (x,u) = (S.monomial v q : ℂ)⁻¹ := by
  have ht : Finset.Iic (Fin.last n) = Finset.univ := by ext j; simp [Fin.le_last]
  have he (i : Fin (n+1)) : Expansion.weight (T.Z i) (coefficients v i) (x,u) =
      (Real.exp (ofLex v i.rev * S.Z i.rev q) : ℂ) := by
    change Expansion.weight ((T.D x).Z i) (ofLex v i.rev) u = _
    rw [(T.D x).weight_ray _ _ hu,hs]
  rw [factors,ht]
  simp_rw [he]
  have hp := Equiv.prod_comp Fin.revPerm (fun j : Fin (n+1) => (Real.exp (ofLex v j * S.Z j q) : ℂ))
  change (∏ j : Fin (n+1), (Real.exp (ofLex v j.rev * S.Z j.rev q) : ℂ)) = _ at hp
  rw [hp,Scales.monomial,Real.exp_neg,Complex.ofReal_inv,inv_inv]
  simp [Scales.charge,Real.exp_sum]
variable {T S v} {Y : Type} [Zero Y] {R : β → TestPath.Bands Y}
  {c : ℝ} {c' : ℂ} {d : ℕ} {g : X.Scalar} {y : X.Y} {π : β → X.X × X.Y}
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Realization.Moving.Targets
section -- module Hilbert16.Realization.Moving.Ordinary
noncomputable section
namespace Hilbert16.Elimination.Flagged
open Flags Layout Set Filter Topology
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a) {M A B U p : ℝ}
public def sample (y : C.box.Y) := (atTop : Filter ℕ) ×ˢ 𝓝 y
public instance (y : C.box.Y) : (C.sample y).NeBot := by unfold sample; infer_instance
public def before (y : C.box.Y) (B : ℝ) : C.layout.Ray (C.sample y) :=
  { C.ray y with
    height := fun _ => 1-B
    far := .inl (tendsto_map.comp tendsto_fst)
    backstep := B
    lower := Eventually.of_forall fun _ => by linarith
    real := fun _ _ _ => rfl
    bounded := C.bg_bounded y }
lemma ordinary_holo (y : C.box.Y) (B : ℝ) :
    ∃ Y, ∀ᶠ x in C.sample y, C.layout.Holo (B+1) Y ((C.before y B).test x) := by
  have h (i : Fin (C.n+1)) : ∃ K : ℝ, ∀ᶠ x in C.sample y, C.layout.dep i → ‖C.bg i x‖ ≤ K := by
    by_cases hi : C.layout.dep i
    · obtain ⟨K,hK⟩ := (C.bg_bounded y _ hi).bound
      exact ⟨K,hK.mono fun x h _ => by simpa using h⟩
    · exact ⟨0,Eventually.of_forall fun _ h => (hi h).elim⟩
  choose K hK using h
  obtain ⟨Y,hY⟩ := (finite_range K).bddAbove
  refine ⟨max Y 0,?_⟩
  filter_upwards [eventually_all.mpr hK] with x h
  change C.layout.Holo (B+1) (max Y 0) (fun i _ => (C.bg i x:ℂ))
  refine ⟨fun _ _ _ _ => analyticAt_const,by simp,fun _ _ i hi => ?_,by simp⟩
  rw [Complex.norm_real]
  exact (h i hi).trans ((hY (mem_range_self i)).trans (le_max_left _ _))
/-- A central point, with its original scale values, lies beyond
the prescribed number of stages. -/
theorem ordinary_tests (H : C.layout.Fixed M) (hA : M ≤ A) (hp : p ∈ Icc 2 U) (y : C.box.Y)
    (d : ℕ) (hB : 10*d+1 ≤ B) :
    ∃ T : C.layout.Moving (C.sample y) A B U p, T.M = M ∧ (∀ x, T.stage d x ≤ 0) ∧
      (∀ᶠ x in C.sample y, T.a x = (C.ray y).anchor x ∧ T.b x = (C.ray y).test x) ∧
      ∀ᶠ x in C.sample y, ∀ i, (T.D x).scale i 0 = C.weights.Z i.rev (C.input x) := by
  obtain ⟨Y,hY⟩ := C.ordinary_holo y B
  obtain ⟨T,hM,hd,hT⟩ := H.moving hA hp (C.before y B)
    (fun _ => show -B < 1-B by linarith) (tendsto_map.comp tendsto_fst) hY
  refine ⟨T,hM,?_,hT,?_⟩
  · intro x
    rw [Moving.stage,hd]
    change 1 - B + 10*d ≤ 0
    linarith
  filter_upwards [hT,eventually_all.mpr (C.ray_scales y)] with x hx h i
  change Real.exp (C.layout.realPath (T.a x) (T.b x) i 0) = C.scales i.rev.rev (C.input x)
  rw [hx.1,hx.2,Fin.rev_rev]
  exact h i
/-- Only raw band expansion and coefficient data remain to be
supplied, separately at each ordinary target. -/
public def HasLeaf (g : C.box.Scalar) (v : Exponent (C.n+1)) (y : C.box.Y) (c : ℝ) (c' : ℂ) :=
  ∃ (M A U p : ℝ) (d : ℕ), C.layout.Fixed M ∧ M ≤ A ∧ p ∈ Icc 2 U ∧
    ∀ T : C.layout.Moving (C.sample y) A (10*d+1) U p, T.M = M →
      (∀ᶠ x in C.sample y, T.a x = (C.ray y).anchor x ∧ T.b x = (C.ray y).test x) →
      ∃ (Y : Type) (_ : Zero Y) (R : ℕ × C.box.Y → TestPath.Bands Y),
        T.Expands R ∧ (∀ᶠ x in C.sample y, (R x).admissible [] ∧ (R x).band [] 0 = g (C.input x)) ∧
        T.Regular (Fin.last C.n) 0 (T.zone (Fin.last C.n)) (Moving.raw R []) ∧
        T.Leaf R (Moving.coefficients v) c c' (Fin.last C.n) [] d
variable {C} {g : C.box.Scalar} {v : Exponent (C.n+1)} {y : C.box.Y} {c : ℝ} {c' : ℂ}
end Hilbert16.Elimination.Flagged
end
end -- module Hilbert16.Realization.Moving.Ordinary
section -- module Hilbert16.Realization.Root
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
open CauchyGreen
variable {G : ℂ → ℂ} {Y : Type} [Zero Y] {R : Bands Y} {g : ℝ → ℝ}
public def emptyCosts {V : Set ℂ} (h : ∀ z ∈ V, DifferentiableAt ℂ G z) : CauchyGreen.Defects V G where
  q := 0
  support := Fin.elim0
  cost := Fin.elim0
  c := 1
  k := 1
  hc := one_pos
  hk := one_pos
  exponential := fun i => Fin.elim0 i
  defect := fun z hz => by simp [dbar_eq_zero (h z hz)]
theorem root_setting_smooth (hh : ∀ᶠ z in far (D.zone i), ContDiffAt ℝ 1 G z ∧ DifferentiableAt ℂ G z) (hg : D.Growth i (D.zone i) G) :
    ∃ (S : Maximum.Setting) (X : ℝ), S.G = G ∧ DifferentiableOn ℂ S.G S.Ω ∧ S.q = 0 ∧
      IsPreconnected S.Ω ∧ (∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ S.Ω ∧ (S.L u).re ≤ D.scale i u + (D.band i).δ) ∧
      0 ≤ X ∧ (∀ z ∈ frontier S.Ω, (S.L z).re ≤ X) ∧ ∃ z ∈ S.Ω, X < (S.L z).re := by
  obtain ⟨C,hc,K,_,hg⟩ := hg
  obtain ⟨d,hd⟩ := eventually_far.mp (hh.and hg)
  let c := max (-B) d
  have hm : (D.band i).b ≤ c := by rw [D.left]; exact le_max_left _ _
  let P := (D.band i).cut c hm
  have hs : P.W ⊆ D.zone i := (D.band i).narrowed c hm
  have h₀ (z) (hz : z ∈ P.W) := hd z (hs hz) ((le_max_right _ _).trans hz.1)
  have h₁ (z) (hz : z ∈ P.W) : ‖G z‖ ≤ Real.exp (C * (Complex.exp (P.f z)).re + K) := by
    change ‖G z‖ ≤ Real.exp (C * (Complex.exp ((D.band i).f z)).re + K)
    rw [D.log]
    exact (h₀ z hz).2
  let H : P.Bounds G := {
    smooth := fun z hz => (h₀ z hz).1.1.contDiffWithinAt
    C := C
    C_nonneg := hc
    Bg := K
    Bfront := K
    growth := by
      intro z hz
      have he := (le_abs_self _).trans (Complex.abs_re_le_norm (Complex.exp (P.f z)))
      rw [Complex.norm_exp] at he
      exact (h₁ z hz).trans (Real.exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_left he hc) _))
    boundary := fun z hz _ => h₁ z hz
    E := emptyCosts (fun z hz => (h₀ z hz).1.2)
    dominates := fun j => Fin.elim0 j }
  let X := Real.exp (L.realPath a b i c + 1) + 1
  have hu : ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ P.Ω ∧
      D.scale i u/2-1 ≤ (P.side.func u).re ∧ (P.side.func u).re ≤ D.scale i u + (D.band i).δ := by
    filter_upwards [eventually_gt_atTop c] with u hu
    refine ⟨P.domain.2.2.2.1 _ hu,?_⟩
    change _ ≤ ((D.band i).side.func u).re ∧ ((D.band i).side.func u).re ≤ _
    have h := D.ray_bounds i ((le_max_left _ _).trans hu.le)
    have he := abs_le.mp ((D.band i).side.re_error u)
    constructor <;> linarith [(D.band i).δ_small]
  refine ⟨H.setting,X,rfl,fun z hz => (h₀ z (P.subset_W hz)).1.2.differentiableWithinAt,
    rfl,P.domain.2.1.isPreconnected,hu.mono fun u h => ⟨h.1,h.2.2⟩,by unfold X; positivity,?_,?_⟩
  · intro z hz
    change (P.side.func z).re ≤ X
    rcases P.domain.2.2.2.2 z hz with hz' | hz'
    · rw [hz']; unfold X; positivity
    have h := D.strip i z (D.zone_sector i (hs (P.closure_W (frontier_subset_closure hz))))
    have he := (le_abs_self _).trans (Complex.abs_re_le_norm (Complex.exp (L.path a b i z)))
    rw [Complex.norm_exp] at he
    have ht : (L.path a b i z).re ≤ L.realPath a b i c + 1 := by
      have hv := (abs_le.mp h.real_error).2
      change (L.path a b i z).re - L.realPath a b i z.re ≤ 1 at hv
      rw [show z.re = c from hz'] at hv
      linarith
    have hq := (h.upper p D.exponent).trans (he.trans (Real.exp_le_exp.mpr ht))
    change (L.sideFn a b i A p z).re ≤ _ at hq
    rw [← D.side i] at hq
    change ((D.band i).side.func z).re ≤ _
    unfold X
    linarith [(abs_le.mp ((D.band i).side.re_error z)).2,(D.band i).δ_small]
  have hv : Tendsto (D.scale i) atTop atTop := Real.tendsto_exp_atTop.comp (PointRate.grows (D.rates i))
  obtain ⟨u,hu,hv⟩ := (hu.and ((hv.atTop_div_const two_pos).eventually_gt_atTop (X+1))).exists
  exact ⟨u,hu.1,show X < (P.side.func u).re by linarith [hu.2.1]⟩
theorem root_setting_drift (hh : ∀ᶠ z in far (D.zone i), AnalyticAt ℂ G z) (hg : D.Growth i (D.zone i) G) :
    ∃ (S : Maximum.Setting) (X : ℝ), S.G = G ∧ DifferentiableOn ℂ S.G S.Ω ∧ S.q = 0 ∧
      IsPreconnected S.Ω ∧ (∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ S.Ω ∧ (S.L u).re ≤ D.scale i u + (D.band i).δ) ∧
      0 ≤ X ∧ (∀ z ∈ frontier S.Ω, (S.L z).re ≤ X) ∧ ∃ z ∈ S.Ω, X < (S.L z).re := by
  exact D.root_setting_smooth (hh.mono fun _ hz =>
    ⟨(hz.restrictScalars (𝕜:=ℝ)).contDiffAt,hz.differentiableAt⟩) hg
theorem root_setting (D : L.TestPath a b A B U p) (hh : ∀ᶠ z in far (D.zone i), AnalyticAt ℂ G z) (hg : D.Growth i (D.zone i) G) :
    ∃ (S : Maximum.Setting) (X : ℝ), S.G = G ∧ DifferentiableOn ℂ S.G S.Ω ∧ S.q = 0 ∧
      IsPreconnected S.Ω ∧ (∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ S.Ω ∧ (S.L u).re ≤ D.scale i u) ∧
      0 ≤ X ∧ (∀ z ∈ frontier S.Ω, (S.L z).re ≤ X) ∧ ∃ z ∈ S.Ω, X < (S.L z).re := by
  simpa only [D.zero,add_zero] using D.root_setting_drift hh hg
variable {D}
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Realization.Root
section -- module Hilbert16.Realization.Moving.Zero
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
variable {Y : Type} [Zero Y] {R : Bands Y}
public def ZeroRoot (R : Bands Y) (v : ℝ) : Prop :=
  D.Expands R ∧ R.admissible [] ∧ (∀ w, R.array w = 0) ∧
    (∀ᶠ z in far (D.zone (Fin.last n)), AnalyticAt ℂ (R.band []) z) ∧
    D.Growth (Fin.last n) (D.zone (Fin.last n)) (R.band []) ∧
    AnalyticOnNhd ℝ (fun x : ℝ => R.band [] x) (Ici 0) ∧ R.band [] 0 = v
variable {D}
theorem ZeroRoot.value [Driven drift] {v : ℝ} (h : D.ZeroRoot R v) : v = 0 := by
  obtain ⟨h,hv,hz,hh,hg,hr,ht⟩ := h
  obtain ⟨S,X,hS,hhol,hq,hp,hu,hX,hfront,hin⟩ := D.root_setting_drift hh hg
  let H := D.root R hv (Regular.of_hol hh hg)
  have hi : (D.chart R).ZeroAt H := hz
  have he := (D.chart R).root_zero h.allOrders hi S hhol hq hp
    (hu.mono fun _ hu => ⟨congrFun hS _,hu.2.trans (add_le_add_right ((D.band _).δ_small.trans (by norm_num)) _)⟩) hX hfront hin
  have hz : ∀ᶠ u : ℝ in atTop, R.band [] u = 0 := hu.mono fun _ hu => (congrFun hS _).symm.trans (he hu.1)
  have h₀ := Continuation.zero_on_interval isPreconnected_Ici (eventually_ge_atTop 0) hr hz (mem_Ici.mpr le_rfl)
  exact Complex.ofReal_eq_zero.mp (ht.symm.trans h₀)
end Hilbert16.Flags.Layout.TestPath
namespace Hilbert16.Elimination.Flagged
open Flags Layout Set Filter Topology
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a) {g : C.box.Scalar} {y : C.box.Y}
public def ZeroArray (g : C.box.Scalar) (y : C.box.Y) : Prop :=
  ∀ᶠ x in C.sample y, ∃ (A B U p : ℝ) (Y : Type) (_ : Zero Y) (R : TestPath.Bands Y)
    (D : C.layout.TestPath ((C.ray y).anchor x) ((C.ray y).test x) A B U p), D.ZeroRoot R (g (C.input x))
variable {C}
end Hilbert16.Elimination.Flagged
end
end -- module Hilbert16.Realization.Moving.Zero
section -- module Hilbert16.Flags.ComplexLimit
noncomputable section
open Function Filter Set Asymptotics Topology
namespace Hilbert16.Flags.Generated
variable {n : ℕ} {α : Type} (Z : Fin n → α → ℂ)
public def charge (a : Exponent n) (t : α) : ℂ := ∑ i, ofLex a i • Z i t
@[simp] theorem charge_zero (t : α) : charge Z 0 t = 0 := by
  change (∑ i, (0:ℝ) • Z i t) = _
  simp
theorem charge_add (a b : Exponent n) (t : α) :
    charge Z (a+b) t = charge Z a t + charge Z b t := by
  unfold charge
  change (∑ i, (ofLex a i + ofLex b i) • Z i t) = _
  simp only [add_smul,Finset.sum_add_distrib]
public def character : Multiplicative (Exponent n) →* (α → ℂ) where
  toFun a t := Complex.exp (-charge Z a.toAdd t)
  map_one' := by ext; simp
  map_mul' a b := by
    ext t
    change Complex.exp (-charge Z (a.toAdd + b.toAdd) t) = _
    rw [charge_add,neg_add,Complex.exp_add]
    rfl
public def heights (i : Fin n) (t : α) := (Z i t).re
theorem charge_re (a : Exponent n) :
    (fun t => (charge Z a t).re) = ∑ i, ofLex a i • heights Z i := by
  ext t
  change Complex.reCLM (∑ i, ofLex a i • Z i t) = _
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ => map_smul _ _ _)
public structure Separated (l : Filter α) : Prop where
  grows : ∀ i, Tendsto (heights Z i) l atTop
  apart : ∀ i j, i < j → heights Z j =o[l] heights Z i
variable {Z} {l : Filter α}
theorem Separated.grows_charge (hZ : Separated Z l) {a : Exponent n} (h : 0 < a) :
    Tendsto (fun t => (charge Z a t).re) l atTop := by
  rw [charge_re]
  obtain ⟨i,hi,hp⟩ := h
  change 0 < ofLex a i at hp
  have hs (j : Fin n) (hj : j ≠ i) (hn : ofLex a j ≠ 0) : heights Z j =o[l] heights Z i := by
    rcases lt_or_gt_of_ne hj with he | he
    · exact (hn (hi j he).symm).elim
    exact hZ.apart i j he
  apply grows_of_remainder (hZ.grows i) hp
  simpa only [add_zero] using dominant_sum (b := 0) (isLittleO_zero _ _) hs
theorem Separated.small (hZ : Separated Z l) (a : Exponent n) (ha : 0 < a) :
    Tendsto (character Z (.ofAdd a)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  change Tendsto (fun t => ‖Complex.exp (-charge Z a t)‖) l (𝓝 0)
  simp only [Complex.norm_exp,Complex.neg_re]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hZ.grows_charge ha))
end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.ComplexLimit
section -- module Hilbert16.Flags.HeadGenerators
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Generated
open Exponent
variable {K α P I E : Type} [RCLike K] {n : ℕ}
public abbrev Character (n : ℕ) (α K : Type) [Monoid K] :=
  Multiplicative (Exponent n) →* (α → K)
public def remaining (χ : Character (n+1) α K) : Character n α K where
  toFun a := χ (.ofAdd (cons 0 a.toAdd))
  map_one' := by simp
  map_mul' a b := by
    change χ (.ofAdd (cons 0 (a.toAdd + b.toAdd))) = _
    rw [show cons 0 (a.toAdd + b.toAdd) = cons 0 a.toAdd + cons 0 b.toAdd from by
      simpa using cons_add 0 0 a.toAdd b.toAdd]
    exact map_mul χ _ _
theorem remaining_small {l : Filter α} {χ : Character (n+1) α K}
    (h : ∀ a, 0 < a → Tendsto (χ (.ofAdd a)) l (𝓝 0)) (b : Exponent n) (hb : 0 < b) :
    Tendsto (remaining χ (.ofAdd b)) l (𝓝 0) :=
  h _ (lt_iff.mpr (Or.inr ⟨rfl,by simpa⟩))
theorem split_character (χ : Character (n+1) α K) (a : Exponent (n+1)) :
    χ (.ofAdd a) = χ (.ofAdd (cons (head a) 0)) * remaining χ (.ofAdd (tail a)) := by
  have he : a = cons (head a) 0 + cons 0 (tail a) := by rw [← cons_add]; simp
  nth_rw 1 [he]
  exact map_mul χ _ _
@[simp] theorem remaining_character (Z : Fin (n+1) → α → ℂ) :
    remaining (character Z) = character (Fin.tail Z) := by
  apply MonoidHom.ext
  intro a
  funext t
  change Complex.exp (-charge Z (cons 0 a.toAdd) t) = Complex.exp (-charge (Fin.tail Z) a.toAdd t)
  unfold charge
  rw [Fin.sum_univ_succ]
  simp [cons,Fin.tail]
namespace Generators
variable (A : Generators (n+1) P I)
public abbrev Active := {i | head (A.step i) ≠ 0}
public abbrev Dormant := {i | head (A.step i) = 0}
public def front : Generators (n+1) P A.Active := ⟨A.shift,fun i => A.step i,fun _ => A.pos _⟩
theorem active_pos (i : A.Active) : 0 < head (A.step i) :=
  ((lt_iff.mp (A.pos i)).resolve_right fun h => i.2 h.1.symm)
theorem dormant_pos (i : A.Dormant) : 0 < tail (A.step i) :=
  ((lt_iff.mp (A.pos i)).resolve_left fun h => (lt_irrefl _ (i.2 ▸ h))).2
public def levels : Generators 1 P A.Active :=
  ⟨fun p => cons (head (A.shift p)) 0,fun i => cons (head (A.step i)) 0,
    fun i => lt_iff.mpr (.inl (A.active_pos i))⟩
public def level (u : P × List A.Active) := head (A.front.index u)
theorem levels_index (u : P × List A.Active) : A.levels.index u = cons (A.level u) 0 := by
  have hh (w : List A.Active) : head (A.levels.advance w) = head (A.front.advance w) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      change head (A.levels.step i + A.levels.advance w) = head (A.front.step i + A.front.advance w)
      rw [head_add,head_add,ih]
      rfl
  apply Exponent.inj
  · simp only [level,index,head_cons,head_add,hh]
    rfl
  exact Subsingleton.elim _ _
variable [Fintype P] [Fintype I]
theorem parents : LeftFinite (range A.level) :=
  A.front.tree.1.mono (by rintro _ ⟨u,rfl⟩; exact ⟨_,mem_range_self u,rfl⟩)
public def cut (r : ℝ) := (A.parents r).toFinset
@[simp] theorem mem_cut {r h : ℝ} : h ∈ A.cut r ↔ h ∈ range A.level ∧ h ≤ r :=
  Set.Finite.mem_toFinset _
public def pieces (h : ℝ) := A.levels.terms (cons h 0)
@[simp] theorem mem_pieces {h : ℝ} {u : P × List A.Active} :
    u ∈ A.pieces h ↔ A.level u = h := by
  rw [pieces,mem_terms,levels_index]
  exact ⟨fun he => congrArg head he,fun he => by rw [he]⟩
public def child (h : ℝ) : Generators n ↥(A.pieces h) A.Dormant :=
  ⟨fun u => tail (A.front.index u),fun i => tail (A.step i),fun i => A.dormant_pos i⟩
variable (χ : Character (n+1) α K)
public def idle (t : α) (i : A.Dormant) := χ (.ofAdd (A.step i)) t
theorem child_inputs (h : ℝ) (t : α) : (A.child h).inputs (remaining χ) t = A.idle χ t := by
  ext i
  change χ (.ofAdd (cons 0 (tail (A.step i)))) t = _
  rw [show cons 0 (tail (A.step i)) = A.step i from inj (by exact i.2.symm) (by simp)]
  rfl
public def flatten (x : Space (Space E A.Dormant K) A.Active K) : Space E I K :=
  (x.1.1,fun i => if h : head (A.step i) = 0 then x.1.2 ⟨i,h⟩ else x.2 ⟨i,h⟩)
omit [Fintype P] in
theorem analytic_flatten [NormedAddCommGroup E] [NormedSpace K E]
    (x : Space (Space E A.Dormant K) A.Active K) : AnalyticAt K A.flatten x := by
  apply AnalyticAt.prod (analyticAt_fst.comp analyticAt_fst)
  apply AnalyticAt.pi
  intro i
  by_cases h : head (A.step i) = 0
  · simp only [dif_pos h]
    exact ((ContinuousLinearMap.proj (R := K) (φ := fun _ : A.Dormant => K) ⟨i,h⟩).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)
  simp only [dif_neg h]
  exact ((ContinuousLinearMap.proj (R := K) (φ := fun _ : A.Active => K) ⟨i,h⟩).analyticAt _).comp
    analyticAt_snd
omit [Fintype P] [Fintype I] in
theorem flatten_inputs (y : E) (t : α) :
    A.flatten ((y,A.idle χ t),A.front.inputs χ t) = (y,A.inputs χ t) := by
  ext i
  · rfl
  simp only [flatten]
  split <;> rfl
end Generators
end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.HeadGenerators
section -- module Hilbert16.Flags.WordCut
noncomputable section
open Function Set Filter Metric Topology
open scoped Classical
namespace Hilbert16.Flags.Generated
variable {K E P I α : Type} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype P] [Fintype I] {n : ℕ} {b : E} {F : P → Space E I K → K}
theorem partial_sum {V : Type} (s : Finset V) (f : V → K) :
    HasSum (fun u => if u ∈ s then f u else 0) (∑ u ∈ s, f u) := by
  have h : HasSum (fun u => if u ∈ s then f u else 0) (∑ u ∈ s, if u ∈ s then f u else 0) :=
    hasSum_sum_of_ne_finset_zero fun u hu => if_neg hu
  simpa using h
theorem shifted_character (χ : Character n α K) (a e : Exponent n) (t : α) :
    χ (.ofAdd (-a)) t * χ (.ofAdd e) t = χ (.ofAdd (e-a)) t := by
  rw [sub_eq_add_neg,add_comm]
  exact (congrFun (map_mul χ (.ofAdd (-a)) (.ofAdd e)) t).symm
namespace Expansion
variable (T : Expansion b F) (A : Generators n P I) (χ : Character n α K)
  (s : Finset (P × List I))
public def accepted (y : E) (t : α) := ∑ u ∈ s, χ (.ofAdd (A.index u)) t * T.raw u y
public def rejected (a : Exponent n) (y : E) (t : α) (u : P × List I) :=
  if u ∈ s then 0 else χ (.ofAdd (A.index u-a)) t * T.raw u y
theorem subtract_cut {t : α} {y : E} (hy : y ∈ ball b T.radius) (ht : ‖A.inputs χ t‖ ≤ T.radius)
    (a : Exponent n) :
    HasSum (T.rejected A χ s a y t)
      (χ (.ofAdd (-a)) t * (A.read χ F y t - T.accepted A χ s y t)) := by
  have he := (T.sums A χ hy ht).sub (partial_sum s fun u => χ (.ofAdd (A.index u)) t * T.raw u y)
  refine (he.mul_left _).congr_fun fun u => ?_
  by_cases h : u ∈ s
  · simp [rejected,h]
  simp only [rejected,if_neg h,sub_zero,← mul_assoc,shifted_character]
theorem cut_limit {l : Filter α} {ord : α → E} {y : E} {a : Exponent n}
    (hχ : ∀ e, 0 < e → Tendsto (χ (.ofAdd e)) l (𝓝 0))
    (hy : y ∈ ball b T.radius) (ho : Tendsto ord l (𝓝 y)) (ha : ∀ u ∉ s, a < A.index u) :
    Tendsto (fun t => χ (.ofAdd (-a)) t * (A.read χ F (ord t) t - T.accepted A χ s (ord t) t))
      l (𝓝 0) := by
  have hout := ho.eventually (isOpen_ball.mem_nhds hy)
  have he (u) : Tendsto (fun t => T.rejected A χ s a (ord t) t u) l (𝓝 0) := by
    by_cases h : u ∈ s
    · simpa [rejected,h] using (tendsto_const_nhds (x := (0:K)) (f := l))
    have hh := (hχ _ (sub_pos.mpr (ha u h))).mul ((T.raw_analytic u _ hy).continuousAt.tendsto.comp ho)
    simpa [rejected,h,comp_def] using hh
  have hb : ∀ᶠ t in l, ∀ u, ‖T.rejected A χ s a (ord t) t u‖ ≤ T.bound u := by
    filter_upwards [hout,A.uniform_tail χ hχ a T.pos] with t ht hu u
    by_cases h : u ∈ s
    · simpa [rejected,h] using T.nonneg u
    rw [rejected,if_neg h,norm_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (hu u (ha u h)) (norm_nonneg _)).trans (T.majorant ht u)
  have hh := tendsto_tsum_of_dominated_convergence T.summable he hb
  rw [tsum_zero] at hh
  apply hh.congr'
  filter_upwards [hout,(tendsto_zero_iff_norm_tendsto_zero.mp (A.inputs_small χ hχ)).eventually
    (eventually_le_nhds T.pos)] with t ht hv
  exact (T.subtract_cut A χ s ht hv a).tsum_eq
end Expansion
end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.WordCut
section -- module Hilbert16.Flags.HeadExpansion
noncomputable section
open Function Set Filter Metric Topology
open scoped Classical
namespace Hilbert16.Flags.Generated
open Exponent
variable {K E P I α : Type} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype P] [Fintype I] {n : ℕ} {b : E} {F : P → Space E I K → K}
namespace Generators
variable (A : Generators (n+1) P I)
public def initial (r : ℝ) := (A.cut r).biUnion A.pieces
@[simp] theorem mem_initial {u : P × List A.Active} {r : ℝ} :
    u ∈ A.initial r ↔ A.level u ≤ r := by
  simp [initial]
theorem disjoint_pieces (r : ℝ) : (↑(A.cut r) : Set ℝ).PairwiseDisjoint A.pieces := by
  intro h _ k _ hk
  exact Finset.disjoint_left.mpr fun _ hu hv => hk ((A.mem_pieces.mp hu).symm.trans (A.mem_pieces.mp hv))
public def mixed (F : P → Space E I K → K) (p : P) := F p ∘ A.flatten
omit [Fintype P] in
theorem mixed_analytic (hf : ∀ p, AnalyticAt K (F p) (b,0)) (p : P) :
    AnalyticAt K (A.mixed F p) ((b,0),0) := by
  apply (hf p).comp_of_eq (A.analytic_flatten _)
  ext <;> simp [flatten]
omit [Fintype I] [NormedAddCommGroup E] [NormedSpace K E] in
theorem mixed_read (χ : Character (n+1) α K) (y : E) (t : α) :
    A.front.read χ (A.mixed F) (y,A.idle χ t) t = A.read χ F y t := by
  simp only [read,mixed,comp_apply,flatten_inputs]
  rfl
end Generators
public structure HeadExpansion (A : Generators (n+1) P I) (b : E) (F : P → Space E I K → K) where
  terms : Expansion (b,0) (A.mixed F)
namespace HeadExpansion
variable {A : Generators (n+1) P I} (H : HeadExpansion A b F)
public def fn (h : ℝ) (u : ↥(A.pieces h)) := H.terms.raw u.val
public def child (h : ℝ) (χ : Character n α K) (y : E) (t : α) :=
  (A.child h).read χ (H.fn h) y t
variable (χ : Character (n+1) α K)
public def term (h : ℝ) (y : E) (t : α) :=
  χ (.ofAdd (cons h 0)) t * H.child h (remaining χ) y t
public def truncate (r : ℝ) (y : E) (t : α) := ∑ h ∈ A.cut r, H.term χ h y t
theorem term_eq (h : ℝ) (y : E) (t : α) :
    H.term χ h y t = H.terms.accepted A.front χ (A.pieces h) (y,A.idle χ t) t := by
  simp only [term,child,Generators.read,Generators.child_inputs,Finset.mul_sum,Expansion.accepted]
  rw [← Finset.sum_coe_sort (A.pieces h) (fun u => χ (.ofAdd (A.front.index u)) t *
    H.terms.raw u (y,A.idle χ t))]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have he : head (A.front.index u.val) = h := A.mem_pieces.mp u.2
  rw [split_character χ (A.front.index u.val),Pi.mul_apply,he,mul_assoc]
  rfl
theorem truncate_eq (r : ℝ) (y : E) (t : α) :
    H.truncate χ r y t = H.terms.accepted A.front χ (A.initial r) (y,A.idle χ t) t := by
  simp only [truncate,term_eq,Expansion.accepted,Generators.initial,Finset.sum_biUnion (A.disjoint_pieces r)]
variable {l : Filter α} {ord : α → E} {y : E}
theorem transition (hχ : ∀ a, 0 < a → Tendsto (χ (.ofAdd a)) l (𝓝 0))
    (hy : y ∈ ball b H.terms.radius) (ho : Tendsto ord l (𝓝 y))
    (r : ℝ) (e : Exponent (n+1)) (he : head e ≤ r) :
    Tendsto (fun t => χ (.ofAdd (-e)) t * (A.read χ F (ord t) t - H.truncate χ r (ord t) t))
      l (𝓝 0) := by
  have hp : (y,(0 : A.Dormant → K)) ∈ ball (b,0) H.terms.radius := by
    simpa [mem_ball,Prod.dist_eq] using hy
  have hm : Tendsto (A.idle χ) l (𝓝 0) := tendsto_pi_nhds.mpr fun i => hχ _ (A.pos i)
  have hu (u) (h : u ∉ A.initial r) : e < A.front.index u :=
    lt_iff.mpr (.inl (he.trans_lt (lt_of_not_ge (fun h' => h (A.mem_initial.mpr h')))))
  simpa only [Generators.mixed_read,truncate_eq] using
    H.terms.cut_limit A.front χ (A.initial r) hχ hp (ho.prodMk_nhds hm) hu
end HeadExpansion
end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.HeadExpansion
end
namespace H16_SM
open scoped Classical Topology
public def m5 : Prop := type_of% @Hilbert16.Maximum.Window.one_side
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m5
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 => h2 hc a1 a2 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1
