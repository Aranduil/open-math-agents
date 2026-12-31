import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[17] wrapped on R_A. -/
section
variable [_ca : H16CutA]
section
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Elimination
private theorem analytic_derivative : ∀ {z : Real} {f : Real → Real},AnalyticAt Real f z → ∀ (k : Nat),AnalyticAt Real (iteratedDeriv k f) z := @H16CutA.t137 _ca
private theorem analytic_vertical : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {f : Prod P Real → Real} {q : Prod P Real},AnalyticAt Real f q → ∀ (k : Nat),AnalyticAt Real (vertical f k) q := @H16CutA.t138 _ca
private theorem axial_analytic : ∀ {E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : E → Real} {b : E},AnalyticAt Real f b → ∀ (k : Nat) (v : E),AnalyticAt Real (axial f k v) b := @H16CutA.t139 _ca
@[simp] private theorem axial_zero : ∀ {E : Type} [inst : AddCommGroup E] [inst_1 : Module Real E] (f : E → Real) (v b : E),Eq (axial f (0 : Nat) v b) (f b) := @H16CutA.t141 _ca
private theorem contact : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {l : Filter P} {f : Prod P Real → Real} {t : Real} {m : Nat},LT.lt (0 : Nat) m → ∀ {c : Real},Ne c (0 : Real) → Filter.Eventually (fun (q : Prod P Real) => AnalyticAt Real f q) (SProd.sprod l (nhds t)) → Filter.Tendsto (vertical f m) (SProd.sprod l (nhds t)) (nhds c) → Filter.Tendsto (vertical f (HSub.hSub m (1 : Nat))) (SProd.sprod l (nhds t)) (nhds (0 : Real)) → Nonempty (Coordinate l (vertical f (HSub.hSub m (1 : Nat))) t) := @H16CutA.t143 _ca
private theorem exists_contact : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {l : Filter P} {f : Prod P Real → Real} {t : Real} {m : Nat},LE.le (2 : Nat) m → ∀ {g : Real},Ne g (0 : Real) → Filter.Eventually (fun (q : Prod P Real) => AnalyticAt Real f q) (SProd.sprod l (nhds t)) → Filter.Tendsto (vertical f m) (SProd.sprod l (nhds t)) (nhds g) → (∀ (j : Nat),LT.lt j m → Filter.Tendsto (vertical f j) (SProd.sprod l (nhds t)) (nhds (0 : Real))) → Nonempty (Contact l f t m) := @H16CutA.t144 _ca
private theorem vertical_succ : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {f : Prod P Real → Real} {m : Nat} {q : Prod P Real},DifferentiableAt Real (vertical f m) q → Eq (vertical f (HAdd.hAdd m (1 : Nat)) q) (DFunLike.coe (fderiv Real (vertical f m) q) (Prod.mk ((0 : P)) ((1 : Real)))) := @H16CutA.t149 _ca
@[simp] private theorem vertical_zero : ∀ {P : Type} (f : Prod P Real → Real),Eq (vertical f (0 : Nat)) f := @H16CutA.t150 _ca
end Hilbert16.Elimination
namespace Hilbert16.Elimination.Box
private theorem ranges_le_nearby : ∀ (B : Elimination.Box),LE.le (ranges B) (nearby B) := @H16CutA.t50 _ca
end Hilbert16.Elimination.Box
namespace Hilbert16.Elimination.Box.Axis
private theorem analytic_field : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real} (A : Elimination.Box.Axis B),Elimination.Box.Limits B F g → Filter.Eventually (fun (z : Prod (Prod (Elimination.Box.X B) (E A)) Real) => AnalyticAt Real (field A F) z) (SProd.sprod (Elimination.Box.ranges (rest A)) (nhds (t A))) := @H16CutA.t29 _ca
private theorem analytic_profile : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B) {g : Elimination.Box.Y B → Real},AnalyticAt Real g (Elimination.Box.b B) → AnalyticAt Real (profile A g) (t A) := @H16CutA.t30 _ca
private theorem axial_vertical : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B) (f : Elimination.Box.Y B → Real) (p : E A) (t : Real) (k : Nat),Eq (Elimination.axial f k (DFunLike.coe (e A) (Prod.mk ((0 : E A)) ((1 : Real)))) (read A (Prod.mk (p) (t)))) (Elimination.jet (fun (z : Real) => f (read A (Prod.mk (p) (z)))) t k) := @H16CutA.t31 _ca
private theorem put_limit : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B),Filter.Tendsto (put A) (SProd.sprod (Elimination.Box.ranges (rest A)) (nhds (t A))) (Elimination.Box.ranges B) := @H16CutA.t33 _ca
private theorem vertical_limit : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B) {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real},Elimination.Box.Limits B F g → ∀ (k : Nat),Filter.Tendsto (Elimination.vertical (field A F) k) (SProd.sprod (Elimination.Box.ranges (rest A)) (nhds (t A))) (nhds (Elimination.jet (profile A g) (t A) k)) := @H16CutA.t34 _ca
end Hilbert16.Elimination.Box.Axis
namespace Hilbert16.Elimination.Box.Axis.CentreImage
private theorem quotient_bound : ∀ {B D : Elimination.Box} {F : Elimination.Box.Scalar B} {A : Elimination.Box.Axis B} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} (R : Elimination.Box.Axis.CentreImage C D) {j : Nat},LT.lt j (HSub.hSub m (1 : Nat)) → Elimination.Box.BoundedValues D (quotient R j) := @H16CutA.t22 _ca
end Hilbert16.Elimination.Box.Axis.CentreImage
namespace Hilbert16.Elimination.Box.Axis.Order
private theorem data : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real} {A : Elimination.Box.Axis B} {m : Nat},Elimination.Box.Axis.Order A g m → Elimination.Box.Limits B F g → And (Ne (Elimination.jet (Elimination.Box.Axis.profile A g) (Elimination.Box.Axis.t A) m) (0 : Real)) (∀ (k : Nat),LT.lt k m → Filter.Tendsto (Elimination.vertical (Elimination.Box.Axis.field A F) k) (SProd.sprod (Elimination.Box.ranges (Elimination.Box.Axis.rest A)) (nhds (Elimination.Box.Axis.t A))) (nhds (0 : Real))) := @H16CutA.t25 _ca
end Hilbert16.Elimination.Box.Axis.Order
namespace Hilbert16.Elimination.Box.Stable
private theorem visible : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B},Elimination.Box.Stable B F → ∀ (L : Elimination.Floor Filter.atTop),Elimination.Floor.Visible L (comp F (Elimination.Box.atHit B)) := @H16CutA.t48 _ca
end Hilbert16.Elimination.Box.Stable
namespace Hilbert16.Elimination.Centre
private theorem dominant : ∀ {ι : Type} {l : Filter ι} {m : Nat} (D : Elimination.Centre l m) {r : ι → Real} {u : Real},Filter.Tendsto (fun (i : ι) => HDiv.hDiv (w D i) (r i)) l (nhds u) → Filter.Tendsto (fun (i : ι) => HDiv.hDiv (H D i) (HPow.hPow (r i) (HMul.hMul (2 : Nat) (Nat.factorial m)))) l (nhds (0 : Real)) → Filter.Tendsto (fun (i : ι) => HDiv.hDiv (field D i) (HPow.hPow (r i) m)) l (nhds (principal D u)) := @H16CutA.t56 _ca
private theorem principal_nonzero : ∀ {ι : Type} {l : Filter ι} {m : Nat} (D : Elimination.Centre l m) {u : Real},Ne u (0 : Real) → Ne (principal D u) (0 : Real) := @H16CutA.t59 _ca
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
namespace Hilbert16.Elimination.Contact
private theorem product_drop : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {l : Filter P} {f : Prod P Real → Real} {t : Real} {m : Nat} (C : Elimination.Contact l f t m) {p : Nat → P} {r : Nat → Real} {G : Real → Real} {u κ B : Real},Filter.Tendsto p Filter.atTop l → Filter.Tendsto r Filter.atTop (nhds (0 : Real)) → LT.lt (0 : Real) κ → Filter.Eventually (fun (i : Nat) => And (LE.le κ (HDiv.hDiv (H C (p i)) (HPow.hPow (r i) (HMul.hMul (2 : Nat) (Nat.factorial m))))) (LE.le (HDiv.hDiv (H C (p i)) (HPow.hPow (r i) (HMul.hMul (2 : Nat) (Nat.factorial m)))) B)) Filter.atTop → Filter.Eventually (fun (v : Real) => Filter.Tendsto (fun (i : Nat) => divided C (p i) (r i) v) Filter.atTop (nhds (G v))) (nhds u) → LT.lt (analyticOrderAt G u) (Nat.cast m) := @H16CutA.t73 _ca
end Hilbert16.Elimination.Contact
namespace Hilbert16.Elimination.Floor
private theorem moderate_const : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] (c : E),Moderate D fun (x : ι) => c := @H16CutA.t103 _ca
private theorem moderate_of_bounded : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {B : Real},Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (f i)) B) l → Moderate D f := @H16CutA.t104 _ca
private theorem moderate_of_limit : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {v : E},Filter.Tendsto f l (nhds v) → Moderate D f := @H16CutA.t105 _ca
private theorem valid : ∀ {ι : Type} {l : Filter ι} (D : Elimination.Floor l),Filter.Eventually (fun (i : ι) => And (LT.lt (0 : Real) (r D i)) (LE.le (r D i) (1 : Real))) l := @H16CutA.t107 _ca
private theorem visible_of_limit : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {v : E},Filter.Tendsto f l (nhds v) → Ne v (0 : E) → Visible D f := @H16CutA.t108 _ca
private theorem visible_r : ∀ {ι : Type} {l : Filter ι} (D : Elimination.Floor l),Visible D (r D) := @H16CutA.t109 _ca
end Hilbert16.Elimination.Floor
namespace Hilbert16.Elimination.Floor.Moderate
private theorem add : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D g → Elimination.Floor.Moderate D fun (i : ι) => HAdd.hAdd (f i) (g i) := @H16CutA.t76 _ca
private theorem apply : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} [inst_2 : NormedSpace Real E] [inst_3 : NormedSpace Real F] {A : ι → ContinuousLinearMap (RingHom.id Real) E F},Elimination.Floor.Moderate D A → Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D fun (i : ι) => DFunLike.coe (A i) (f i) := @H16CutA.t77 _ca
private theorem congr : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Moderate D f → Filter.EventuallyEq l f g → Elimination.Floor.Moderate D g := @H16CutA.t78 _ca
private theorem product : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {H : Type} [inst_2 : NormedAddCommGroup H] {g : ι → F} {z : ι → H},Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D g → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (z i)) (HMul.hMul (Norm.norm (f i)) (Norm.norm (g i)))) l → Elimination.Floor.Moderate D z := @H16CutA.t82 _ca
private theorem transfer : ∀ {ι : Type} {l : Filter ι} {D L : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E},Elimination.Floor.Moderate L f → Elimination.Floor.Visible D (Elimination.Floor.r L) → Elimination.Floor.Moderate D f := @H16CutA.t83 _ca
end Hilbert16.Elimination.Floor.Moderate
namespace Hilbert16.Elimination.Floor.Negligible
private theorem congr : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Negligible D f → Filter.EventuallyEq l f g → Elimination.Floor.Negligible D g := @H16CutA.t84 _ca
private theorem product : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {H : Type} [inst_2 : NormedAddCommGroup H] {g : ι → F} {z : ι → H},Elimination.Floor.Negligible D f → Elimination.Floor.Moderate D g → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (z i)) (HMul.hMul (Norm.norm (f i)) (Norm.norm (g i)))) l → Elimination.Floor.Negligible D z := @H16CutA.t88 _ca
end Hilbert16.Elimination.Floor.Negligible
namespace Hilbert16.Elimination.Floor.Visible
private theorem congr : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Visible D f → Filter.EventuallyEq l f g → Elimination.Floor.Visible D g := @H16CutA.t91 _ca
private theorem factor : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v w : ι → Real},Elimination.Floor.Visible D u → Elimination.Floor.Moderate D v → Filter.Eventually (fun (i : ι) => Eq (u i) (HMul.hMul (v i) (w i))) l → Elimination.Floor.Visible D w := @H16CutA.t92 _ca
private theorem inverse : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Visible D f → Elimination.Floor.Moderate D fun (i : ι) => Inv.inv (f i) := @H16CutA.t93 _ca
private theorem mul : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v : ι → Real},Elimination.Floor.Visible D u → Elimination.Floor.Visible D v → Elimination.Floor.Visible D fun (i : ι) => HMul.hMul (u i) (v i) := @H16CutA.t94 _ca
private theorem nonzero : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E},Elimination.Floor.Visible D f → Filter.Eventually (fun (i : ι) => Ne (f i) (0 : E)) l := @H16CutA.t95 _ca
private theorem of_ratio : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v : ι → Real},Elimination.Floor.Visible D v → ∀ {c : Real},Filter.Tendsto (fun (i : ι) => HDiv.hDiv (u i) (v i)) l (nhds c) → Ne c (0 : Real) → Elimination.Floor.Visible D u := @H16CutA.t99 _ca
private theorem pow : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Visible D f → ∀ (k : Nat),Elimination.Floor.Visible D fun (i : ι) => HPow.hPow (f i) k := @H16CutA.t100 _ca
private theorem pull : ∀ {ι : Type} {κ : Type} {l : Filter ι} {k : Filter κ} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {s : κ → ι},Elimination.Floor.Visible D f → ∀ (hs : Filter.Tendsto s k l),Elimination.Floor.Visible (Elimination.Floor.pull D hs) (comp f s) := @H16CutA.t101 _ca
private theorem transfer : ∀ {ι : Type} {l : Filter ι} {D L : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E},Elimination.Floor.Visible L f → Elimination.Floor.Visible D (Elimination.Floor.r L) → Elimination.Floor.Visible D f := @H16CutA.t102 _ca
end Hilbert16.Elimination.Floor.Visible
namespace Hilbert16.Elimination.Scales.Differentiated
private theorem bounded : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B},Elimination.Scales.Differentiated W F → Elimination.Box.BoundedValues B F → Exists fun (g : Elimination.Box.Y B → Real) => And (Elimination.Box.Converges B F g) (Elimination.Box.Limits B F g) := @H16CutA.t115 _ca
end Hilbert16.Elimination.Scales.Differentiated
namespace Hilbert16.Flags.Records
private theorem all : ∀ {α : Type} {ι : Type} {l : Filter α} [Countable ι] {P : ι → Filter α → Prop},(∀ (i : ι),Flags.Records l (P i)) → Flags.Records l fun (k : Filter α) => ∀ (i : ι),P i k := @H16CutA.t367 _ca
private theorem eventually : ∀ {α : Type} {l : Filter α} {p : α → Prop},Filter.Eventually (fun (a : α) => p a) l → Flags.Records l fun (k : Filter α) => Filter.Eventually (fun (a : α) => p a) k := @H16CutA.t368 _ca
private theorem extract : ∀ {α : Type} {l : Filter α} {P : Filter α → Prop} [Filter.NeBot l] {a : Nat → α},LE.le l (Filter.map a Filter.atTop) → Flags.Records l P → Exists fun (σ : Nat → Nat) => And (StrictMono σ) (P (Filter.map (comp a σ) Filter.atTop)) := @H16CutA.t369 _ca
private theorem finite : ∀ {α : Type} {ι : Type} {l : Filter α} {S : Finset ι} {P : ι → Filter α → Prop},(∀ (i : ι),Membership.mem S i → Flags.Records l (P i)) → Flags.Records l fun (k : Filter α) => ∀ (i : ι),Membership.mem S i → P i k := @H16CutA.t370 _ca
private theorem mono : ∀ {α : Type} {l : Filter α} {P Q : Filter α → Prop},Flags.Records l P → (∀ (k : Filter α),P k → Q k) → Flags.Records l Q := @H16CutA.t371 _ca
end Hilbert16.Flags.Records
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
end
section -- module Hilbert16.Insertion.ClearedStart
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {K : GraphRules} {B : Chart} {f : B.Scalar} (h : K.Signed B f)
public def leaves : Subring B.Scalar where
  carrier := {u | K.Leaf B u}
  one_mem' := Leaf.const h 1
  zero_mem' := Leaf.const h 0
  mul_mem' := Leaf.mul
  add_mem' := Leaf.add
  neg_mem' := Leaf.neg
theorem leaves_model (T : K.Differential) (W : K.WidthRules) (L : HitFloor) :
    Cleared.Model (leaves h) B L id where
  constants c := Leaf.const h c
  analytic u hu := by
    have ht : K.Leaf B u := hu
    exact eventually_bind.mpr (ht.signed.differentiated.analytic.mono fun _ h => h.eventually_analyticAt)
  fields v u hu := Cleared.from_base (R := leaves h) (p := id) (Leaf.diff T W hu v)
variable {L : HitFloor}
theorem cleared_weight {a : Exponent B.n} (ha : 0 ≤ a) :
    Cleared (D := B) (leaves h) L id (B.W.monomial a) :=
  Cleared.from_base (R := leaves h) (p := id) (Leaf.weight h ha)
theorem cleared_fraction (u : K.Fraction B) (hu : u.Visible L B.box.atHit) :
    Cleared (D := B) (leaves h) L id u.read :=
  ⟨u.num,u.leaf,u.den,u.denom,Divisor.weight u.order hu,.rfl⟩
end Hilbert16.Insertion.GraphRules
namespace Hilbert16.Insertion.Cleared
open Elimination Box Flags
variable {X : Type} {R : Subring (X → ℝ)} {D : Chart} {L : HitFloor} {p : D.box.X × D.box.Y → X}
  {f : D.Scalar} {a : Exponent D.n}
theorem normalize (hf : Cleared R L p f) (hm : Cleared R L p (D.W.monomial a))
    (hv : L.Visible (D.values (D.W.monomial a))) : Cleared R L p (D.W.normalize a f) := by
  rw [Scales.normalize,div_eq_mul_inv]
  exact hf.mul (hm.inv (Divisor.weight a hv))
theorem transfer {U : HitFloor} (hf : Cleared R L p f) (hv : U.Visible L.r) :
    Cleared R U p f := by
  obtain ⟨a,ha,b,hb,hc,he⟩ := hf
  exact ⟨a,ha,b,hb,⟨hc.joint,hc.visible.transfer hv,hc.nonzero⟩,he⟩
theorem Model.transfer {U : HitFloor} (h : Model R D L p) (hv : U.Visible L.r) :
    Model R D U p := ⟨h.constants,h.analytic,fun v u hu => (h.fields v u hu).transfer hv⟩
end Hilbert16.Insertion.Cleared
end
end -- module Hilbert16.Insertion.ClearedStart
section -- module Hilbert16.Insertion.ThickBall
noncomputable section
open Filter Set Function Metric Topology
namespace Hilbert16.Elimination.Box
open Reexpansion
variable (B : Box)
theorem thick_iff {p : B.X × B.Y → Prop} : (∀ᶠ z in B.thick.ranges, p z) ↔
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, ∀ z ∈ ball (B.atHit i) r, p z := by
  change (∀ᶠ z in B.drift ×ˢ 𝓝 B.b, p z) ↔ _
  rw [B.thick_at,eventually_map]
  constructor
  · intro h
    obtain ⟨A,hA,U,hU,hh⟩ := mem_prod_iff.mp h
    obtain ⟨I,hI,V,hV,hv⟩ := mem_prod_iff.mp hA
    obtain ⟨s,hs,hS⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨t,ht,hT⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨min s (t/2),lt_min hs (half_pos ht),?_⟩
    filter_upwards [hI, B.hy.eventually (ball_mem_nhds _ (half_pos ht))] with i hi hy z hz
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hz
    have hx : z.1 - B.x i ∈ V := by
      apply hS
      rw [mem_ball,dist_zero_right,← dist_eq_norm]
      exact hz.1.trans_le (min_le_left _ _)
    have hu : z.2 ∈ U := hT (by
      refine (dist_triangle _ (B.y i) _).trans_lt ?_
      rw [← add_halves t]
      exact add_lt_add (hz.2.trans_le (min_le_right _ _)) hy)
    have he := hh (a := ((i,z.1-B.x i),z.2)) ⟨hv ⟨hi,hx⟩,hu⟩
    change p (B.x i + (z.1 - B.x i),z.2) at he
    rwa [add_sub_cancel] at he
  rintro ⟨r,hr,h⟩
  filter_upwards [(tendsto_fst.comp tendsto_fst).eventually
      (h.and (B.hy.eventually (ball_mem_nhds _ (half_pos hr)))),
    (tendsto_snd.comp tendsto_fst).eventually (ball_mem_nhds (0:B.X) hr),
    tendsto_snd.eventually (ball_mem_nhds B.b (half_pos hr))] with z hz hx hy
  apply hz.1
  change dist (B.x z.1.1 + z.1.2,z.2) (B.x z.1.1,B.y z.1.1) < r
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨?_,(dist_triangle _ B.b _).trans_lt ?_⟩
  · simpa only [mem_ball,comp_apply,dist_eq_norm,sub_zero,add_sub_cancel_left] using hx
  rw [← add_halves r,dist_comm B.b]
  exact add_lt_add hy hz.2
theorem thick_open : B.thick.nearby = B.thick.ranges := by
  apply le_antisymm _ B.thick.ranges_le_nearby
  intro U hU
  obtain ⟨r,hr,h⟩ := B.thick_iff.mp hU
  apply eventually_bind.mpr
  exact B.thick_iff.mpr ⟨r,hr,h.mono fun _ hi _ hz => (isOpen_ball.eventually_mem hz).mono hi⟩
theorem late_balls {ι : Type} {l : Filter ι} {σ : ι → ℕ} (hσ : Tendsto σ l atTop)
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) :
    Tendsto Prod.snd (overFilter l (fun i => closedBall (B.atHit (σ i)) (r i))) B.thick.ranges := by
  intro U hU
  obtain ⟨s,hs,h⟩ := B.thick_iff.mp hU
  apply over_iff.mpr
  filter_upwards [hσ.eventually h,hr.eventually (Iio_mem_nhds hs)] with i hi he z hz
  exact hi _ (closedBall_subset_ball he hz)
theorem power_tube {ι : Type} {l : Filter ι} {σ : ι → ℕ} (hσ : Tendsto σ l atTop)
    (L : Floor l) {a : ℕ} (ha : a ≠ 0) :
    Tendsto Prod.snd (overFilter l (balls L (B.atHit ∘ σ) a)) B.thick.ranges :=
  B.late_balls hσ (by simpa only [zero_pow ha] using L.zero.pow a)
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Insertion.ThickBall
section -- module Hilbert16.Insertion.Prescribed
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Flags
variable {α : Type} {D : System α} {a : ℕ → α}
theorem shifted_representatives (h : D.Total) {q : ℕ → Space D.f}
    (hq : D.Vicinity q atTop) (ha : ∀ᶠ i in atTop, a i ∈ active D.f)
    (he : read D.f ∘ a = q) : ∃ R : Reanchor D q, R.x = a ∘ R.σ := by
  let u := Ultrafilter.of (map a atTop)
  have ht : Flags.Records u D.f.Decided := by
    refine Flags.Records.finite fun x _ => Flags.Records.finite fun y _ => Flags.Records.all fun j => ?_
    by_cases hb : ∀ᶠ t in (u : Filter α), x t ≤ Real.exp^[j] (y t)
    · exact (Flags.Records.eventually hb).mono fun _ h => .inl h
    push Not at hb
    exact (Flags.Records.eventually hb).mono fun _ h => .inr h
  obtain ⟨σ,hm,hd⟩ := ht.extract (Ultrafilter.of_le _)
  have hu : D.Vicinity (read D.f ∘ (a ∘ σ)) atTop := by
    rw [← comp_assoc,he]
    exact hq.comp hm.tendsto_atTop
  exact ⟨⟨h,σ,hm,a ∘ σ,fun _ => congrFun he _,hu.motion (hm.tendsto_atTop.eventually ha),hd⟩,rfl⟩
namespace System.Vicinity
variable {ι : Type} {p : Filter ι} {q : ι → Space D.f} (U : D.Vicinity q p)
theorem goes : Tendsto q p (D.box.drift ×ˢ 𝓝 U.c) :=
  (D.box.translates U.far U.drift).prodMk U.snd
include U in
theorem grows {f : Space D.f → ℝ} (h : f ∈ D.W.forms)
    (hv : Tendsto (f ∘ D.box.atHit) atTop atTop) : Tendsto (f ∘ q) p atTop := by
  obtain ⟨a,L,c,he⟩ := h
  have ht := ((L.continuous.tendsto _).comp D.box.hy).add_const c
  have hg : Tendsto (D.W.charge (-a) ∘ D.box.atHit) atTop atTop := by
    rw [D.W.charge_neg]
    refine (hv.atTop_add ht.neg).congr' (Eventually.of_forall fun i => ?_)
    change f (D.box.atHit i) + -(L (D.box.y i) + c) = _
    rw [he]; exact add_neg_cancel_right _ _
  have ha : 0 < -a := by
    rcases lt_trichotomy a 0 with h|rfl|h
    · exact neg_pos.mpr h
    · obtain ⟨_,hh⟩ := (hg.eventually_gt_atTop 0).exists
      simp at hh
    rw [D.W.charge_neg] at hg
    obtain ⟨i,hi,hj⟩ := ((hg.eventually_gt_atTop 0).and
      (((D.W.charge_grows h _).comp D.box.hits).eventually_gt_atTop 0)).exists
    exact ((neg_pos.mp hi).not_gt hj).elim
  have hs := (D.thickScales.charge_grows ha U.c).comp U.goes
  rw [D.thickScales.charge_neg] at hs
  exact (hs.atTop_add (((L.continuous.tendsto _).comp U.snd).add_const c)).congr'
    (Eventually.of_forall fun i => (he (q i)).symm)
end System.Vicinity
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Prescribed
section -- module Hilbert16.Insertion.NearIndices
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box
variable (B : Box) {p : ℕ → B.X}
theorem near_indices (hp : Tendsto p atTop B.drift) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧ Tendsto (fun i => p i - B.x (σ i)) atTop (𝓝 0) := by
  classical
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let S := fun i n : ℕ => ∃ k, n ≤ k ∧ ‖p i - B.x k‖ ≤ r n
  have hs (n) : ∀ᶠ i in atTop, S i n := by
    have hv : ∀ᶠ x in B.drift, ∃ k, n ≤ k ∧ ‖x - B.x k‖ ≤ r n := by
      rw [drift,eventually_map]
      filter_upwards [tendsto_fst.eventually (eventually_ge_atTop n),
        tendsto_snd.eventually (Metric.ball_mem_nhds (0:B.X) (hr n))] with z hz he
      refine ⟨z.1,hz,?_⟩
      rw [translate,add_sub_cancel_left]
      simpa only [dist_zero_right] using (Metric.mem_ball.mp he).le
    exact hp.eventually hv
  let j := fun i => Nat.findGreatest (S i) i
  have hj : Tendsto j atTop atTop := tendsto_atTop.mpr fun n =>
    ((eventually_ge_atTop n).and (hs n)).mono fun _ h => Nat.le_findGreatest h.1 h.2
  let σ := fun i => Classical.epsilon (fun k => j i ≤ k ∧ ‖p i - B.x k‖ ≤ r (j i))
  have hv : ∀ᶠ i in atTop, j i ≤ σ i ∧ ‖p i - B.x (σ i)‖ ≤ r (j i) := by
    filter_upwards [hs 0] with i hi
    exact Classical.epsilon_spec (Nat.findGreatest_spec (Nat.zero_le i) hi)
  exact ⟨σ,tendsto_atTop_mono' _ (hv.mono fun _ h => h.1) hj,
    squeeze_zero_norm' (hv.mono fun _ h => h.2) (ht.comp hj)⟩
end Hilbert16.Elimination.Box
namespace Hilbert16.Insertion.System
variable {α : Type} (D : System α) {q : ℕ → Space D.f} {c : Y D.f}
theorem in_vicinity (hq : Tendsto q atTop (D.box.drift ×ˢ 𝓝 c)) : Nonempty (D.Vicinity q atTop) := by
  obtain ⟨σ,hs,ht⟩ := D.box.near_indices (tendsto_fst.comp hq)
  exact ⟨σ,hs,c,tendsto_snd.comp hq,ht⟩
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Insertion.NearIndices
section -- module Hilbert16.Insertion.TransportLift
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Flags Reexpansion
variable {α : Type} {B : Box} {D : System α} {E : System (α × ℝ)}
  (G : StateGraph D B) (A : Addition D.f E.f) (p : ℕ → Space E.f)
public structure TransportLift where
  L : HitFloor
  base : Reanchor D (G.push ∘ B.atHit)
  newPoint : Reanchor E (p ∘ base.σ)
  sequence : ∀ i, newPoint.x i = (base.x (newPoint.σ i),clock L (base.σ (newPoint.σ i)))
theorem transport_lift (he : E.Total) (t : E.Vicinity p atTop)
    (hp : ∀ i, A.old (p i) = G.push (B.atHit i))
    (hv : Tendsto (A.logWidth E.M.valid ∘ p) atTop atTop) :
    Nonempty (TransportLift G p) := by
  choose a ha h using fun i => he (p i)
  let b := fun i => (a i).1
  have h₀ : read D.f ∘ b = G.push ∘ B.atHit := by
    funext i
    rw [comp_apply,← A.project (a i),h,comp_apply,hp]
  have ht : Tendsto (read D.f ∘ b) atTop (D.box.free ×ˢ 𝓝 G.c) := by rw [h₀]; exact G.goes.comp B.hits
  have hs : Shifted D b G.c := ⟨Eventually.of_forall fun i => A.active_fst (ha i),
    tendsto_fst.comp ht,tendsto_snd.comp ht⟩
  obtain ⟨σ,hσ,hd⟩ := hs.subseq
  have hk : map (b ∘ σ) atTop ≤ map b atTop := by rw [← map_map]; exact map_mono hσ.tendsto_atTop
  let R : Reanchor D (G.push ∘ B.atHit) := ⟨G.total,σ,hσ,b ∘ σ,fun _ => congrFun h₀ _,hs.motion hk,hd⟩
  obtain ⟨T,hT⟩ := shifted_representatives (a := a ∘ R.σ) he (t.comp R.inc.tendsto_atTop)
    (Eventually.of_forall fun _ => ha _) (funext fun i => h _)
  let l := A.logWidth E.M.valid
  let L : HitFloor := ⟨fun i => Real.exp (-l (p i)),Eventually.of_forall fun _ => Real.exp_pos _,
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hv)⟩
  have h₁ (i) : clock L i = (a i).2 := by
    change -Real.log (Real.exp (-l (p i))) = _
    rw [Real.log_exp,neg_neg,← h i]
    exact (A.log_spec E.M.valid).2 _ (ha i)
  exact ⟨⟨L,R,T,fun i => by rw [hT,h₁]; rfl⟩⟩
namespace TransportLift
variable {G p} (J : TransportLift G p)
public abbrev lift : GraphLift G (clock J.L) :=
  ⟨J.base,⟨J.newPoint.σ,J.newPoint.inc,J.newPoint.shifted,A,J.sequence⟩⟩
theorem hit (i) : (J.lift A).E.box.atHit i = p ((J.lift A).σ i) := J.newPoint.hit i
theorem width : (J.lift A).T.logWidth = A.logWidth E.M.valid := by
  exact E.equal (A.log_spec J.newPoint.shifted.M.valid) (A.log_spec E.M.valid)
theorem scales (a : Exponent (E.n+1)) :
    (J.lift A).graph.W.monomial a = E.W.monomial a ∘ (J.lift A).push := by
  rw [StateGraph.mono,J.newPoint.mono]
  rfl
end TransportLift
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.TransportLift
section -- module Hilbert16.Insertion.Copy
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Flags
variable {α : Type} {D : System α}
public structure System.Copy (D : System α) where
  x : ℕ → α
  M : Layout D.f (map x atTop) D.n
  full : Full D.f (map x atTop)
  same : ∀ i, M.scale i = D.M.scale i
public abbrev System.original (D : System α) : D.Copy := ⟨D.x,D.M,D.full,fun _ => rfl⟩
namespace System.Copy
variable (I : D.Copy)
public abbrev sys : System α := ⟨D.f,I.x,D.n,I.M,I.full⟩
theorem node (i) : I.sys.node i = D.node i := by
  have h := I.sys.spec i
  change Represents D.f (I.M.scale i) (I.sys.node i) at h
  rw [I.same] at h
  exact D.equal h (D.spec i)
theorem mono (a : Exponent (D.n+1)) : I.sys.W.monomial a = D.W.monomial a := by
  have he : I.sys.W.Z = D.W.Z := funext fun j => I.node j.rev
  exact congrArg (fun (Z : Fin (D.n+1) → Space D.f → ℝ) z =>
    Real.exp (-(∑ i, ofLex a i • Z i) z)) he
public abbrev trans (J : I.sys.Copy) : D.Copy := ⟨J.x,J.M,J.full,fun i => (J.same i).trans (I.same i)⟩
end System.Copy
public abbrev Reanchor.copy {q} (R : Reanchor D q) : D.Copy :=
  ⟨R.x,R.shifted.M,R.shifted.full,fun _ => rfl⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Copy
section -- module Hilbert16.Insertion.Slots
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Flags
variable {α β γ : Type} {D : System α} {E : System β} {F : System γ}
public structure Slots (D : System α) (E : System β) where
  V : Type
  [grp : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [dim : FiniteDimensional ℝ V]
  first : X E.f →L[ℝ] X D.f
  split : Y E.f ≃L[ℝ] Y D.f × V
  drifts : Tendsto first E.box.drift D.box.drift
  nodes : ∀ i, ∃ j, ∀ p : Space E.f, D.node i (first p.1,(split p.2).1) = E.node j p
public instance {α β : Type} {D : System α} {E : System β} (S : Slots D E) : NormedAddCommGroup S.V := S.grp
public instance {α β : Type} {D : System α} {E : System β} (S : Slots D E) : NormedSpace ℝ S.V := S.space
public instance {α β : Type} {D : System α} {E : System β} (S : Slots D E) : FiniteDimensional ℝ S.V := S.dim
namespace Slots
variable (S : Slots D E) (T : Slots E F)
public def old : Space E.f →L[ℝ] Space D.f :=
  S.first.prodMap ((ContinuousLinearMap.fst _ _ _).comp S.split.toContinuousLinearMap)
public def empty (D : System α) : Slots D D where
  V := Fin 0 → ℝ
  first := ContinuousLinearMap.id ℝ _
  split := (ContinuousLinearEquiv.prodUnique ℝ _ _).symm
  drifts := tendsto_id
  nodes i := ⟨i,fun _ => rfl⟩
public def append : Slots D F where
  V := S.V × T.V
  first := S.first.comp T.first
  split := T.split.trans ((S.split.prodCongr (ContinuousLinearEquiv.refl ℝ T.V)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _))
  drifts := S.drifts.comp T.drifts
  nodes i := by
    obtain ⟨j,hj⟩ := S.nodes i
    obtain ⟨k,hk⟩ := T.nodes j
    exact ⟨k,fun p => (hj (T.old p)).trans (hk p)⟩
theorem append_old (p) : (S.append T).old p = S.old (T.old p) := rfl
theorem vicinity {p : ℕ → Space E.f} (t : E.Vicinity p atTop) :
    Nonempty (D.Vicinity (S.old ∘ p) atTop) := by
  have ht := S.drifts.comp (E.box.translates t.far t.drift)
  have hu := (continuous_fst.tendsto _).comp ((S.split.continuous.tendsto _).comp t.snd)
  exact D.in_vicinity (ht.prodMk hu)
theorem mono (a : Exponent (D.n+1)) :
    ∃ b : Exponent (E.n+1), D.W.monomial a ∘ S.old = E.W.monomial b := by
  choose j hj using S.nodes
  let b := toLex (fun k : Fin (E.n+1) => ∑ i : Fin (D.n+1), if k = (j i.rev).rev then ofLex a i else 0)
  refine ⟨b,funext fun z => ?_⟩
  apply congrArg (fun x : ℝ => Real.exp (-x))
  simp only [Scales.charge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,b,ofLex_toLex,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change _ * D.node i.rev (S.old z) = _ * E.node (j i.rev).rev.rev z
  rw [Fin.rev_rev]
  exact congrArg (ofLex a i * ·) (hj _ z)
end Slots
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Slots
section -- module Hilbert16.Insertion.OneSlot
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Flags Reexpansion
variable {α : Type} {f : Frame α} {g : Frame (α × ℝ)}
public def Addition.split (A : Addition f g) : Y g ≃L[ℝ] Y f × A.Extra :=
  ContinuousLinearEquiv.equivOfInverse (A.second.prod A.take) A.fill A.fill_take
    (fun _ => Prod.ext (A.project_fill _ _) (A.take_fill _ _))
namespace GraphLift
variable {D : System α} {B : Box} {G : StateGraph D B} {w : ℕ → ℝ} (P : GraphLift G w)
theorem drifts : Tendsto P.T.add.first P.E.box.drift D.box.drift := by
  have hx : Tendsto (P.T.add.first ∘ P.E.box.x) atTop D.box.free :=
    ((G.inputs.comp B.hx).comp P.inc.tendsto_atTop).congr'
      (Eventually.of_forall fun i => (congrArg Prod.fst (P.anchor i)).symm)
  have hu : D.box.free ≤ D.box.drift := D.box.thick.hx
  obtain ⟨σ,hs,hh⟩ := D.box.near_indices (hx.mono_right hu)
  exact D.box.drift_map _ _ hs hh
public def slots : Slots D P.E where
  V := P.T.add.Extra
  first := P.T.add.first
  split := P.T.add.split
  drifts := P.drifts
  nodes i := by
    refine ⟨P.T.index i,fun z => ?_⟩
    have h := congrFun (P.T.exact_node i) z
    rw [P.R.exact_node] at h
    exact h
theorem old_slots (z) : P.slots.old z = P.T.old z := rfl
end GraphLift
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.OneSlot
section -- module Hilbert16.Insertion.SlotGraph
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion.Slots
open Elimination Flags
variable {α β γ : Type} {D : System α} {E : System β} {F : System γ}
  {B C A : Box} {I : D.Copy} {J : E.Copy} {N : F.Copy}
  (S : Slots D E) (G : StateGraph I.sys B) (H : StateGraph J.sys C)
public def project (e : C.Y ≃L[ℝ] B.Y × S.V) : C.X × C.Y →L[ℝ] B.X × B.Y :=
  ((G.free.symm.toContinuousLinearMap.comp S.first).comp H.free.toContinuousLinearMap).prodMap
    ((ContinuousLinearMap.fst _ _ _).comp e.toContinuousLinearMap)
public structure Graph where
  split : C.Y ≃L[ℝ] B.Y × S.V
  states : ∀ p, S.split (H.state p) = (G.state (S.project G H split p),(split p.2).2)
  goes : Tendsto (S.project G H split) C.ranges B.ranges
namespace Graph
variable {S G H} (P : S.Graph G H)
public abbrev old := S.project G H P.split
theorem square (q) : S.old (H.push q) = G.push (P.old q) :=
  Prod.ext (G.free.apply_symm_apply _).symm (congrArg Prod.fst (P.states q))
theorem mono (a : Exponent (D.n+1)) :
    ∃ b : Exponent (E.n+1), G.W.monomial a ∘ P.old = H.W.monomial b := by
  obtain ⟨b,hb⟩ := S.mono a
  refine ⟨b,?_⟩
  rw [G.mono,H.mono,I.mono,J.mono,← hb]
  exact funext fun q => congrArg _ (P.square q).symm
public abbrev vacuous (G : StateGraph I.sys B) : (empty D).Graph G G where
  split := (ContinuousLinearEquiv.prodUnique ℝ B.Y (Fin 0 → ℝ)).symm
  states q := by
    have ht : (G.free.symm (G.free q.1),q.2) = q := Prod.ext (G.free.symm_apply_apply _) rfl
    exact Prod.ext (congrArg G.state ht.symm) rfl
  goes := tendsto_id.congr' (Eventually.of_forall fun q => Prod.ext (G.free.symm_apply_apply _).symm rfl)
theorem vacuous_old (q) : (vacuous G).old q = q := Prod.ext (G.free.symm_apply_apply _) rfl
variable {T : Slots E F} {U : StateGraph N.sys A} (Q : T.Graph H U)
public abbrev both : A.Y ≃L[ℝ] B.Y × (S.append T).V :=
  Q.split.trans ((P.split.prodCongr (ContinuousLinearEquiv.refl ℝ T.V)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _))
theorem project_both (z) : (S.append T).project G U (P.both Q) z = P.old (Q.old z) :=
  Prod.ext (congrArg (G.free.symm ∘ S.first) (H.free.apply_symm_apply _).symm) rfl
public def append : (S.append T).Graph G U where
  split := P.both Q
  states q := by
    rw [P.project_both Q]
    have h := Q.states q
    change ((S.split (T.split (U.state q)).1).1,(S.split (T.split (U.state q)).1).2,(T.split (U.state q)).2) = _
    rw [h,P.states]
    rfl
  goes := (P.goes.comp Q.goes).congr' (Eventually.of_forall fun q => (P.project_both Q q).symm)
theorem append_old (z) : (P.append Q).old z = P.old (Q.old z) := P.project_both Q z
end Graph
end Hilbert16.Insertion.Slots
end
end -- module Hilbert16.Insertion.SlotGraph
section -- module Hilbert16.Insertion.TransportChain
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion.Slots
open Elimination Flags Reexpansion
variable {α β γ : Type} {D : System α} {E : System β} {F : System γ}
  {B : Box} {I : D.Copy} (S : Slots D E) (K : GraphRules)
  (U : Set (Space E.f → ℝ)) (G : StateGraph I.sys B) (p : ℕ → Space E.f)
public structure Transport where
  σ : ℕ → ℕ
  inc : StrictMono σ
  J : E.Copy
  box : Box
  H : StateGraph J.sys box
  good : K.good H
  proj : S.Graph G H
  hit : ∀ i, H.push (box.atHit i) = p (σ i)
  previous : ∀ i, proj.old (box.atHit i) = B.atHit (σ i)
  pull : ∀ f ∈ K.algebra G.chart, f ∘ proj.old ∈ K.algebra H.chart
  widths : ∀ u ∈ U, u ∘ H.push ∈ K.algebra H.chart
public def Portable : Prop :=
  ∀ {I : D.Copy} {B : Box} (G : StateGraph I.sys B), K.good G → ∀ p, E.Vicinity p atTop →
    (∀ i, S.old (p i) = G.push (B.atHit i)) → Nonempty (S.Transport K U G p)
theorem portable_empty : (empty D).Portable K ∅ := by
  intro I B G hg p _ he
  let R := Graph.vacuous G
  refine ⟨id,strictMono_id,I,B,G,hg,R,(fun i => (he i).symm),
    (fun _ => Graph.vacuous_old _),?_,by simp⟩
  intro f hf
  have h : f ∘ R.old = f := funext fun q => congrArg f (Graph.vacuous_old _)
  rwa [h]
public def extended (T : Slots E F) (U : Set (Space E.f → ℝ)) (V : Set (Space F.f → ℝ)) :=
  (fun u => u ∘ T.old) '' U ∪ V
variable {S K U} {T : Slots E F} {V : Set (Space F.f → ℝ)}
theorem Portable.append (h : S.Portable K U) (k : T.Portable K V) :
    (S.append T).Portable K (T.extended U V) := by
  intro I B G hg p t he
  obtain ⟨s⟩ := T.vicinity t
  obtain ⟨P⟩ := h G hg (T.old ∘ p) s he
  obtain ⟨Q⟩ := k P.H P.good (p ∘ P.σ) (t.comp P.inc.tendsto_atTop) (fun i => (P.hit i).symm)
  refine ⟨P.σ ∘ Q.σ,P.inc.comp Q.inc,Q.J,Q.box,Q.H,Q.good,P.proj.append Q.proj,Q.hit,?_,?_,?_⟩
  · intro i
    rw [Graph.append_old,Q.previous,P.previous]
    rfl
  · intro f hf
    have ht : f ∘ (P.proj.append Q.proj).old = (f ∘ P.proj.old) ∘ Q.proj.old :=
      funext fun q => congrArg f (P.proj.append_old Q.proj q)
    rw [ht]
    exact Q.pull _ (P.pull f hf)
  rintro _ (⟨u,hu,rfl⟩|hu)
  · have ht : (u ∘ T.old) ∘ Q.H.push = (u ∘ P.H.push) ∘ Q.proj.old :=
      funext fun q => congrArg u (Q.proj.square q)
    change (u ∘ T.old) ∘ Q.H.push ∈ _
    rw [ht]
    exact Q.pull _ (P.widths u hu)
  exact Q.widths _ hu
end Hilbert16.Insertion.Slots
end
end -- module Hilbert16.Insertion.TransportChain
section -- module Hilbert16.Insertion.PortableSlot
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion.GraphLift
open Elimination Flags Reexpansion
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {L : HitFloor} (P : GraphLift G (clock L))
theorem portable {K : GraphRules} (W : K.WidthRules) : P.slots.Portable K {P.T.width} := by
  intro I C H hg p t hp
  have hl := (P.T.grows ((Reexpansion.time L).comp P.R.inc.tendsto_atTop) P.E.box.b).comp P.E.box.hits
  have hs := t.grows P.T.log_form hl
  let A : Addition I.sys.f P.E.f := P.T.add
  obtain ⟨J⟩ := transport_lift H A p P.graph.total t hp hs
  let Q := J.lift A
  obtain ⟨hq,hw,hf⟩ := W.insert H hg J.L Q
  let R : P.slots.Graph H (J := J.newPoint.copy) Q.graph :=
    { split := ContinuousLinearEquiv.refl ℝ Q.box.Y
      states q := Prod.ext (A.project_fill _ _) (A.take_fill _ _)
      goes := Q.goes }
  refine ⟨Q.σ,Q.inc,J.newPoint.copy,Q.box,Q.graph,hq,R,fun i => (Q.at_state i).trans (J.hit A i),
    Q.hit,hf,?_⟩
  intro u hu
  rw [Set.mem_singleton_iff] at hu
  rw [hu]
  have he : Q.T.width = P.T.width :=
    congrArg (fun f : Space P.E.f → ℝ => Real.exp ∘ (-f)) (J.width A)
  rw [← he]
  exact hw
end Hilbert16.Insertion.GraphLift
end
end -- module Hilbert16.Insertion.PortableSlot
section -- module Hilbert16.Insertion.SlotTower
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags Reexpansion
public inductive SlotTower : ∀ {α β} {D : System α} {E : System β},
    Slots D E → Set (Space E.f → ℝ) → Prop
  | empty {α} (D : System α) : SlotTower (Slots.empty D) ∅
  | one {α} {D : System α} {B : Box} {G : StateGraph D B} {L : HitFloor}
      (P : GraphLift G (clock L)) : SlotTower P.slots {P.T.width}
  | append {α β γ} {D : System α} {E : System β} {F : System γ}
      {S : Slots D E} {T : Slots E F} {U V} (h : SlotTower S U) (k : SlotTower T V) :
      SlotTower (S.append T) (T.extended U V)
namespace SlotTower
variable {α β : Type} {D : System α} {E : System β} {S : Slots D E} {U : Set (Space E.f → ℝ)}
  (h : SlotTower S U) {K : GraphRules}
include h
theorem portable (W : K.WidthRules) : S.Portable K U := by
  induction h with
  | empty => exact Slots.portable_empty _
  | one P => exact P.portable W
  | append _ _ ih ik => exact ih.append ik
theorem finite : U.Finite := by
  induction h with
  | empty => exact finite_empty
  | one _ => exact finite_singleton _
  | append _ _ ih ik => exact (ih.image _).union ik
theorem moved (W : K.WidthRules) {I : D.Copy} {B : Box} (G : StateGraph I.sys B)
    (hg : K.good G) {p : ℕ → Space E.f} {c : Y E.f}
    (ht : Tendsto p atTop (E.box.drift ×ˢ 𝓝 c))
    (he : ∀ i, S.old (p i) = G.push (B.atHit i)) :
    Nonempty (S.Transport K U G p) :=
  h.portable W G hg p (E.in_vicinity ht).some he
end SlotTower
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.SlotTower
section -- module Hilbert16.Insertion.ClearedMap
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {D E : Chart} {L U : HitFloor} {g : E.box.X × E.box.Y → D.box.X × D.box.Y}
public structure ReadsDivisors (D E : Chart) (g : E.box.X × E.box.Y → D.box.X × D.box.Y) (σ : ℕ → ℕ) : Prop where
  inc : StrictMono σ
  hits : ∀ᶠ i in atTop, g (E.box.atHit i) = D.box.atHit (σ i)
  goes : Tendsto g E.box.ranges D.box.ranges
  nearby : Tendsto g E.box.nearby D.box.nearby
  joint : ∀ a, JointFactor E (D.W.monomial a ∘ g)
namespace ReadsDivisors
variable {σ : ℕ → ℕ} (h : ReadsDivisors D E g σ) {K : GraphRules}
  {f : D.Scalar} {X : Type} {R : Subring (X → ℝ)} {p : D.box.X × D.box.Y → X}
include h
theorem pull (hd : Divisor D L f) (hv : U.Visible (L.r ∘ σ)) :
    Divisor E U (f ∘ g) := by
  refine ⟨hd.joint.pull h.goes h.joint,?_,h.nearby.eventually hd.nonzero⟩
  exact ((hd.visible.pull h.inc.tendsto_atTop).transfer hv).congr (h.hits.mono fun _ he => congrArg f he.symm)
theorem preserves (hv : U.Visible (L.r ∘ σ)) :
    Cleared.Preserves R D E L U p g := fun _ _ hd => h.pull hd hv
omit h
theorem change {r : D.box.Change E.box} (hc : ∀ a, JointFactor E (D.W.monomial a ∘ r.map)) (ht : Conditioned r L) :
    ReadsDivisors D E r.map r.σ :=
  ⟨r.inc,r.hit,ht.goes,Box.nearby_map ht.goes (ht.analytic.mono fun _ h => h.continuousAt),hc⟩
end ReadsDivisors
theorem Slots.Transport.reads {α β : Type} {F : System α} {M : System β} {K : GraphRules}
    {S : Slots F M} {V} {I : F.Copy} {B : Box} {G : StateGraph I.sys B} {p}
    (P : S.Transport K V G p) : ReadsDivisors G.chart P.H.chart P.proj.old P.σ :=
  ⟨P.inc,Eventually.of_forall P.previous,P.proj.goes,
    Box.nearby_map P.proj.goes (Eventually.of_forall fun _ => P.proj.old.continuous.continuousAt),
    fun a => by
      obtain ⟨b,hb⟩ := P.proj.mono a
      change JointFactor P.H.chart (G.W.monomial a ∘ P.proj.old)
      rw [hb]
      exact JointFactor.weight _⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ClearedMap
section -- module Hilbert16.Insertion.ClearedRebuild
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {ι : Type} {l : Filter ι} {α : Type} {M : System α} {B : Box} {G : StateGraph M B}
  {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m)
  (hg : G.Tame) (hp : Core B.ranges (pivot C)) {d : B.Scalar} (hd : Core B.ranges d)
  {a : Exponent (M.n+1)} (ha : 0 ≤ a) (L : Floor l)
  {x : ι → B.X × B.Y} (hx : Tendsto x l B.ranges)
  {N : ℝ} (hw : ∀ᶠ i in l, |pivot C (x i)| ≤ N * L.r i)
include hg hp hd ha hx hw
theorem rebuild_normalize {n q : ℕ} (hn : q+1 < n) {r : ℝ} (hr : 0 < r)
    (hv : ∀ᶠ i in l, r * L.r i ^ q ≤ G.W.monomial a (x i))
    {c : ℝ} (hc : Tendsto (G.W.normalize a d ∘ freeze C ∘ x) l (𝓝 c)) :
    Tendsto (G.W.normalize a (rebuild C d n) ∘ x) l (𝓝 c) := by
  let u := G.W.monomial a
  have hv' : ∀ᶠ i in l, r * L.r i^q ≤ |u (x i)| := hv.mono fun _ h => h.trans (le_abs_self _)
  have ht : Tendsto (fun i => u (freeze C (x i)) / u (x i)) l (𝓝 1) := by
    rcases ha.eq_or_lt with h | h
    · simp only [u,← h,Scales.one,Pi.one_apply,div_one]; exact tendsto_const_nhds
    exact active_divisor C L hp hg h hx hw (Or.inr ⟨q,r,hr,hv'⟩)
  have he := (hc.mul ht).sub (rebuild_relative C L hx hw hp hd hn hr hv')
  rw [mul_one,sub_zero] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  change d (freeze C (x i)) / u (freeze C (x i)) * (u (freeze C (x i)) / u (x i)) -
    (d (freeze C (x i)) - rebuild C d n (x i)) / u (x i) = rebuild C d n (x i) / u (x i)
  rw [← mul_div_assoc,div_mul_cancel₀ _ (G.W.pos _ _).ne',sub_div,sub_sub_cancel]
omit hg hp hd ha hx hw
theorem Divisor.of_ratio {D : Chart} {f g : D.Scalar} {K : GraphRules} (hf : K.Signed D f)
    {U : HitFloor} (h : Divisor D U g) (hu : D.box.Stable (f/g)) : Divisor D U f := by
  have hm : D.Monomial ((f/g)*g) := (Chart.monomial_of_stable (B := D) hu).mul h.monomial
  have he : (f/g)*g =ᶠ[D.box.nearby] f := h.nonzero.mono fun _ hz => div_mul_cancel₀ _ hz
  have ht := he.filter_mono D.box.ranges_le_nearby
  exact of_signed hf (hm.congr ((D.box.slice_limit _).eventually ht))
    (((hu.visible U).mul h.visible).congr (D.box.hits.eventually ht))
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ClearedRebuild
section -- module Hilbert16.Insertion.FiniteRatio
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Chart
variable {B : Chart} {f : B.Scalar} {u : ℝ}
theorem Monomial.slice_limit (h : B.Monomial f) (hu : Tendsto (B.values f) atTop (𝓝 u)) :
    Tendsto (f ∘ B.box.slice) B.box.slices (𝓝 u) := by
  obtain ⟨a,c,hc,ht⟩ := h
  have hv : Tendsto (B.values (B.W.normalize a f)) atTop (𝓝 c) :=
    ht.comp (tendsto_id.prodMk B.box.hy)
  rcases lt_trichotomy a 0 with hn|rfl|hp
  · have he := hu.mul (tendsto_inv_atTop_zero.comp ((B.W.large hn B.box.b).comp B.box.hits))
    rw [mul_zero] at he
    have he' : Tendsto (B.values (B.W.normalize a f)) atTop (𝓝 0) := by
      simpa only [Chart.values,Scales.normalize,comp_def,Pi.mul_apply,Pi.inv_apply,div_eq_mul_inv] using he
    exact (hc (tendsto_nhds_unique hv he')).elim
  · rw [Scales.normalize_zero] at hv ht
    rwa [tendsto_nhds_unique hv hu] at ht
  have he := ((B.W.small hp B.box.b).comp (B.box.slice_limit B.box.b)).mul ht
  rw [zero_mul] at he
  have hz : Tendsto (f ∘ B.box.slice) B.box.slices (𝓝 0) :=
    he.congr' (Eventually.of_forall fun _ => mul_div_cancel₀ _ (B.W.pos _ _).ne')
  rwa [tendsto_nhds_unique hu (hz.comp (tendsto_id.prodMk B.box.hy))]
end Hilbert16.Elimination.Chart
namespace Hilbert16.Insertion.GraphSolution
open Elimination Box Reexpansion Flags
variable {α : Type} {D : System α} {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
  {G : StateGraph D B} {L : HitFloor} {P : GraphLift G (clock L)} (V : GraphSolution P A (pivot C))
  {a : Exponent (D.n+1)} (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) (ha : 0 < a) {u : ℝ}
include hg hf ha
theorem change_ratio {ι : Type} {l : Filter ι} {p : ι → (P.axis A).rest.X × (P.axis A).rest.Y}
    (hp : Tendsto p l (P.axis A).rest.ranges) :
    Tendsto (fun i => G.W.monomial a (V.project (p i)) / V.height (p i)) l (𝓝 u) ↔
    Tendsto (fun i => G.W.monomial a (StateGraph.embed C (P.lower A (p i))) / V.height (p i)) l (𝓝 u) := by
  apply ratio_transfer
  refine ((offset C hf hg ha).comp (V.large.comp hp)).congr' ?_
  filter_upwards [hp.eventually (point C V)] with i hi
  exact congrArg (fun z => (G.W.monomial a z -
    G.W.monomial a (StateGraph.embed C (P.lower A (p i)))) / V.height (p i)) hi.self_of_nhds
theorem finite_ratio (ht : Tendsto (fun i => G.W.monomial a (StateGraph.embed C (A.rest.atHit (P.σ i))) /
      A.w F m (P.σ i)) atTop (𝓝 u)) :
    Tendsto (fun q => G.W.monomial a (StateGraph.embed C (P.lower A ((P.axis A).rest.slice q))) /
      V.height ((P.axis A).rest.slice q)) (P.axis A).rest.slices (𝓝 u) := by
  let J := (P.axis A).rest
  apply (change_ratio C V hg hf ha (J.slice_limit J.b)).mp
  apply ((V.compatible a).div V.monomial).slice_limit
  apply (change_ratio C V hg hf ha J.hits).mpr
  refine ht.congr' ?_
  filter_upwards [input_hit C V] with i hi
  exact congrArg (fun z => G.W.monomial a (StateGraph.embed C z.1) / z.2) hi.symm
end Hilbert16.Insertion.GraphSolution
end
end -- module Hilbert16.Insertion.FiniteRatio
section -- module Hilbert16.Insertion.Radius
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Chart
variable {B : Chart} {f : B.Scalar}
theorem Monomial.slice_unit (h : B.Monomial f) : ∀ᶠ q in B.box.slices, f (B.box.slice q) ≠ 0 := by
  obtain ⟨a,c,hc,ht⟩ := h
  exact (ht.eventually_ne hc).mono fun _ hi => (div_ne_zero_iff.mp hi).1
public structure Radius (B : Chart) where
  w : B.Scalar
  monomial : B.Monomial w
  small : Tendsto (B.values w) atTop (𝓝 0)
namespace Radius
variable (L : B.Radius)
public def domain : Floor B.box.slices :=
  ⟨fun q => |L.w (B.box.slice q)|,L.monomial.slice_unit.mono fun _ h => abs_pos.mpr h,
    by simpa only [abs_zero,comp_apply] using (L.monomial.slice_limit L.small).abs⟩
public def floor : HitFloor := L.domain.pull (tendsto_id.prodMk B.box.hy)
theorem power (h : B.Monomial f) {c : ℝ} (hc : 0 < c) {k : ℕ}
    (hh : ∀ᶠ i in atTop, c * L.floor.r i ^ k ≤ |B.values f i|) :
    ∀ᶠ q in B.box.slices, L.domain.r q ^ (k+1) ≤ |f (B.box.slice q)| := by
  have ht : Tendsto (B.values (L.w^(k+1) / f)) atTop (𝓝 0) := by
    have hr : Tendsto (fun i => L.floor.r i / c) atTop (𝓝 0) := by
      simpa only [zero_div] using L.floor.zero.div_const c
    apply squeeze_zero_norm' _ hr
    filter_upwards [hh,L.floor.pos] with i hi hp
    change |L.w (B.box.atHit i)^(k+1) / B.values f i| ≤ _
    rw [abs_div,abs_pow]
    change L.floor.r i^(k+1) / |B.values f i| ≤ _
    calc
      _ ≤ L.floor.r i^(k+1) / (c * L.floor.r i^k) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hi
      _ = _ := by rw [pow_succ]; field_simp
  have hs := ((L.monomial.pow (k+1)).div h).slice_limit ht
  filter_upwards [hs.abs.eventually (eventually_le_nhds (by norm_num : |(0:ℝ)| < 1)),h.slice_unit] with q hq he
  simp only [comp_apply,Pi.div_apply,Pi.pow_apply,abs_div,abs_pow,div_le_iff₀ (abs_pos.mpr he),one_mul] at hq
  exact hq
theorem visible (h : B.Monomial f) (hh : L.floor.Visible (B.values f)) :
    L.domain.Visible (f ∘ B.box.slice) := by
  obtain ⟨k,c,hc,hh⟩ := hh
  exact ⟨k+1,1,one_pos,(L.power h hc hh).mono fun _ he => by rw [one_mul]; exact he⟩
end Radius
end Hilbert16.Elimination.Chart
end
end -- module Hilbert16.Insertion.Radius
section -- module Hilbert16.Insertion.ClearedInverse
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {K : GraphRules} (T : K.Differential) (W : K.WidthRules)
  {α : Type} {M : System α} {B : Box} {G : StateGraph M B} (hg : K.good G)
  {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m) (hf : K.Signed G.chart F)
  {d : B.Scalar} (hd : K.Leaf G.chart d)
  {E : Chart} {p : E.box.X × E.box.Y → B.X × B.Y} (L : E.Radius)
  (ht : Tendsto (p ∘ E.box.slice) E.box.slices B.ranges)
  {N : ℝ} (hw : ∀ᶠ z in E.box.slices, |Insertion.pivot C (p (E.box.slice z))| ≤ N * L.domain.r z)
  {a : Exponent (M.n+1)} (ha : 0 ≤ a) (hu : JointFactor E (G.W.monomial a ∘ p))
  {c : ℝ} (hc : c ≠ 0) (hv : Tendsto (G.W.normalize a d ∘ freeze C ∘ p ∘ E.box.slice) E.box.slices (𝓝 c))
include T W hg hf hd ht hw ha hu hc hv
theorem rebuilt_divisor {r : ℝ} (hr : 0 < r) {q n : ℕ} (hn : q+2 < n)
    (hh : ∀ᶠ i in atTop, r * L.floor.r i^q ≤ |G.W.monomial a (p (E.box.atHit i))|)
    (hs : K.Signed E (Insertion.rebuild C d n ∘ p)) :
    Divisor E L.floor (Insertion.rebuild C d n ∘ p) := by
  have hh' : ∀ᶠ z in E.box.slices, 1 * L.domain.r z^(q+1) ≤ G.W.monomial a (p (E.box.slice z)) := by
    filter_upwards [L.power hu.monomial hr hh] with z hz
    simpa only [comp_apply,one_mul,abs_of_pos (G.W.pos _ _)] using hz
  have hp := (Leaf.pivot C hf).core T W
  have ht' := rebuild_normalize C (W.tame G hg) hp (hd.core T W) ha L.domain ht hw hn one_pos hh' hv
  have he : Divisor E L.floor (G.W.monomial a ∘ p) := ⟨hu,⟨q,r,hr,hh⟩,Eventually.of_forall fun _ => (G.W.pos _ _).ne'⟩
  exact Divisor.of_ratio hs he ⟨c,hc,ht'⟩
theorem rebuilt_quotient {b : B.Scalar} (hb : K.Leaf G.chart b) {r : ℝ} (hr : 0 < r) {q n : ℕ} (hn : q+2 < n)
    (hh : ∀ᶠ i in atTop, r * L.floor.r i^q ≤ |G.W.monomial a (p (E.box.atHit i))|)
    (pull : ∀ {f}, K.Signed G.chart f → K.Signed E (f ∘ p)) :
    K.Signed E ((Insertion.rebuild C b n / Insertion.rebuild C d n) ∘ p) := by
  have hu' := pull (Differential.rebuild C hf T hb.signed n)
  have hd' := pull (Differential.rebuild C hf T hd.signed n)
  have h := rebuilt_divisor T W hg C hf hd L ht hw ha hu hc hv hr hn hh hd'
  have hi := T.inverse hd' h.monomial
  rw [div_eq_mul_inv]
  exact hu'.from_mem ((K.algebra E).mul_mem hu'.mem hi.mem)
end Hilbert16.Insertion.GraphRules
end
end -- module Hilbert16.Insertion.ClearedInverse
section -- module Hilbert16.Insertion.Calculated
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags
public inductive Calculated (D : Chart) (L : HitFloor) (S : Set D.Scalar) : D.Scalar → Prop
  | input {f} (h : f ∈ S) : Calculated D L S f
  | constant (r : ℝ) : Calculated D L S (fun _ => r)
  | ordinary (u : D.box.Y →L[ℝ] ℝ) : Calculated D L S (u ∘ Prod.snd)
  | weight (a : Exponent D.n) (ha : 0 ≤ a) : Calculated D L S (D.W.monomial a)
  | add {f g} (h : Calculated D L S f) (k : Calculated D L S g) : Calculated D L S (f+g)
  | neg {f} (h : Calculated D L S f) : Calculated D L S (-f)
  | mul {f g} (h : Calculated D L S f) (k : Calculated D L S g) : Calculated D L S (f*g)
  | inv {f} (h : Calculated D L S f) (k : Divisor D L f) : Calculated D L S f⁻¹
  | diff {f} (h : Calculated D L S f) (v : D.box.X × D.box.Y) : Calculated D L S (Scales.diff f v)
  | germ {f g} (h : Calculated D L S f) (he : f =ᶠ[D.box.nearby] g) : Calculated D L S g
namespace Calculated
variable {D : Chart} {L : HitFloor} {S : Set D.Scalar} {f : D.Scalar} (h : Calculated D L S f)
public def ring (D : Chart) (L : HitFloor) (S : Set D.Scalar) : D.box.GermRing where
  ring := { carrier := {f | Calculated D L S f}, zero_mem' := constant 0, one_mem' := constant 1,
            add_mem' := add, neg_mem' := neg, mul_mem' := mul }
  germ := germ
  constants := constant
include h
theorem cleared {X : Type} {R : Subring (X → ℝ)} {p : D.box.X × D.box.Y → X}
    (H : Cleared.Model R D L p) (hi : ∀ u ∈ S, Cleared R L p u)
    (ho : ∀ u : D.box.Y →L[ℝ] ℝ, Cleared R L p (u ∘ Prod.snd))
    (hw : ∀ a, 0 ≤ a → Cleared R L p (D.W.monomial a)) :
    Cleared R L p f := by
  induction h with
  | input hu => exact hi _ hu
  | constant r => exact Cleared.from_base (p := p) (H.constants r)
  | ordinary u => exact ho u
  | weight a ha => exact hw a ha
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.neg
  | mul _ _ ih ik => exact ih.mul ik
  | inv _ k ih => exact ih.inv k
  | diff _ v ih => exact H.diff ih v
  | germ _ he ih => exact ih.congr he
theorem signed {K : GraphRules} (T : K.Differential) (W : K.WidthRules)
    {g} (hg : K.Signed D g) (hi : ∀ u ∈ S, K.Signed D u) : K.Signed D f := by
  induction h with
  | input hu => exact hi _ hu
  | constant r => exact hg.from_mem (hg.constant r)
  | ordinary u =>
    cases hg with
    | intro G hh _ => exact .intro G hh (K.ordinary G hh (u.analyticAt _))
  | weight a _ => exact hg.weight a
  | add _ _ ih ik => exact hg.from_mem ((K.algebra _).add_mem ih.mem ik.mem)
  | neg _ ih => exact hg.from_mem ((K.algebra _).neg_mem ih.mem)
  | mul _ _ ih ik => exact hg.from_mem ((K.algebra _).mul_mem ih.mem ik.mem)
  | inv _ k ih => exact T.inverse ih k.monomial
  | diff _ v ih => exact T.partials ih v
  | germ _ he ih => exact GraphRules.Signed.germ W ih he
end Calculated
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Calculated
section -- module Hilbert16.Insertion.Calculation
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Calculated
open Elimination Flags
variable {D : Chart} {L U : HitFloor} {S P : Set D.Scalar} {f : D.Scalar} (h : Calculated D L S f)
include h
theorem substitute (hi : ∀ u ∈ S, Calculated D U P u)
    (ht : ∀ g, Divisor D L g → Divisor D U g) : Calculated D U P f := by
  induction h with
  | input hu => exact hi _ hu
  | constant _ => exact constant _
  | ordinary _ => exact ordinary _
  | weight a ha => exact weight a ha
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.neg
  | mul _ _ ih ik => exact ih.mul ik
  | inv _ k ih => exact ih.inv (ht _ k)
  | diff _ v ih => exact ih.diff v
  | germ _ he ih => exact ih.germ he
theorem transfer (hv : U.Visible L.r) : Calculated D U S f :=
  h.substitute (fun _ h => input h) (fun _ k => ⟨k.joint,k.visible.transfer hv,k.nonzero⟩)
theorem compose (hi : ∀ u ∈ S, Calculated D L P u) : Calculated D L P f :=
  h.substitute hi (fun _ k => k)
theorem full (ha : ∀ᶠ z in D.box.nearby, AnalyticAt ℝ f z) : f ∈ (ring D L S).full := by
  intro k
  induction k generalizing f with
  | zero => exact ⟨h,ha⟩
  | succ _ ih => exact ⟨ih h ha,fun v => ih (h.diff v) (ha.mono fun _ hu => Scales.analytic_diff hu _)⟩
theorem jet (ha : ∀ᶠ z in D.box.ranges, AnalyticAt ℝ f z) (j : ℕ) (v : D.box.Y) :
    Calculated D L S (Scales.jet f j v) :=
  (Box.GermRing.jet (h.full (eventually_bind.mpr (ha.mono fun _ k => k.eventually_analyticAt))) j v 0).1
theorem normalize {a : Exponent D.n} (ha : 0 ≤ a) (hv : L.Visible (D.values (D.W.monomial a))) :
    Calculated D L S (D.W.normalize a f) := by
  rw [Scales.normalize,div_eq_mul_inv]
  exact h.mul ((weight a ha).inv (Divisor.weight a hv))
theorem pow (n : ℕ) : Calculated D L S (f^n) := (ring D L S).ring.pow_mem h n
theorem pivot {A : D.box.Axis} {m : ℕ} (C : A.Contacts f m) (ha : ∀ᶠ z in D.box.ranges, AnalyticAt ℝ f z) :
    Calculated D L S (Insertion.pivot C) := h.jet ha (m-1) _
theorem mass {A : D.box.Axis} {m : ℕ} (C : A.Contacts f m) (ha : ∀ᶠ z in D.box.ranges, AnalyticAt ℝ f z) :
    Calculated D L S (GraphRules.preMass C) :=
  (ring D L S).ring.sum_mem fun j _ => (h.jet ha j A.dir).pow (power m j)
end Hilbert16.Insertion.Calculated
end
end -- module Hilbert16.Insertion.Calculation
section -- module Hilbert16.Insertion.Program
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
public structure Vertex (K : GraphRules) where
  α : Type
  system : System α
  box : Box
  graph : StateGraph system box
  good : K.good graph
namespace Vertex
variable {α : Type} {D : System α} {B : Box} {K : GraphRules} {G : StateGraph D B}
public abbrev of (hg : K.good G) : Vertex K := ⟨α,D,B,G,hg⟩
public abbrev chart (X : Vertex K) := X.graph.chart
public abbrev points (X : Vertex K) := X.box.X × X.box.Y
public abbrev fields (X : Vertex K) := Set X.box.Scalar
public abbrev sub (X : Vertex K) (σ : ℕ → ℕ) (hs : StrictMono σ) :=
  of (K.subseq X.graph X.good σ hs).1
end Vertex
public def pulled {X Y : Type} (S : Set (X → ℝ)) (g : Y → X) := (fun f => f ∘ g) '' S
public inductive Program (K : GraphRules) : (X : Vertex K) → HitFloor → X.fields →
    (Y : Vertex K) → Y.fields → (ℕ → ℕ) → (Y.points → X.points) → Prop
  | evaluate (X : Vertex K) (L : HitFloor) (S T : X.fields)
      (h : ∀ f ∈ T, Calculated X.chart L S f) : Program K X L S X T id id
  | sub (X : Vertex K) (L : HitFloor) (S : X.fields) (σ : ℕ → ℕ) (hs : StrictMono σ) :
      Program K X L S (X.sub σ hs) S σ id
  | param (X : Vertex K) (L : HitFloor) (S : X.fields) (P : Parameter)
      (hp : K.good (P.graph X.graph)) :
      Program K X L S (Vertex.of hp) (pulled S (P.old X.box)) P.σ (P.old X.box)
  | slot (X : Vertex K) (L : HitFloor) (S : X.fields) {U : HitFloor} (P : GraphLift X.graph (clock U))
      (hp : K.good P.graph) (hv : (L.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth)) :
      Program K X L S (Vertex.of hp) (insert P.liftWidth (pulled S P.old)) P.σ P.old
  | root (X : Vertex K) (L : HitFloor) (S : X.fields) {A : X.box.Axis} {f : X.box.Scalar}
      (hf : Calculated X.chart L S f) {t} (ht : A.RootGraph f t)
      (hit : ∀ᶠ i in atTop, A.plan t (A.rest.atHit i) = X.box.atHit i)
      {H : StateGraph X.system A.rest} (hh : K.good H)
      (he : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ A.plan t)
      (pull : ∀ u ∈ K.algebra X.chart, u ∘ A.plan t ∈ K.algebra H.chart) :
      Program K X L S (Vertex.of hh) (pulled S (A.plan t)) id (A.plan t)
  | append {X Y Z : Vertex K} {S T U L σ τ g p} (hs : StrictMono σ)
      (h : Program K X L S Y T σ g) (k : Program K Y (L.pull hs.tendsto_atTop) T Z U τ p) :
      Program K X L S Z U (σ ∘ τ) (g ∘ p)
  | germ {X Y : Vertex K} {S T L σ g p}
      (h : Program K X L S Y T σ g) (he : g =ᶠ[Y.box.nearby] p) : Program K X L S Y T σ p
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Program
section -- module Hilbert16.Insertion.ProgramReads
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X Y Z : Vertex K} {σ τ : ℕ → ℕ} {g : Y.points → X.points}
  {p : Z.points → Y.points}
public structure Path (X Y : Vertex K) (σ : ℕ → ℕ) (g : Y.points → X.points) where
  inc : StrictMono σ
  hit : ∀ᶠ i in atTop, g (Y.box.atHit i) = X.box.atHit (σ i)
  goes : Tendsto g Y.box.ranges X.box.ranges
  smooth : ∀ᶠ z in Y.box.ranges, AnalyticAt ℝ g z
  slots : Slots X.system Y.system
  widths : Set (Space Y.system.f → ℝ)
  tower : SlotTower slots widths
  square : slots.old ∘ Y.graph.push =ᶠ[Y.box.nearby] X.graph.push ∘ g
namespace Path
variable (h : Path X Y σ g) (k : Path Y Z τ p)
include h
theorem near : Tendsto g Y.box.nearby X.box.nearby :=
  Box.nearby_map h.goes (h.smooth.mono fun _ h => h.continuousAt)
theorem exact_weight (a : Exponent X.chart.n) :
    ∃ b : Exponent Y.chart.n, X.chart.W.monomial a ∘ g =ᶠ[Y.box.nearby] Y.chart.W.monomial b := by
  obtain ⟨b,hb⟩ := h.slots.mono a
  refine ⟨b,?_⟩
  change X.graph.W.monomial a ∘ g =ᶠ[Y.box.nearby] Y.graph.W.monomial b
  rw [X.graph.mono,Y.graph.mono,← hb]
  exact h.square.symm.fun_comp _
theorem reads : ReadsDivisors X.chart Y.chart g σ := by
  refine ⟨h.inc,h.hit,h.goes,h.near,fun a => ?_⟩
  obtain ⟨b,hb⟩ := h.exact_weight a
  exact (JointFactor.weight b).congr (hb.symm.filter_mono Y.box.ranges_le_nearby)
public def append : Path X Z (σ ∘ τ) (g ∘ p) where
  inc := h.inc.comp k.inc
  hit := (k.hit.and (k.inc.tendsto_atTop.eventually h.hit)).mono fun _ hx => (congrArg g hx.1).trans hx.2
  goes := h.goes.comp k.goes
  smooth := ((k.goes.eventually h.smooth).and k.smooth).mono fun _ ht => ht.1.comp ht.2
  slots := h.slots.append k.slots
  widths := k.slots.extended h.widths k.widths
  tower := h.tower.append k.tower
  square := (k.square.fun_comp h.slots.old).trans (k.near.eventually h.square)
public def germ {q : Y.points → X.points} (he : g =ᶠ[Y.box.nearby] q) : Path X Y σ q where
  inc := h.inc
  hit := ((Y.box.hits.eventually (he.filter_mono Y.box.ranges_le_nearby)).and h.hit).mono fun _ hv => hv.1.symm.trans hv.2
  goes := h.goes.congr' (he.filter_mono Y.box.ranges_le_nearby)
  smooth := (h.smooth.and (eventually_bind.mp he)).mono fun _ ht => ht.1.congr ht.2
  slots := h.slots
  widths := h.widths
  tower := h.tower
  square := h.square.trans (he.fun_comp X.graph.push)
end Path
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ProgramReads
section -- module Hilbert16.Insertion.ProgramPath
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X Y Z : Vertex K} {S : X.fields} {U : Y.fields} {L : HitFloor}
  {σ τ : ℕ → ℕ} {g : Y.points → X.points} {p : Z.points → Y.points}
public def Path.Visible (h : Path X Y σ g) (L : HitFloor) :=
  ∀ u ∈ h.widths, (L.pull h.inc.tendsto_atTop).Visible (Y.chart.values (u ∘ Y.graph.push))
theorem Path.Visible.append {h : Path X Y σ g} {k : Path Y Z τ p}
    (hu : h.Visible L) (hv : k.Visible (L.pull h.inc.tendsto_atTop)) : (h.append k).Visible L := by
  rintro u (⟨v,ht,rfl⟩|ht)
  · refine ((hu v ht).pull k.inc.tendsto_atTop).congr ?_
    filter_upwards [Z.box.hits.eventually (k.square.filter_mono Z.box.ranges_le_nearby),k.hit] with i hi he
    exact congrArg v ((congrArg Y.graph.push he.symm).trans hi.symm)
  exact hv u ht
theorem Program.path (h : Program K X L S Y U σ g) : ∃ P : Path X Y σ g, P.Visible L := by
  induction h with
  | evaluate =>
    exact ⟨⟨strictMono_id,Eventually.of_forall fun _ => rfl,tendsto_id,
      Eventually.of_forall fun _ => analyticAt_id,_,∅,.empty _,.rfl⟩,fun _ h => h.elim⟩
  | sub X L S σ hs =>
    exact ⟨⟨hs,Eventually.of_forall fun _ => rfl,tendsto_id,
      Eventually.of_forall fun _ => analyticAt_id,_,∅,.empty _,.rfl⟩,fun _ h => h.elim⟩
  | param X L S P hp =>
    exact ⟨⟨P.inc,Eventually.of_forall fun _ => rfl,P.goes X.box,
      Eventually.of_forall fun z => (P.old X.box).analyticAt z,_,∅,.empty _,.rfl⟩,fun _ h => h.elim⟩
  | slot X L S P hp hv =>
    refine ⟨⟨P.inc,Eventually.of_forall P.hit,P.goes,Eventually.of_forall P.old.analyticAt,
      P.slots,{P.T.width},.one P,Eventually.of_forall P.square⟩,?_⟩
    rintro _ rfl
    exact hv
  | root X L S _ ht hit hh he _ =>
    exact ⟨⟨strictMono_id,hit,ht.plan_goes,ht.plan_analytic,_,∅,.empty _,he⟩,fun _ h => h.elim⟩
  | append _ _ _ ih ik =>
    obtain ⟨P,hp⟩ := ih
    obtain ⟨Q,hq⟩ := ik
    exact ⟨P.append Q,hp.append hq⟩
  | germ _ he ih =>
    obtain ⟨P,hp⟩ := ih
    exact ⟨P.germ he,hp⟩
theorem Program.reads (h : Program K X L S Y U σ g) : ReadsDivisors X.chart Y.chart g σ :=
  h.path.choose.reads
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ProgramPath
section -- module Hilbert16.Insertion.ProgramSigned
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X Y : Vertex K} {S : X.fields} {U : Y.fields} {L : HitFloor}
  {σ : ℕ → ℕ} {g : Y.points → X.points}
public def Vertex.available (X : Vertex K) (S : X.fields) := ∀ f ∈ S, f ∈ K.algebra X.chart
namespace Program
variable (h : Program K X L S Y U σ g)
include h
theorem transfer {J : HitFloor} (hv : J.Visible L.r) : Program K X J S Y U σ g := by
  induction h generalizing J with
  | evaluate X _ S T he => exact .evaluate _ _ _ _ fun f hf => (he f hf).transfer hv
  | sub X _ S σ hs => exact .sub _ _ _ σ hs
  | param X _ S P hp => exact .param _ _ _ P hp
  | slot X _ S P hp ht => exact .slot _ _ _ P hp (ht.transfer (hv.pull P.inc.tendsto_atTop))
  | root X _ S hf ht hit hh he hp => exact .root _ _ _ (hf.transfer hv) ht hit hh he hp
  | append hs _ _ ih ik => exact .append hs (ih hv) (ik (hv.pull hs.tendsto_atTop))
  | germ _ he ih => exact .germ (ih hv) he
theorem available (T : K.Differential) (W : K.WidthRules) (V : K.Parameters) :
    X.available S → Y.available U := by
  induction h with
  | evaluate X L S T' he =>
    intro h f hf
    have h₀ := GraphRules.Signed.intro X.graph X.good (K.algebra X.chart).zero_mem
    exact ((he f hf).signed T W h₀ fun u hu => .intro X.graph X.good (h u hu)).mem
  | sub X L S σ hs =>
    intro h f hf
    change f ∈ K.algebra (X.graph.sub σ hs).chart
    rw [(K.subseq X.graph X.good σ hs).2]
    exact h f hf
  | param X L S P hp =>
    rintro h _ ⟨f,hf,rfl⟩
    exact (V X.graph X.good P).2 f (h f hf)
  | slot X L S P hp _ =>
    obtain ⟨_,hw,ht⟩ := W.insert X.graph X.good _ P
    rintro h _ (rfl | ⟨f,hf,rfl⟩)
    · exact hw
    exact ht f (h f hf)
  | root X L S _ _ _ _ _ hp =>
    rintro h _ ⟨f,hf,rfl⟩
    exact hp f (h f hf)
  | append _ _ _ ih ik => exact fun ht => ik (ih ht)
  | germ _ _ ih => exact ih
theorem pull (W : K.WidthRules) (V : K.Parameters) :
    ∀ f ∈ K.algebra X.chart, f ∘ g ∈ K.algebra Y.chart := by
  induction h with
  | evaluate => exact fun _ h => h
  | sub X L S σ hs => exact fun _ h => ((GraphRules.Signed.intro X.graph X.good h).sub σ hs).mem
  | param X _ _ P _ => exact (V X.graph X.good P).2
  | slot X _ _ P _ _ => exact (W.insert X.graph X.good _ P).2.2
  | root _ _ _ _ _ _ _ _ hp => exact hp
  | append _ _ _ ih ik => exact fun f hf => ik _ (ih f hf)
  | germ _ he ih => exact fun f hf => W.germ (ih f hf) (he.fun_comp f)
end Program
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ProgramSigned
section -- module Hilbert16.Insertion.ProgramLift
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X Y : Vertex K} {S T : X.fields} {U V : Y.fields} {L : HitFloor}
  {σ : ℕ → ℕ} {g : Y.points → X.points}
namespace Program
variable (h : Program K X L S Y U σ g)
include h
theorem before (hi : ∀ f ∈ S, Calculated X.chart L T f) : Program K X L T Y U σ g :=
  append (σ := id) (τ := σ) (g := id) (p := g) strictMono_id (.evaluate _ _ _ _ hi) h
theorem after (hs : StrictMono σ) (hi : ∀ f ∈ V, Calculated Y.chart (L.pull hs.tendsto_atTop) U f) :
    Program K X L S Y V σ g :=
  append hs h (.evaluate _ _ _ _ hi)
theorem restrict (he : V ⊆ U) : Program K X L S Y V σ g :=
  h.after h.reads.inc fun _ hf => .input (he hf)
end Program
variable {α : Type} {M : System α} {B : Box} {G : StateGraph M B}
  {A : B.Axis} {F : B.Scalar} {J : HitFloor} {P : GraphLift G (clock J)}
theorem GraphSolution.program (V : GraphSolution P A F) (W : K.WidthRules)
    (hg : K.good G) (hh : K.good V.H) (ht : K.Section P.graph V.H V.C)
    (S : Set B.Scalar) (hf : Calculated G.chart L S F)
    (hw : (L.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth)) :
    Program K (Vertex.of hg) L S (Vertex.of hh) (pulled S V.project) P.σ V.project := by
  let T := insert F S
  let Q := insert P.liftWidth (pulled T P.old)
  let D := L.pull P.inc.tendsto_atTop
  have hp := (W.insert G hg J P).1
  have ha : Calculated P.graph.chart D Q (F ∘ P.old) := .input (Or.inr ⟨F,Or.inl rfl,rfl⟩)
  have hb : Calculated P.graph.chart D Q P.liftWidth := .input (Or.inl rfl)
  have he : Calculated P.graph.chart D Q (P.variableTarget F V.ε) :=
    (Calculated.ring _ _ _).ring.sub_mem ha ((Calculated.constant V.ε).mul hb)
  have h₁ := Program.slot (Vertex.of hg) L T P hp hw
  have h₂ := Program.root (Vertex.of hp) D Q he ht.solves (ZeroGraph.anchor V.C V.equation)
    hh (eventually_bind.mpr V.nearby) ht.pull
  have h₃ := Program.append P.inc h₁ h₂
  refine (h₃.restrict (V := pulled S V.project) ?_).before ?_
  · rintro f ⟨u,hu,rfl⟩
    exact ⟨u ∘ P.old,Or.inr ⟨u,Or.inr hu,rfl⟩,rfl⟩
  rintro f (rfl|hu)
  · exact hf
  exact .input hu
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ProgramLift
section -- module Hilbert16.Insertion.ProgramResult
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box Flags
variable {K : GraphRules} (X : Vertex K) (F : X.box.Scalar)
public structure Result where
  Y : Vertex K
  R : X.box.Change Y.box
  valid : K.conditioned.records.Valid X.chart Y.chart R F
  mono : Y.chart.Monomial (F ∘ R.map)
  program : ∀ L : HitFloor, L.Visible (X.chart.values F) → Program K X L {F} Y ∅ R.σ R.map
namespace Result
variable {X F}
theorem returns (T : X.Result F) : K.conditioned.records.Returns X.chart F :=
  ⟨T.Y.chart,T.R,T.valid,T.mono⟩
public def stable (hm : X.chart.Monomial F) : X.Result F where
  Y := X
  R := Change.same X.box
  valid := K.conditioned.records.valid_sub X.chart F id strictMono_id
  mono := hm
  program L _ := Program.evaluate X L {F} ∅ (fun _ h => h.elim)
public def of_sub {σ} {hs : StrictMono σ} (T : (X.sub σ hs).Result F) : X.Result F where
  Y := T.Y
  R := (Change.subseq X.box σ hs).compose T.R
  valid := ⟨(X.chart.compatible_sub σ hs).compose T.valid.1,fun L hv =>
    K.conditioned.records.compose _ _ _ _ _ _ (K.conditioned.records.sub X.chart σ hs L)
      (T.valid.2 _ (hv.pull hs.tendsto_atTop))⟩
  mono := T.mono
  program L hv := by
    have h := Program.append hs (Program.sub X L {F} σ hs) (T.program _ (hv.pull hs.tendsto_atTop))
    exact h
public def extend {Y : Vertex K} {G M : Y.box.Scalar} (R : X.box.Change Y.box)
    (h : K.conditioned.records.Valid X.chart Y.chart R F)
    (hm : Y.chart.Monomial M) (hb : ∀ L : HitFloor, L.Moderate (Y.chart.values M))
    (he : (M*G) ∘ Y.box.slice =ᶠ[Y.box.slices] (F ∘ R.map) ∘ Y.box.slice)
    (hp : ∀ L : HitFloor, L.Visible (X.chart.values F) → Program K X L {F} Y {G} R.σ R.map)
    (T : Y.Result G) : X.Result F := by
  have ht {L : HitFloor} (hl : L.Visible (X.chart.values F)) :
      (L.pull R.inc.tendsto_atTop).Visible (Y.chart.values G) := by
    refine (hl.pull R.inc.tendsto_atTop).factor (hb _) ?_
    filter_upwards [R.hit,(tendsto_id.prodMk Y.box.hy).eventually he] with i hi he
    exact (congrArg F hi.symm).trans he.symm
  let S := T.R
  refine ⟨T.Y,R.compose S,⟨h.1.compose T.valid.1,fun L hl =>
    K.conditioned.records.compose _ _ _ _ _ _ (h.2 L hl) (T.valid.2 _ (ht hl))⟩,?_,
    fun L hl => by
      have h := Program.append R.inc (hp L hl) (T.program _ (ht hl))
      exact h⟩
  apply ((T.valid.1.pull hm).mul T.mono).congr
  filter_upwards [S.approach.eventually he,S.onSlice] with q he hs
  change M (S.map (T.Y.box.slice q)) * G (S.map (T.Y.box.slice q)) = F (R.map (S.map (T.Y.box.slice q)))
  rw [show S.map (T.Y.box.slice q) = _ from hs]
  exact he
public def normalize (H : X.chart.W.First F) (ha : 0 ≤ H.order) (T : X.Result (X.chart.W.normalize H.order F)) :
    X.Result F := by
  let a := H.order
  refine extend (Y := X) (Change.same X.box) (K.conditioned.records.valid_sub X.chart F id strictMono_id)
    ⟨a,X.chart.basic a⟩ (Records.monomial_moderate ha)
    (Eventually.of_forall fun _ => mul_div_cancel₀ _ (X.chart.W.pos _ _).ne') ?_ T
  intro L hl
  have hm : L.Visible (X.chart.values (X.chart.W.monomial a)) :=
    hl.factor (Floor.moderate_of_limit (H.limit.self_of_nhds.comp X.box.hits))
      (Eventually.of_forall fun _ => (div_mul_cancel₀ _ (X.chart.W.pos _ _).ne').symm)
  have hf : Calculated X.chart L {F} F := .input rfl
  exact Program.evaluate _ _ _ _ (by rintro _ rfl; exact hf.normalize ha hm)
end Result
end Hilbert16.Insertion.Vertex
end
end -- module Hilbert16.Insertion.ProgramResult
section -- module Hilbert16.Insertion.ProgramCentre
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box Flags
variable {K : GraphRules} (X : Vertex K) (F : X.box.Scalar) (A : X.box.Axis) (m : ℕ)
public structure Centre where
  field : F ∈ K.algebra X.chart
  C : A.Contacts F m
  H : StateGraph X.system A.rest
  good : K.good H
  base : H.c = X.graph.c
  agree : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ StateGraph.embed C
  pull : ∀ f ∈ K.algebra X.chart, f ∘ StateGraph.embed C ∈ K.algebra H.chart
theorem has_centre (hf : F ∈ K.algebra X.chart) (hc : Nonempty (A.Contacts F m)) :
    Nonempty (X.Centre F A m) := by
  obtain ⟨C⟩ := hc
  obtain ⟨H,h,hb,he,hp⟩ := K.lower X.graph X.good hf C
  exact ⟨hf,C,H,h,hb,he,hp⟩
namespace Centre
variable {X F A m} (S : X.Centre F A m)
public abbrev lower : Vertex K := of S.good
public abbrev site : Site X.chart F A m := ⟨S.C,_,S.H.W⟩
theorem placed : K.Placed S.site :=
  .intro X.graph X.good S.field S.C S.H S.good S.base S.agree S.pull
theorem mass : S.C.H ∈ K.algebra S.lower.chart := (K.mass Conditioned.records _ S.placed).1.mem
public def sub (σ : ℕ → ℕ) (hs : StrictMono σ) : (X.sub σ hs).Centre F (A.sub σ hs) m where
  field := by
    change F ∈ K.algebra (X.graph.sub σ hs).chart
    rw [(K.subseq X.graph X.good σ hs).2]
    exact S.field
  C := S.C
  H := S.H.sub σ hs
  good := (K.subseq S.H S.good σ hs).1
  base := S.base
  agree := S.agree
  pull := by
    change ∀ (f : X.box.Scalar), f ∈ K.algebra (X.graph.sub σ hs).chart →
      f ∘ StateGraph.embed S.C ∈ K.algebra (S.H.sub σ hs).chart
    rw [(K.subseq X.graph X.good σ hs).2,(K.subseq S.H S.good σ hs).2]
    exact S.pull
theorem site_sub (σ) (hs) : (S.sub σ hs).site = S.site.sub σ hs := rfl
public structure Image where
  result : S.lower.Result S.C.H
  lift : Axis.CentreImage S.C result.Y.box
  index : lift.σ = result.R.σ
  forward : lift.forward = result.R.map
  width : ∃ a, lift.width = result.Y.chart.W.monomial a
public def Image.data {S : X.Centre F A m} (I : S.Image) : K.conditioned.Image S.site :=
  ⟨I.result.Y.chart,I.result.R,I.result.valid,I.lift,I.index,I.forward,I.width⟩
theorem image (hv : ∃ L : HitFloor, L.Visible S.site.mass) (T : S.lower.Result S.C.H) : Nonempty S.Image := by
  obtain ⟨I,hi,hf,hw⟩ := Chart.image (C := S.C) (D := T.Y.chart) T.R T.mono
    (fun a _ => K.expanded Conditioned.records S.site S.placed hv T.Y.chart T.R T.valid a)
  exact ⟨T,I,hi,hf,hw⟩
end Centre
end Hilbert16.Insertion.Vertex
end
end -- module Hilbert16.Insertion.ProgramCentre
section -- module Hilbert16.Insertion.ThickCore
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
theorem Vanishes.iterated {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter X} {L : Floor l} {f : X → E}
    {k : ℕ} (h : Vanishes L id k f) : Tendsto (fun z => ‖iteratedFDeriv ℝ k f z‖) l (𝓝 0) := by
  induction k generalizing E with
  | zero => simpa only [norm_iteratedFDeriv_zero,comp_id,norm_zero] using h.small.null.norm
  | succ k ih => simpa only [norm_iteratedFDeriv_fderiv] using ih h.derivative
variable {α β : Type} {D : System α} {E : System β}
theorem System.thick_damped {v : Space D.f → ℝ} (hv : v ∈ D.W.forms)
    (ha : ∀ p, AnalyticAt ℝ v p) (y : Y D.f) (ht : Tendsto v (D.box.drift ×ˢ 𝓝 y) atTop) :
    Core (D.box.drift ×ˢ 𝓝 y) (Real.exp ∘ (-v)) := by
  refine ⟨Eventually.of_forall fun z => (ha z).neg.rexp,fun k => ?_⟩
  have he := D.damped (p := id) (D.thick_ordered y) tendsto_snd hv ht k
  exact ⟨1,he.iterated.eventually (eventually_le_nhds zero_lt_one)⟩
theorem System.thick_weight {a : Exponent (D.n+1)} (ha : 0 ≤ a) (y : Y D.f) :
    Core (D.box.drift ×ˢ 𝓝 y) (D.W.monomial a) := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,D.W.one]; exact Core.const 1
  have hm : D.W.charge a ∈ D.W.forms := D.W.forms.sum_mem fun i _ => D.W.forms.smul_mem _ (D.W.scale_mem i)
  refine D.thick_damped hm ?_ y (D.thickScales.charge_grows h y)
  intro z
  exact Finset.univ.analyticAt_sum fun i _ => ((D.spec i.rev).1 z).const_smul
theorem System.thick_grows {v : Space D.f → ℝ} (hv : v ∈ D.W.forms)
    (ht : Tendsto (v ∘ D.box.atHit) atTop atTop) (y : Y D.f) :
    Tendsto v (D.box.drift ×ˢ 𝓝 y) atTop := by
  rw [D.box.thick_at,tendsto_map'_iff]
  let q := Prod.map D.box.translate (@id (Y D.f))
  let U : D.Vicinity q ((atTop ×ˢ 𝓝 0) ×ˢ 𝓝 y) :=
    ⟨_,tendsto_fst.comp tendsto_fst,y,tendsto_snd,by
      simpa only [q,Prod.map_fst,Box.translate,comp_apply,add_sub_cancel_left] using
        (show Tendsto (fun p : (ℕ × X D.f) × Y D.f => p.1.2) ((atTop ×ˢ 𝓝 0) ×ˢ 𝓝 y) (𝓝 0) from
          tendsto_snd.comp tendsto_fst)⟩
  exact U.grows hv ht
theorem SlotTower.core {S : Slots D E} {U} (h : SlotTower S U) :
    ∀ u ∈ U, ∀ y, Core (E.box.drift ×ˢ 𝓝 y) u := by
  induction h with
  | empty => simp
  | @one α D B G L P =>
    rintro _ rfl y
    have ht := (P.T.grows ((time L).comp P.R.inc.tendsto_atTop) _).comp P.E.box.hits
    exact P.E.thick_damped P.T.log_form (P.T.add.log_spec P.E.M.valid).1 y
      (P.E.thick_grows P.T.log_form ht y)
  | @append α β γ D E F S T U V _ _ ih ik =>
    rintro _ (⟨u,hu,rfl⟩|hu) y
    · have ht := (continuous_fst.tendsto _).comp (T.split.continuous.tendsto y)
      exact Core.pre T.old (ih u hu _) ((T.drifts.comp tendsto_fst).prodMk (ht.comp tendsto_snd))
    exact ik _ hu y
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ThickCore
section -- module Hilbert16.Insertion.AmbientDiff
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination
variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable (A : X →L[ℝ] Y) (hA : Surjective A)
include hA
theorem surj_differentiable {u : Y → ℝ} {z : X} (h : DifferentiableAt ℝ (u ∘ A) z) :
    DifferentiableAt ℝ u (A z) := by
  obtain ⟨M,hM⟩ := A.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hA)
  let B := M.toContinuousLinearMap
  have hb (y) : A (B y) = y := DFunLike.congr_fun hM y
  let g := fun y => z + B (y - A z)
  have ht : g (A z) = z := by simp [g]
  have he : (u ∘ A) ∘ g = u := by
    funext y
    simp [g,hb]
  have ha : AnalyticAt ℝ g (A z) := analyticAt_const.add ((B.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  have hu : DifferentiableAt ℝ (u ∘ A) (g (A z)) := by rwa [ht]
  simpa only [he] using hu.comp _ ha.differentiableAt
theorem surj_diff (u : Y → ℝ) (v : X) :
    Scales.diff (u ∘ A) v = Scales.diff u (A v) ∘ A := by
  funext z
  unfold Scales.diff
  by_cases h : DifferentiableAt ℝ u (A z)
  · rw [fderiv_comp z h A.differentiableAt,A.fderiv]; rfl
  have hn : ¬ DifferentiableAt ℝ (u ∘ A) z := fun hc => h (surj_differentiable A hA hc)
  simp only [fderiv_zero_of_not_differentiableAt hn,comp_apply,fderiv_zero_of_not_differentiableAt h,zero_apply]
omit hA
theorem Addition.onto_first {α : Type} {f : Flags.Frame α} {g : Flags.Frame (α × ℝ)}
    (H : Addition f g) : Surjective H.first := by
  have hi : Injective H.oldX := fun i j he => Subtype.ext (lift.injective (congrArg Subtype.val he))
  intro u
  exact ⟨Function.extend H.oldX u 0,funext fun i => hi.extend_apply _ _ _⟩
theorem SlotTower.onto {α β : Type} {D : System α} {E : System β} {S : Slots D E} {U}
    (h : SlotTower S U) : Surjective S.first := by
  induction h with
  | empty => exact surjective_id
  | one P => exact P.T.add.onto_first
  | append _ _ ih ik => exact ih.comp ik
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.AmbientDiff
section -- module Hilbert16.Insertion.ChartTrace
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Cleared
open Elimination Box Flags
variable {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {D : Chart} {L : HitFloor} {R : Subring (X → ℝ)} {p : D.box.X × D.box.Y → X}
public def velocity (p : D.box.X × D.box.Y → X) (a : X →L[ℝ] ℝ) (v : D.box.X × D.box.Y) : D.Scalar :=
  fun z => a (fderiv ℝ p z v)
public structure ChartTrace (R : Subring (X → ℝ)) (D : Chart) (L : HitFloor)
    (p : D.box.X × D.box.Y → X) : Prop where
  analytic : ∀ᶠ z in D.box.nearby, AnalyticAt ℝ p z
  coordinates : ∀ a v, Cleared R L p (velocity p a v)
namespace ChartTrace
variable (h : ChartTrace R D L p)
include h
theorem model (hc : ∀ c, (fun _ => c) ∈ R)
    (ha : ∀ f ∈ R, ∀ᶠ z in D.box.nearby, AnalyticAt ℝ f (p z))
    (hd : ∀ f ∈ R, ∀ v, Scales.diff f v ∈ R) : Model R D L p := by
  refine ⟨hc,fun f hf => ((ha _ hf).and h.analytic).mono fun _ ht => ht.1.comp ht.2,?_⟩
  intro v f hf
  let b := Module.finBasis ℝ X
  let a := fun i => (b.coord i).toContinuousLinearMap
  let q := fun i => velocity p (a i) v * (Scales.diff f (b i) ∘ p)
  have hm : Cleared R L p (∑ i, q i) := (ring R L p).sum_mem fun i _ =>
    (h.coordinates _ _).mul (from_base (hd _ hf (b i)))
  refine hm.congr ?_
  filter_upwards [ha f hf,h.analytic] with z hz hu
  rw [Scales.diff,fderiv_comp z hz.differentiableAt hu.differentiableAt,ContinuousLinearMap.comp_apply,Finset.sum_apply]
  change (∑ i, b.repr (fderiv ℝ p z v) i • fderiv ℝ f (p z) (b i)) = _
  simp only [← map_smul,← map_sum,b.sum_repr]
omit h [FiniteDimensional ℝ X]
theorem initial (hc : ∀ c, (fun _ => c) ∈ R) (q : D.box.X × D.box.Y →L[ℝ] X) :
    ChartTrace R D L q := by
  refine ⟨Eventually.of_forall q.analyticAt,fun a v => ?_⟩
  refine (from_base (p := q) (hc (a (q v)))).congr (Eventually.of_forall fun z => ?_)
  simp [velocity]
end ChartTrace
end Hilbert16.Insertion.Cleared
end
end -- module Hilbert16.Insertion.ChartTrace
section -- module Hilbert16.Insertion.TraceRoot
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Cleared
open Elimination Box
variable {X : Type} {D : Chart} {L U : HitFloor} {R : Subring (X → ℝ)} {p : D.box.X × D.box.Y → X}
  {A : D.box.Axis} {t : A.rest.Scalar} {n : ℕ} (V : Scales A.rest n) {f : D.Scalar}
  (ht : A.RootGraph f t) (hd : Preserves R D ⟨A.rest,n,V⟩ L U p (A.plan t))
public def Ordinary (R : Subring (X → ℝ)) (D : Chart) (L : HitFloor) (p : D.box.X × D.box.Y → X) :=
  ∀ u : D.box.Y →L[ℝ] ℝ, Cleared R L p (u ∘ Prod.snd)
include ht hd
theorem Ordinary.root (h : Ordinary R D L p) (hc : ∀ c, (fun _ => c) ∈ R) :
    Ordinary R ⟨A.rest,n,V⟩ U (p ∘ A.plan t) ∧
      Cleared (D := ⟨A.rest,n,V⟩) R U (p ∘ A.plan t) t := by
  have hu (a : A.E × ℝ →L[ℝ] ℝ) :
      Cleared (D := ⟨A.rest,n,V⟩) R U (p ∘ A.plan t) (fun z => a (z.2,t z)) := by
    let b := a.comp A.e.symm.toContinuousLinearMap
    have hr := (h b).add (from_base (p := p) (hc (-b A.origin)))
    refine (hr.pull ht.nearby hd).congr (Eventually.of_forall fun z => ?_)
    change b (A.origin + A.e (z.2,t z)) + -(b A.origin) = _
    rw [map_add,add_comm (b A.origin),add_neg_cancel_right]
    exact congrArg a (A.e.symm_apply_apply _)
  exact ⟨fun u => hu (u.comp (ContinuousLinearMap.fst ℝ A.E ℝ)),hu (ContinuousLinearMap.snd ℝ A.E ℝ)⟩
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem ChartTrace.root (h : ChartTrace R D L p) (hm : Model R D L p) (ho : Ordinary R D L p)
    (hf : Cleared R L p f) : ChartTrace R ⟨A.rest,n,V⟩ U (p ∘ A.plan t) := by
  let E : Chart := ⟨A.rest,n,V⟩
  have he := hm.root V hf ht hd
  have hv := (ho.root V ht hd hm.constants).2
  have ha : ∀ᶠ z in A.rest.nearby, AnalyticAt ℝ (A.plan t) z :=
    eventually_bind.mpr (ht.plan_analytic.mono fun _ hz => hz.eventually_analyticAt)
  have hb := ht.nearby.eventually h.analytic
  refine ⟨(ha.and hb).mono (fun _ hz => hz.2.comp hz.1),fun a v => ?_⟩
  have hx := (h.coordinates a (A.flat v)).pull ht.nearby hd
  have hy := (h.coordinates a (0,A.dir)).pull ht.nearby hd
  refine (hx.add ((he.diff hv v).mul hy)).congr ?_
  filter_upwards [ht.near_analytic,ha,hb] with z hz ha hb
  rw [velocity,fderiv_comp z hb.differentiableAt ha.differentiableAt,ContinuousLinearMap.comp_apply,
    A.plan_diff hz.differentiableAt]
  simp only [map_add,map_smul,smul_eq_mul,Pi.add_apply,Pi.mul_apply,comp_apply,velocity]
end Hilbert16.Insertion.Cleared
end
end -- module Hilbert16.Insertion.TraceRoot
section -- module Hilbert16.Insertion.RawTerm
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
public inductive RawTerm (S : Set (X → ℝ)) : (X → ℝ) → Prop
  | input {f} (h : f ∈ S) : RawTerm S f
  | const (c : ℝ) : RawTerm S (fun _ => c)
  | add {f g} (h : RawTerm S f) (k : RawTerm S g) : RawTerm S (f+g)
  | neg {f} (h : RawTerm S f) : RawTerm S (-f)
  | mul {f g} (h : RawTerm S f) (k : RawTerm S g) : RawTerm S (f*g)
  | diff {f} (h : RawTerm S f) (v : X) : RawTerm S (Scales.diff f v)
namespace RawTerm
public def ring (S : Set (X → ℝ)) : Subring (X → ℝ) where
  carrier := {f | RawTerm S f}
  one_mem' := const 1
  zero_mem' := const 0
  add_mem' := add
  neg_mem' := neg
  mul_mem' := mul
variable {S : Set (X → ℝ)} {T : Set (Y → ℝ)} {f : X → ℝ} (h : RawTerm S f)
include h
theorem core {l : Filter X} (ha : ∀ f ∈ S, Core l f) : Core l f := by
  induction h with
  | input hf => exact ha _ hf
  | const c => exact Core.const c
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.map (-ContinuousLinearMap.id ℝ ℝ)
  | mul _ _ ih ik => exact ih.smul ik
  | diff _ v ih => exact ih.diff.map (ContinuousLinearMap.apply ℝ ℝ v)
variable [FiniteDimensional ℝ X]
theorem pre (q : Y →L[ℝ] X) (hq : Surjective q) (hs : ∀ f ∈ S, RawTerm T (f ∘ q)) : RawTerm T (f ∘ q) := by
  induction h with
  | input hf => exact hs _ hf
  | const c => exact const c
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.neg
  | mul _ _ ih ik => exact ih.mul ik
  | diff _ v ih =>
    obtain ⟨w,rfl⟩ := hq v
    rw [← surj_diff q hq]
    exact ih.diff _
theorem calculated {D : Chart} {L : HitFloor} {U : Set D.Scalar} (q : D.box.X × D.box.Y →L[ℝ] X)
    (hq : Surjective q) (hs : ∀ f ∈ S, Calculated D L U (f ∘ q)) : Calculated D L U (f ∘ q) := by
  induction h with
  | input hf => exact hs _ hf
  | const c => exact .constant c
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.neg
  | mul _ _ ih ik => exact ih.mul ik
  | diff _ v ih =>
    obtain ⟨w,rfl⟩ := hq v
    rw [← surj_diff q hq]
    exact ih.diff _
omit h
theorem model {D : Chart} {L : HitFloor} {p : D.box.X × D.box.Y → X}
    (ht : Cleared.ChartTrace (ring S) D L p) {l : Filter X} (hp : Tendsto p D.box.ranges l)
    (hi : ∀ f ∈ S, Core l f) : Cleared.Model (ring S) D L p := by
  refine ht.model (fun c => const c) ?_ (fun _ h v => diff h v)
  intro u hu
  apply eventually_bind.mpr
  filter_upwards [hp.eventually (core hu hi).analytic,ht.analytic.filter_mono D.box.ranges_le_nearby] with z hy hx
  exact hx.continuousAt.eventually hy.eventually_analyticAt
end RawTerm
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.RawTerm
section -- module Hilbert16.Insertion.Workspace
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {K : GraphRules} {α : Type} (B : Vertex K) (D : System α)
public structure Workspace where
  slots : Slots B.system D
  widths : Set (Space D.f → ℝ)
  tower : SlotTower slots widths
  P : Type
  [grp : NormedAddCommGroup P]
  [space : NormedSpace ℝ P]
  [dim : FiniteDimensional ℝ P]
public instance {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D) : NormedAddCommGroup W.P := W.grp
public instance {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D) : NormedSpace ℝ W.P := W.space
public instance {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D) : FiniteDimensional ℝ W.P := W.dim
namespace Workspace
variable {B D} (W : Workspace B D)
public abbrev Ord := B.box.Y × W.slots.V × W.P
public abbrev Inputs := X D.f × W.Ord
public def project := B.graph.free.symm.toContinuousLinearMap.comp W.slots.first
public def original : W.Inputs →L[ℝ] B.points := W.project.prodMap (ContinuousLinearMap.fst ℝ _ _)
public def state (q : W.Inputs) := W.slots.split.symm (B.graph.state (W.original q),q.2.2.1)
public def physical (q : W.Inputs) : Space D.f := (q.1,W.state q)
theorem square (q : W.Inputs) : W.slots.old (W.physical q) = B.graph.push (W.original q) :=
  Prod.ext (B.graph.free.apply_symm_apply _).symm (congrArg Prod.fst (W.slots.split.apply_symm_apply _))
public def free := D.box.drift ⊓ comap W.project B.box.free
public def ranges (c : W.slots.V × W.P) := W.free ×ˢ 𝓝 (B.box.b,c)
theorem goes (c) : Tendsto W.original (W.ranges c) B.box.ranges :=
  ((tendsto_comap.mono_left inf_le_right).comp tendsto_fst).prodMk ((continuous_fst.tendsto _).comp tendsto_snd)
public def base (c : W.slots.V × W.P) := W.slots.split.symm (B.graph.c,c.1)
theorem approach (c) : Tendsto W.physical (W.ranges c) (D.box.drift ×ˢ 𝓝 (W.base c)) :=
  (tendsto_fst.mono_right inf_le_left).prodMk ((W.slots.split.symm.continuous.tendsto _).comp
    ((B.graph.target.comp (W.goes c)).prodMk_nhds (((continuous_fst.comp continuous_snd).tendsto _).comp tendsto_snd)))
public def inputs (S : B.fields) : Set (W.Inputs → ℝ) :=
  pulled S W.original ∪ range (fun a : W.Ord →L[ℝ] ℝ => a ∘ Prod.snd) ∪
    pulled W.widths W.physical ∪ (fun a => D.W.monomial a ∘ W.physical) '' Ici 0
public abbrev ring (S : B.fields) := RawTerm.ring (W.inputs S)
theorem state_core (h : Core B.box.ranges B.graph.state) (c) : Core (W.ranges c) W.state := by
  let s : W.Inputs →L[ℝ] W.slots.V := (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hs : Tendsto s (W.ranges c) (𝓝 c.1) := ((continuous_fst.comp continuous_snd).tendsto _).comp tendsto_snd
  exact ((h.pre W.original (W.goes c)).pair (Core.clm s hs)).map W.slots.split.symm.toContinuousLinearMap
theorem along (h : Core B.box.ranges B.graph.state) (c) {u : Space D.f → ℝ}
    (hu : Core (D.box.drift ×ˢ 𝓝 (W.base c)) u) : Core (W.ranges c) (u ∘ W.physical) := by
  let A : W.Inputs →L[ℝ] Space D.f := (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let F := (ContinuousLinearMap.inr ℝ (X D.f) (Y D.f)) ∘ W.state
  have he : W.physical = fun q => A q + F q := funext fun q => Prod.ext (add_zero _).symm (zero_add _).symm
  have ht := W.approach c
  rw [he] at ht ⊢
  exact hu.along A ((W.state_core h c).map _) ht
theorem core {S : B.fields} (h : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
    (c) : ∀ f ∈ W.inputs S, Core (W.ranges c) f := by
  rintro f (((⟨u,hu,rfl⟩|⟨u,rfl⟩)|⟨u,hu,rfl⟩)|⟨a,ha,rfl⟩)
  · exact (hs _ hu).pre W.original (W.goes c)
  · let p := u.comp (ContinuousLinearMap.snd ℝ (X D.f) W.Ord)
    have hp : Tendsto p (W.ranges c) (𝓝 (u (B.box.b,c))) := (u.continuous.tendsto _).comp tendsto_snd
    exact Core.clm p hp
  · exact W.along h c (W.tower.core _ hu _)
  exact W.along h c (D.thick_weight ha _)
end Workspace
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Workspace
section -- module Hilbert16.Insertion.WorkspaceFibre
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
open Metric
theorem _root_.Hilbert16.Elimination.Box.drift_add (D : Box) :
    Tendsto (fun p : D.X × D.X => p.1 + p.2) (D.drift ×ˢ 𝓝 0) D.drift := by
  rw [show D.drift ×ˢ 𝓝 (0:D.X) = map (Prod.map D.translate id) ((atTop ×ˢ 𝓝 0) ×ˢ 𝓝 0) from prod_map_left _ _ _,
    tendsto_map'_iff]
  let l := ((atTop : Filter ℕ) ×ˢ 𝓝 (0:D.X)) ×ˢ 𝓝 (0:D.X)
  have ht : Tendsto (fun p : (ℕ × D.X) × D.X => p.1.2 + p.2) l (𝓝 0) := by
    simpa only [zero_add,comp_apply] using (tendsto_snd.comp tendsto_fst : Tendsto _ l (𝓝 (0:D.X))).add tendsto_snd
  refine ((tendsto_map (f := D.translate)).comp ((tendsto_fst.comp tendsto_fst).prodMk ht)).congr' ?_
  exact Eventually.of_forall fun _ => (add_assoc _ _ _).symm
namespace Workspace
variable {α : Type} {D : System α} (W : Workspace B D) {c : W.slots.V × W.P}
  {ι : Type} {l : Filter ι} {x h : ι → W.Inputs}
theorem displaced (hx : Tendsto x l (W.ranges c)) (hh : Tendsto h l (𝓝 0))
    (hz : ∀ᶠ i in l, W.original (h i) = 0) : Tendsto (fun i => x i + h i) l (W.ranges c) := by
  have hu := tendsto_fst.comp hx
  have ha := D.box.drift_add.comp ((hu.mono_right inf_le_left).prodMk hh.fst_nhds)
  have hb := tendsto_comap_iff.mp (hu.mono_right inf_le_right)
  have hd : Tendsto (fun i => (x i).1 + (h i).1) l W.free := by
    refine tendsto_inf.mpr ⟨ha,tendsto_comap_iff.mpr (hb.congr' ?_)⟩
    filter_upwards [hz] with i hi
    have he : W.project (h i).1 = 0 := congrArg Prod.fst hi
    exact (by rw [map_add,he,add_zero] : W.project (x i).1 = W.project ((x i).1 + (h i).1))
  have ht := (tendsto_snd.comp hx).add hh.snd_nhds
  rw [Prod.snd_zero,add_zero] at ht
  exact hd.prodMk ht
public def fibre (x : W.Inputs) (r : ℝ) := closedBall x r ∩ {y | W.original y = W.original x}
theorem convex (x : W.Inputs) (r : ℝ) : Convex ℝ (W.fibre x r) :=
  (convex_closedBall _ _).inter ((convex_singleton _).linear_preimage W.original.toLinearMap)
theorem reaches (hx : Tendsto x l (W.ranges c)) {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) :
    Tendsto Prod.snd (overFilter l (fun i => W.fibre (x i) (r i))) (W.ranges c) := by
  let d := fun q : ι × W.Inputs => q.2 - x q.1
  let s := fun i => W.fibre (x i) (r i)
  have hb : ∀ᶠ q in overFilter l s, q.2 ∈ s q.1 := over_iff.mpr (Eventually.of_forall fun _ _ h => h)
  have ht : Tendsto d (overFilter l s) (𝓝 0) := squeeze_zero_norm'
    (hb.mono fun _ h => by rw [show ‖d _‖ = _ from (dist_eq_norm _ _).symm]; exact h.1) (hr.comp (Reexpansion.base l s))
  have hz : ∀ᶠ q in overFilter l s, W.original (d q) = 0 :=
    hb.mono fun q h => by rw [show d q = _ - _ from rfl,map_sub,show W.original _ = _ from h.2,sub_self]
  exact (W.displaced (hx.comp (Reexpansion.base l s)) ht hz).congr' (Eventually.of_forall fun _ => add_sub_cancel _ _)
end Workspace
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.WorkspaceFibre
section -- module Hilbert16.Insertion.FibreNewton
noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Insertion.Workspace
open Elimination Box Reexpansion
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {f g : W.Inputs → E} {x : W.Inputs} {j : E →L[ℝ] W.Inputs}
public def vary (x : W.Inputs) (j : E →L[ℝ] W.Inputs) (y : E) := x + j y
omit [FiniteDimensional ℝ E] in
theorem varies {r : ℝ} {k : ℕ} (hr : 0 ≤ r) (hj : ‖j‖ * r^k ≤ 1) (hz : ∀ y, W.original (j y) = 0)
    {y : E} (hy : y ∈ closedBall 0 (r^(k+(k+1)))) : W.vary x j y ∈ W.fibre x (r^(k+1)) := by
  refine ⟨?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm,vary,add_sub_cancel_left]
    rw [mem_closedBall,dist_zero_right,pow_add] at hy
    exact (j.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_of_le_one_left (pow_nonneg hr _) hj))
  change W.original (x+j y) = _
  rw [map_add,hz,add_zero]
omit [FiniteDimensional ℝ E] in
theorem newton {r M : ℝ} {k : ℕ} (hr : 0 < r) (hp : 0 ≤ M) (ht : (1+M)*r ≤ 1/2)
    (hj : ‖j‖ * r^k ≤ 1) (hz : ∀ y, W.original (j y) = 0)
    (hv : (fderiv ℝ f x).comp j = ContinuousLinearMap.id ℝ E)
    (hd : ∀ y ∈ W.fibre x (r^(k+1)), DifferentiableAt ℝ (fderiv ℝ f) y ∧ ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M)
    (ha : ∀ y ∈ W.fibre x (r^(k+1)), DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y - fderiv ℝ f y‖ ≤ r^(k+1)) :
    Newton (g ∘ W.vary x j) (ContinuousLinearMap.id ℝ E) 0 (r^(k+(k+1))) := by
  have hx : x ∈ W.fibre x (r^(k+1)) := ⟨mem_closedBall_self (by positivity),rfl⟩
  have he y (hy : y ∈ closedBall 0 (r^(k+(k+1)))) : HasFDerivAt (g ∘ W.vary x j)
      ((fderiv ℝ g (W.vary x j y)).comp j) y :=
    (ha _ (W.varies hr.le hj hz hy)).1.hasFDerivAt.comp y (j.hasFDerivAt.const_add x)
  refine ⟨by positivity,injective_id,fun y hy => (he y hy).differentiableAt,fun y hy => ?_⟩
  let z := W.vary x j y
  have hu := W.varies (x := x) hr.le hj hz hy
  have hb := (W.convex x _).norm_image_sub_le_of_norm_fderiv_le (fun _ h => (hd _ h).1)
    (fun _ h => (hd _ h).2) hx hu
  have hs : ‖fderiv ℝ g z - fderiv ℝ f x‖ ≤ (1+M)*r^(k+1) := by
    rw [add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ f z) _).trans (add_le_add (ha _ hu).2 (hb.trans ?_))
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hu.1) hp
  rw [ContinuousLinearMap.id_comp,(he _ hy).fderiv,← hv,norm_sub_rev,← ContinuousLinearMap.sub_comp]
  calc
    _ ≤ ‖fderiv ℝ g z - fderiv ℝ f x‖ * ‖j‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1+M)*r^(k+1)*‖j‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ = (1+M)*r*(‖j‖*r^k) := by rw [pow_succ]; ring
    _ ≤ (1+M)*r := mul_le_of_le_one_right (by positivity) hj
    _ ≤ _ := ht
end Hilbert16.Insertion.Workspace
end
end -- module Hilbert16.Insertion.FibreNewton
section -- module Hilbert16.Insertion.FibreCorrect
noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Insertion.Workspace
open Elimination Box Reexpansion
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {c : W.slots.V × W.P} {ι : Type} {l : Filter ι} {f : W.Inputs → E} {L : Floor l}
  {x : ι → W.Inputs} {j : ι → E →L[ℝ] W.Inputs} {g : ι → W.Inputs → E}
public def tube (L : Floor l) (x : ι → W.Inputs) := fun i => W.fibre (x i) (L.r i)
public structure Approaches (L : Floor l) (x : ι → W.Inputs) (f : W.Inputs → E) (g : ι → W.Inputs → E) : Prop where
  diff : ∀ᶠ q in overFilter l (W.tube L x), DifferentiableAt ℝ (g q.1) q.2
  slope : (overFloor L (W.tube L x)).Negligible (fun q => fderiv ℝ (g q.1) q.2 - fderiv ℝ f q.2)
  residual : L.Negligible (fun i => g i (x i))
theorem correct (hf : Core (W.ranges c) f) (hx : Tendsto x l (W.ranges c)) (hj : L.Moderate j)
    (hj' : ∀ᶠ i in l, (∀ u, W.original (j i u) = 0) ∧ (fderiv ℝ f (x i)).comp (j i) = ContinuousLinearMap.id ℝ E)
    (hg : W.Approaches L x f g) :
    ∃ p : ι → W.Inputs, L.Negligible (fun i => p i - x i) ∧ ∀ᶠ i in l, W.original (p i) = W.original (x i) ∧ g i (p i) = 0 := by
  obtain ⟨k,hk⟩ := hj.coeff_one
  obtain ⟨M,hp,hb⟩ := hf.diff.slope.bound
  have ht := W.reaches hx L.zero
  have hm := over_iff.mp (ht.eventually (hf.diff.slope.diff.and hb))
  let G := fun i => g i ∘ W.vary (x i) (j i)
  let I := ContinuousLinearMap.id ℝ E
  have hu : Tendsto (fun i => (1+M)*L.r i) l (𝓝 0) := by simpa only [mul_zero] using L.zero.const_mul (1+M)
  have hn : ∀ᶠ i in l, Newton (G i) I 0 (L.r i ^ (k+(k+1))) := by
    filter_upwards [L.valid,hk,hj',hm,over_iff.mp (hg.diff.and (hg.slope (k+1))),
      hu.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2))] with i hr hk hj hb he ht
    have hs : W.fibre (x i) (L.r i^(k+1)) ⊆ W.tube L x i := by
      refine inter_subset_inter_left _ (closedBall_subset_closedBall ?_)
      simpa only [pow_one] using pow_le_pow_of_le_one hr.1.le hr.2 (show 1 ≤ k+1 by omega)
    exact W.newton hr.1 hp ht hk hj.1 hj.2 (fun _ hy => hb _ (hs hy)) (fun _ hy => he _ (hs hy))
  have he : L.Negligible (cost (fun _ => I) G (fun _ => 0) (fun _ => 0)) := by
    refine cost_bound (Floor.moderate_const I) (hg.residual.neg.congr (Eventually.of_forall fun _ => ?_))
    simp only [G,comp_apply,vary,map_zero,add_zero,zero_sub]
  obtain ⟨y,hy,he⟩ := Reexpansion.solve hn he
  simp only [sub_zero] at hy
  have hh : L.Negligible (fun i => j i (y i)) := hy.product hj
    (Eventually.of_forall fun i => ((j i).le_opNorm _).trans_eq (mul_comm _ _))
  refine ⟨fun i => W.vary (x i) (j i) (y i),hh.congr (Eventually.of_forall fun _ => (add_sub_cancel_left _ _).symm),?_⟩
  filter_upwards [he,hj'] with i hi hj
  refine ⟨?_,hi.2.1⟩
  rw [vary,map_add,hj.1,add_zero]
end Hilbert16.Insertion.Workspace
end
end -- module Hilbert16.Insertion.FibreCorrect
section -- module Hilbert16.Insertion.WorkspaceMap
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags
variable {K : GraphRules} {B : Vertex K} {α β : Type} {D : System α} {E : System β}
theorem Slots.nonneg_mono (T : Slots D E) {a : Exponent (D.n+1)} (ha : 0 ≤ a) :
    ∃ b : Exponent (E.n+1), 0 ≤ b ∧ D.W.monomial a ∘ T.old = E.W.monomial b := by
  rcases ha.eq_or_lt with rfl|ha
  · exact ⟨0,le_rfl,by rw [D.W.one,E.W.one]; rfl⟩
  obtain ⟨b,hb⟩ := T.mono a
  refine ⟨b,?_,hb⟩
  have ht : Tendsto (T.old ∘ E.box.atHit) atTop (D.box.drift ×ˢ 𝓝 (T.split E.box.b).1) :=
    (T.drifts.comp E.box.thick.hx).prodMk ((continuous_fst.tendsto _).comp ((T.split.continuous.tendsto _).comp E.box.hy))
  have hh : Tendsto ((D.W.monomial a ∘ T.old) ∘ E.box.atHit) atTop (𝓝 0) :=
    (D.thickScales.small ha _).comp ht
  rw [hb] at hh
  exact le_of_not_gt fun hn => not_tendsto_nhds_of_tendsto_atTop ((E.W.large hn _).comp E.box.hits) _ hh
namespace Workspace
variable (W : Workspace B D) (V : Workspace B E)
public structure Prefix where
  drop : V.Inputs →L[ℝ] W.Inputs
  onto : Surjective drop
  original : ∀ z, W.original (drop z) = V.original z
  ordinary : V.Ord →L[ℝ] W.Ord
  state : ∀ z, (drop z).2 = ordinary z.2
  ambient : Slots D E
  old : ∀ z, W.physical (drop z) = ambient.old (V.physical z)
  widths : ∀ u ∈ W.widths, u ∘ ambient.old ∈ V.widths
namespace Prefix
variable {W V} (h : W.Prefix V) (S : B.fields)
theorem pull {u : W.Inputs → ℝ} (hu : u ∈ W.inputs S) : u ∘ h.drop ∈ V.inputs S := by
  rcases hu with (((⟨f,hf,rfl⟩|⟨f,rfl⟩)|⟨f,hf,rfl⟩)|⟨a,ha,rfl⟩)
  · exact .inl (.inl (.inl ⟨f,hf,funext fun z => congrArg f (h.original z).symm⟩))
  · exact .inl (.inl (.inr ⟨f.comp h.ordinary,funext fun z => congrArg f (h.state z).symm⟩))
  · exact .inl (.inr ⟨_,h.widths _ hf,funext fun z => congrArg f (h.old z).symm⟩)
  obtain ⟨b,hb,he⟩ := h.ambient.nonneg_mono ha
  refine .inr ⟨b,hb,funext fun z => ?_⟩
  exact (congrFun he (V.physical z)).symm.trans (congrArg _ (h.old z).symm)
theorem raw {f : W.Inputs → ℝ} (hf : f ∈ W.ring S) : f ∘ h.drop ∈ V.ring S :=
  RawTerm.pre hf h.drop h.onto (fun _ h' => .input (h.pull S h'))
end Prefix
end Workspace
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.WorkspaceMap
section -- module Hilbert16.Insertion.WorkspaceAdd
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Workspace
open Elimination Flags
variable {K : GraphRules} {B : Vertex K} {α β : Type} {D : System α} {E : System β}
public abbrev start (B : Vertex K) : Workspace B B.system :=
  ⟨Slots.empty B.system,∅,.empty _,Fin 0 → ℝ⟩
variable (W : Workspace B D)
public abbrev parameter : Workspace B D := ⟨W.slots,W.widths,W.tower,W.P × ℝ⟩
public def paramOrd : W.parameter.Ord →L[ℝ] W.Ord :=
  (ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.fst ℝ _ _))
public def param : W.Prefix W.parameter where
  drop := (ContinuousLinearMap.id ℝ _).prodMap W.paramOrd
  onto := fun z => ⟨(z.1,z.2.1,z.2.2.1,z.2.2.2,0),rfl⟩
  original _ := rfl
  ordinary := W.paramOrd
  state _ := rfl
  ambient := Slots.empty D
  old _ := rfl
  widths _ h := h
variable {T : Slots D E} {U : Set (Space E.f → ℝ)} (h : SlotTower T U)
public abbrev widen : Workspace B E := ⟨W.slots.append T,T.extended W.widths U,W.tower.append h,W.P⟩
public def slotOrd : (W.widen h).Ord →L[ℝ] W.Ord :=
  (ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.fst ℝ _ _).prodMap (ContinuousLinearMap.id ℝ _))
public def slot : W.Prefix (W.widen h) where
  drop := T.first.prodMap (W.slotOrd h)
  onto z := by
    obtain ⟨x,hx⟩ := h.onto z.1
    exact ⟨(x,z.2.1,(z.2.2.1,0),z.2.2.2),Prod.ext hx rfl⟩
  original _ := rfl
  ordinary := W.slotOrd h
  state _ := rfl
  ambient := T
  old z := by
    let y := W.slots.split.symm (B.graph.state ((W.widen h).original z),z.2.2.1.1)
    exact Prod.ext rfl (congrArg Prod.fst (T.split.apply_symm_apply (y,z.2.2.1.2))).symm
  widths u hu := .inl ⟨u,hu,rfl⟩
end Hilbert16.Insertion.Workspace
end
end -- module Hilbert16.Insertion.WorkspaceAdd
section -- module Hilbert16.Insertion.View
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
public structure View (B : Vertex K) (S : B.fields) (X : Vertex K) (L : HitFloor) (U : X.fields) where
  W : Workspace B X.system
  p : X.points → W.Inputs
  c : W.slots.V × W.P
  goes : Tendsto p X.box.ranges (W.ranges c)
  agree : W.physical ∘ p =ᶠ[X.box.nearby] X.graph.push
  trace : Cleared.ChartTrace (W.ring S) X.chart L p
  recover : W.Ord →L[ℝ] X.box.Y
  offset : X.box.Y
  restored : ∀ z, recover (p z).2 + offset = z.2
  terms : ∀ f ∈ U, Cleared (D := X.chart) (W.ring S) L p f
namespace View
variable (v : View B S X L U)
theorem ordinary : Cleared.Ordinary (v.W.ring S) X.chart L v.p := by
  intro a
  have h : (a.comp v.recover) ∘ Prod.snd ∈ v.W.ring S :=
    RawTerm.input (.inl (.inl (.inr ⟨_,rfl⟩)))
  have ht := (Cleared.from_base (D := X.chart) (L := L) (p := v.p) h).add
    (Cleared.from_base (RawTerm.const (S := v.W.inputs S) (a v.offset)))
  exact ht.congr (Eventually.of_forall fun z => (map_add a _ _).symm.trans (congrArg a (v.restored z)))
theorem weights (a : Exponent X.chart.n) (ha : 0 ≤ a) :
    Cleared (D := X.chart) (v.W.ring S) L v.p (X.graph.W.monomial a) := by
  have h : X.system.W.monomial a ∘ v.W.physical ∈ v.W.ring S := RawTerm.input (.inr ⟨a,ha,rfl⟩)
  rw [X.graph.mono]
  exact (Cleared.from_base h).congr (v.agree.fun_comp _)
theorem width {u} (h : u ∈ v.W.widths) :
    Cleared (D := X.chart) (v.W.ring S) L v.p (u ∘ X.graph.push) := by
  have hu : u ∘ v.W.physical ∈ v.W.ring S := RawTerm.input (.inl (.inr ⟨u,h,rfl⟩))
  exact (Cleared.from_base hu).congr (v.agree.fun_comp u)
variable (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
include hb hs
theorem model : Cleared.Model (v.W.ring S) X.chart L v.p :=
  RawTerm.model v.trace v.goes (v.W.core hb hs v.c)
theorem clears {f} (hf : Calculated X.chart L U f) : Cleared (D := X.chart) (v.W.ring S) L v.p f :=
  hf.cleared (v.model hb hs) v.terms v.ordinary v.weights
public def evaluate {T} (ht : ∀ f ∈ T, Calculated X.chart L U f) : View B S X L T :=
  { v with terms := fun _ hf => v.clears hb hs (ht _ hf) }
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.View
section -- module Hilbert16.Insertion.VectorRecords
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {l : Filter V}
theorem Core.sum {I : Type} {u : I → V → E} {s : Finset I} (h : ∀ i ∈ s, Core l (u i)) :
    Core l (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Core.const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem Core.of_components {f : V → E} (h : ∀ a : E →L[ℝ] ℝ, Core l (a ∘ f)) : Core l f := by
  let b := Module.finBasis ℝ E
  have he : f = fun z => ∑ i, b.repr (f z) i • b i := funext fun _ => (b.sum_repr _).symm
  rw [he]
  exact sum fun i _ => (h (b.coord i).toContinuousLinearMap).smul (const (b i))
variable {D : Chart} {L : HitFloor} {R : Subring (V → ℝ)} {p : D.box.X × D.box.Y → V}
  {A : D.box.X × D.box.Y → E →L[ℝ] ℝ} {f : D.box.X × D.box.Y → E}
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem Cleared.contract (h : ∀ u, Cleared R L p (fun z => A z u))
    (hf : ∀ a : E →L[ℝ] ℝ, Cleared R L p (a ∘ f)) : Cleared R L p (fun z => A z (f z)) := by
  let b := Module.finBasis ℝ E
  let term := fun i z => (b.coord i) (f z) * A z (b i)
  have he : Cleared R L p (∑ i, term i) := (ring R L p).sum_mem fun i _ =>
    (hf (b.coord i).toContinuousLinearMap).mul (h (b i))
  refine he.congr (Eventually.of_forall fun z => ?_)
  rw [Finset.sum_apply]
  change (∑ i, b.repr (f z) i • A z (b i)) = _
  simp only [← map_smul,← map_sum,b.sum_repr]
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.VectorRecords
section -- module Hilbert16.Insertion.RawBound
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Floor
variable {ι : Type} {l : Filter ι} {L : Floor l} {E H : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup H]
theorem moderate_sum {I : Type} {s : Finset I} {u : I → ι → E} (h : ∀ j ∈ s, L.Moderate (u j)) :
    L.Moderate (fun i => ∑ j ∈ s, u j i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (moderate_const (D := L) (0:E))
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ H]
theorem moderate_coords {f : ι → E} (h : ∀ a : E →L[ℝ] ℝ, L.Moderate (a ∘ f)) : L.Moderate f := by
  let b := Module.finBasis ℝ E
  have he : f = fun z => ∑ i, b.repr (f z) i • b i := funext fun _ => (b.sum_repr _).symm
  rw [he]
  exact moderate_sum (fun i _ => (h (b.coord i).toContinuousLinearMap).scalar (moderate_const (b i)))
theorem moderate_operator {f : ι → E →L[ℝ] H} (h : ∀ v, L.Moderate (fun i => f i v)) : L.Moderate f := by
  let b := Module.finBasis ℝ E
  let a := fun i => ContinuousLinearMap.smulRightL ℝ E H (b.coord i).toContinuousLinearMap
  have he : f = fun z => ∑ i, a i (f z (b i)) := by
    funext z
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    change f z x = ∑ i, b.repr x i • f z (b i)
    simp only [← map_smul,← map_sum,b.sum_repr]
  rw [he]
  exact moderate_sum (fun i _ => (moderate_const (a i)).apply (h (b i)))
end Hilbert16.Elimination.Floor
namespace Hilbert16.Insertion.View
open Elimination Box
variable {K : GraphRules} {B X : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
  (v : View B S X L U) (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
include hb hs
theorem moderate {f} (h : Cleared (D := X.chart) (v.W.ring S) L v.p f) : L.Moderate (X.chart.values f) := by
  obtain ⟨a,ha,b,_,hd,he⟩ := h
  obtain ⟨C,hc⟩ := (RawTerm.core ha (v.W.core hb hs v.c)).value
  have hu : L.Moderate (a ∘ v.p ∘ X.box.atHit) := Floor.moderate_of_bounded ((v.goes.comp X.box.hits).eventually hc)
  refine (hu.mul hd.visible.inverse).congr ?_
  filter_upwards [X.box.hits.eventually (he.filter_mono X.box.ranges_le_nearby)] with i hi
  exact (div_eq_mul_inv _ _).symm.trans hi.symm
theorem moderateD : L.Moderate (fderiv ℝ v.p ∘ X.box.atHit) :=
  Floor.moderate_operator (fun d => Floor.moderate_coords (fun a => v.moderate hb hs (v.trace.coordinates a d)))
end Hilbert16.Insertion.View
end
end -- module Hilbert16.Insertion.RawBound
section -- module Hilbert16.Insertion.ViewStart
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (B)
public def includeStart : B.points →L[ℝ] (Workspace.start B).Inputs :=
  B.graph.free.toContinuousLinearMap.prodMap (ContinuousLinearMap.inl ℝ _ _)
theorem include_project (z) : (Workspace.start B).original (includeStart B z) = z :=
  Prod.ext (B.graph.free.symm_apply_apply _) rfl
public def start (S : B.fields) (L : HitFloor) : View B S B L S where
  W := Workspace.start B
  p := includeStart B
  c := 0
  goes := by
    have ht : Tendsto B.graph.free B.box.free (Workspace.start B).free :=
      tendsto_inf.mpr ⟨B.graph.inputs.mono_right B.system.box.thick.hx,
        tendsto_comap_iff.mpr (tendsto_id.congr' (Eventually.of_forall fun _ => (B.graph.free.symm_apply_apply _).symm))⟩
    exact (ht.comp tendsto_fst).prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)
  agree := Eventually.of_forall fun z => Prod.ext rfl (congrArg B.graph.state (include_project B z))
  trace := Cleared.ChartTrace.initial (fun c => RawTerm.const c) _
  recover := ContinuousLinearMap.fst ℝ _ _
  offset := 0
  restored _ := add_zero _
  terms f hf := by
    have hp : f ∘ (Workspace.start B).original ∈ (Workspace.start B).ring S :=
      RawTerm.input (.inl (.inl (.inl ⟨f,hf,rfl⟩)))
    exact (Cleared.from_base hp).congr (Eventually.of_forall fun z => congrArg f (include_project B z))
variable {B} (v : View B S X L U)
public def address := v.W.original ∘ v.p
theorem start_address : (start B S L).address = id := funext (include_project B)
public def sub (σ : ℕ → ℕ) (hs : StrictMono σ) : View B S (X.sub σ hs) (L.pull hs.tendsto_atTop) U := by
  have hr := (Program.sub X L U σ hs).reads
  have hu {f} (hf : Cleared (D := X.chart) (v.W.ring S) L v.p f) :
      Cleared (D := (X.sub σ hs).chart) (v.W.ring S) (L.pull hs.tendsto_atTop) v.p f :=
    hf.pull hr.nearby (hr.preserves (L.pull hs.tendsto_atTop).visible_r)
  exact ⟨v.W,v.p,v.c,v.goes,v.agree,⟨v.trace.analytic,fun a u => hu (v.trace.coordinates a u)⟩,
    v.recover,v.offset,v.restored,fun f hf => hu (v.terms f hf)⟩
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ViewStart
section -- module Hilbert16.Insertion.ViewExtend
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U) {σ : ℕ → ℕ} {q : Y.points →L[ℝ] X.points}
  (hr : ReadsDivisors X.chart Y.chart q σ) {W : Workspace B Y.system}
  (h : v.W.Prefix W) {p : Y.points → W.Inputs}
  (hp : h.drop ∘ p =ᶠ[Y.box.nearby] v.p ∘ q)
include hr h hp
theorem carry {f} (hf : Cleared (D := X.chart) (v.W.ring S) L v.p f) :
    Cleared (D := Y.chart) (W.ring S) (L.pull hr.inc.tendsto_atTop) p (f ∘ q) := by
  obtain ⟨a,ha,b,hb,hd,he⟩ := hf
  refine ⟨_,h.raw S ha,_,h.raw S hb,?_,?_⟩
  · exact (hr.pull hd (L.pull hr.inc.tendsto_atTop).visible_r).congr (hp.symm.fun_comp b)
  exact EventuallyEq.trans (hr.nearby.eventually he) (hp.symm.fun_comp (a/b))
omit hr
theorem next_address : W.original ∘ p =ᶠ[Y.box.nearby] v.address ∘ q :=
  hp.mono fun _ he => (h.original _).symm.trans (congrArg v.W.original he)
include hr
theorem carry_trace (g : Y.points × v.W.Inputs →L[ℝ] W.Inputs) (he : p = fun z => g (z,v.p (q z))) :
    Cleared.ChartTrace (W.ring S) Y.chart (L.pull hr.inc.tendsto_atTop) p := by
  have ht := hr.nearby.eventually v.trace.analytic
  refine ⟨?_,fun a u => ?_⟩
  · rw [he]
    exact ht.mono fun z hz => (g.analyticAt _).comp (analyticAt_id.prod (hz.comp (q.analyticAt _)))
  let t := a.comp g
  let b := t.comp (ContinuousLinearMap.inr ℝ Y.points v.W.Inputs)
  have hx := v.carry hr h hp (v.trace.coordinates b (q u))
  have hc : Cleared (D := Y.chart) (W.ring S) (L.pull hr.inc.tendsto_atTop) p (fun _ => t (u,0)) :=
    Cleared.from_base (R := W.ring S) (D := Y.chart) (L := L.pull hr.inc.tendsto_atTop) (p := p) (RawTerm.const (t (u,0)))
  refine (hc.add hx).congr ?_
  filter_upwards [ht] with z hz
  have hd := g.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk (hz.differentiableAt.hasFDerivAt.comp z q.hasFDerivAt))
  have hu : fderiv ℝ p z u = g (u,fderiv ℝ v.p (q z) (q u)) := by
    rw [he]
    exact congrArg (fun d : Y.points →L[ℝ] W.Inputs => d u) hd.fderiv
  change t (u,0) + t (0,fderiv ℝ v.p (q z) (q u)) = a (fderiv ℝ p z u)
  rw [hu,← map_add,Prod.mk_add_mk,add_zero,zero_add]
  rfl
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ViewExtend
section -- module Hilbert16.Insertion.ViewParam
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U) (P : Parameter) (hP : K.good (P.graph X.graph))
public def paramInputs : ((Vertex.of hP).points × v.W.Inputs) →L[ℝ] v.W.parameter.Inputs :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,z.1.2.2)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
public def paramP (z : (Vertex.of hP).points) := v.paramInputs P hP (z,v.p (P.old X.box z))
public def parameter : View B S (Vertex.of hP) (L.pull P.inc.tendsto_atTop) (pulled U (P.old X.box)) where
  W := v.W.parameter
  p := v.paramP P hP
  c := (v.c.1,v.c.2,P.c)
  goes := by
    have ht := v.goes.comp (P.goes X.box)
    have ho := tendsto_snd.comp ht
    have hf := (continuous_snd.tendsto _).comp ho
    exact (tendsto_fst.comp ht).prodMk (((continuous_fst.tendsto _).comp ho).prodMk_nhds
      (((continuous_fst.tendsto _).comp hf).prodMk_nhds (((continuous_snd.tendsto _).comp hf).prodMk_nhds (P.values X.box))))
  agree := (Program.param X L U P hP).reads.nearby.eventually v.agree
  trace := v.carry_trace (Program.param X L U P hP).reads v.W.param .rfl (v.paramInputs P hP) rfl
  recover := (v.recover.comp v.W.paramOrd).prod
    (LinearMap.toContinuousLinearMap
      { toFun := fun z : v.W.parameter.Ord => z.2.2.2, map_add' _ _ := rfl, map_smul' _ _ := rfl })
  offset := (v.offset,0)
  restored z := Prod.ext (v.restored (P.old X.box z)) (add_zero _)
  terms := by
    rintro _ ⟨f,hf,rfl⟩
    exact v.carry (Program.param X L U P hP).reads v.W.param .rfl (v.terms f hf)
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ViewParam
section -- module Hilbert16.Insertion.ViewRoot
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U)
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
  {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
  (ht : A.RootGraph F t) {H : StateGraph X.system A.rest} (hh : K.good H)
  (he : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ A.plan t)
public def restrict (hf : Cleared (D := X.chart) (v.W.ring S) L v.p F)
    (hd : Cleared.Preserves (v.W.ring S) X.chart H.chart L L v.p (A.plan t))
    {T : (Vertex.of hh).fields}
    (hT : ∀ f ∈ T, Cleared (D := H.chart) (v.W.ring S) L (v.p ∘ A.plan t) f) :
    View B S (Vertex.of hh) L T where
  W := v.W
  p := v.p ∘ A.plan t
  c := v.c
  goes := v.goes.comp ht.plan_goes
  agree := EventuallyEq.trans (ht.nearby.eventually v.agree) he.symm
  trace := v.trace.root H.W ht hd (v.model hb hs) v.ordinary hf
  recover := ((ContinuousLinearMap.fst ℝ A.E ℝ).comp A.e.symm.toContinuousLinearMap).comp v.recover
  offset := (A.e.symm (v.offset - A.origin)).1
  restored z := by
    let a := (ContinuousLinearMap.fst ℝ A.E ℝ).comp A.e.symm.toContinuousLinearMap
    change a (v.recover (v.p (A.plan t z)).2) + a (v.offset - A.origin) = z.2
    rw [← map_add,← add_sub_assoc,v.restored]
    change a (A.origin + A.e (z.2,t z) - A.origin) = _
    rw [add_sub_cancel_left]
    exact congrArg Prod.fst (A.e.symm_apply_apply _)
  terms := hT
public def root (hf : Calculated X.chart L U F)
    (hr : ReadsDivisors X.chart H.chart (A.plan t) id) :
    View B S (Vertex.of hh) L (pulled U (A.plan t)) := by
  have hd := hr.preserves (R := v.W.ring S) (L := L) (p := v.p) L.visible_r
  refine v.restrict hb hs ht hh he (v.clears hb hs hf) hd ?_
  rintro _ ⟨u,hu,rfl⟩
  exact (v.terms _ hu).pull hr.nearby hd
public def centre {m : ℕ} (T : X.Centre F A m) (hw : K.WidthRules)
    (hf : Cleared (D := X.chart) (v.W.ring S) L v.p F)
    {N : ℝ} (hm : ∀ᶠ i in atTop, |T.site.w i| ≤ N * L.r i) :
    View B S T.lower L {T.C.H} := by
  have h : K.Signed X.chart F := .intro X.graph X.good T.field
  have hd := Cleared.preserves_centre (p := v.p) (R := v.W.ring S) T.C hw X.good h hm T.agree
  have H := v.model hb hs
  refine v.restrict hb hs (A.root_contact T.C) T.good T.agree (H.jet hf (m-1) A.dir) hd ?_
  rintro _ rfl
  exact (H.centre T.C hw X.good h hm T.agree hf).2
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ViewRoot
section -- module Hilbert16.Insertion.ViewSlot
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U) {J : HitFloor} (P : GraphLift X.graph (clock J))
  (hP : K.good P.graph) (hv : (L.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth))
public abbrev slotW := v.W.widen (SlotTower.one P)
public def slotInputs : ((Vertex.of hP).points × v.W.Inputs) →L[ℝ] (v.slotW P).Inputs :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (z.1.1,z.2.2.1,(z.2.2.2.1,z.1.2.2),z.2.2.2.2)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
public def slotP (z : (Vertex.of hP).points) := v.slotInputs P hP (z,v.p (P.old z))
include hv
theorem slot_drop : (v.W.slot (.one P)).drop ∘ v.slotP P hP =ᶠ[P.box.nearby] v.p ∘ P.old := by
  filter_upwards [(Program.slot X L U P hP hv).reads.nearby.eventually v.agree] with z hz
  exact Prod.ext ((congrArg Prod.fst (P.square z)).trans (congrArg Prod.fst hz).symm) rfl
theorem slot_agree : (v.slotW P).physical ∘ v.slotP P hP =ᶠ[P.box.nearby] P.graph.push := by
  have h := (Program.slot X L U P hP hv).reads.nearby.eventually v.agree
  filter_upwards [h,v.slot_drop P hP hv] with z hz he
  refine Prod.ext rfl ?_
  change P.T.add.fill (v.W.state ((v.W.slot (.one P)).drop (v.slotP P hP z)),z.2.2) = P.T.add.fill (X.graph.state (P.old z),z.2.2)
  exact congrArg (fun y => P.T.add.fill (y,z.2.2)) ((congrArg v.W.state he).trans (congrArg Prod.snd hz))
theorem slot_goes : Tendsto (v.slotP P hP) P.box.ranges ((v.slotW P).ranges ((v.c.1,P.box.b.2),v.c.2)) := by
  have ht := v.goes.comp P.goes
  have ho := tendsto_snd.comp ht
  have hf := (continuous_snd.tendsto _).comp ho
  have he := v.next_address (Y := Vertex.of hP) (v.W.slot (.one P)) (v.slot_drop P hP hv)
  have hx : Tendsto (fun z : (Vertex.of hP).points => z.1) P.box.ranges (v.slotW P).free := by
    refine tendsto_inf.mpr ⟨tendsto_fst.mono_right P.E.box.thick.hx,tendsto_comap_iff.mpr ?_⟩
    exact (tendsto_fst.comp ((v.W.goes v.c).comp ht)).congr'
      ((he.symm.fun_comp Prod.fst).filter_mono P.box.ranges_le_nearby)
  have hs : Tendsto (fun z : (Vertex.of hP).points => z.2.2) P.box.ranges (𝓝 P.box.b.2) :=
    (continuous_snd.tendsto _).comp tendsto_snd
  exact hx.prodMk (((continuous_fst.tendsto _).comp ho).prodMk_nhds
    ((((continuous_fst.tendsto _).comp hf).prodMk_nhds hs).prodMk_nhds ((continuous_snd.tendsto _).comp hf)))
public def slot : View B S (Vertex.of hP) (L.pull P.inc.tendsto_atTop) (insert P.liftWidth (pulled U P.old)) where
  W := v.slotW P
  p := v.slotP P hP
  c := ((v.c.1,P.box.b.2),v.c.2)
  goes := v.slot_goes P hP hv
  agree := v.slot_agree P hP hv
  trace := v.carry_trace (Program.slot X L U P hP hv).reads (v.W.slot (.one P))
    (v.slot_drop P hP hv) (v.slotInputs P hP) rfl
  recover := (v.recover.comp (v.W.slotOrd (.one P))).prod
    (LinearMap.toContinuousLinearMap
      { toFun := fun z : (v.slotW P).Ord => z.2.1.2, map_add' _ _ := rfl, map_smul' _ _ := rfl })
  offset := (v.offset,0)
  restored z := Prod.ext (v.restored (P.old z)) (add_zero _)
  terms := by
    rintro _ (rfl|⟨f,hf,rfl⟩)
    · have hu : P.T.width ∘ (v.slotW P).physical ∈ (v.slotW P).ring S :=
        RawTerm.input (.inl (.inr ⟨P.T.width,.inr rfl,rfl⟩))
      exact (Cleared.from_base hu).congr ((v.slot_agree P hP hv).fun_comp P.T.width)
    exact v.carry (Program.slot X L U P hP hv).reads (v.W.slot (.one P)) (v.slot_drop P hP hv) (v.terms f hf)
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ViewSlot
section -- module Hilbert16.Insertion.ViewWalk
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (B S) (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
public inductive Walk (B : Vertex K) (S : B.fields) (hb : Core B.box.ranges B.graph.state)
    (hs : ∀ f ∈ S, Core B.box.ranges f) : {X : Vertex K} → {L : HitFloor} → {U : X.fields} → View B S X L U →
    {Y : Vertex K} → {J : HitFloor} → {T : Y.fields} → View B S Y J T →
    (ℕ → ℕ) → (Y.points → X.points) → Prop
  | same {X : Vertex K} {L : HitFloor} {U : X.fields} (v : View B S X L U) {T}
      (h : ∀ f ∈ T, Cleared (D := X.chart) (v.W.ring S) L v.p f) :
      Walk B S hb hs v {v with terms := h} id id
  | sub {X : Vertex K} {L : HitFloor} {U : X.fields} (v : View B S X L U) (σ) (hi : StrictMono σ) : Walk B S hb hs v (v.sub σ hi) σ id
  | param {X : Vertex K} {L : HitFloor} {U : X.fields} (v : View B S X L U) (P : Parameter) (hP) :
      Walk B S hb hs v (v.parameter P hP) P.σ (P.old X.box)
  | slot {X : Vertex K} {L : HitFloor} {U : X.fields} (v : View B S X L U) {J} (P : GraphLift X.graph (clock J)) (hP) (hv) :
      Walk B S hb hs v (v.slot P hP hv) P.σ P.old
  | solve {X : Vertex K} {L : HitFloor} {U : X.fields} (v : View B S X L U) {A : X.box.Axis} {f : X.box.Scalar} {t : A.rest.Scalar}
      (ht : A.RootGraph f t) {H : StateGraph X.system A.rest} (hh : K.good H) (he) (hf) (hd)
      {T : (Vertex.of hh).fields} (hT) :
      Walk B S hb hs v (v.restrict hb hs ht hh he hf hd (T := T) hT) id (A.plan t)
  | append {X Y Z : Vertex K} {L J N : HitFloor} {U : X.fields} {T : Y.fields} {R : Z.fields} {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N R}
      {σ τ g p} (h : Walk B S hb hs u v σ g) (k : Walk B S hb hs v w τ p) : Walk B S hb hs u w (σ ∘ τ) (g ∘ p)
  | germ {X Y : Vertex K} {L J : HitFloor} {U : X.fields} {T : Y.fields} {u : View B S X L U} {v : View B S Y J T} {σ g p}
      (h : Walk B S hb hs u v σ g) (he : g =ᶠ[Y.box.nearby] p) : Walk B S hb hs u v σ p
variable {B S hb hs} {σ : ℕ → ℕ} {T : Y.fields} {J : HitFloor} {g : Y.points → X.points}
  {u : View B S X L U} {v : View B S Y J T}
theorem Walk.projects (h : Walk B S hb hs u v σ g) :
    Tendsto g Y.box.nearby X.box.nearby ∧ v.address =ᶠ[Y.box.nearby] u.address ∘ g := by
  induction h with
  | same => exact ⟨tendsto_id,.rfl⟩
  | sub => exact ⟨tendsto_id,.rfl⟩
  | @param X L U v P hp => exact ⟨(Program.param X L U P hp).reads.nearby,.rfl⟩
  | @slot X L U v J P hp hv =>
    exact ⟨(Program.slot X L U P hp hv).reads.nearby,
      v.next_address (Y := Vertex.of hp) (v.W.slot (.one P)) (v.slot_drop P hp hv)⟩
  | solve v ht => exact ⟨ht.nearby,.rfl⟩
  | append _ _ ih ik => exact ⟨ih.1.comp ik.1,ik.2.trans (ik.1.eventually ih.2)⟩
  | germ _ he ih => exact ⟨ih.1.congr' he,ih.2.trans (he.fun_comp _)⟩
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ViewWalk
section -- module Hilbert16.Insertion.ProgramView
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
variable {T : Y.fields} {σ : ℕ → ℕ} {g : Y.points → X.points}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
theorem Program.walk (hp : Program K X L U Y T σ g) (v : View B S X L U) :
    ∃ w : View B S Y (L.pull hp.reads.inc.tendsto_atTop) T, View.Walk B S hb hs v w σ g := by
  induction hp with
  | evaluate _ _ _ _ h => exact ⟨v.evaluate hb hs h,.same _ _⟩
  | sub _ _ _ σ hi => exact ⟨v.sub σ hi,.sub _ _ _⟩
  | param _ _ _ P hP => exact ⟨v.parameter P hP,.param _ _ _⟩
  | slot _ _ _ P hP hv => exact ⟨v.slot P hP hv,.slot _ _ _ _⟩
  | root X L U hf ht hit hh he pull =>
    have hr := (Program.root X L U hf ht hit hh he pull).reads
    exact ⟨v.root hb hs ht hh he hf hr,.solve v ht hh he (v.clears hb hs hf) (hr.preserves L.visible_r) _⟩
  | append _ _ _ ih ik =>
    obtain ⟨w,hw⟩ := ih v
    obtain ⟨z,hz⟩ := ik w
    exact ⟨z,hw.append hz⟩
  | germ _ he ih =>
    obtain ⟨w,hw⟩ := ih v
    exact ⟨w,hw.germ he⟩
theorem Program.view {g : Y.points → B.points} (hp : Program K B L S Y T σ g) :
    ∃ w : View B S Y (L.pull hp.reads.inc.tendsto_atTop) T,
      View.Walk B S hb hs (View.start B S L) w σ g ∧ w.address =ᶠ[Y.box.nearby] g := by
  obtain ⟨w,hw⟩ := hp.walk hb hs (View.start B S L)
  exact ⟨w,hw,by simpa only [View.start_address,id_comp] using hw.projects.2⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ProgramView
section -- module Hilbert16.Insertion.WorkspaceAppend
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace Workspace.Prefix
variable {α β γ : Type} {D : System α} {E : System β} {F : System γ}
  {u : Workspace B D} {v : Workspace B E} {w : Workspace B F}
public def same (u : Workspace B D) : u.Prefix u where
  drop := ContinuousLinearMap.id ℝ _
  onto := surjective_id
  original _ := rfl
  ordinary := ContinuousLinearMap.id ℝ _
  state _ := rfl
  ambient := Slots.empty D
  old _ := rfl
  widths _ h := h
public def append (h : u.Prefix v) (k : v.Prefix w) : u.Prefix w where
  drop := h.drop.comp k.drop
  onto := h.onto.comp k.onto
  original z := (h.original _).trans (k.original z)
  ordinary := h.ordinary.comp k.ordinary
  state z := (h.state _).trans (congrArg h.ordinary (k.state z))
  ambient := h.ambient.append k.ambient
  old z := (h.old _).trans (congrArg h.ambient.old (k.old z))
  widths f hf := k.widths _ (h.widths f hf)
end Workspace.Prefix
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.WorkspaceAppend
section -- module Hilbert16.Insertion.WalkProject
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}
public structure Project (u : View B S X L U) (v : View B S Y J T) (g : Y.points → X.points) where
  proj : u.W.Prefix v.W
  near : Tendsto g Y.box.nearby X.box.nearby
  square : proj.drop ∘ v.p =ᶠ[Y.box.nearby] u.p ∘ g
  keep : Cleared.Preserves (u.W.ring S) X.chart Y.chart L J u.p g
namespace Project
variable (h : Project u v g)
theorem divisor {f : u.W.Inputs → ℝ} (hf : f ∈ u.W.ring S) (hd : Divisor X.chart L (f ∘ u.p)) :
    Divisor Y.chart J ((f ∘ h.proj.drop) ∘ v.p) :=
  (h.keep _ hf hd).congr (h.square.symm.fun_comp f)
include h in
theorem clears {f} (hf : Cleared (D := X.chart) (u.W.ring S) L u.p f) :
    Cleared (D := Y.chart) (v.W.ring S) J v.p (f ∘ g) := by
  obtain ⟨a,ha,b,hb,hd,he⟩ := hf
  exact ⟨_,h.proj.raw S ha,_,h.proj.raw S hb,h.divisor hb hd,
    EventuallyEq.trans (h.near.eventually he) (h.square.symm.fun_comp (a/b))⟩
public def append (k : Project v w q) : Project u w (g ∘ q) where
  proj := h.proj.append k.proj
  near := h.near.comp k.near
  square := (k.square.fun_comp h.proj.drop).trans (k.near.eventually h.square)
  keep f hf hd := (k.keep _ (h.proj.raw S hf) (h.divisor hf hd)).congr (k.near.eventually (h.square.fun_comp f))
public def germ {p} (he : g =ᶠ[Y.box.nearby] p) : Project u v p :=
  ⟨h.proj,h.near.congr' he,h.square.trans (he.fun_comp u.p),
    fun f hf hd => (h.keep f hf hd).congr (he.fun_comp (f ∘ u.p))⟩
end Project
theorem Walk.project (h : Walk B S hb hs u v σ g) : Nonempty (Project u v g) := by
  induction h with
  | same v => exact ⟨.same v.W,tendsto_id,.rfl,fun _ _ h => h⟩
  | @sub X L U v σ hi =>
    have hr := (Program.sub X L U σ hi).reads
    exact ⟨.same v.W,hr.nearby,.rfl,hr.preserves (L.pull hi.tendsto_atTop).visible_r⟩
  | @param X L U v P hp =>
    have hr := (Program.param X L U P hp).reads
    exact ⟨v.W.param,hr.nearby,.rfl,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  | @slot X L U v J P hp hv =>
    have hr := (Program.slot X L U P hp hv).reads
    exact ⟨v.W.slot (.one P),hr.nearby,v.slot_drop P hp hv,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  | solve v ht _ _ _ hd => exact ⟨.same v.W,ht.nearby,.rfl,hd⟩
  | append _ _ ih ik => exact ⟨ih.some.append ik.some⟩
  | germ _ he ih => exact ⟨ih.some.germ he⟩
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.WalkProject
section -- module Hilbert16.Insertion.Surface
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U)
public structure Surface where
  E : Type
  [grp : NormedAddCommGroup E]
  [sp : NormedSpace ℝ E]
  [fin : FiniteDimensional ℝ E]
  dim : Module.finrank ℝ v.W.Ord = Module.finrank ℝ X.box.Y + Module.finrank ℝ E
  F : v.W.Inputs → E
  raw : ∀ a : E →L[ℝ] ℝ, a ∘ F ∈ v.W.ring S
  core : Core (v.W.ranges v.c) F
  zero : F ∘ v.p =ᶠ[X.box.nearby] 0
  J : X.points → E →L[ℝ] v.W.Ord
  tangent : ∀ᶠ z in X.box.ranges, ∀ e, v.recover (J z e) = 0 ∧ fderiv ℝ F (v.p z) (0,J z e) = e
  cleared : ∀ (a : v.W.Ord →L[ℝ] ℝ) e, Cleared (D := X.chart) (v.W.ring S) L v.p (fun z => a (J z e))
public instance (s : v.Surface) : NormedAddCommGroup s.E := s.grp
public instance (s : v.Surface) : NormedSpace ℝ s.E := s.sp
public instance (s : v.Surface) : FiniteDimensional ℝ s.E := s.fin
public def ordinaryD (z : X.points) : X.points →L[ℝ] v.W.Ord :=
  (ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ v.p z)
theorem tangent : ∀ᶠ z in X.box.ranges, ∀ u : X.points,
    (fderiv ℝ v.p z u).1 = X.graph.free u.1 ∧ v.recover (v.ordinaryD z u) = u.2 := by
  let a := ContinuousLinearMap.fst ℝ (Insertion.X X.system.f) v.W.Ord
  let b := v.recover.comp (ContinuousLinearMap.snd ℝ (Insertion.X X.system.f) v.W.Ord)
  let d := X.graph.free.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ X.box.X X.box.Y)
  have hr : (fun z => b (v.p z) + v.offset) = Prod.snd := funext v.restored
  have ho : a ∘ v.p =ᶠ[X.box.nearby] d := v.agree.fun_comp Prod.fst
  filter_upwards [eventually_bind.mp ho,v.trace.analytic.filter_mono X.box.ranges_le_nearby] with z hz hp u
  have ha := (a.hasFDerivAt.comp z hp.differentiableAt.hasFDerivAt).fderiv
  rw [EventuallyEq.fderiv_eq hz,d.fderiv] at ha
  have hb := ((b.hasFDerivAt.comp z hp.differentiableAt.hasFDerivAt).add_const v.offset).fderiv
  change fderiv ℝ (fun z => b (v.p z) + v.offset) z = _ at hb
  rw [hr,fderiv_snd] at hb
  exact ⟨congrArg (fun q : X.points →L[ℝ] _ => q u) ha.symm,congrArg (fun q : X.points →L[ℝ] _ => q u) hb.symm⟩
theorem ordinary_cleared (a : v.W.Ord →L[ℝ] ℝ) (u : X.points) :
    Cleared (D := X.chart) (v.W.ring S) L v.p (fun z => a (v.ordinaryD z u)) :=
  v.trace.coordinates (a.comp (ContinuousLinearMap.snd ℝ _ _)) u
variable {v} (s : v.Surface)
theorem Surface.flat : ∀ᶠ z in X.box.ranges, ∀ u, fderiv ℝ s.F (v.p z) (fderiv ℝ v.p z u) = 0 := by
  filter_upwards [eventually_bind.mp s.zero,v.trace.analytic.filter_mono X.box.ranges_le_nearby,
    v.goes.eventually s.core.analytic] with z he ha hb u
  have ht := fderiv_comp z hb.differentiableAt ha.differentiableAt
  rw [EventuallyEq.fderiv_eq he,fderiv_zero] at ht
  exact congrArg (fun q : X.points →L[ℝ] _ => q u) ht.symm
public def Surface.start (B : Vertex K) (S : B.fields) (L : HitFloor) : (View.start B S L).Surface where
  E := Fin 0 → ℝ
  dim := by
    change Module.finrank ℝ (B.box.Y × (Fin 0 → ℝ) × (Fin 0 → ℝ)) = _
    simp
  F := fun _ => 0
  raw a := RawTerm.const (a 0)
  core := Core.const 0
  zero := .rfl
  J _ := 0
  tangent := Eventually.of_forall fun _ e => ⟨map_zero _,Subsingleton.elim _ e⟩
  cleared a _ := Cleared.from_base (R := (Workspace.start B).ring S) (D := B.chart) (L := L)
    (p := View.includeStart B) (RawTerm.const (a 0))
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Surface
section -- module Hilbert16.Insertion.SurfaceEquation
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {v : View B S X L U} {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
public structure Equation (v : View B S X L U) (F : X.box.Scalar) where
  num : v.W.Inputs → ℝ
  den : v.W.Inputs → ℝ
  nh : num ∈ v.W.ring S
  dh : den ∈ v.W.ring S
  vis : Divisor X.chart L (den ∘ v.p)
  eq : num ∘ v.p =ᶠ[X.box.nearby] F * (den ∘ v.p)
namespace Equation
theorem exists_eq (h : Cleared (D := X.chart) (v.W.ring S) L v.p F) : Nonempty (v.Equation F) := by
  obtain ⟨a,ha,b,hb,hd,he⟩ := h
  refine ⟨a,b,ha,hb,hd,?_⟩
  filter_upwards [hd.nonzero,he] with z hz he
  rw [Pi.mul_apply,he]
  exact (div_mul_cancel₀ _ hz).symm
variable (e : v.Equation F)
include e in
theorem clears : Cleared (D := X.chart) (v.W.ring S) L v.p F := by
  refine ⟨_,e.nh,_,e.dh,e.vis,?_⟩
  filter_upwards [e.eq,e.vis.nonzero] with z hz hn
  exact (eq_div_iff hn).mpr hz.symm
public def row (z : X.points) : v.W.Ord →L[ℝ] ℝ :=
  (fderiv ℝ e.num (v.p z)).comp (ContinuousLinearMap.inr ℝ _ _)
theorem row_cleared (u : v.W.Ord) : Cleared (D := X.chart) (v.W.ring S) L v.p (fun z => e.row z u) :=
  Cleared.from_base (R := v.W.ring S) (p := v.p) (D := X.chart) (L := L) (RawTerm.diff e.nh (0,u))
public def diagonal (A : X.box.Axis) := (e.den ∘ v.p) * Scales.diff F (0,A.dir)
include hb hs
theorem diagonal_divisor (ht : A.RootGraph F t) : Divisor X.chart L (e.diagonal A) := by
  have ha := ((v.model hb hs).smooth e.clears).filter_mono X.box.ranges_le_nearby
  obtain ⟨c,hc,hu⟩ := ht.derivative_limit ha
  have h := hu.mono_left X.box.ranges_le_nearby
  exact e.vis.mul ⟨JointFactor.of_limit hc h, Floor.visible_of_limit (h.comp X.box.hits) hc,hu.eventually_ne hc⟩
theorem inverse (ht : A.RootGraph F t) :
    Cleared (D := X.chart) (v.W.ring S) L v.p (e.diagonal A)⁻¹ :=
  ((Cleared.from_base e.dh).mul ((v.model hb hs).diff e.clears _)).inv (e.diagonal_divisor hb hs ht)
theorem at_zero (A : X.box.Axis) : ∀ᶠ z in X.box.ranges, F z = 0 →
    e.row z (v.ordinaryD z (0,A.dir)) = e.diagonal A z := by
  let m := v.model hb hs
  have hn := (RawTerm.core e.nh (v.W.core hb hs v.c)).analytic
  filter_upwards [eventually_bind.mp e.eq,v.tangent,v.goes.eventually hn,
    v.trace.analytic.filter_mono X.box.ranges_le_nearby,(m.smooth e.clears).filter_mono X.box.ranges_le_nearby,
    (m.analytic _ e.dh).filter_mono X.box.ranges_le_nearby] with z he h ha hp hf hg hz
  have hw : fderiv ℝ v.p z (0,A.dir) = (0,v.ordinaryD z (0,A.dir)) :=
    Prod.ext ((h _).1.trans (map_zero _)) rfl
  have ht := EventuallyEq.fderiv_eq (𝕜 := ℝ) he
  rw [fderiv_comp z ha.differentiableAt hp.differentiableAt,fderiv_mul hf.differentiableAt hg.differentiableAt,
    hz,zero_smul,zero_add] at ht
  have hr := congrArg (fun d : X.points →L[ℝ] ℝ => d (0,A.dir)) ht
  rw [ContinuousLinearMap.comp_apply,hw] at hr
  exact hr
end Equation
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.SurfaceEquation
section -- module Hilbert16.Insertion.SurfaceRow
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {v : View B S X L U} {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
namespace Surface
variable (s : v.Surface) (e : v.Equation F) (A : X.box.Axis)
public def supplement (z : X.points) : s.E × ℝ →L[ℝ] v.W.Ord :=
  let j := (s.J z).comp (ContinuousLinearMap.fst ℝ s.E ℝ)
  j + ((e.diagonal A z)⁻¹ • (ContinuousLinearMap.snd ℝ s.E ℝ - (e.row z).comp j)).smulRight
    (v.ordinaryD z (0,A.dir))
theorem supplement_eq (z : X.points) (u : s.E × ℝ) :
    s.supplement e A z u = s.J z u.1 +
      ((e.diagonal A z)⁻¹ * (u.2 - e.row z (s.J z u.1))) • v.ordinaryD z (0,A.dir) := rfl
variable {A} {r : A.rest.Scalar} (ht : A.RootGraph F r)
include ht hb hs
theorem supplement_cleared (a : v.W.Ord →L[ℝ] ℝ) (u : s.E × ℝ) :
    Cleared (D := X.chart) (v.W.ring S) L v.p (fun z => a (s.supplement e A z u)) := by
  have h := Cleared.contract (D := X.chart) (p := v.p) (R := v.W.ring S) (L := L) (A := e.row) (f := fun z => s.J z u.1) e.row_cleared (fun a => s.cleared a u.1)
  have hi := e.inverse hb hs ht
  have hk := Cleared.from_base (p := v.p) (D := X.chart) (L := L) (R := v.W.ring S) (RawTerm.const u.2)
  have hm := ((hi.mul (hk.add h.neg)).mul (v.ordinary_cleared a (0,A.dir)))
  refine ((s.cleared a u.1).add hm).congr (Eventually.of_forall fun z => ?_)
  dsimp only [comp_apply,Pi.add_apply,Pi.neg_apply,Pi.mul_apply,Pi.inv_apply]
  rw [supplement_eq,map_add,map_smul,smul_eq_mul,sub_eq_add_neg]
theorem supplement_spec : ∀ᶠ z in X.box.ranges, F z = 0 → ∀ u : s.E × ℝ,
    (A.e.symm (v.recover (s.supplement e A z u))).1 = 0 ∧
      fderiv ℝ s.F (v.p z) (0,s.supplement e A z u) = u.1 ∧ e.row z (s.supplement e A z u) = u.2 := by
  have hn := (e.diagonal_divisor hb hs ht).nonzero.filter_mono X.box.ranges_le_nearby
  filter_upwards [s.tangent,v.tangent,s.flat,e.at_zero hb hs A,hn] with z hj hc hf he hn hz u
  obtain ⟨h₁,h₂⟩ := hj u.1
  let d := v.ordinaryD z (0,A.dir)
  have hu : fderiv ℝ v.p z (0,A.dir) = (0,d) := Prod.ext ((hc _).1.trans (map_zero _)) rfl
  have hd : v.recover d = A.dir := (hc _).2
  have hf' : fderiv ℝ s.F (v.p z) (0,d) = 0 := by rw [← hu]; exact hf _
  let b := (e.diagonal A z)⁻¹ * (u.2 - e.row z (s.J z u.1))
  have hw : s.supplement e A z u = s.J z u.1 + b • d := rfl
  rw [hw]
  refine ⟨?_,?_,?_⟩
  · simp only [map_add,map_smul,h₁,hd,zero_add,Axis.dir,ContinuousLinearEquiv.symm_apply_apply,Prod.smul_fst,smul_zero]
  · have hh : ((0:Insertion.X X.system.f),s.J z u.1 + b • d) = (0,s.J z u.1) + b • (0,d) := by simp
    rw [hh,map_add,map_smul,h₂,hf',smul_zero,add_zero]
  rw [map_add,map_smul,smul_eq_mul,show e.row z d = _ from he hz]
  dsimp only [b]
  field_simp
  ring
end Surface
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.SurfaceRow
section -- module Hilbert16.Insertion.SurfaceAdd
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}
namespace Surface
variable (s : u.Surface)
public def extend (h : Project u v g) (ht : Tendsto g Y.box.ranges X.box.ranges)
    (i : u.W.Ord →L[ℝ] v.W.Ord) (hi : ∀ y, h.proj.drop (0,i y) = (0,y))
    (hz : ∀ y, u.recover y = 0 → v.recover (i y) = 0)
    (hd : Module.finrank ℝ v.W.Ord = Module.finrank ℝ Y.box.Y + Module.finrank ℝ s.E)
    (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f) : v.Surface where
  E := s.E
  dim := hd
  F := s.F ∘ h.proj.drop
  raw a := h.proj.raw S (s.raw a)
  core := Core.of_components (fun a => RawTerm.core (h.proj.raw S (s.raw a)) (v.W.core hb hs v.c))
  zero := (h.square.fun_comp s.F).trans (h.near.eventually s.zero)
  J z := i.comp (s.J (g z))
  tangent := by
    filter_upwards [h.square.filter_mono Y.box.ranges_le_nearby,ht.eventually s.tangent,
      (u.goes.comp ht).eventually s.core.analytic] with z he hr ha e
    change h.proj.drop (v.p z) = u.p (g z) at he
    obtain ⟨hr,hm⟩ := hr e
    refine ⟨hz _ hr,?_⟩
    have hp : DifferentiableAt ℝ s.F (h.proj.drop (v.p z)) := by rw [he]; exact ha.differentiableAt
    rw [fderiv_comp _ hp h.proj.drop.differentiableAt,h.proj.drop.fderiv,he]
    change fderiv ℝ s.F (u.p (g z)) (h.proj.drop (0,i (s.J (g z) e))) = _
    rw [hi]; exact hm
  cleared a e := h.clears (s.cleared (a.comp i) e)
public def same {T : X.fields} (h : ∀ f ∈ T, Cleared (D := X.chart) (u.W.ring S) L u.p f) :
    Surface ({u with terms := h} : View B S X L T) :=
  ⟨s.E,s.dim,s.F,s.raw,s.core,s.zero,s.J,s.tangent,s.cleared⟩
public def sub (σ : ℕ → ℕ) (hi : StrictMono σ) : (u.sub σ hi).Surface := by
  have hr := (Program.sub X L U σ hi).reads
  exact ⟨s.E,s.dim,s.F,s.raw,s.core,s.zero,s.J,s.tangent,
    fun a e => (s.cleared a e).pull hr.nearby (hr.preserves (L.pull hi.tendsto_atTop).visible_r)⟩
end Surface
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.SurfaceAdd
section -- module Hilbert16.Insertion.SurfaceSlot
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}
namespace Surface
variable (s : u.Surface) (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
public def parameter (P : Parameter) (hp : K.good (P.graph X.graph)) : (u.parameter P hp).Surface := by
  let i : u.W.Ord →L[ℝ] u.W.parameter.Ord :=
    (ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.inl ℝ _ ℝ))
  have hr := (Program.param X L U P hp).reads
  let h : Project u (u.parameter P hp) (P.old X.box) :=
    ⟨u.W.param,hr.nearby,.rfl,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  refine s.extend h (P.goes X.box) i (fun _ => rfl) (fun _ he => Prod.ext he rfl) ?_ hb hs
  change Module.finrank ℝ (B.box.Y × u.W.slots.V × (u.W.P × ℝ)) =
    Module.finrank ℝ (X.box.Y × ℝ) + Module.finrank ℝ s.E
  have hh := s.dim
  simp only [Workspace.Ord,Module.finrank_prod] at hh ⊢
  omega
public def slot {M : HitFloor} (P : GraphLift X.graph (clock M)) (hp : K.good P.graph)
    (hv : (L.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth)) :
    (u.slot P hp hv).Surface := by
  let i : u.W.Ord →L[ℝ] (u.slotW P).Ord :=
    (ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.inl ℝ _ P.T.add.Extra).prodMap (ContinuousLinearMap.id ℝ _))
  have hr := (Program.slot X L U P hp hv).reads
  let h : Project u (u.slot P hp hv) P.old :=
    ⟨u.W.slot (.one P),hr.nearby,u.slot_drop P hp hv,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  refine s.extend h P.goes i (fun _ => Prod.ext (map_zero P.slots.first) rfl)
    (fun _ he => Prod.ext he rfl) ?_ hb hs
  change Module.finrank ℝ (B.box.Y × (u.W.slots.V × P.T.add.Extra) × u.W.P) =
    Module.finrank ℝ (X.box.Y × P.T.add.Extra) + Module.finrank ℝ s.E
  have hh := s.dim
  simp only [Workspace.Ord,Module.finrank_prod] at hh ⊢
  omega
end Surface
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.SurfaceSlot
section -- module Hilbert16.Insertion.SurfaceSolve
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {v : View B S X L U} {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
namespace Surface
variable (s : v.Surface) (ht : A.RootGraph F t) {H : StateGraph X.system A.rest} (hh : K.good H)
    (he : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ A.plan t)
    (hf : Cleared (D := X.chart) (v.W.ring S) L v.p F)
    (hd : Cleared.Preserves (v.W.ring S) X.chart H.chart L L v.p (A.plan t))
    {T : (Vertex.of hh).fields}
    (hT : ∀ f ∈ T, Cleared (D := H.chart) (v.W.ring S) L (v.p ∘ A.plan t) f)
public def solve (e : v.Equation F) : (v.restrict hb hs ht hh he hf hd hT).Surface where
  E := s.E × ℝ
  dim := by
    change Module.finrank ℝ v.W.Ord = Module.finrank ℝ A.E + Module.finrank ℝ (s.E × ℝ)
    have ha := A.e.toLinearEquiv.finrank_eq
    rw [s.dim,← ha,Module.finrank_prod,Module.finrank_prod]
    omega
  F z := (s.F z,e.num z)
  raw a := by
    let u := a.comp (ContinuousLinearMap.inl ℝ s.E ℝ)
    have hu : (fun z => a (s.F z,e.num z)) = (u ∘ s.F) + e.num * (fun _ => a (0,1)) := by
      funext z
      have hv : (s.F z,e.num z) = (s.F z,0) + e.num z • (0,(1:ℝ)) := by simp
      rw [hv,map_add,map_smul]; rfl
    change (fun z => a (s.F z,e.num z)) ∈ v.W.ring S
    rw [hu]; exact (v.W.ring S).add_mem (s.raw u) ((v.W.ring S).mul_mem e.nh (RawTerm.const _))
  core := s.core.pair (RawTerm.core e.nh (v.W.core hb hs v.c))
  zero := by
    filter_upwards [ht.nearby.eventually s.zero,ht.nearby.eventually e.eq,ht.zero] with z hz hu hf
    refine Prod.ext hz ?_
    exact hu.trans (by change F (A.plan t z) * _ = 0; rw [show F _ = 0 from hf,zero_mul])
  J z := s.supplement e A (A.plan t z)
  tangent := by
    have hn := (RawTerm.core e.nh (v.W.core hb hs v.c)).analytic
    have hg := v.goes.comp ht.plan_goes
    filter_upwards [ht.plan_goes.eventually (s.supplement_spec hb hs e ht),hg.eventually hn,
      hg.eventually s.core.analytic,ht.zero.filter_mono A.rest.ranges_le_nearby] with z hr ha hb hz r
    obtain ⟨hc,hm,hk⟩ := hr hz r
    refine ⟨hc,?_⟩
    change fderiv ℝ (fun q => (s.F q,e.num q)) ((v.p ∘ A.plan t) z) (0,s.supplement e A (A.plan t z) r) = r
    rw [(hb.differentiableAt.hasFDerivAt.prodMk ha.differentiableAt.hasFDerivAt).fderiv]
    exact Prod.ext hm hk
  cleared a r := (s.supplement_cleared hb hs e ht a r).pull ht.nearby hd
end Surface
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.SurfaceSolve
section -- module Hilbert16.Insertion.WalkSurface
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}
theorem Walk.surface (h : Walk B S hb hs u v σ g) : Nonempty u.Surface → Nonempty v.Surface := by
  induction h with
  | same _ h => exact fun s => ⟨s.some.same h⟩
  | sub _ σ hi => exact fun s => ⟨s.some.sub σ hi⟩
  | param _ P hp => exact fun s => ⟨s.some.parameter hb hs P hp⟩
  | slot _ P hp hv => exact fun s => ⟨s.some.slot hb hs P hp hv⟩
  | solve _ ht hh he hf hd hT =>
    obtain ⟨e⟩ := Equation.exists_eq hf
    exact fun s => ⟨s.some.solve hb hs ht hh he hf hd hT e⟩
  | append _ _ ih ik => exact fun s => ik (ih s)
  | germ _ _ ih => exact ih
theorem Surface.rank (s : u.Surface) : Module.finrank ℝ u.W.Inputs = Module.finrank ℝ X.points + Module.finrank ℝ s.E := by
  have hr := X.graph.free.toLinearEquiv.finrank_eq
  change Module.finrank ℝ (Insertion.X X.system.f × u.W.Ord) =
    Module.finrank ℝ (X.box.X × X.box.Y) + Module.finrank ℝ s.E
  rw [Module.finrank_prod,s.dim,Module.finrank_prod,hr,add_assoc]
theorem Surface.moderate (s : u.Surface) (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f) :
    L.Moderate (s.J ∘ X.box.atHit) :=
  Floor.moderate_operator (fun e => Floor.moderate_coords (fun a => u.moderate hb hs (s.cleared a e)))
end View
variable {T : Y.fields} {σ : ℕ → ℕ} {g : Y.points → B.points}
theorem Program.surface (p : Program K B L S Y T σ g)
    (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f) :
    ∃ v : View B S Y (L.pull p.reads.inc.tendsto_atTop) T,
      View.Walk B S hb hs (View.start B S L) v σ g ∧ v.address =ᶠ[Y.box.nearby] g ∧ Nonempty v.Surface := by
  obtain ⟨w,hw,he⟩ := p.view hb hs
  exact ⟨w,hw,he,hw.surface ⟨.start B S L⟩⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.WalkSurface
section -- module Hilbert16.Insertion.SurfaceBound
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {v : View B S X L U} {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
namespace Surface
variable (s : v.Surface) {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (q : v.W.Inputs →L[ℝ] Z) (G : ℕ → Z →L[ℝ] X.points)
public def normal (z : X.points) : s.E →L[ℝ] v.W.Inputs :=
  (ContinuousLinearMap.inr ℝ _ _).comp (s.J z)
public def matrix (p : v.W.Inputs) := q.prod (fderiv ℝ s.F p)
public def lift (i : ℕ) : Z × s.E →L[ℝ] v.W.Inputs :=
  let z := X.box.atHit i
  let n := (s.normal z).comp (ContinuousLinearMap.snd ℝ Z s.E)
  (fderiv ℝ v.p z).comp ((G i).comp (ContinuousLinearMap.fst ℝ Z s.E - q.comp n)) + n
theorem right (hr : ∀ᶠ i in atTop, RightInverse (G i) (q.comp (fderiv ℝ v.p (X.box.atHit i)))) :
    ∀ᶠ i in atTop, RightInverse (s.lift q G i) (s.matrix q (v.p (X.box.atHit i))) := by
  filter_upwards [hr,X.box.hits.eventually s.flat,X.box.hits.eventually s.tangent] with i hr hf ht a
  let z := X.box.atHit i
  let e := s.normal z a.2
  let b := a.1 - q e
  change (q (fderiv ℝ v.p z (G i b) + e), fderiv ℝ s.F (v.p z) (fderiv ℝ v.p z (G i b) + e)) = a
  have he : q (fderiv ℝ v.p z (G i b)) = b := hr b
  rw [map_add,map_add,he,hf,zero_add]
  exact Prod.ext (sub_add_cancel _ _) (ht a.2).2
variable [FiniteDimensional ℝ Z]
include hb hs
theorem lift_moderate (h : L.Moderate G) : L.Moderate (s.lift q G) := by
  refine Floor.moderate_operator fun a => ?_
  have he : L.Moderate (fun i => s.normal (X.box.atHit i) a.2) :=
    (Floor.moderate_const (ContinuousLinearMap.inr ℝ (Insertion.X X.system.f) v.W.Ord)).apply
      ((s.moderate hb hs).apply (Floor.moderate_const a.2))
  have hd := (Floor.moderate_const a.1).add ((Floor.moderate_const q).apply he).neg
  have hi := ((v.moderateD hb hs).apply (h.apply hd)).add he
  refine hi.congr (Eventually.of_forall fun i => ?_)
  change _ = fderiv ℝ v.p _ (G i (a.1 - q _)) + _
  rw [sub_eq_add_neg]; rfl
theorem estimates (h : L.Moderate G)
    (eq : Module.finrank ℝ X.points = Module.finrank ℝ Z)
    (hr : ∀ᶠ i in atTop, RightInverse (G i) (q.comp (fderiv ℝ v.p (X.box.atHit i)))) :
    L.Moderate (s.lift q G) ∧ ∀ᶠ i in atTop,
      LeftInverse (s.lift q G i) (s.matrix q (v.p (X.box.atHit i))) ∧
      RightInverse (s.lift q G i) (s.matrix q (v.p (X.box.atHit i))) := by
  refine ⟨s.lift_moderate hb hs q G h,?_⟩
  have hd : Module.finrank ℝ v.W.Inputs = Module.finrank ℝ (Z × s.E) := by rw [s.rank,eq,Module.finrank_prod]
  filter_upwards [s.right q G hr] with i hi
  have hu := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (s.matrix q (v.p (X.box.atHit i))).toLinearMap)).mpr hi.surjective
  exact ⟨fun x => hu (hi _),hi⟩
end Surface
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.SurfaceBound
section -- module Hilbert16.Insertion.SurfaceSystem
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {v : View B S X L U} {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
namespace Surface
variable (s : v.Surface) {D : Box} (q : v.W.Inputs →L[ℝ] D.X × D.Y)
public def Square := ∃ J : ℕ → ((D.X × D.Y) × s.E) →L[ℝ] v.W.Inputs,
    L.Moderate J ∧ ∀ᶠ i in atTop, LeftInverse (J i) (s.matrix q (v.p (X.box.atHit i))) ∧
      RightInverse (J i) (s.matrix q (v.p (X.box.atHit i)))
include hb hs
theorem square {T : D.Change X.box} {M : HitFloor} (hr : Conditioned T M)
    (hm : L.Visible (M.r ∘ T.σ)) (b : D.X × D.Y)
    (he : (fun z => q (v.p z) + b) =ᶠ[X.box.nearby] T.map) : s.Square q := by
  obtain ⟨j,hj,hi⟩ := hr.estimates
  refine ⟨_,s.estimates hb hs q j (hj.transfer hm) hr.rank_eq ?_⟩
  filter_upwards [X.box.hits.eventually (eventually_bind.mp he),hi,
    X.box.hits.eventually (v.trace.analytic.filter_mono X.box.ranges_le_nearby)] with i he hi hp
  have hd := ((q.hasFDerivAt.comp _ hp.differentiableAt.hasFDerivAt).add_const b).fderiv
  change fderiv ℝ (fun z => q (v.p z) + b) _ = _ at hd
  rw [EventuallyEq.fderiv_eq he] at hd
  rw [← hd]
  exact hi.2
end Surface
end View
variable {T : Y.fields} {R : B.box.Change Y.box}
theorem Program.square (p : Program K B L S Y T R.σ R.map) (h : Conditioned R L)
    (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f) :
    ∃ v : View B S Y (L.pull R.inc.tendsto_atTop) T, ∃ s : v.Surface,
      View.Walk B S hb hs (View.start B S L) v R.σ R.map ∧ v.address =ᶠ[Y.box.nearby] R.map ∧
        s.Square (D := B.box) v.W.original := by
  obtain ⟨v,hv,he,⟨s⟩⟩ := p.surface hb hs
  refine ⟨v,s,hv,he,s.square hb hs _ h (L.pull R.inc.tendsto_atTop).visible_r 0 ?_⟩
  exact he.mono fun _ hz => (add_zero _).trans hz
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.SurfaceSystem
section -- module Hilbert16.Insertion.SurfaceCorrect
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {v : View B S X L U} {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
namespace Surface
variable (s : v.Surface) (h : s.Square (D := B.box) v.W.original)
include h
theorem directions :
    ∃ j : ℕ → s.E →L[ℝ] v.W.Inputs, L.Moderate j ∧ ∀ᶠ i in atTop,
      (∀ u, v.W.original (j i u) = 0) ∧ (fderiv ℝ s.F (v.p (X.box.atHit i))).comp (j i) = ContinuousLinearMap.id ℝ s.E := by
  obtain ⟨J,hJ,h⟩ := h
  let j := fun i => (J i).comp (ContinuousLinearMap.inr ℝ B.points s.E)
  refine ⟨j,Floor.moderate_operator (fun u => hJ.apply (Floor.moderate_const (0,u))),?_⟩
  filter_upwards [h] with i hi
  have ht (u : s.E) := hi.2 (0,u)
  exact ⟨fun u => congrArg Prod.fst (ht u),ContinuousLinearMap.ext (fun u => congrArg Prod.snd (ht u))⟩
theorem correct {ι : Type} {l : Filter ι} {σ : ι → ℕ} (hσ : Tendsto σ l atTop)
    (N : Floor l) (hv : N.Visible (L.r ∘ σ)) {g : ι → v.W.Inputs → s.E}
    (hg : v.W.Approaches N (v.p ∘ X.box.atHit ∘ σ) s.F g) :
    ∃ p : ι → v.W.Inputs, N.Negligible (fun i => p i - v.p (X.box.atHit (σ i))) ∧ ∀ᶠ i in l,
      v.W.original (p i) = v.address (X.box.atHit (σ i)) ∧ g i (p i) = 0 := by
  obtain ⟨j,hj,hj'⟩ := s.directions h
  exact v.W.correct s.core (v.goes.comp (X.box.hits.comp hσ)) ((hj.pull hσ).transfer hv) (hσ.eventually hj') hg
end Surface
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.SurfaceCorrect
section -- module Hilbert16.Insertion.SquareImage
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace Vertex.Centre
variable {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ} (C : X.Centre F A m)
    (d : K.Differential) (w : K.WidthRules)
include d w
theorem mass_core : Core A.rest.ranges C.C.H :=
  d.core w (.intro C.H C.good C.mass) (bounded_of_limit C.C.mass_limit)
theorem pivot_core : Core X.box.ranges (pivot C.C) :=
  d.core w (GraphRules.Signed.pivot C.C (.intro X.graph X.good C.field)) (bounded_of_limit (A.root_contact C.C).base)
theorem premass_core : Core X.box.ranges (GraphRules.preMass (B := X.chart) C.C) :=
  (GraphRules.preMass_leaf C.C (GraphRules.Signed.intro X.graph X.good C.field)).core d w
theorem graph_core (hb : Core X.box.ranges X.graph.state) : Core A.rest.ranges C.H.state := by
  let j := ContinuousLinearMap.inl ℝ (X.box.X × A.E) ℝ
  have ht : Tendsto j A.rest.ranges (A.rest.ranges ×ˢ 𝓝 0) := tendsto_id.prodMk tendsto_const_nhds
  have hs : Core A.rest.ranges (X.graph.state ∘ StateGraph.embed C.C) :=
    (Core.realize C.C (C.pivot_core d w) hb).pre j ht
  have he : C.H.state =ᶠ[A.rest.nearby] X.graph.state ∘ StateGraph.embed C.C := C.agree.fun_comp Prod.snd
  refine ⟨C.H.analytic,fun k => ?_⟩
  obtain ⟨b,hb⟩ := hs.bound k
  refine ⟨b,?_⟩
  filter_upwards [eventually_bind.mp he,hb] with z he hb
  rw [(EventuallyEq.iteratedFDeriv (𝕜 := ℝ) he k).eq_of_nhds]
  exact hb
theorem Image.square {C : X.Centre F A m} (I : C.Image) (h : L.Visible C.site.mass)
    (hb : Core X.box.ranges X.graph.state) :
    ∃ v : View C.lower {C.C.H} I.result.Y (L.pull I.result.R.inc.tendsto_atTop) ∅, ∃ s : v.Surface,
      v.address =ᶠ[I.result.Y.box.nearby] I.lift.forward ∧ s.Square (D := A.rest) v.W.original ∧
        ∃ (hG : Core A.rest.ranges C.H.state) (hH : ∀ f ∈ ({C.C.H} : C.lower.fields), Core A.rest.ranges f),
          View.Walk C.lower _ hG hH (View.start C.lower _ L) v I.lift.σ I.lift.forward := by
  have hG := C.graph_core d w hb
  have hH : ∀ f ∈ ({C.C.H} : C.lower.fields), Core A.rest.ranges f := by rintro _ rfl; exact C.mass_core d w
  obtain ⟨v,s,hw,he,hi⟩ := (I.result.program L h).square (I.result.valid.2 L h).1 hG hH
  rw [I.index,I.forward]
  exact ⟨v,s,he,hi,hG,hH,hw⟩
end Vertex.Centre
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.SquareImage
section -- module Hilbert16.Insertion.ThickShift
noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Insertion.System
open Elimination Box Flags Reexpansion
variable {α : Type} (D : System α) {ι : Type} {l : Filter ι} {c : Y D.f}
  {x y : ι → Space D.f} {L : Floor l} {M : ℝ}
theorem ball_shift (hx : Tendsto x l (D.box.drift ×ˢ 𝓝 c)) {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) :
    Tendsto Prod.snd (overFilter l (fun i => closedBall (x i) (r i))) (D.box.drift ×ˢ 𝓝 c) := by
  let s := fun i => closedBall (x i) (r i)
  let d := fun q : ι × Space D.f => q.2 - x q.1
  have ht : Tendsto d (overFilter l s) (𝓝 0) := squeeze_zero_norm' (over_iff.mpr
    (Eventually.of_forall fun i z hz => by change ‖z-x i‖ ≤ _; rw [← dist_eq_norm]; exact hz)) (hr.comp (base l s))
  have hu := hx.comp (base l s)
  have hf := D.box.drift_add.comp ((tendsto_fst.comp hu).prodMk ht.fst_nhds)
  have hs := (tendsto_snd.comp hu).add ht.snd_nhds
  rw [Prod.snd_zero,add_zero] at hs
  exact (hf.prodMk hs).congr' (Eventually.of_forall fun z => add_sub_cancel (x z.1) z.2)
theorem shift_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space D.f → E}
    (hf : BoundedSlope (D.box.drift ×ˢ 𝓝 c) f) (hx : Tendsto x l (D.box.drift ×ˢ 𝓝 c))
    (hd : ∀ᶠ i in l, ‖y i-x i‖ ≤ M * L.r i) :
    ∃ b : ℝ, ∀ᶠ i in l, ‖f (y i)-f (x i)‖ ≤ b * L.r i := by
  obtain ⟨C,hC,hg⟩ := hf.bound
  have ht := D.ball_shift hx (show Tendsto (fun i => M * L.r i) l (𝓝 0) by simpa only [mul_zero] using L.zero.const_mul M)
  refine ⟨C*M,?_⟩
  filter_upwards [hd,over_iff.mp (ht.eventually (hf.diff.and hg))] with i hi hg
  have hh : y i ∈ closedBall (x i) (M * L.r i) := by rwa [mem_closedBall,dist_eq_norm]
  have he := (convex_closedBall (x i) _).norm_image_sub_le_of_norm_fderiv_le (fun _ h => (hg _ h).1)
    (fun _ h => (hg _ h).2) (mem_closedBall_self ((norm_nonneg _).trans hi)) hh
  exact he.trans ((mul_le_mul_of_nonneg_left hi hC).trans_eq (mul_assoc _ _ _).symm)
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Insertion.ThickShift
section -- module Hilbert16.Insertion.WidthRoot
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {α β γ : Type} {D : System α} {E : System β} {F : System γ}
  {B : Box} {I : D.Copy} {S : Slots D E} {K : GraphRules}
  {U : Set (Space E.f → ℝ)} {G : StateGraph I.sys B} {p : ℕ → Space E.f}
public def System.Roots (D : System α) (f : Space D.f → ℝ) := ∀ k : ℕ, 0 < k →
  ∃ g : Space D.f → ℝ, (∀ z, 0 < g z ∧ g z ^ k = f z) ∧ ∀ y, Core (D.box.drift ×ˢ 𝓝 y) g
theorem System.weight_roots (D : System α) {a : Exponent (D.n+1)} (ha : 0 < a) : D.Roots (D.W.monomial a) :=
  fun k hk => ⟨D.W.monomial (Scales.fraction a k),fun z => ⟨D.W.pos _ z,fraction_power D.W a hk z⟩,
    D.thick_weight (Scales.fraction_pos ha hk).le⟩
theorem System.exponential_roots (D : System α) {f : Space D.f → ℝ} (hf : f ∈ D.W.forms)
    (ha : ∀ z, AnalyticAt ℝ f z) (ht : Tendsto (f ∘ D.box.atHit) atTop atTop) :
    D.Roots (Real.exp ∘ (-f)) := by
  intro k hk
  let r := (k:ℝ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  let g := r • f
  refine ⟨Real.exp ∘ (-g),fun z => ⟨Real.exp_pos _,?_⟩,fun y => ?_⟩
  · change Real.exp (-(r * f z)) ^ k = Real.exp (-f z)
    rw [← Real.exp_nat_mul]
    congr 1
    unfold r; field_simp
  exact D.thick_damped (D.W.forms.smul_mem _ hf) (fun z => (ha z).const_smul) y
    ((D.thick_grows hf ht y).const_mul_atTop hr)
theorem Slots.roots (P : Slots D E) {f} (hf : D.Roots f) : E.Roots (f ∘ P.old) := by
  intro k hk
  obtain ⟨g,he,hg⟩ := hf k hk
  refine ⟨g ∘ P.old,fun z => he _,fun y => ?_⟩
  have ht := (continuous_fst.tendsto _).comp (P.split.continuous.tendsto y)
  exact Core.pre P.old (hg _) ((P.drifts.comp tendsto_fst).prodMk (ht.comp tendsto_snd))
theorem SlotTower.roots (s : SlotTower S U) : ∀ f ∈ U, E.Roots f := by
  induction s with
  | empty => exact fun _ h => h.elim
  | @one α D B G L P =>
    rintro _ rfl
    exact P.E.exponential_roots P.T.log_form (P.T.add.log_spec P.E.M.valid).1
      ((P.T.grows ((time L).comp P.R.inc.tendsto_atTop) _).comp P.E.box.hits)
  | @append α β γ D E F S T U V _ _ ih ik =>
    rintro _ (⟨u,hu,rfl⟩|hu)
    · exact T.roots (ih _ hu)
    exact ik _ hu
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.WidthRoot
section -- module Hilbert16.Insertion.WidthShift
noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Insertion.System
open Elimination Box Flags Reexpansion
variable {α : Type} (D : System α) {ι : Type} {l : Filter ι} {c : Y D.f}
  {x y : ι → Space D.f} {L : Floor l} {M : ℝ}
variable {D} {f : Space D.f → ℝ} (h : D.Roots f)
include h
theorem Roots.pos (q) : 0 < f q := by
  obtain ⟨g,hg,_⟩ := h 1 one_pos
  rw [← (hg q).2,pow_one]; exact (hg q).1
theorem Roots.ratio (hx : Tendsto x l (D.box.drift ×ˢ 𝓝 c))
    (hd : ∀ᶠ i in l, ‖y i-x i‖ ≤ M * L.r i) (hv : L.Visible (f ∘ x)) :
    Tendsto (fun i => f (y i) / f (x i)) l (𝓝 1) := by
  obtain ⟨k,a,ha,hl⟩ := hv
  obtain ⟨g,hg,hs⟩ := h (k+1) (by omega)
  obtain ⟨b,hb⟩ := D.shift_bound (hs c).slope hx hd
  have he : Tendsto (fun i => (g (y i) - g (x i)) / g (x i)) l (𝓝 0) := by
    apply (power_zero (by omega : 0 < k+1)).mp
    have ht : Tendsto (fun i => b^(k+1)/a * L.r i) l (𝓝 0) := by simpa only [mul_zero] using L.zero.const_mul _
    apply squeeze_zero_norm' _ ht
    filter_upwards [hb,hl,L.pos] with i hb hl hr
    change a * L.r i^k ≤ ‖f (x i)‖ at hl
    rw [div_pow,(hg _).2,norm_div,norm_pow]
    calc
      _ ≤ ‖g (y i)-g (x i)‖^(k+1) / (a * L.r i^k) := div_le_div_of_nonneg_left (by positivity) (by positivity) hl
      _ ≤ (b*L.r i)^(k+1) / (a * L.r i^k) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity)
      _ = _ := by rw [mul_pow,pow_succ (L.r i)]; field_simp
  have ht := (he.add_const 1).pow (k+1)
  rw [zero_add,one_pow] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  rw [sub_div,div_self (hg _).1.ne',sub_add_cancel,div_pow,(hg _).2,(hg _).2]
theorem Roots.visible (hx : Tendsto x l (D.box.drift ×ˢ 𝓝 c))
    (hd : ∀ᶠ i in l, ‖y i-x i‖ ≤ M * L.r i) (hv : L.Visible (f ∘ x)) :
    L.Visible (f ∘ y) :=
  ((Floor.visible_of_limit (h.ratio hx hd hv) one_ne_zero).mul hv).congr
    (Eventually.of_forall fun _ => div_mul_cancel₀ _ (h.pos _).ne')
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Insertion.WidthShift
section -- module Hilbert16.Insertion.PowerRates
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}
theorem root_rate {v : ι → ℝ} {n : ℕ} (hn : 0 < n) (hr : Rate l U a (fun i => v i ^ n)) :
    Rate l U (a/n) v := by
  intro d hd
  filter_upwards [hr (d*n) ((lt_div_iff₀ (by exact_mod_cast hn)).mp hd)] with i hi
  rw [norm_pow,show -(d*n)*U i = ↑n*(-d*U i) by ring,Real.exp_nat_mul] at hi
  exact le_of_not_gt (fun h => (not_lt_of_ge hi) (pow_lt_pow_left₀ h (Real.exp_pos _).le hn.ne'))
theorem many_roots (hu : Tendsto U l atTop) (hr : Rate l U a (f ∘ x))
    (hv : ∀ n : ℕ, 0 < n → ∃ g : V → ℝ, g^n = f ∧ JetRate l U x 0 k 0 g) :
    JetRate l U x 0 k a f := by
  apply JetRate.discharge
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (max (a / ε) 0)
  have hn' : 0 < (n:ℝ) := (le_max_right _ _).trans_lt hn
  obtain ⟨g,hg,ht⟩ := hv n (by exact_mod_cast hn')
  rw [← hg] at hr ⊢
  have ha : a / n ≤ ε := (div_le_iff₀ hn').mpr (by
    rw [mul_comm]; exact ((div_lt_iff₀ he).mp ((le_max_left _ _).trans_lt hn)).le)
  have hd := Reexpansion.charge ht (root_rate (v := g ∘ x) (by exact_mod_cast hn') hr) he.le (sub_nonpos.mpr ha)
  simpa only [mul_div_cancel₀ _ hn'.ne'] using Reexpansion.power hu hd n
variable {α : Type} {D : System α} {y : Y D.f} {p : ι → Space D.f} {u : Space D.f → ℝ}
theorem System.Roots.rate (h : D.Roots u) (hu : Tendsto U l atTop)
    (hx : Tendsto p l (D.box.drift ×ˢ 𝓝 y)) (hr : Rate l U a (u ∘ p)) :
    JetRate l U p 0 k a u := by
  apply many_roots hu hr
  intro n hn
  obtain ⟨g,hg,hb⟩ := h n hn
  exact ⟨g,funext (fun z => (hg z).2),(hb y).rate hx hu⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.PowerRates
section -- module Hilbert16.Insertion.InverseRates
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}
theorem inverse_charge {ε : ℝ} (hu : Tendsto U l atTop) (he : 0 ≤ ε) (hb : -ε ≤ b)
    (hn : ∀ᶠ i in l, f (x i) ≠ 0) (hf : JetRate l U x 0 k 0 f)
    (hv : Rate l U b (f⁻¹ ∘ x)) : JetRate l U x ε k b f⁻¹ := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    have hp := (Reexpansion.power hu (ih hf.lower) 2).neg hu
    have hh := hp.bilin (hf.2.2.charge he) hu (ContinuousLinearMap.lsmul ℝ ℝ)
    refine JetRate.construct hv ?_ (hh.weaken (by norm_num; linarith))
    filter_upwards [hf.2.1,hn] with i hi hn
    filter_upwards [hi,hi.self_of_nhds.continuousAt.tendsto.eventually_ne hn] with z hd hz
    change HasFDerivAt (fun t => (f t)⁻¹) (-((f z)⁻¹^2) • fderiv ℝ f z) z
    rw [inv_pow]
    exact (hasDerivAt_inv hz).comp_hasFDerivAt z hd.hasFDerivAt
theorem inverse_roots (hu : Tendsto U l atTop) (hn : ∀ᶠ i in l, f (x i) ≠ 0)
    (hr : Rate l U a (f⁻¹ ∘ x))
    (hv : ∀ n : ℕ, 0 < n → ∃ g : V → ℝ, g^n = f ∧ JetRate l U x 0 k 0 g) :
    JetRate l U x 0 k a f⁻¹ := by
  apply JetRate.discharge
  intro ε he
  obtain ⟨n,hh⟩ := exists_nat_gt (max (-a / ε) 0)
  have hp : 0 < (n:ℝ) := (le_max_right _ _).trans_lt hh
  have hp' : 0 < n := by exact_mod_cast hp
  obtain ⟨g,hg,ht⟩ := hv n hp'
  have hi : ∀ᶠ i in l, g (x i) ≠ 0 := hn.mono fun i h hz => h (by rw [← hg,Pi.pow_apply,hz,zero_pow hp'.ne'])
  rw [← hg,← inv_pow] at hr ⊢
  have ha : -ε ≤ a / n := (le_div_iff₀ hp).mpr (by
    linarith [(div_lt_iff₀ he).mp ((le_max_left _ _).trans_lt hh)])
  have hd := inverse_charge hu he.le ha hi ht (root_rate (v := g⁻¹ ∘ x) hp' hr)
  simpa only [mul_div_cancel₀ _ hp.ne'] using Reexpansion.power hu hd n
variable {α : Type} {D : System α} {y : Y D.f} {p : ι → Space D.f} {u : Space D.f → ℝ}
theorem System.Roots.inverse_rate (h : D.Roots u) (hu : Tendsto U l atTop)
    (hx : Tendsto p l (D.box.drift ×ˢ 𝓝 y)) (hr : Rate l U a (u⁻¹ ∘ p)) :
    JetRate l U p 0 k a u⁻¹ := by
  apply inverse_roots hu (Eventually.of_forall fun i => (h.pos _).ne') hr
  intro n hn
  obtain ⟨g,hg,hb⟩ := h n hn
  exact ⟨g,funext (fun z => (hg z).2),(hb y).rate hx hu⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.InverseRates
section -- module Hilbert16.Insertion.JetGap
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit
variable {V E F G : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type} {l : Filter ι} {x y : ι → V} {U : ι → ℝ} {k : ℕ} {a b c d : ℝ}
public def JetGap (l : Filter ι) (U : ι → ℝ) (x y : ι → V) (k : ℕ) (b : ℝ)
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (f g : V → H) : Prop :=
  match k with
  | 0 => Rate l U b (fun i => f (x i) - g (y i))
  | k+1 => Rate l U b (fun i => f (x i) - g (y i)) ∧ JetGap l U x y k b (fderiv ℝ f) (fderiv ℝ g)
public structure PairRate (l : Filter ι) (U : ι → ℝ) (x y : ι → V) (k : ℕ) (a b : ℝ) (f g : V → E) : Prop where
  left : JetRate l U x 0 k a f
  right : JetRate l U y 0 k a g
  gap : JetGap l U x y k (a+b) f g
variable {f g p q : V → E}
namespace JetGap
theorem value (h : JetGap l U x y k b f g) : Rate l U b (fun i => f (x i)-g (y i)) := by
  cases k with
  | zero => exact h
  | succ k => exact h.1
theorem lower (h : JetGap l U x y (k+1) b f g) : JetGap l U x y k b f g := by
  induction k generalizing E with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,ih h.2⟩
theorem weaken (h : JetGap l U x y k b f g) (he : a ≤ b) : JetGap l U x y k a f g := by
  induction k generalizing E with
  | zero => exact h.value.weaken he
  | succ k ih => exact ⟨h.1.weaken he,ih h.2⟩
theorem congr (h : JetGap l U x y k b f g) (hf : NearEq l x f p) (hg : NearEq l y g q) :
    JetGap l U x y k b p q := by
  induction k generalizing E with
  | zero => exact h.value.congr ((hf.and hg).mono fun _ h => congrArg₂ (· - ·) h.1.eq_of_nhds h.2.eq_of_nhds)
  | succ k ih => exact ⟨(ih h.lower hf hg).value,ih h.2 hf.deriv hg.deriv⟩
theorem compared (h : Jets l U b x y k f g) : JetGap l U x y k b f g := by
  induction k generalizing E with
  | zero => exact h.diff
  | succ k ih => exact ⟨h.1.diff,ih h.2.2.2⟩
theorem equal (f : V → E) : JetGap l U x x k b f f := by
  induction k generalizing E with
  | zero => exact Rate.zero (Eventually.of_forall fun _ => sub_self _)
  | succ k ih => exact ⟨Rate.zero (Eventually.of_forall fun _ => sub_self _),ih _⟩
end JetGap
namespace PairRate
theorem diff (h : PairRate l U x y (k+1) a b f g) :
    PairRate l U x y k a b (fderiv ℝ f) (fderiv ℝ g) :=
  ⟨by simpa only [sub_zero] using h.left.2.2,by simpa only [sub_zero] using h.right.2.2,h.gap.2⟩
theorem lower (h : PairRate l U x y (k+1) a b f g) : PairRate l U x y k a b f g :=
  ⟨h.left.lower,h.right.lower,h.gap.lower⟩
theorem weaken (h : PairRate l U x y k a b f g) (hc : c ≤ a) (hd : c+d ≤ a+b) : PairRate l U x y k c d f g :=
  ⟨h.left.weaken hc,h.right.weaken hc,h.gap.weaken hd⟩
theorem jets (h : PairRate l U x y k 0 b f g) : Jets l U b x y k f g := by
  induction k generalizing E with
  | zero => exact ⟨h.left.value,h.right.value,by simpa only [zero_add,comp_apply] using h.gap.value⟩
  | succ k ih => exact ⟨(ih h.lower).value,h.left.2.1,h.right.2.1,ih h.diff⟩
end PairRate
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.JetGap
section -- module Hilbert16.Insertion.PairProduct
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit
variable {V E F G : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type} {l : Filter ι} {x y : ι → V} {U : ι → ℝ} {k : ℕ} {a b c d : ℝ}
namespace PairRate
variable {f g p q : V → E} {u v : V → F} (hu : Tendsto U l atTop)
theorem construct {df dg : V → V →L[ℝ] E}
    (hl : JetRate l U x 0 (k+1) a f) (hr : JetRate l U y 0 (k+1) a g)
    (hv : Rate l U (a+b) (fun i => f (x i) - g (y i)))
    (hf : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt f (df z) z)
    (hg : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (y i), HasFDerivAt g (dg z) z)
    (hd : PairRate l U x y k a b df dg) : PairRate l U x y (k+1) a b f g :=
  ⟨hl,hr,hv,hd.gap.congr (NearDiff.has hf).2 (NearDiff.has hg).2⟩
include hu
theorem linear (h : PairRate l U x y k a b f g) (A : E →L[ℝ] F) :
    PairRate l U x y k a b (A ∘ f) (A ∘ g) := by
  induction k generalizing E F with
  | zero => exact ⟨h.left.linear hu A,h.right.linear hu A,
      (h.gap.value.linear hu A).congr (Eventually.of_forall fun i => A.map_sub _ _)⟩
  | succ k ih =>
    refine construct (h.left.linear hu A) (h.right.linear hu A) (ih h.lower A).gap.value ?_ ?_
      (ih h.diff (ContinuousLinearMap.compL ℝ V E F A))
    · exact h.left.2.1.mono fun _ hi => hi.mono fun z hz => A.hasFDerivAt.comp z hz.hasFDerivAt
    · exact h.right.2.1.mono fun _ hi => hi.mono fun z hz => A.hasFDerivAt.comp z hz.hasFDerivAt
theorem add (h : PairRate l U x y k a b f g) (t : PairRate l U x y k a b p q) :
    PairRate l U x y k a b (f+p) (g+q) := by
  induction k generalizing E with
  | zero =>
    exact ⟨h.left.add t.left hu,h.right.add t.right hu,
      (h.gap.value.add t.gap.value hu).congr (Eventually.of_forall fun _ => by dsimp; abel)⟩
  | succ k ih =>
    refine construct (h.left.add t.left hu) (h.right.add t.right hu) (ih h.lower t.lower).gap.value ?_ ?_ (ih h.diff t.diff)
    · exact (h.left.2.1.and t.left.2.1).mono fun _ hi => (hi.1.and hi.2).mono fun _ hz => hz.1.hasFDerivAt.add hz.2.hasFDerivAt
    · exact (h.right.2.1.and t.right.2.1).mono fun _ hi => (hi.1.and hi.2).mono fun _ hz => hz.1.hasFDerivAt.add hz.2.hasFDerivAt
theorem bilin (h : PairRate l U x y k a b f g) (t : PairRate l U x y k c b u v)
    (A : E →L[ℝ] F →L[ℝ] G) : PairRate l U x y k (a+c) b (fun z => A (f z) (u z)) (fun z => A (g z) (v z)) := by
  induction k generalizing E F G a c with
  | zero =>
    have h₁ := (h.gap.value.linear hu A).apply t.left.value
    have h₂ := (h.right.value.linear hu A).apply t.gap.value
    rw [add_right_comm a b c] at h₁
    rw [← add_assoc] at h₂
    exact ⟨h.left.bilin t.left hu A,h.right.bilin t.right hu A,
      (h₁.add h₂ hu).congr (Eventually.of_forall fun _ => by simp)⟩
  | succ k ih =>
    have h₁ := ih (h.lower.linear hu A) t.diff (ContinuousLinearMap.compL ℝ V F G)
    have h₂ := ih (t.lower.linear hu A.flip) h.diff (ContinuousLinearMap.compL ℝ V E G)
    rw [add_comm c a] at h₂
    refine construct (h.left.bilin t.left hu A) (h.right.bilin t.right hu A)
      (ih h.lower t.lower A).gap.value ?_ ?_ (h₁.add hu h₂)
    · filter_upwards [h.left.2.1,t.left.2.1] with i hi hj
      filter_upwards [hi,hj] with z hz hw
      exact (A.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt
    · filter_upwards [h.right.2.1,t.right.2.1] with i hi hj
      filter_upwards [hi,hj] with z hz hw
      exact (A.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt
end PairRate
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.PairProduct
section -- module Hilbert16.Insertion.PairInverse
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit
variable {V E F G : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type} {l : Filter ι} {x y : ι → V} {U : ι → ℝ} {k : ℕ} {a b c d : ℝ}
namespace PairRate
variable {f g : V → ℝ} (hu : Tendsto U l atTop)
theorem neg {f g : V → E} (h : PairRate l U x y k a b f g) (hu : Tendsto U l atTop) :
    PairRate l U x y k a b (-f) (-g) :=
  h.linear hu (-ContinuousLinearMap.id ℝ E)
private theorem derivative (hf : NearDiff l x f) (hn : ∀ᶠ i in l, f (x i) ≠ 0) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt f⁻¹ (-((f z)⁻¹*(f z)⁻¹) • fderiv ℝ f z) z := by
  filter_upwards [hf,hn] with i hi hn
  filter_upwards [hi,hi.self_of_nhds.continuousAt.tendsto.eventually_ne hn] with z hd hz
  rw [← pow_two,inv_pow]
  exact (hasDerivAt_inv hz).comp_hasFDerivAt z hd.hasFDerivAt
include hu
theorem inverse (h : PairRate l U x y k a b f g)
    (hf : ∀ᶠ i in l, f (x i) ≠ 0) (hg : ∀ᶠ i in l, g (y i) ≠ 0)
    (he : Rate l U (-a) (f⁻¹ ∘ x)) (hh : Rate l U (-a) (g⁻¹ ∘ y)) :
    PairRate l U x y k (-a) b f⁻¹ g⁻¹ := by
  induction k with
  | zero =>
    have ht := he.product hh (v := fun i => (f (x i))⁻¹*(g (y i))⁻¹)
      (Eventually.of_forall fun _ => (norm_mul _ _).le)
    have hz := ht.product h.gap.value.neg (v := fun i => (f (x i))⁻¹*(g (y i))⁻¹ * -(f (x i) - g (y i)))
      (Eventually.of_forall fun _ => (norm_mul _ _).le)
    rw [show -a + -a + (a+b) = -a + b by ring] at hz
    refine ⟨he,hh,hz.congr ?_⟩
    filter_upwards [hf,hg] with i hf hg
    change _ = (f (x i))⁻¹ - (g (y i))⁻¹
    field_simp
    ring
  | succ k ih =>
    have hi := ih h.lower
    have ht := ((hi.bilin hu hi (ContinuousLinearMap.mul ℝ ℝ)).neg hu).bilin hu h.diff (ContinuousLinearMap.lsmul ℝ ℝ)
    rw [show -a + -a + a = -a by ring] at ht
    have ha := derivative h.left.2.1 hf
    have hb := derivative h.right.2.1 hg
    exact construct (JetRate.construct he ha (by rw [sub_zero]; exact ht.left))
      (JetRate.construct hh hb (by rw [sub_zero]; exact ht.right)) hi.gap.value ha hb ht
theorem quotient {p q : V → ℝ} (h : PairRate l U x y k a b f g) (t : PairRate l U x y k a b p q)
    (hf : ∀ᶠ i in l, p (x i) ≠ 0) (hg : ∀ᶠ i in l, q (y i) ≠ 0)
    (he : Rate l U (-a) (p⁻¹ ∘ x)) (hh : Rate l U (-a) (q⁻¹ ∘ y)) :
    Jets l U b x y k (f/p) (g/q) := by
  have ht := h.bilin hu (t.inverse hu hf hg he hh) (ContinuousLinearMap.mul ℝ ℝ)
  rw [add_neg_cancel] at ht
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact ht.jets
end PairRate
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.PairInverse
section -- module Hilbert16.Insertion.GapTransfer
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit
variable {V E F G : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type} {l : Filter ι} {x y : ι → V} {U : ι → ℝ} {k : ℕ} {a b c d : ℝ}
variable {f g h : V → E} {z : ι → V}
namespace JetGap
theorem symm (hh : JetGap l U x y k b f g) : JetGap l U y x k b g f := by
  induction k generalizing E with
  | zero => exact hh.value.neg.congr (Eventually.of_forall fun _ => neg_sub _ _)
  | succ k ih => exact ⟨(ih hh.lower).value,ih hh.2⟩
theorem trans (hh : JetGap l U x y k b f g) (ht : JetGap l U y z k b g h) (hu : Tendsto U l atTop) :
    JetGap l U x z k b f h := by
  induction k generalizing E with
  | zero => exact (hh.value.add ht.value hu).congr (Eventually.of_forall fun _ => sub_add_sub_cancel _ _ _)
  | succ k ih => exact ⟨(ih hh.lower ht.lower).value,ih hh.2 ht.2⟩
theorem transfer (hg : JetGap l U x y k b f g) (hu : Tendsto U l atTop) (ha : a ≤ b)
    (ht : JetRate l U x 0 k a f) (hd : JetRate l U y 0 k c g) :
    JetRate l U y 0 k a g := by
  induction k generalizing E with
  | zero => exact ((hg.symm.value.weaken ha).add ht.value hu).congr (Eventually.of_forall fun _ => sub_add_cancel _ _)
  | succ k ih =>
    refine ⟨(ih hg.lower ht.lower hd.lower).value,hd.2.1,?_⟩
    rw [sub_zero]
    exact ih hg.2 (by simpa only [sub_zero] using ht.2.2) (by simpa only [sub_zero] using hd.2.2)
theorem pair (hg : JetGap l U x y k b f g) (hu : Tendsto U l atTop) (ha : a ≤ b)
    (ht : JetRate l U x 0 k a f) (hd : JetRate l U y 0 k c g) :
    PairRate l U x y k a (b-a) f g :=
  ⟨ht,hg.transfer hu ha ht hd,hg.weaken (by linarith)⟩
end JetGap
namespace PairRate
theorem symm (hh : PairRate l U x y k a b f g) : PairRate l U y x k a b g f :=
  ⟨hh.right,hh.left,hh.gap.symm⟩
theorem of_jets (hh : Jets l U b x y k f g) : PairRate l U x y k 0 b f g := by
  have hr : JetRate l U y 0 k 0 g := by
    induction k generalizing E with
    | zero => exact hh.value.right
    | succ k ih => exact ⟨hh.1.right,hh.2.2.1,by rw [sub_zero]; exact ih hh.2.2.2⟩
  exact ⟨JetRate.of_jets hh,hr,by rw [zero_add]; exact JetGap.compared hh⟩
theorem power {f g : V → ℝ} (hu : Tendsto U l atTop) (hh : PairRate l U x y k a b f g) (n : ℕ) :
    PairRate l U x y k (↑n*a) b (f^n) (g^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Nat.cast_zero,zero_mul]; exact of_jets (Jets.const hu 1)
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ih.bilin hu hh (ContinuousLinearMap.mul ℝ ℝ)
end PairRate
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.GapTransfer
section -- module Hilbert16.Insertion.FilterJets
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit
variable {V E F G : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type} {l : Filter ι} {x y : ι → V} {U : ι → ℝ} {k : ℕ} {a b c d : ℝ}
variable {κ : Type} {p : Filter κ} {σ : κ → ι} {f g : V → E}
theorem gap_pull (h : JetGap l U x y k a f g) (hs : Tendsto σ p l) :
    JetGap p (U ∘ σ) (x ∘ σ) (y ∘ σ) k a f g := by
  induction k generalizing E with
  | zero => exact fun d hd => hs.eventually (h d hd)
  | succ k ih => exact ⟨(ih h.lower).value,ih h.2⟩
theorem rate_pull (h : JetRate l U x 0 k a f) (hs : Tendsto σ p l) :
    JetRate p (U ∘ σ) (x ∘ σ) 0 k a f := by
  induction k generalizing E a with
  | zero => exact fun d hd => hs.eventually (h d hd)
  | succ k ih => exact ⟨(ih h.lower).value,hs.eventually h.2.1,ih h.2.2⟩
theorem jets_pull (h : Jets l U a x y k f g) (hs : Tendsto σ p l) :
    Jets p (U ∘ σ) a (x ∘ σ) (y ∘ σ) k f g :=
  let K := PairRate.of_jets h
  PairRate.jets ⟨rate_pull K.left hs,rate_pull K.right hs,gap_pull K.gap hs⟩
theorem all_filters {P : ι → Prop} (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → ∀ᶠ i in (u : Filter ι), P i) :
    ∀ᶠ i in l, P i := by
  rw [eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  exact fun u hu => le_principal_iff.mpr (h u hu)
theorem jets_descent (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → Jets u U a x y k f g) :
    Jets l U a x y k f g := by
  induction k generalizing E with
  | zero =>
    exact ⟨fun d hd => all_filters fun u hu => (h u hu).value.left d hd,
      fun d hd => all_filters fun u hu => (h u hu).value.right d hd,
      fun d hd => all_filters fun u hu => (h u hu).value.diff d hd⟩
  | succ k ih =>
    exact ⟨(ih fun u hu => (h u hu).lower).value,all_filters fun u hu => (h u hu).2.1,
      all_filters fun u hu => (h u hu).2.2.1,ih fun u hu => (h u hu).2.2.2⟩
theorem jets_weaken (h : Jets l U a x y k f g) (hb : b ≤ a) : Jets l U b x y k f g :=
  ((PairRate.of_jets h).weaken le_rfl (add_le_add_right hb 0)).jets
theorem jets_symm (h : Jets l U a x y k f g) : Jets l U a y x k g f := (PairRate.of_jets h).symm.jets
theorem jets_trans {h : V → E} {z : ι → V}
    (hf : Jets l U a x y k f g) (hg : Jets l U a y z k g h) (hu : Tendsto U l atTop) :
    Jets l U a x z k f h :=
  let F := PairRate.of_jets hf
  let G := PairRate.of_jets hg
  PairRate.jets ⟨F.left,G.right,F.gap.trans G.gap hu⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.FilterJets
section -- module Hilbert16.Insertion.SharpWeight
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}
public def IntervalPower (D : Floor l) (q : ℕ) (v : ι → ℝ) := ∀ᶠ i in l, D.r i^q ≤ v i ∧ v i ≤ 1
public structure Sharp (l : Filter ι) (U : ι → ℝ) (a : ℝ) (v : ι → ℝ) : Prop where
  nonzero : ∀ᶠ i in l, v i ≠ 0
  rate : Rate l U a v
  inverse : Rate l U (-a) v⁻¹
variable {D : Floor l} {v : ι → ℝ} {q : ℕ}
theorem interval_power (hv : D.Visible v) (ht : ∀ᶠ i in l, 0 < v i ∧ v i ≤ 1) :
    ∃ q, IntervalPower D q v := by
  obtain ⟨q,b,hb,hh⟩ := hv
  refine ⟨q+1,?_⟩
  filter_upwards [ht,hh,D.pos,D.zero.eventually (eventually_le_nhds hb)] with i hi hh hr he
  rw [Real.norm_eq_abs,abs_of_pos hi.1] at hh
  rw [pow_succ']
  exact ⟨(mul_le_mul_of_nonneg_right he (by positivity)).trans hh,hi.2⟩
theorem sharp_of_log (ht : Tendsto U l atTop) (hv : ∀ᶠ i in l, 0 < v i)
    (h : Tendsto (fun i => -Real.log (v i) / U i) l (𝓝 a)) : Sharp l U a v := by
  refine ⟨hv.mono fun _ hi => hi.ne',?_,?_⟩
  · intro d hd
    filter_upwards [h.eventually (eventually_ge_nhds hd),hv,ht.eventually_gt_atTop 0] with i hi hv hu
    rw [Real.norm_eq_abs,abs_of_pos hv,← Real.exp_log hv,Real.exp_le_exp]
    linarith [(le_div_iff₀ hu).mp hi]
  intro d hd
  filter_upwards [h.eventually (eventually_le_nhds (show a < -d by linarith)),hv,ht.eventually_gt_atTop 0] with i hi hv hu
  change ‖(v i)⁻¹‖ ≤ _
  rw [norm_inv,Real.norm_eq_abs,abs_of_pos hv,← Real.exp_log hv,← Real.exp_neg,Real.exp_le_exp]
  exact (div_le_iff₀ hu).mp hi
theorem IntervalPower.sharp (h : IntervalPower D q v) (u : Ultrafilter ι) (hu : (u : Filter ι) ≤ l) :
    ∃ a ∈ Icc 0 (q:ℝ), Sharp u (clock D) a v := by
  let t := fun i => -Real.log (v i) / clock D i
  have hp : ∀ᶠ i in l, 0 < v i := (D.pos.and h).mono fun _ hi => (pow_pos hi.1 _).trans_le hi.2.1
  have ht : ∀ᶠ i in l, t i ∈ Icc 0 (q:ℝ) := by
    filter_upwards [h,hp,(time D).eventually_gt_atTop 0,weight D q] with i hi hp ht he
    have hh := Real.log_le_log (Real.exp_pos _) (he.le.trans hi.1)
    rw [Real.log_exp] at hh
    exact ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le hi.2)) ht.le,(div_le_iff₀ ht).mpr (by linarith)⟩
  obtain ⟨a,ha,he⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map t) (ht.filter_mono hu)
  exact ⟨a,ha,sharp_of_log ((time D).mono_left hu) (hp.filter_mono hu) he⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.SharpWeight
section -- module Hilbert16.Insertion.TransferPower
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}
variable {u v : ι → ℝ}
theorem rate_zero {E : Type} [NormedAddCommGroup E] {u : ι → E}
    (h : Rate l U a u) (ht : Tendsto U l atTop) (ha : 0 < a) : Tendsto u l (𝓝 0) :=
  squeeze_zero_norm' (h (a/2) (half_lt_self ha))
    (Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos ha))))
theorem sharp_ratio (hu : Sharp l U a u) (ht : Tendsto U l atTop) (ha : a < b)
    (hv : Rate l U b (fun i => u i-v i)) : Tendsto (fun i => v i / u i) l (𝓝 1) := by
  have he := hv.product hu.inverse (v := fun i => (u i - v i) * (u i)⁻¹)
    (Eventually.of_forall fun _ => (norm_mul _ _).le)
  have hf := (rate_zero he ht (by linarith)).const_sub 1
  rw [sub_zero] at hf
  refine hf.congr' ?_
  filter_upwards [hu.nonzero] with i hi
  rw [sub_mul,mul_inv_cancel₀ hi,sub_sub_cancel,div_eq_mul_inv]
theorem Sharp.ratio {c : ℝ} (hu : Sharp l U a u) (ht : Tendsto U l atTop) (hc : c ≠ 0)
    (hr : Tendsto (fun i => v i / u i) l (𝓝 c)) : Sharp l U a v := by
  have hf := Rate.bounded ht (hr.norm.eventually (eventually_le_nhds (lt_add_one _)))
  have hg := Rate.bounded ht ((hr.inv₀ hc).norm.eventually (eventually_le_nhds (lt_add_one _)))
  have he := hr.eventually_ne hc
  refine ⟨he.mono fun _ h => (div_ne_zero_iff.mp h).1,?_,?_⟩
  · rw [← zero_add a]
    refine hf.product hu.rate ?_
    filter_upwards [he] with i hi
    rw [← norm_mul,div_mul_cancel₀ _ (div_ne_zero_iff.mp hi).2]
  rw [← zero_add (-a)]
  refine hg.product hu.inverse ?_
  filter_upwards [he] with i hi
  change ‖(v i)⁻¹‖ ≤ ‖(v i/u i)⁻¹‖ * ‖(u i)⁻¹‖
  rw [← norm_mul,← mul_inv,div_mul_cancel₀ _ (div_ne_zero_iff.mp hi).2]
theorem floor_rate {E : Type} [NormedAddCommGroup E] {u : ι → E} {D : Floor l} (q : ℕ)
    {c : ℝ} (h : ∀ᶠ i in l, ‖u i‖ ≤ c * D.r i^q) : Rate l (clock D) q u := by
  have hr : Rate l (clock D) q (fun i => D.r i^q) := by
    intro d hd
    filter_upwards [weight D q,(time D).eventually_ge_atTop 0] with i hi ht
    rw [← hi,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hd.le) ht
  rw [← zero_add (q:ℝ)]
  refine (Rate.const (time D) c).product hr ?_
  filter_upwards [h,D.pos] with i hi hp
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pow_pos hp _)]
  exact hi.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.TransferPower
section -- module Hilbert16.Insertion.NormalizedJets
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit
variable {V E F G : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type} {l : Filter ι} {x y : ι → V} {U : ι → ℝ} {k : ℕ} {a b c d : ℝ}
variable {f g p q : V → ℝ} {L : Floor l} {N : ℕ}
public def Dampens (l : Filter ι) (U : ι → ℝ) (x : ι → V) (k : ℕ) (p : V → ℝ) :=
  ∀ n : ℕ, 0 < n → ∃ g : V → ℝ, g^n = p ∧ JetRate l U x 0 k 0 g
theorem Dampens.pull {K : Type} {t : Filter K} {σ : K → ι} (hm : Dampens l U x k p)
    (hs : Tendsto σ t l) : Dampens t (U ∘ σ) (x ∘ σ) k p := by
  intro n hn
  obtain ⟨g,he,hg⟩ := hm n hn
  exact ⟨g,he,rate_pull hg hs⟩
theorem JetGap.regular_division (ht : Tendsto U l atTop) (hn : a < b)
    (hp : Sharp l U a (p ∘ x))
    (hv : JetRate l U x 0 k a p) (hf : JetRate l U x 0 k a f)
    (hg : JetRate l U y 0 k c g) (hq : JetRate l U y 0 k d q)
    (he : JetGap l U x y k b f g) (hr : JetGap l U x y k b p q) :
    Jets l U (b-a) x y k (f/p) (g/q) := by
  have hs := hp.ratio ht one_ne_zero (sharp_ratio (v := q ∘ y) hp ht hn hr.value)
  exact (he.pair ht hn.le hf hg).quotient ht (hr.pair ht hn.le hv hq) hp.nonzero hs.nonzero hp.inverse hs.inverse
open Reexpansion (clock time)
theorem normalized_jets (hn : (N:ℝ) < b) (hp : IntervalPower L N (p ∘ x))
    (hw : Dampens l (clock L) x k p) (hf : JetRate l (clock L) x 0 k 0 (f/p))
    (he : Jets l (clock L) b x y k f g) (hr : Jets l (clock L) b x y k p q) :
    Jets l (clock L) (b-N) x y k (f/p) (g/q) := by
  apply jets_descent
  intro u hu
  obtain ⟨a,ha,hp⟩ := hp.sharp u hu
  have ht := (time L).mono_left hu
  have hs : Tendsto id (u : Filter ι) l := tendsto_id.mono_left hu
  have hv := many_roots ht hp.rate (hw.pull hs)
  have hj := (rate_pull hf hs).bilin hv ht (ContinuousLinearMap.mul ℝ ℝ)
  rw [zero_add] at hj
  have he' := jets_pull he hs
  have hr' := jets_pull hr hs
  have hg : JetRate (u : Filter ι) (clock L) x 0 k a f := by
    cases k with
    | zero => exact hj.value.congr (hp.nonzero.mono fun i hi => div_mul_cancel₀ _ hi)
    | succ k =>
      refine hj.congr ?_
      filter_upwards [hp.nonzero,hv.2.1] with i hi hz
      exact (hz.self_of_nhds.continuousAt.tendsto.eventually_ne hi).mono fun z hz => div_mul_cancel₀ _ hz
  exact jets_weaken (JetGap.regular_division ht (ha.2.trans_lt hn) hp hv hg
    (PairRate.of_jets he').right (PairRate.of_jets hr').right (JetGap.compared he') (JetGap.compared hr'))
    (sub_le_sub_left ha.2 _)
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.NormalizedJets
section -- module Hilbert16.Insertion.AxialGap
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}
theorem axial_diff {z : V} (hf : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t) (v : V) (k : ℕ) :
    axial f (k+1) v z = axial (Scales.diff f v) k v z := by
  let γ := fun t : ℝ => z + t • v
  have hd (t) : HasDerivAt γ v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z
  have ht := (hd 0).continuousAt.tendsto
  rw [show γ 0 = z by simp [γ]] at ht
  have he : deriv (f ∘ γ) =ᶠ[𝓝 0] Scales.diff f v ∘ γ :=
    (ht.eventually hf).mono fun t h => (h.hasFDerivAt.comp_hasDerivAt t (hd t)).deriv
  change iteratedDeriv (k+1) (f ∘ γ) 0 = _
  rw [iteratedDeriv_succ']
  exact he.iteratedDeriv_eq k
theorem axial_gap {y : ι → V} (h : Implicit.Jets l U a x y k f g) (hu : Tendsto U l atTop) (v : V) :
    Rate l U a (fun i => axial f k v (x i) - axial g k v (y i)) := by
  induction k generalizing f g with
  | zero => simpa only [axial_zero,comp_apply] using h.value.diff
  | succ k ih =>
    have hd : Implicit.Jets l U a x y k (Scales.diff f v) (Scales.diff g v) :=
      h.2.2.2.linear hu (ContinuousLinearMap.apply ℝ ℝ v)
    refine (ih hd).congr ?_
    filter_upwards [h.2.1,h.2.2.1] with i hf hg
    rw [axial_diff hf,axial_diff hg]
variable {B : Box} {u : B.Scalar}
theorem sample_full (u : B.Scalar) (v : B.Y) (k i : ℕ) : B.sampleJet u k v i = axial u k (0,v) (B.atHit i) := by
  unfold Box.sampleJet axial Box.atHit
  congr 2
  funext z
  simp
theorem jet_decay {U : ℕ → ℝ} (hu : Tendsto U atTop atTop) (ha : 0 < a)
    (h : ∀ k, JetRate atTop U B.atHit 0 k a u) : B.JetZero u := by
  intro k v
  have he := rate_zero (axial_gap ((h k).jets ha.le) hu (0,v)) hu ha
  refine he.congr' (Eventually.of_forall fun i => ?_)
  rw [sample_full]
  simp [axial]
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.AxialGap
section -- module Hilbert16.Insertion.MatchedSolve
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}
variable {K : GraphRules} {B : Vertex K} {F G : B.box.Scalar} {A : B.box.Axis}
  {p : ℕ → B.points} {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) {c : ℝ} (hc : 0 < c)
  (h : ∀ k, Implicit.Jets atTop u c p B.box.atHit k F G)
include hu hc h
theorem sample_difference (k : ℕ) (v : B.box.Y) :
    Tendsto (fun i => axial F k (0,v) (p i) - B.box.sampleJet G k v i) atTop (𝓝 0) := by
  simp only [sample_full]
  exact rate_zero (axial_gap (h k) hu _) hu hc
theorem sample_limit {k : ℕ} {v : B.box.Y} {b : ℝ}
    (ht : Tendsto (fun i => axial F k (0,v) (p i)) atTop (𝓝 b)) :
    Tendsto (B.box.sampleJet G k v) atTop (𝓝 b) := by
  simpa only [sub_sub_cancel,sub_zero] using ht.sub (sample_difference hu hc h k v)
theorem sample_bound (ht : ∀ k v, ∃ M : ℝ, ∀ᶠ i in atTop, ‖axial F k (0,v) (p i)‖ ≤ M) :
    B.box.JetBound G := by
  intro k v
  obtain ⟨M,ht⟩ := ht k v
  have hs := (sample_difference hu hc h k v).norm
  rw [norm_zero] at hs
  refine ⟨M+1,?_⟩
  filter_upwards [ht,hs.eventually (eventually_le_nhds zero_lt_one)] with i hi hh
  linarith [norm_sub_norm_le (B.box.sampleJet G k v i) (axial F k (0,v) (p i)),
    norm_sub_rev (B.box.sampleJet G k v i) (axial F k (0,v) (p i))]
omit hu hc h
theorem sample_simple (W : K.WidthRules) (hf : G ∈ K.algebra B.chart)
    (hb : B.box.JetBound G) (hz : ∀ᶠ i in atTop, G (B.box.atHit i) = 0)
    {d : ℝ} (hd : d ≠ 0) (ht : Tendsto (B.box.sampleJet G 1 A.dir) atTop (𝓝 d)) :
    ∃ (C : A.Simple G) (H : StateGraph B.system A.rest), K.good H ∧ K.Section B.graph H C ∧
      H.push =ᶠ[A.rest.nearby] B.graph.push ∘ ZeroGraph.embed C := by
  have hs := GraphRules.Signed.intro B.graph B.good hf
  have hv := hs.limit_of_jets hb (tendsto_const_nhds.congr' (hz.mono fun _ he => he.symm))
  obtain ⟨g,_,hg⟩ := hs.limits_of_jets hb
  have he : axial g 1 A.dir B.box.b = d := tendsto_nhds_unique (hg.sample _ _) ht
  have hh : Tendsto (vertical (A.field G) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 d) := by
    rw [← he,← A.read_coords B.box.b,Axis.dir,A.axial_vertical]
    exact A.vertical_limit hg 1
  have hc : Nonempty (A.Simple G) := by
    have hv' : Tendsto (vertical (A.field G) 0) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 0) := by
      rw [vertical_zero]; exact hv.comp A.put_limit
    simpa only [Nat.sub_self,vertical_zero] using contact one_pos hd (A.analytic_field hg) hh hv'
  obtain ⟨C⟩ := hc
  obtain ⟨H,hH,_,_,he,hp⟩ := W.simple_graph B.good hf C hv hd hh
  exact ⟨C,H,hH,⟨ZeroGraph.root C hv hd hh,hp⟩,he⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.MatchedSolve
section -- module Hilbert16.Insertion.AlongSolve
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}
variable {B : Box} (A : B.Axis) {F G : B.Scalar} {s t : A.rest.Scalar}
  {x y : ι → A.rest.X × A.rest.Y}
public structure SolvesAt (l : Filter ι) (x : ι → A.rest.X × A.rest.Y) (F : B.Scalar) (s : A.rest.Scalar) : Prop where
  root : ∀ᶠ i in l, AnalyticAt ℝ s (x i)
  eqn : ∀ᶠ i in l, F ∘ A.plan s =ᶠ[𝓝 (x i)] 0
  field : ∀ᶠ i in l, AnalyticAt ℝ F (A.plan s (x i))
  slope : ∃ c : ℝ, c ≠ 0 ∧ Tendsto (Scales.diff F (0,A.dir) ∘ A.plan s ∘ x) l (𝓝 c)
variable {A}
theorem solves_at (h : A.RootGraph F s) (ha : ∀ᶠ z in B.ranges, AnalyticAt ℝ F z) (hx : Tendsto x l A.rest.ranges) :
    SolvesAt A l x F s := by
  obtain ⟨c,hc,ht⟩ := h.derivative_limit ha
  exact ⟨hx.eventually h.analytic,hx.eventually (eventually_bind.mp h.zero),(h.plan_goes.comp hx).eventually ha,
    c,hc,ht.comp ((h.plan_goes.comp hx).mono_right B.ranges_le_nearby)⟩
theorem SolvesAt.regular (h : SolvesAt A l x F s) (hu : Tendsto U l atTop) :
    RegularAlong l U x (A.field F) s := by
  obtain ⟨c,hc,ht⟩ := h.slope
  let D := ds (A.field F)
  let J := ContinuousLinearMap.mul ℝ ℝ c
  have hj : IsUnit J := ContinuousLinearMap.isUnit_iff_bijective.mpr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : ℝ ≃L[ℝ] ℝ).bijective
  have hd : Tendsto (D ∘ Implicit.graph s ∘ x) l (𝓝 J) := by
    refine (((ContinuousLinearMap.mul ℝ ℝ).continuous.tendsto c).comp ht).congr' ?_
    filter_upwards [h.field] with i hi
    refine ContinuousLinearMap.ext_ring ?_
    change Scales.diff F (0,A.dir) (A.plan s (x i)) * 1 = fderiv ℝ (A.field F) (x i,s (x i)) (0,1)
    change AnalyticAt ℝ F (A.put (x i,s (x i))) at hi
    rw [mul_one,Axis.field,(hi.differentiableAt.hasFDerivAt.comp _ (A.has_put _)).fderiv]
    rfl
  constructor
  · filter_upwards [h.root,h.eqn,h.field,hd.eventually (Units.isOpen.eventually_mem hj)] with i hr he hf hi
    change AnalyticAt ℝ F (A.put (x i,s (x i))) at hf
    have hh : AnalyticAt ℝ (A.field F) (x i,s (x i)) := hf.comp (A.analytic _)
    have hg : ContinuousAt (Implicit.graph s) (x i) := continuousAt_id.prodMk hr.continuousAt
    have ht : ContinuousAt D (x i,s (x i)) := hh.fderiv.continuousAt.clm_comp continuousAt_const
    filter_upwards [hr.eventually_analyticAt,eventually_eventually_nhds.mpr he,hg.eventually hh.eventually_analyticAt,
      hg.eventually (ht.eventually (Units.isOpen.eventually_mem hi))] with z hr he hf hi
    exact ⟨he,hr.differentiableAt,hf.differentiableAt,hi⟩
  have hh : ContinuousAt Ring.inverse J := by
    obtain ⟨v,hv⟩ := hj
    rw [← hv]
    exact (hasFDerivAt_ringInverse (𝕜 := ℝ) v).continuousAt
  exact Rate.bounded hu ((hh.tendsto.comp hd).norm.eventually (eventually_le_nhds (lt_add_one _)))
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.AlongSolve
section -- module Hilbert16.Insertion.JetsAlong
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit
variable {V E F G : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type} {l : Filter ι} {x y : ι → V} {U : ι → ℝ} {k : ℕ} {a b c d : ℝ}
variable {f g : V → E} {p q : ι → V} {r s : E → F} (hu : Tendsto U l atTop)
theorem jets_points (h : Jets l U a x y k f g) (hx : x =ᶠ[l] p) (hy : y =ᶠ[l] q) :
    Jets l U a p q k f g := by
  induction k generalizing E with
  | zero => exact h.value.congr (hx.fun_comp f) (hy.fun_comp g)
  | succ k ih => exact ⟨(ih h.lower).value,(hx.and h.2.1).mono fun _ h => h.1 ▸ h.2,
       (hy.and h.2.2.1).mono fun _ h => h.1 ▸ h.2,ih h.2.2.2⟩
theorem jets_same (h : JetRate l U x 0 k 0 f) : Jets l U a x x k f f :=
  PairRate.jets ⟨h,h,JetGap.equal _⟩
include hu in
theorem jets_along (h : Jets l U a (f ∘ x) (g ∘ y) k r s)
    (hf : NearDiff l x f) (hg : NearDiff l y g) (hd : Jets l U a x y k (fderiv ℝ f) (fderiv ℝ g)) :
    Jets l U a x y k (r ∘ f) (s ∘ g) := by
  cases k with
  | zero => exact h
  | succ k => exact h.comp_succ hf hg hd.lower hu
include hu in
theorem jets_affine (h : Jets l U a (f ∘ x) (f ∘ y) k r s) (L : V →L[ℝ] E) (he : ∀ z, HasFDerivAt f L z) :
    Jets l U a x y k (r ∘ f) (s ∘ f) := by
  have hf (z : ι → V) : NearDiff l z f := Eventually.of_forall fun _ => Eventually.of_forall fun z => (he z).differentiableAt
  refine jets_along hu h (hf _) (hf _) ?_
  rw [show fderiv ℝ f = fun _ => L from funext fun z => (he z).fderiv]
  exact Jets.const hu L
include hu in
theorem jets_of_error (ha : 0 ≤ a) (h : JetRate l U x 0 k a (f-g)) (hf : JetRate l U x 0 k 0 f) :
    Jets l U a x x k f g := by
  have hs := ((jets_same (a := a) hf).add ((jets_symm (h.jets ha)).neg hu) hu)
  refine hs.congr (Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp)
theorem Core.axial_bound {l : Filter V} {f : V → ℝ} (h : Core l f) (v : V) (k : ℕ) :
    ∃ b, ∀ᶠ z in l, ‖axial f k v z‖ ≤ b := by
  induction k generalizing f with
  | zero => simpa only [axial_zero] using h.value
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih (h.diff.map (ContinuousLinearMap.apply ℝ ℝ v))
    refine ⟨b,?_⟩
    filter_upwards [hb,h.analytic] with z hb ha
    rw [axial_diff (ha.eventually_analyticAt.mono fun _ hz => hz.differentiableAt)]
    exact hb
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.JetsAlong
section -- module Hilbert16.Insertion.SolveJets
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}
variable {B : Box} (A : B.Axis) {F G : B.Scalar} {s t : A.rest.Scalar}
  {x y : ι → A.rest.X × A.rest.Y}
variable {A} (hu : Tendsto U l atTop) (hf : SolvesAt A l x F s) (hg : SolvesAt A l y G t)
  (hv : Implicit.Compared l U a (s ∘ x) (t ∘ y))
  (he : ∀ k, Implicit.Jets l U a (A.plan s ∘ x) (A.plan t ∘ y) k F G)
include hu hf hg hv he
theorem solve_jets : Implicit.Jets l U a x y k s t := by
  cases k with
  | zero => exact hv
  | succ k =>
    have ht : Implicit.Jets l U a (Implicit.graph s ∘ x) (Implicit.graph t ∘ y) (k+1) (A.field F) (A.field G) :=
      jets_affine hu (x := Implicit.graph s ∘ x) (y := Implicit.graph t ∘ y) (f := A.put) (he (k+1)) A.turn A.has_put
    exact Implicit.Jets.implicit hu (hf.regular hu) (hg.regular hu) hv ht.2.2.2
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : B.X × B.Y → E}
theorem solve_pull (h : Implicit.Jets l U a (A.plan s ∘ x) (A.plan t ∘ y) k f g) :
    Implicit.Jets l U a x y k (f ∘ A.plan s) (g ∘ A.plan t) := by
  have ht := jets_affine hu (x := Implicit.graph s ∘ x) (y := Implicit.graph t ∘ y) (f := A.put) h A.turn A.has_put
  exact Implicit.Jets.graph ht (solve_jets hu hf hg hv he) hu
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.SolveJets
section -- module Hilbert16.Insertion.StackRow
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {P V E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
public structure Split (V E : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  e : (E × ℝ) ≃L[ℝ] V
  origin : V
namespace Split
variable (A : Split V E)
public def read (y : E × ℝ) : V := A.origin + A.e y
public def dir := A.e (0,1)
public def plan (t : P × E → ℝ) (z : P × E) := (z.1,A.read (z.2,t z))
public structure Regular (x : ℕ → P × E) (f : P × V → ℝ) (t : P × E → ℝ) : Prop where
  limit : ∃ c : ℝ, Tendsto (t ∘ x) atTop (𝓝 c)
  root : ∀ᶠ i in atTop, AnalyticAt ℝ t (x i)
  eqn : ∀ᶠ i in atTop, f ∘ A.plan t =ᶠ[𝓝 (x i)] 0
  core : Core (map (A.plan t ∘ x) atTop) f
  slope : ∃ c : ℝ, c ≠ 0 ∧ Tendsto (Scales.diff f (0,A.dir) ∘ A.plan t ∘ x) atTop (𝓝 c)
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem analytic {t : P × E → ℝ} {z : P × E} (ht : AnalyticAt ℝ t z) : AnalyticAt ℝ (A.plan t) z :=
  analyticAt_fst.prod (analyticAt_const.add ((A.e.analyticAt _).comp (analyticAt_snd.prod ht)))
public abbrev of {B : Box} (A : B.Axis) : Split B.Y A.E := ⟨A.e,A.origin⟩
end Split
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
theorem Core.refine {l m : Filter P} {f : P → V} (h : Core l f) (hm : m ≤ l) : Core m f :=
  ⟨h.analytic.filter_mono hm,fun k => (h.bound k).imp fun _ ht => ht.filter_mono hm⟩
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
theorem Core.replace {l : Filter P} {f g : P → V} (h : Core l f) (he : ∀ᶠ z in l, f =ᶠ[𝓝 z] g) :
    Core l g := by
  refine ⟨(h.analytic.and he).mono fun _ h => h.1.congr h.2,fun k => ?_⟩
  obtain ⟨c,hc⟩ := h.bound k
  exact ⟨c,(hc.and he).mono fun _ h => (h.2.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds ▸ h.1⟩
variable {A : Split V E} {x y : ℕ → P × E} {f g : P × V → ℝ} {t : P × E → ℝ}
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Split.Regular.congr (h : A.Regular x f t) (he : ∀ᶠ i in atTop, f =ᶠ[𝓝 (A.plan t (x i))] g) :
    A.Regular x g t := by
  obtain ⟨d,hd,ht⟩ := h.slope
  refine ⟨h.limit,h.root,?_,h.core.replace he,d,hd,ht.congr' ?_⟩
  · filter_upwards [h.eqn,h.root,he] with i hi hu he
    exact EventuallyEq.trans ((A.analytic hu).continuousAt.eventually he.symm) hi
  exact he.mono fun _ hx => congrArg (fun d : P × V →L[ℝ] ℝ => d (0,A.dir)) hx.fderiv_eq
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.StackRow
section -- module Hilbert16.Insertion.Stack
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
namespace Workspace
public def factor (a : Exponent (D.n+1)) := D.W.monomial a ∘ W.physical
public def trace (p : X D.f × V → W.Ord) (z : X D.f × V) : W.Inputs := (z.1,p z)
public def row (F : W.Inputs → E) (u : E →L[ℝ] ℝ) (a : Exponent (D.n+1)) := (u ∘ F) / W.factor a
public inductive Stack (W : Workspace B D) (F : W.Inputs → E) (L : HitFloor) :
    {V : Type} → [NormedAddCommGroup V] → [NormedSpace ℝ V] → [FiniteDimensional ℝ V] →
    (X D.f × V → W.Ord) → (ℕ → X D.f × V) → Prop
  | start {V : Type}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (e : V ≃L[ℝ] W.Ord)
      (x : ℕ → X D.f × V) : Stack W F L (e ∘ Prod.snd) x
  | solve {V T : Type}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      (A : Split V T) (t : X D.f × T → ℝ) (p : X D.f × V → W.Ord) (x : ℕ → X D.f × T)
      (head : Stack W F L p (A.plan t ∘ x))
      (u : E →L[ℝ] ℝ) (a : Exponent (D.n+1)) (ha : 0 ≤ a)
      (hv : L.Visible (W.factor a ∘ W.trace p ∘ A.plan t ∘ x))
      (hr : A.Regular x (W.row F u a ∘ W.trace p) t) :
      Stack W F L (p ∘ A.plan t) x
  | germ {V : Type}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      {p q : X D.f × V → W.Ord} {x y : ℕ → X D.f × V}
      (head : Stack W F L p x) (he : Implicit.NearEq atTop x p q) (hy : x =ᶠ[atTop] y) : Stack W F L q y
namespace Stack
variable {W} {F : W.Inputs → E} {L : HitFloor} {p : X D.f × V → W.Ord} {x : ℕ → X D.f × V}
theorem analytic (h : W.Stack F L p x) : ∀ᶠ i in atTop, AnalyticAt ℝ p (x i) := by
  induction h with
  | start e _ => exact Eventually.of_forall fun _ => (e.analyticAt _).comp analyticAt_snd
  | solve A t p x _ u a ha hv hr ih =>
    filter_upwards [ih,hr.root] with i hi ht
    exact hi.comp_of_eq (A.analytic ht) rfl
  | germ _ he hy ih =>
    filter_upwards [ih,he,hy] with i hi he hy
    rw [← hy]; exact hi.congr he
theorem extend {H : Type}
      [NormedAddCommGroup H] [NormedSpace ℝ H] {G : W.Inputs → H} (r : H →L[ℝ] E) (he : F = r ∘ G)
    (h : W.Stack F L p x) : W.Stack G L p x := by
  subst F
  induction h with
  | start => exact .start _ _
  | solve A t p x _ u a ha hv hr ih => exact .solve A t p x ih (u.comp r) a ha hv hr
  | germ _ he hy ih => exact ih.germ he hy
end Stack
end Workspace
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Stack
section -- module Hilbert16.Insertion.StackLift
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V T H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
namespace Split
variable (A : Split V T) (H)
public def extend : Split (V × H) (T × H) where
  e := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (A.e (z.1.1,z.2),z.1.2)
      invFun := fun z => (((A.e.symm z.1).1,z.2),(A.e.symm z.1).2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp
      map_add' := fun z q => Prod.ext (A.e.map_add (z.1.1,z.2) (q.1.1,q.2)) rfl
      map_smul' := fun r z => Prod.ext (A.e.map_smul r (z.1.1,z.2)) rfl }
  origin := (A.origin,0)
theorem extend_read (z : T × H) (t : ℝ) : (A.extend H).read (z,t) = (A.read (z.1,t),z.2) :=
  Prod.ext rfl (zero_add _)
end Split
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
variable {β : Type} {D' : System β} (Z : Workspace B D')
namespace Workspace
public structure Extra (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  pref : W.Prefix Z
  block : Z.Ord ≃L[ℝ] (W.Ord × H)
  first : ∀ z, (block z).1 = pref.ordinary z
variable {W Z}
namespace Extra
variable (M : W.Extra Z H) (V)
public def prev : X D'.f × (V × H) →L[ℝ] X D.f × V := M.pref.ambient.first.prodMap (ContinuousLinearMap.fst ℝ _ _)
variable {V}
public def push (p : X D.f × V → W.Ord) (w : X D'.f × (V × H)) := M.block.symm (p (M.prev V w),w.2.2)
omit [FiniteDimensional ℝ H] in
theorem square (p : X D.f × V → W.Ord) (w) : M.pref.drop (Z.trace (M.push p) w) = W.trace p (M.prev V w) := by
  have hu := congrArg Prod.fst (M.pref.old (Z.trace (M.push p) w))
  refine Prod.ext hu ?_
  rw [M.pref.state,← M.first]
  exact congrArg Prod.fst (M.block.apply_symm_apply _)
theorem commute (A : Split V T) (s : X D.f × T → ℝ) :
    M.prev V ∘ (A.extend H).plan (s ∘ M.prev T) = A.plan s ∘ M.prev T := rfl
theorem turn (A : Split V T) : M.prev V (0,(A.extend H).dir) = (0,A.dir) := Prod.ext (map_zero M.pref.ambient.first) rfl
theorem plans (A : Split V T) (p : X D.f × V → W.Ord) (s : X D.f × T → ℝ) :
    M.push (p ∘ A.plan s) = M.push p ∘ (A.extend H).plan (s ∘ M.prev T) := by
  funext w
  change M.block.symm (_,_) = M.block.symm (_,0 + w.2.2)
  rw [zero_add]; rfl
end Extra
omit [FiniteDimensional ℝ H] in
theorem Prefix.factor (P : W.Prefix Z) {a} (ha : 0 ≤ a) :
    ∃ b, 0 ≤ b ∧ W.factor a ∘ P.drop = Z.factor b := by
  obtain ⟨b,hb,he⟩ := P.ambient.nonneg_mono ha
  exact ⟨b,hb,funext fun z => (congrArg _ (P.old z)).trans (congrFun he (Z.physical z))⟩
end Workspace
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.StackLift
section -- module Hilbert16.Insertion.StackPre
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {P V E Q T H : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
namespace Split
variable {A : Split V E} {C : Split T H} {z : ℕ → Q × H} {x : ℕ → P × E}
    {f : P × V → ℝ} {s : P × E → ℝ}
theorem Regular.pre (L : Q × T →L[ℝ] P × V) (M : Q × H →L[ℝ] P × E)
    (he : M ∘ z =ᶠ[atTop] x) (hu : L ∘ C.plan (s ∘ M) = A.plan s ∘ M)
    (hv : L (0,C.dir) = (0,A.dir)) (h : A.Regular x f s) :
    C.Regular z (f ∘ L) (s ∘ M) := by
  have hc : L ∘ C.plan (s ∘ M) ∘ z =ᶠ[atTop] A.plan s ∘ x := by
    rw [← comp_assoc,hu,comp_assoc]; exact he.fun_comp _
  have ht : Tendsto L (map (C.plan (s ∘ M) ∘ z) atTop) (map (A.plan s ∘ x) atTop) :=
    tendsto_map'_iff.mpr (tendsto_map.congr' hc.symm)
  obtain ⟨c,hr⟩ := h.limit
  obtain ⟨d,hd,hs⟩ := h.slope
  refine ⟨⟨c,hr.congr' (he.symm.fun_comp s)⟩,?_,?_,h.core.pre L ht,d,hd,hs.congr' ?_⟩
  · filter_upwards [h.root,he] with i hi he
    exact hi.comp_of_eq (M.analyticAt _) he
  · rw [comp_assoc,hu,← comp_assoc]
    filter_upwards [he,h.eqn] with i hi he
    change M (z i) = x i at hi
    rw [← hi] at he
    exact (M.continuous.tendsto _).eventually he
  filter_upwards [hc,tendsto_map.eventually h.core.analytic] with i hi hf
  let q := C.plan (s ∘ M) (z i)
  change L q = A.plan s (x i) at hi
  change fderiv ℝ f (A.plan s (x i)) (0,A.dir) = fderiv ℝ (f ∘ L) q (0,C.dir)
  change AnalyticAt ℝ f (A.plan s (x i)) at hf
  rw [← hi] at hf ⊢
  rw [fderiv_comp q hf.differentiableAt L.differentiableAt,L.fderiv,ContinuousLinearMap.comp_apply,hv]
end Split
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.StackPre
section -- module Hilbert16.Insertion.StackGrowth
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V H E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
variable {β : Type} {D' : System β} (Z : Workspace B D')
namespace Workspace
variable {W Z} (M : W.Extra Z H) {F : W.Inputs → E} {L : HitFloor}
    {p : X D.f × V → W.Ord} {x : ℕ → X D.f × V}
theorem Stack.lift (h : W.Stack F L p x) {z : ℕ → X D'.f × (V × H)} (hz : M.prev V ∘ z =ᶠ[atTop] x) :
    Z.Stack (F ∘ M.pref.drop) L (M.push p) z := by
  induction h with
  | start e _ => exact .start ((e.prodCongr (ContinuousLinearEquiv.refl ℝ H)).trans M.block.symm) z
  | @solve V T _ _ _ _ _ _ A t p x hp u a ha hv hr ih =>
    let A' := A.extend H
    let s := t ∘ M.prev T
    have he : M.prev V ∘ A'.plan s ∘ z =ᶠ[atTop] A.plan t ∘ x := by
      rw [← comp_assoc,M.commute,comp_assoc]
      exact hz.fun_comp _
    obtain ⟨b,hb,hg⟩ := M.pref.factor ha
    have hs : Z.factor b ∘ Z.trace (M.push p) = W.factor a ∘ W.trace p ∘ M.prev V := by
      rw [← hg]
      exact funext fun w => congrArg _ (M.square p w)
    have hy : L.Visible (Z.factor b ∘ Z.trace (M.push p) ∘ A'.plan s ∘ z) := by
      rw [← comp_assoc (Z.factor b),hs]
      exact hv.congr (he.symm.fun_comp (W.factor a ∘ W.trace p))
    have hu : Z.row (F ∘ M.pref.drop) u b ∘ Z.trace (M.push p) = (W.row F u a ∘ W.trace p) ∘ M.prev V := by
      funext w
      exact congrArg₂ (· / ·) (congrArg (u ∘ F) (M.square p w)) (congrFun hs w)
    rw [M.plans]
    refine Stack.solve A' s (M.push p) z (ih he) u b hb hy ?_
    rw [hu]
    exact hr.pre (M.prev V) (M.prev T) hz (M.commute A t) (M.turn A)
  | @germ V _ _ _ p q x y _ he hy ih =>
    have ht := hz.trans hy.symm
    refine (ih ht).germ ?_ .rfl
    filter_upwards [ht,he] with i ht he
    change M.prev V (z i) = x i at ht
    rw [← ht] at he
    filter_upwards [((M.prev V).continuous.tendsto _).eventually he] with w hw
    exact congrArg (fun y => M.block.symm (y,w.2.2)) hw
end Workspace
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.StackGrowth
section -- module Hilbert16.Insertion.StackExtra
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
namespace Workspace
public def paramExtra : W.Extra W.parameter ℝ where
  pref := W.param
  block := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => ((q.1,q.2.1,q.2.2.1),q.2.2.2)
      invFun := fun z => (z.1.1,z.1.2.1,z.1.2.2,z.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  first _ := rfl
public def slotExtra {β : Type} {E : System β} {T : Slots D E} {U : Set (Space E.f → ℝ)} (h : SlotTower T U) :
    W.Extra (W.widen h) T.V where
  pref := W.slot h
  block := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => ((q.1,q.2.1.1,q.2.2),q.2.1.2)
      invFun := fun z => (z.1.1,(z.1.2.1,z.2),z.1.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  first _ := rfl
end Workspace
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.StackExtra
section -- module Hilbert16.Insertion.Cursor
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
variable (Y : Vertex K)
namespace Workspace
public structure Setup where
  Extra : Type
  [grp : NormedAddCommGroup Extra]
  [sp : NormedSpace ℝ Extra]
  [fin : FiniteDimensional ℝ Extra]
  free : Y.box.X →L[ℝ] X D.f
  ordinary : Y.box.Y ≃L[ℝ] W.Ord × Extra
public instance (S : Setup W Y) : NormedAddCommGroup S.Extra := S.grp
public instance (S : Setup W Y) : NormedSpace ℝ S.Extra := S.sp
public instance (S : Setup W Y) : FiniteDimensional ℝ S.Extra := S.fin
namespace Setup
variable {W Y} (M : W.Setup Y)
public def project := M.free.prodMap ((ContinuousLinearMap.fst ℝ _ _).comp M.ordinary.toContinuousLinearMap)
public def extra (z : Y.points) := (M.ordinary z.2).2
public structure Cursor (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  Z : Vertex K
  first : Z.box.X ≃L[ℝ] Y.box.X
  ordinary : Z.box.Y ≃L[ℝ] V × M.Extra
  forward : Z.points → Y.points
  linear : ∀ z, (forward z).1 = first z.1
  extra : ∀ z, M.extra (forward z) = (ordinary z.2).2
  recover : Y.points →L[ℝ] Z.points
  offset : Z.points
  identity : ∀ z, recover (forward z) + offset = z
public def initial (e : V ≃L[ℝ] W.Ord) : M.Cursor V where
  Z := Y
  first := .refl ℝ _
  ordinary := M.ordinary.trans (e.symm.prodCongr (.refl ℝ _))
  forward := id
  linear _ := rfl
  extra _ := rfl
  recover := .id ℝ _
  offset := 0
  identity _ := add_zero _
namespace Cursor
variable {M} (Q : M.Cursor V) (p : X D.f × V → W.Ord) (x : ℕ → X D.f × V) (ξ : ℕ → Y.points)
public def param := (M.free.comp Q.first.toContinuousLinearMap).prodMap
  ((ContinuousLinearMap.fst ℝ _ _).comp Q.ordinary.toContinuousLinearMap)
public def ref (z : Q.Z.points) : Y.points :=
  (Q.first z.1,M.ordinary.symm (p (Q.param z),(Q.ordinary z.2).2))
public def shadow (i : ℕ) : Q.Z.points :=
  (Q.first.symm (ξ i).1,Q.ordinary.symm ((x i).2,M.extra (ξ i)))
theorem proj_ref : M.project ∘ Q.ref p = W.trace p ∘ Q.param :=
  funext fun _ => Prod.ext rfl (congrArg Prod.fst (M.ordinary.apply_symm_apply _))
theorem matching (h : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ x) :
    Q.param ∘ Q.shadow x ξ =ᶠ[atTop] x := by
  filter_upwards [h] with i hi
  exact Prod.ext ((congrArg M.free (Q.first.apply_symm_apply _)).trans (congrArg Prod.fst hi))
    (congrArg Prod.fst (Q.ordinary.apply_symm_apply _))
theorem aligned (h : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ x) :
    Q.ref p ∘ Q.shadow x ξ =ᶠ[atTop] ξ := by
  filter_upwards [h,Q.matching p x ξ h] with i hi hh
  refine Prod.ext (Q.first.apply_symm_apply _) ?_
  apply M.ordinary.injective
  rw [show ((Q.ref p ∘ Q.shadow x ξ) i).2 = M.ordinary.symm _ from rfl,M.ordinary.apply_symm_apply]
  exact Prod.ext ((congrArg p hh).trans (congrArg Prod.snd hi.symm))
    (congrArg (fun u : V × M.Extra => u.2) (Q.ordinary.apply_symm_apply ((x i).2,M.extra (ξ i))))
end Cursor
end Setup
end Workspace
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Cursor
section -- module Hilbert16.Insertion.Unscaled
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem Core.inv_limit {l : Filter V} {f : V → ℝ} (h : Core l f) {c : ℝ}
    (hc : c ≠ 0) (ht : Tendsto f l (𝓝 c)) : Core l f⁻¹ := by
  let u := fun x : ℝ => x⁻¹
  have ha : AnalyticAt ℝ u c := analyticAt_id.inv hc
  have hh : Core (𝓝 c) u := by
    refine ⟨ha.eventually_analyticAt,fun j => ?_⟩
    have hj : ContinuousAt (iteratedFDeriv ℝ j u) c := ha.contDiffAt.continuousAt_iteratedFDeriv le_rfl
    exact ⟨_,hj.tendsto.norm.eventually (eventually_le_nhds (lt_add_one _))⟩
  have hy := hh.along (0 : V →L[ℝ] ℝ) h (by simpa only [zero_apply,zero_add] using ht)
  simp only [zero_apply,zero_add] at hy
  exact hy
public inductive Unscaled (l : Filter V) (S : Set (V → ℝ)) : (V → ℝ) → Prop
  | input {f} (hf : f ∈ S) : Unscaled l S f
  | constant (c : ℝ) : Unscaled l S (fun _ => c)
  | add {f g} (h : Unscaled l S f) (k : Unscaled l S g) : Unscaled l S (f+g)
  | neg {f} (h : Unscaled l S f) : Unscaled l S (-f)
  | mul {f g} (h : Unscaled l S f) (k : Unscaled l S g) : Unscaled l S (f*g)
  | inv {f} (h : Unscaled l S f) {c} (hc : c ≠ 0) (ht : Tendsto f l (𝓝 c)) : Unscaled l S f⁻¹
  | diff {f} (h : Unscaled l S f) (v : V) : Unscaled l S (Scales.diff f v)
namespace Unscaled
public def ring (l : Filter V) (S : Set (V → ℝ)) : Subring (V → ℝ) where
  carrier := {f | Unscaled l S f}
  one_mem' := constant 1
  zero_mem' := constant 0
  add_mem' := add
  neg_mem' := neg
  mul_mem' := mul
variable {l : Filter V} {S : Set (V → ℝ)} {f : V → ℝ} (h : Unscaled l S f)
include h
theorem core (hs : ∀ f ∈ S, Core l f) : Core l f := by
  induction h with
  | input hf => exact hs _ hf
  | constant c => exact Core.const c
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.map (-ContinuousLinearMap.id ℝ ℝ)
  | mul _ _ ih ik => exact ih.smul ik
  | inv _ hc ht ih => exact ih.inv_limit hc ht
  | diff _ v ih => exact ih.diff.map (ContinuousLinearMap.apply ℝ ℝ v)
theorem calculated [FiniteDimensional ℝ V] {D : Chart} {L : HitFloor} {U : Set D.Scalar}
    (q : D.box.X × D.box.Y →L[ℝ] V) (hq : Surjective q) (ht : Tendsto q D.box.ranges l)
    (ha : ∀ f ∈ S, Core l f) (hs : ∀ f ∈ S, Calculated D L U (f ∘ q)) : Calculated D L U (f ∘ q) := by
  induction h with
  | input hf => exact hs _ hf
  | constant c => exact .constant c
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.neg
  | mul _ _ ih ik => exact ih.mul ik
  | inv h hc hu ih =>
    have he := hu.comp ht
    have hp := ((h.core ha).pre q ht).analytic
    exact ih.inv ⟨JointFactor.of_limit hc he,Floor.visible_of_limit (he.comp D.box.hits) hc,
      (Box.tendsto_nearby he (hp.mono fun _ h => h.continuousAt)).eventually_ne hc⟩
  | diff _ v ih =>
    obtain ⟨w,rfl⟩ := hq v
    rw [← surj_diff q hq]
    exact ih.diff _
end Unscaled
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Unscaled
section -- module Hilbert16.Insertion.UnscaledTower
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m)
    {S : Set B.Scalar} (hp : Unscaled B.ranges S (pivot C)) (hS : ∀ f ∈ S, Core B.ranges f)
namespace Unscaled
include hp hS
theorem inv_jacobian : Unscaled B.ranges S (Insertion.jacobian C)⁻¹ := by
  obtain ⟨u,hu,ht⟩ := (A.root_contact C).derivative_limit (hp.core hS).analytic
  exact (hp.diff _).inv hu (ht.mono_left B.ranges_le_nearby)
theorem tower {f} (hf : Unscaled B.ranges S f) (j : ℕ) : Unscaled B.ranges S (iterate C f j) := by
  induction j with
  | zero => exact hf
  | succ n ih =>
    rw [iterate,div_eq_mul_inv]
    exact (ih.diff _).mul (inv_jacobian C hp hS)
theorem computed {f} (hf : Unscaled B.ranges S f) (n : ℕ) : Unscaled B.ranges S (rebuild C f n) := by
  let R := ring B.ranges S
  let a := fun j : ℕ => (-pivot C)^j * (fun _ => (j.factorial:ℝ)⁻¹) * iterate C f j
  have hj (j : ℕ) : a j ∈ R := R.mul_mem (R.mul_mem (R.pow_mem hp.neg j) (constant _)) (tower C hp hS hf j)
  have he : rebuild C f n = ∑ j ∈ Finset.range n, a j := by
    funext z
    simp only [rebuild,Finset.sum_apply,a,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,div_eq_mul_inv]
  rw [he]; exact R.sum_mem fun j _ => hj j
theorem horizontal {f} (hf : Unscaled B.ranges S f) (v : A.rest.X × A.rest.Y) :
    ∃ g, Unscaled B.ranges S g ∧
      Scales.diff (f ∘ StateGraph.embed C) v =ᶠ[A.rest.nearby] g ∘ StateGraph.embed C := by
  let g := Scales.diff f (A.flat v) - Scales.diff (pivot C) (A.flat v) * iterate C f 1
  refine ⟨g,(ring B.ranges S).sub_mem (hf.diff _) ((hp.diff _).mul (tower C hp hS hf 1)),?_⟩
  have ht := A.root_contact C
  have ha := (hp.core hS).analytic
  have hb := eventually_bind.mpr ((hf.core hS).analytic.mono fun _ h => h.eventually_analyticAt)
  filter_upwards [ht.derivative ha v,ht.near_analytic,ht.nearby.eventually hb] with z he hx hz
  have hv := Axis.diff_plan hx.differentiableAt hz.differentiableAt v
  rw [he] at hv
  change Scales.diff (f ∘ A.plan C.base) v z =
    Scales.diff f (A.flat v) (A.plan C.base z) - Scales.diff (pivot C) (A.flat v) (A.plan C.base z) *
      (Scales.diff f (0,A.dir) (A.plan C.base z) / Scales.diff (pivot C) (0,A.dir) (A.plan C.base z))
  rw [hv]; dsimp only [pivot,comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.inv_apply]; ring
end Unscaled
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.UnscaledTower
section -- module Hilbert16.Insertion.DepthRate
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}
variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m) {u : B.Scalar}
  (hp : Core B.ranges (pivot C)) (hf : Core B.ranges u)
include hp hf
theorem core_iterate (j : ℕ) : Core B.ranges (iterate C u j) := by
  let S : Set B.Scalar := {v | Core B.ranges v}
  exact (Unscaled.tower C (S := S) (.input hp) (fun _ h => h) (.input hf) j).core (fun _ h => h)
variable (L : Floor l) {p : V → B.X × B.Y} (hx : Tendsto (p ∘ x) l B.ranges)
    (hd : NearDiff l x p) (ht : JetRate l (clock L) x 0 k 0 (fderiv ℝ p))
    (hw : JetRate l (clock L) x 0 k 1 (pivot C ∘ p))
include hx hd ht hw
theorem next_rate (n : ℕ) :
    JetRate l (clock L) x 0 k n ((rebuild C u (n+1) - rebuild C u n) ∘ p) := by
  have hu := time L
  have hg := rate_comp hu hd ht ((core_iterate C hp hf n).rate hx hu)
  have he := Reexpansion.power hu (hw.neg hu) n
  let T := ContinuousLinearMap.mul ℝ ℝ
  have hj := (he.bilin (JetRate.const hu (n.factorial:ℝ)⁻¹) hu T).bilin hg hu T
  rw [mul_one,add_zero,add_zero] at hj
  refine hj.congr (Eventually.of_forall fun _ => Eventually.of_forall fun z => ?_)
  change (-pivot C (p z))^n * _ * iterate C u n (p z) = rebuild C u (n+1) (p z) - rebuild C u n (p z)
  rw [rebuild,rebuild,Finset.sum_range_succ,add_sub_cancel_left,div_eq_mul_inv]
theorem fixed_rate {M : ℝ} (hm : ∀ᶠ i in l, |pivot C (p (x i))| ≤ M * L.r i) (n : ℕ) :
    JetRate l (clock L) x 0 k n ((u ∘ freeze C - rebuild C u n) ∘ p) := by
  have he (j : ℕ) : JetRate l (clock L) x 0 k n ((rebuild C u (n+j) - rebuild C u n) ∘ p) := by
    induction j with
    | zero => rw [add_zero,sub_self]; exact JetRate.zero
    | succ j ih =>
      have hg := (next_rate C hp hf L hx hd ht hw (n+j)).weaken (show (n:ℝ) ≤ ↑(n+j) by exact_mod_cast Nat.le_add_right n j)
      exact (hg.add ih (time L)).congr (Eventually.of_forall fun _ => Eventually.of_forall fun _ => sub_add_sub_cancel _ _ _)
  have hg := rate_comp (time L) hd ht (rebuild_error C L hp hf hx hm (n+k) k)
  rw [Nat.cast_add,add_sub_cancel_right] at hg
  exact (hg.add (he k) (time L)).congr (Eventually.of_forall fun _ => Eventually.of_forall fun _ => sub_add_sub_cancel _ _ _)
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.DepthRate
section -- module Hilbert16.Insertion.JetTest.Taylor
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
public def scale (i : ℕ) := R.width (D.atHit i)
public def param (i : ℕ) := (R.forward (D.atHit i)).1
public def argument (z : D.X × D.Y) := (R.forward z).2 / R.width z
public def divided (j : ℕ) (z : D.X × D.Y) := iterate C F j (StateGraph.embed C (R.forward z).1) / R.width z^(m-j)
public def table (m : ℕ) (c : ℕ → ℝ) (t : ℝ) := ∑ j ∈ Finset.range (m+1), c j * t^j / j.factorial
public def model (z : D.X × D.Y) := table m (fun j => divided R j z) (argument R z)
lemma large : Tendsto (param R) atTop A.rest.ranges :=
  (A.rest.hits.comp R.inc.tendsto_atTop).congr' (R.hit.mono fun _ h => (congrArg Prod.fst h).symm)
lemma unit : ∀ᶠ i in atTop,scale R i≠0 := R.unit.mono fun _ h => h.self_of_nhds
lemma scaled (m : ℕ) (c : ℕ → ℝ) (t r : ℝ) (hr : r≠0) :
    table m c (r*t) / r^m = table m (quotients m c r) t := by
  unfold table quotients
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : r^m = r^(m-j) * r^j := by
    rw [← pow_add,Nat.sub_add_cancel (by have := Finset.mem_range.mp hj; omega)]
  rw [he,mul_pow]
  field_simp
lemma expansion {f : ℝ → ℝ} {t : ℝ} (hf : AnalyticOnNhd ℝ f (uIcc 0 t)) (m : ℕ) :
    ∃ a∈uIcc 0 t,f t - table m (jet f 0) t = jet f a (m+1) * t^(m+1) / (m+1).factorial := by
  by_cases he : (0:ℝ)=t
  · subst t
    refine ⟨0,left_mem_uIcc,?_⟩
    rw [table,Finset.sum_eq_single 0]
    · simp [jet]
    · intro i _ hi; simp [hi]
    · simp
  have hu := uniqueDiffOn_uIcc he
  obtain ⟨a,ha,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=m) he (hf.contDiffOn hu)
  have hh (i : ℕ) : iteratedDerivWithin i f (uIcc 0 t) 0 = jet f 0 i :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hf _ left_mem_uIcc).contDiffAt left_mem_uIcc
  rw [taylor_within_apply] at h
  simp only [hh,smul_eq_mul,sub_zero] at h
  refine ⟨a,uIoo_subset_uIcc_self ha,?_⟩
  unfold jet at *
  rw [← h]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : P × ℝ → ℝ}
lemma tower {z : P × ℝ} (h : AnalyticAt ℝ g z) (k : ℕ) :
    vertical g k z = (reverse g).derivative k z := by
  induction k generalizing z with
  | zero => rw [vertical_zero]; rfl
  | succ k ih =>
    have he : vertical g k =ᶠ[𝓝 z] (reverse g).derivative k := h.eventually_analyticAt.mono (fun _ hw => ih hw)
    rw [vertical_succ (analytic_vertical h k).differentiableAt,he.fderiv_eq]
    rfl
theorem change (hp : Core B.ranges (pivot C)) (hf : Core B.ranges F) :
    ∀ᶠ z in A.rest.ranges ×ˢ 𝓝 0,∀ j,vertical (F ∘ realize C) j z = iterate C F j (realize C z) := by
  filter_upwards [C.chart.large,(realize_limit C).eventually hp.analytic,(realize_limit C).eventually hf.analytic]
    with z hz ht hu j
  rw [tower (hu.comp (realize_analytic C hz)) j]
  exact derivative_tower C j hz ht hu
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Taylor
section -- module Hilbert16.Insertion.JetTest.Motion
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
open Implicit Flags TrialSegment
variable {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ι : Type} {l : Filter ι} {U : ι → ℝ} {x : ι → V} {f g : V → W} {a : ℝ}
public def Rates (l : Filter ι) (U : ι → ℝ) (x : ι → V) (a : ℝ) (f : V → W) := ∀ k,JetRate l U x 0 k a f
public structure Motion (l : Filter ι) (U : ι → ℝ) (x : ι → V) (f : V → W) : Prop where
  near : NearDiff l x f
  speed : Rates l U x 0 (fderiv ℝ f)
lemma Rates.motion (h : Rates l U x 0 f) : Motion l U x f :=
  ⟨(h 1).2.1,fun k => by simpa only [sub_zero] using (h (k+1)).2.2⟩
namespace Motion
variable (h : Motion l U x f) (hu : Tendsto U l atTop)
include h hu
lemma post (L : W →L[ℝ] Y) : Motion l U x (L ∘ f) := by
  let T := ContinuousLinearMap.compL ℝ V W Y L
  have hh : ∀ᶠ i in l,∀ᶠ z in 𝓝 (x i),HasFDerivAt (L ∘ f) (T (fderiv ℝ f z)) z :=
    h.near.mono fun _ hi => hi.mono fun z hz => L.hasFDerivAt.comp z hz.hasFDerivAt
  exact ⟨(NearDiff.has hh).1,fun k => ((h.speed k).linear hu T).congr (NearDiff.has hh).2⟩
lemma add (hg : Motion l U x g) : Motion l U x (f+g) := by
  have hh : ∀ᶠ i in l,∀ᶠ z in 𝓝 (x i),HasFDerivAt (f+g) (fderiv ℝ f z+fderiv ℝ g z) z := by
    filter_upwards [h.near,hg.near] with i hi hj
    filter_upwards [hi,hj] with z hz hw
    exact hz.hasFDerivAt.add hw.hasFDerivAt
  exact ⟨(NearDiff.has hh).1,fun k => ((h.speed k).add (hg.speed k) hu).congr (NearDiff.has hh).2⟩
lemma lift : Motion (zone l) (U ∘ Prod.fst) (sample x) (constantAlong f) := by
  have hh : ∀ᶠ i in zone l,∀ᶠ z in 𝓝 (sample x i),
      HasFDerivAt (constantAlong f) (liftSecond (fderiv ℝ f z.2)) z := by
    filter_upwards [tendsto_fst.eventually h.near] with i hi
    filter_upwards [(continuous_snd.tendsto (sample x i)).eventually hi] with z hz
    exact hz.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt
  refine ⟨(NearDiff.has hh).1,fun k => ?_⟩
  exact (JetRate.linear (constantAlong_bound hu (h.speed k)) (hu.comp tendsto_fst) liftSecond).congr (NearDiff.has hh).2
lemma pull {q : Filter W} {g : W → Y} [CompleteSpace Y] (ht : Tendsto (f ∘ x) l q) (hg : Core q g) :
    Rates l U x 0 (g ∘ f) :=
  fun k => rate_comp hu h.near (h.speed k) (hg.rate ht hu)
end Motion
omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma path_motion (S : Reexpansion.Segment V W Y) (hu : Tendsto U l atTop)
    (hb : Motion l U x S.base) (hp : Rates l U x 0 S.pivot) :
    Motion (zone l) (U ∘ Prod.fst) (sample x) S.path := by
  have hv : Tendsto (U ∘ Prod.fst) (zone l) atTop := hu.comp tendsto_fst
  have ht (k) : Bounds l U x k 0 Prod.fst := by
    apply JetRate.clm hv (ContinuousLinearMap.fst ℝ ℝ V)
    apply Rate.bounded hv (B:=1)
    filter_upwards [tendsto_snd.eventually (mem_principal_self (Icc (0:ℝ) 1))] with i hi
    change ‖i.2‖ ≤ 1; rw [Real.norm_of_nonneg hi.1]; exact hi.2
  have hh : Rates (zone l) (U ∘ Prod.fst) (sample x) 0 (fun z : ℝ × V => z.1 • (S.pivot z.2 • S.direction)) := by
    intro k
    have ha := JetRate.bilin (constantAlong_bound hu (hp k)) (JetRate.const hv S.direction) hv (ContinuousLinearMap.lsmul ℝ ℝ)
    have he := JetRate.bilin (ht k) ha hv (ContinuousLinearMap.lsmul ℝ ℝ)
    simp only [zero_add] at he
    exact he
  exact (hb.lift hu).add hv hh.motion
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Motion
section -- module Hilbert16.Insertion.First.Core
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}
public def AffineCore (l : Filter V) (f : V → E) : Prop :=
  ∃ (L : V →L[ℝ] E) (g : V → E), Core l g ∧ f = fun z => L z + g z
theorem AffineCore.linear (L : V →L[ℝ] E) : AffineCore l L :=
  ⟨L,_,Core.const 0,funext fun _ => (add_zero _).symm⟩
theorem AffineCore.analytic (h : AffineCore l f) : ∀ᶠ z in l, AnalyticAt ℝ f z := by
  obtain ⟨L,_,hc,rfl⟩ := h
  exact hc.analytic.mono fun _ hz => (L.analyticAt _).add hz
theorem AffineCore.motion [CompleteSpace E] (h : AffineCore l f)
    {ι : Type} {r : Filter ι} {U : ι → ℝ} {x : ι → V} (hx : Tendsto x r l) (hu : Tendsto U r atTop) :
    JetTest.Motion r U x f := by
  obtain ⟨L,g,hg,rfl⟩ := h
  have hl : JetTest.Motion r U x L := by
    refine ⟨Eventually.of_forall fun _ => Eventually.of_forall fun _ => L.differentiableAt,?_⟩
    have he : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
    rw [he]; exact fun k => JetRate.const hu L
  have hh : JetTest.Rates r U x 0 g := fun _ => hg.rate hx hu
  exact hl.add hu hh.motion
theorem AffineCore.block [CompleteSpace H] (L : V →L[ℝ] E) {u : V → H} (h : Core l u) :
    AffineCore l (fun z => (L z,u z)) :=
  ⟨L.prod 0,_,h.map (ContinuousLinearMap.inr ℝ E H),funext fun _ => Prod.ext (add_zero _).symm (zero_add _).symm⟩
theorem AffineCore.post [CompleteSpace E] (h : AffineCore l f) (L : E →L[ℝ] H) : AffineCore l (L ∘ f) := by
  obtain ⟨M,g,hg,rfl⟩ := h
  exact ⟨L.comp M,_,hg.map L,funext fun _ => L.map_add _ _⟩
theorem AffineCore.along [CompleteSpace E] [CompleteSpace H] (h : AffineCore l f)
    (ht : Tendsto f l q) (hg : Core q g) : Core l (g ∘ f) := by
  obtain ⟨L,_,hc,rfl⟩ := h
  exact hg.along L hc ht
public def BoundedRoots (l : Filter V) (u : V → ℝ) :=
  ∀ k : ℕ, 0 < k → ∃ g, g^k = u ∧ Core l g
theorem BoundedRoots.core {u : V → ℝ} (h : BoundedRoots l u) : Core l u := by
  obtain ⟨g,rfl,hg⟩ := h 1 one_pos
  rwa [pow_one]
theorem BoundedRoots.along [CompleteSpace E] {u : E → ℝ} (h : BoundedRoots q u)
    (hf : AffineCore l f) (ht : Tendsto f l q) : BoundedRoots l (u ∘ f) := by
  intro k hk
  obtain ⟨v,he,hv⟩ := h k hk
  exact ⟨v ∘ f,congrArg (· ∘ f) he,hf.along ht hv⟩
theorem System.Roots.boundedRoots {α : Type} {D : System α} {u} (h : D.Roots u) (y) :
    BoundedRoots (D.box.drift ×ˢ 𝓝 y) u := by
  intro k hk
  obtain ⟨v,he,hv⟩ := h k hk
  exact ⟨v,funext fun z => (he z).2,hv y⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Core
section -- module Hilbert16.Insertion.ProgramRatio
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Parameter.Solution
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
  {P : Parameter} (V : P.Solution G a C) {K : GraphRules} (U : K.Parameters)
  (hg : K.good G) (hh : K.good V.H) (ht : K.Section (P.graph G) V.H V.Z)
  {L : HitFloor}
include U ht
theorem program (S : Set B.Scalar) (hf : Calculated G.chart L S (Insertion.pivot C)) :
    Program K (Vertex.of hg) L S (Vertex.of hh) (pulled S V.project) P.σ V.project := by
  let T := insert (Insertion.pivot C) S
  let Q := pulled T (P.old B)
  let R := L.pull P.inc.tendsto_atTop
  have hp := (U G hg P).1
  have h₀ : Calculated (P.graph G).chart R Q (Insertion.pivot C ∘ P.old B) :=
    .input ⟨Insertion.pivot C,Or.inl rfl,rfl⟩
  have hw : Calculated (P.graph G).chart R Q (P.scale G a) := by
    rw [P.scale_eq]
    exact Calculated.weight (D := (P.graph G).chart) a V.pos.le
  have hx : Calculated (P.graph G).chart R Q (P.value B) :=
    Calculated.ordinary (D := (P.graph G).chart) (ContinuousLinearMap.snd ℝ B.Y ℝ)
  have he : Calculated (P.graph G).chart R Q (P.target G a (Insertion.pivot C)) :=
    (Calculated.ring _ _ _).ring.sub_mem h₀ (hw.mul hx)
  have h₁ := Program.param (Vertex.of hg) L T P hp
  have h₂ := Program.root (Vertex.of hp) R Q he ht.solves (ZeroGraph.anchor V.Z V.eqn) hh V.agrees ht.pull
  have h₃ := Program.append P.inc h₁ h₂
  refine (h₃.restrict (V := pulled S V.project) ?_).before ?_
  · rintro f ⟨u,hu,rfl⟩
    exact ⟨u ∘ P.old B,⟨u,Or.inr hu,rfl⟩,rfl⟩
  rintro f (rfl|hu)
  · exact hf
  exact .input hu
set_option maxHeartbeats 700000 in
theorem program_rescale (hf : F ∈ K.algebra G.chart)
    (hw : (L.pull P.inc.tendsto_atTop).Visible (V.H.chart.values V.width)) :
    Program K (Vertex.of hg) L {F} (Vertex.of hh) {V.calibrated.field} P.σ V.calibrated.project := by
  have hs : Calculated G.chart L {F} F := .input rfl
  have pr := V.program U hg hh ht {F} (hs.pivot (A := A) C (K.analytic G hg hf))
  let R := L.pull P.inc.tendsto_atTop
  let Q := pulled {F} V.project
  have hd : Divisor V.H.chart R V.width := ⟨(JointFactor.weight (D := V.H.chart) a).congr
    ((V.mono a).filter_mono (P.axis A).rest.ranges_le_nearby),hw,Eventually.of_forall fun _ => (V.positive _).ne'⟩
  have hv : Calculated V.H.chart R Q V.width := (Calculated.weight (D := V.H.chart) a V.pos.le).germ (V.mono a)
  have ha : Calculated V.H.chart R Q (F ∘ V.project) := .input ⟨F,rfl,rfl⟩
  have he := (ha.germ (V.germ.symm.fun_comp F)).mul ((hv.inv hd).pow m)
  have hk : Calculated V.H.chart R Q V.calibrated.field := he.germ (Eventually.of_forall fun z => by
    change F (V.calibrated.project z) * (V.width z)⁻¹^m = F (V.calibrated.project z) / V.width z^m
    rw [inv_pow,div_eq_mul_inv])
  exact (pr.after P.inc (Y := Vertex.of hh) (V := ({V.calibrated.field} : Set (P.axis A).rest.Scalar)) (by rintro _ rfl; exact hk)).germ V.germ.symm
end Hilbert16.Insertion.Parameter.Solution
end
end -- module Hilbert16.Insertion.ProgramRatio
section -- module Hilbert16.Insertion.First.Ordinary
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}
theorem Core.finite_sum [CompleteSpace E] {ι : Type} (s : Finset ι) {u : ι → V → E}
    (h : ∀ i ∈ s, Core l (u i)) : Core l (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Core.const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem Core.of_coordinates [FiniteDimensional ℝ E] (h : ∀ b : E →L[ℝ] ℝ, Core l (b ∘ f)) :
    Core l f := by
  let b := Module.finBasis ℝ E
  have he : f = fun z => ∑ i, (b.coord i).toContinuousLinearMap (f z) • b i :=
    funext fun z => (b.sum_repr _).symm
  rw [he]
  exact Core.finite_sum _ fun i _ => (h _).smul (Core.const _)
variable {K : GraphRules} {X Y : Vertex K} {p : Y.points → X.points}
theorem AffineCore.projection (d : K.Differential) (w : K.WidthRules)
    (hp : ∀ f ∈ K.algebra X.chart, f ∘ p ∈ K.algebra Y.chart)
    (ht : Tendsto p Y.box.ranges X.box.ranges)
    (L : Y.box.X →L[ℝ] X.box.X) (hf : ∀ z, (p z).1 = L z.1) : AffineCore Y.box.ranges p := by
  have hu : Core Y.box.ranges (Prod.snd ∘ p) := by
    apply Core.of_coordinates
    intro b
    have he := hp _ (K.ordinary X.graph X.good (b.analyticAt _))
    exact d.core w (.intro Y.graph Y.good he)
      (bounded_of_limit ((b.continuous.tendsto _).comp (tendsto_snd.comp ht)))
  have he : p = fun z => (L z.1,(p z).2) := funext fun z => Prod.ext (hf z) rfl
  rw [he]
  exact AffineCore.block (L.comp (ContinuousLinearMap.fst ℝ _ _)) hu
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {L : HitFloor} (P : GraphLift G (clock L))
theorem GraphLift.onto : Surjective P.fst := by
  obtain ⟨J,hJ⟩ := P.T.old_section
  intro z
  let v := J (G.free z,0)
  have he : P.T.add.first v.1 = G.free z := congrArg Prod.fst (hJ _)
  exact ⟨v.1,(congrArg G.free.symm he).trans (G.free.symm_apply_apply _)⟩
theorem GraphLift.push_core (h : Core B.ranges G.state) : AffineCore P.box.ranges P.push := by
  let q := (ContinuousLinearMap.snd ℝ B.Y P.T.add.Extra).comp (ContinuousLinearMap.snd ℝ P.box.X P.box.Y)
  have hc : Core P.box.ranges q := Core.clm q ((continuous_snd.tendsto P.box.b).comp tendsto_snd)
  exact .block (ContinuousLinearMap.fst ℝ _ _) (((h.pre P.old P.goes).pair hc).map P.T.add.fill)
theorem GraphLift.width_roots (h : Core B.ranges G.state) : BoundedRoots P.box.ranges P.liftWidth := by
  have ht := P.E.exponential_roots P.T.log_form (P.T.add.log_spec P.E.M.valid).1
    ((P.T.grows ((Reexpansion.time L).comp P.R.inc.tendsto_atTop) _).comp P.E.box.hits)
  exact (ht.boundedRoots _).along (P.push_core h) (P.graph.goes.mono_right (prod_mono P.E.box.thick.hx le_rfl))
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Ordinary
section -- module Hilbert16.Insertion.First.Solve
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} (X : Vertex K) {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : A.Contacts F m)
public structure OuterSolve where
  Y : Vertex K
  τ : ℕ → ℕ
  inc : StrictMono τ
  project : Y.points → X.points
  hit : ∀ᶠ i in atTop, project (Y.box.atHit i) = X.box.atHit (τ i)
  goes : Tendsto project Y.box.ranges X.box.ranges
  affine : AffineCore Y.box.ranges project
  dim : rank Y.box = rank X.box
  first : Y.box.X →L[ℝ] X.box.X
  surj : Surjective first
  Extra : Type
  [grp : NormedAddCommGroup Extra]
  [space : NormedSpace ℝ Extra]
  [finite : FiniteDimensional ℝ Extra]
  ordinary : Y.box.Y ≃L[ℝ] A.E × Extra
  unpack : ∀ z, (A.unpack (project z)).1 = (first z.1,(ordinary z.2).1)
  width : Y.box.Scalar
  pos : ∀ z, 0 < width z
  small : Tendsto width Y.box.ranges (𝓝 0)
  roots : BoundedRoots Y.box.ranges width
  joint : JointFactor Y.chart width
  shift : ℝ
  coord : Extra →L[ℝ] ℝ
  value : pivot C ∘ project =ᶠ[Y.box.nearby] fun z => width z * (shift + coord (ordinary z.2).2)
  controls : ∀ {L : HitFloor}, L.Visible (width ∘ Y.box.atHit) →
    Controls L (fderiv ℝ project ∘ Y.box.atHit) (fun _ => ContinuousLinearMap.id ℝ Y.points)
  record : ∀ {L : HitFloor} {S : X.fields}, Calculated X.chart L S (pivot C) →
    (L.pull inc.tendsto_atTop).Visible (width ∘ Y.box.atHit) →
    Program K X L S Y (insert width (pulled S project)) τ project
public instance (s : OuterSolve X C) : NormedAddCommGroup s.Extra := s.grp
public instance (s : OuterSolve X C) : NormedSpace ℝ s.Extra := s.space
public instance (s : OuterSolve X C) : FiniteDimensional ℝ s.Extra := s.finite
namespace OuterSolve
variable {X C} (S : OuterSolve X C)
public def ratio (z : S.Y.points) := S.shift + S.coord (S.ordinary z.2).2
public abbrev lift := (S.first.prodMap ((ContinuousLinearMap.fst ℝ _ _).comp S.ordinary.toContinuousLinearMap))
public def Bounded (a : Exponent X.chart.n) := S.width = X.chart.W.monomial a ∘ S.project ∧
  S.shift = 0 ∧ Bijective S.coord ∧ Bijective S.first
public def Escape := S.shift ≠ 0 ∧ S.coord = 0 ∧
  S.width ∘ S.Y.box.atHit =ᶠ[atTop] fun i => |pivot C (X.box.atHit (S.τ i))|
theorem ratio_core : Core S.Y.box.ranges S.ratio := by
  let u := S.coord.comp ((ContinuousLinearMap.snd ℝ _ _).comp S.ordinary.toContinuousLinearMap)
  let v := u.comp (ContinuousLinearMap.snd ℝ S.Y.box.X S.Y.box.Y)
  exact (Core.const _).add (Core.clm v ((u.continuous.tendsto _).comp tendsto_snd))
theorem analytic : ∀ᶠ z in S.Y.box.ranges, AnalyticAt ℝ S.project z := S.affine.analytic
theorem nearby : Tendsto S.project S.Y.box.nearby X.box.nearby :=
  nearby_map S.goes (S.analytic.mono fun _ hz => hz.continuousAt)
theorem divisor {L : HitFloor} (hv : L.Visible (S.width ∘ S.Y.box.atHit)) : Divisor S.Y.chart L S.width :=
  ⟨S.joint,hv,Eventually.of_forall fun z => (S.pos z).ne'⟩
end OuterSolve
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Solve
section -- module Hilbert16.Insertion.First.Coefficient
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m)
theorem signed_coeff (j : ℕ) : K.Signed C.lower.chart (fun p => C.C.coeff p j) := by
  have ht : Scales.jet F j A.dir ∘ StateGraph.embed C.C = fun p => C.C.coeff p j := by
    funext p; exact A.axial_vertical (fun y => F (p.1,y)) p.2 (C.C.base p) j
  rw [← ht]
  exact .intro C.H C.good (C.pull _ (K.jet X.graph X.good C.field _ _))
namespace Image
variable {C} (I : C.Image) (hv : ∃ L : HitFloor, L.Visible C.site.mass)
public abbrev Y := I.result.Y
public abbrev coeff (j : ℕ) := I.lift.quotient j
include hv in
theorem signed (j : ℕ) : K.Signed I.Y.chart (I.coeff j) := by
  obtain ⟨L,hl⟩ := hv
  have hp := (I.result.valid.2 L hl).2 (C.signed_coeff j)
  obtain ⟨a,ha⟩ := I.width
  have he : I.coeff j = I.Y.chart.W.normalize ((m-j) • a)
      ((fun p => C.C.coeff p j) ∘ I.result.R.map) := by
    unfold coeff Axis.CentreImage.quotient quotients Scales.normalize
    rw [ha,I.forward,Scales.monomial_nat]; rfl
  rw [he]
  exact hp.normalize _
include hv in
theorem goes : Tendsto I.lift.forward I.Y.box.ranges A.rest.ranges := by
  rw [I.forward]
  exact (I.result.valid.2 _ hv.choose_spec).1.goes
include hv in
theorem bounded {j : ℕ} (hj : j ≤ m) : I.Y.box.BoundedValues (I.coeff j) := by
  rcases lt_trichotomy j (m-1) with h|h|h
  · exact I.lift.quotient_bound h
  · subst j
    apply bounded_of_limit (c := 0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [((I.goes hv).prodMk tendsto_const_nhds).eventually C.C.chart.large] with z hz
    have he : C.C.coeff (I.lift.forward z) (m-1) = 0 := C.C.chart.apply_restore hz
    rw [coeff,Axis.CentreImage.quotient,quotients,he,zero_div]
  have he : j=m := by omega
  subst j
  apply bounded_of_limit (c := C.C.g)
  have hp := I.goes hv
  refine (C.C.top.comp (hp.prodMk (C.C.base_limit.comp hp))).congr' (.of_forall fun z => ?_)
  rw [coeff,Axis.CentreImage.quotient,quotients,tsub_self,pow_zero,div_one]; rfl
include hv in
theorem coefficient_limits (j : ℕ) (hj : j ≤ m) : ∃ g, I.Y.box.Limits (I.coeff j) g := by
  obtain ⟨g,_,hg⟩ := (I.signed hv j).differentiated.bounded (I.bounded hv hj)
  exact ⟨g,hg⟩
include hv in
theorem coefficient_core (d : K.Differential) (w : K.WidthRules) (j : ℕ) (hj : j ≤ m) :
    Core I.Y.box.ranges (I.coeff j) :=
  d.core w (I.signed hv j) (I.bounded hv hj)
end Image
end Vertex.Centre
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Coefficient
section -- module Hilbert16.Insertion.JetTest.Bounds
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {D : Box} {u v : D.Scalar} {E : D.Axis}
public def line (u : D.Scalar) (a : D.Y) (i : ℕ) (t : ℝ) := u (D.x i,D.y i+t • a)
public def Smooth (D : Box) (u : D.Scalar) := ∀ᶠ i in atTop,AnalyticAt ℝ u (D.atHit i)
lemma Smooth.line (hu : Smooth D u) (a : D.Y) : ∀ᶠ i in atTop,AnalyticAt ℝ (line u a i) 0 := by
  filter_upwards [hu] with i hi
  exact hi.comp_of_eq (analyticAt_const.prod (analyticAt_const.add (analyticAt_id.smul analyticAt_const))) (by simp [atHit])
lemma sample_zero (u : D.Scalar) (a : D.Y) (i : ℕ) : D.sampleJet u 0 a i = u (D.atHit i) := by
  simp [sampleJet,axial,atHit]
lemma sample_add (hu : Smooth D u) (hv : Smooth D v) (k : ℕ) (a : D.Y) :
    D.sampleJet (u+v) k a =ᶠ[atTop] fun i => D.sampleJet u k a i + D.sampleJet v k a i := by
  filter_upwards [hu.line a,hv.line a] with i hi hj
  exact iteratedDeriv_add hi.contDiffAt hj.contDiffAt
lemma sample_mul (hu : Smooth D u) (hv : Smooth D v) (k : ℕ) (a : D.Y) :
    D.sampleJet (u*v) k a =ᶠ[atTop] fun i => ∑ j ∈ Finset.range (k+1),
      (k.choose j : ℝ)*D.sampleJet u j a i*D.sampleJet v (k-j) a i := by
  filter_upwards [hu.line a,hv.line a] with i hi hj
  exact iteratedDeriv_mul hi.contDiffAt hj.contDiffAt
public structure Controlled (D : Box) (u : D.Scalar) : Prop where
  smooth : Smooth D u
  bound : D.JetBound u
namespace Controlled
lemma const (c : ℝ) : Controlled D (fun _ => c) :=
  ⟨.of_forall fun _ => analyticAt_const,fun k _ => ⟨‖iteratedDeriv k (fun _ : ℝ => c) 0‖,.of_forall fun _ => le_rfl⟩⟩
lemma null (hu : Smooth D u) (hz : D.JetZero u) : Controlled D u :=
  ⟨hu,fun k a => ⟨1,((hz k a).norm.eventually_le_const (by norm_num))⟩⟩
lemma add (h : Controlled D u) (g : Controlled D v) : Controlled D (u+v) := by
  refine ⟨(h.smooth.and g.smooth).mono (fun _ h => h.1.add h.2),fun k a => ?_⟩
  obtain ⟨M,hM⟩ := h.bound k a
  obtain ⟨N,hN⟩ := g.bound k a
  refine ⟨M+N,?_⟩
  filter_upwards [hM,hN,sample_add h.smooth g.smooth k a] with i hi hj he
  rw [he]; exact (norm_add_le _ _).trans (add_le_add hi hj)
lemma mul (h : Controlled D u) (g : Controlled D v) : Controlled D (u*v) := by
  refine ⟨(h.smooth.and g.smooth).mono (fun _ h => h.1.mul h.2),fun k a => ?_⟩
  choose M hM using fun j => h.bound j a
  choose N hN using fun j => g.bound (k-j) a
  let A := Finset.range (k+1)
  let C := fun j => ‖(k.choose j : ℝ)‖*M j * N j
  have he : ∀ᶠ i in atTop,∀ j∈A,‖(k.choose j : ℝ)*D.sampleJet u j a i*D.sampleJet v (k-j) a i‖ ≤ C j := by
    refine (eventually_all_finset A).mpr (fun j _ => ?_)
    filter_upwards [hM j,hN j] with i hi hj
    rw [norm_mul,norm_mul]
    have := (norm_nonneg _).trans hi
    exact mul_le_mul (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) hj (norm_nonneg _) (by positivity)
  refine ⟨∑ j∈A,C j,?_⟩
  filter_upwards [he,sample_mul h.smooth g.smooth k a] with i hi hj
  rw [hj]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hi)
lemma pow (h : Controlled D u) (k : ℕ) : Controlled D (u^k) := by
  induction k with
  | zero => rw [pow_zero]; exact const 1
  | succ k ih => rw [pow_succ]; exact ih.mul h
lemma sum {ι : Type} (A : Finset ι) {f : ι → D.Scalar} (h : ∀ i∈A,Controlled D (f i)) :
    Controlled D (fun z => ∑ i∈A,f i z) := by
  classical
  induction A using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end Controlled
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Bounds
section -- module Hilbert16.Insertion.JetTest.Pure
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {D : Box} {u v : D.Scalar} {E : D.Axis}
variable {l : Filter ℕ} {f g : ℝ → ℝ}
public structure Pure (E : D.Axis) (l : Filter ℕ) (u : D.Scalar) (f : ℝ → ℝ) : Prop where
  smooth : Smooth D u
  analytic : AnalyticAt ℝ f E.t
  sample : ∀ k,Tendsto (D.sampleJet u k E.dir) l (𝓝 (jet f E.t k))
public def Independent (E : D.Axis) (u : D.Scalar) :=
  ∀ k,0<k → Tendsto (D.sampleJet u k E.dir) atTop (𝓝 0)
namespace Pure
lemma fixed {c : ℝ} (hu : Smooth D u) (hi : Independent E u)
    (hl : l ≤ atTop) (hc : Tendsto (u ∘ D.atHit) l (𝓝 c)) :
    Pure E l u (fun _ => c) := by
  refine ⟨hu,analyticAt_const,fun k => ?_⟩
  by_cases he : k = 0
  · subst k
    rw [jet,iteratedDeriv_zero]
    exact hc.congr' (.of_forall fun i => (sample_zero _ _ _).symm)
  simpa [jet,iteratedDeriv_const,he] using (hi k (Nat.pos_of_ne_zero he)).mono_left hl
lemma const (c : ℝ) : Pure E l (fun _ => c) (fun _ => c) := by
  refine ⟨(Controlled.const c).smooth,analyticAt_const,fun k => ?_⟩
  change Tendsto (fun _ => iteratedDeriv k (fun _ : ℝ => c) 0) _ _
  simp only [jet,iteratedDeriv_const]; exact tendsto_const_nhds
lemma null (hu : Smooth D u) (hz : D.JetZero u) (hl : l ≤ atTop) :
    Pure E l u (fun _ => 0) :=
  ⟨hu,analyticAt_const,fun k => by simpa [jet] using (hz k E.dir).mono_left hl⟩
lemma add (h : Pure E l u f) (k : Pure E l v g) (hl : l ≤ atTop) : Pure E l (u+v) (f+g) := by
  refine ⟨(h.smooth.and k.smooth).mono (fun _ h => h.1.add h.2),h.analytic.add k.analytic,fun j => ?_⟩
  rw [jet,iteratedDeriv_add h.analytic.contDiffAt k.analytic.contDiffAt]
  exact ((h.sample j).add (k.sample j)).congr' ((sample_add h.smooth k.smooth j E.dir).symm.filter_mono hl)
lemma mul (h : Pure E l u f) (k : Pure E l v g) (hl : l ≤ atTop) : Pure E l (u*v) (f*g) := by
  refine ⟨(h.smooth.and k.smooth).mono (fun _ h => h.1.mul h.2),h.analytic.mul k.analytic,fun j => ?_⟩
  rw [jet,iteratedDeriv_mul h.analytic.contDiffAt k.analytic.contDiffAt]
  have he := tendsto_finsetSum (Finset.range (j+1)) (fun i _ =>
    ((h.sample i).const_mul (j.choose i:ℝ)).mul (k.sample (j-i)))
  exact he.congr' ((sample_mul h.smooth k.smooth j E.dir).symm.filter_mono hl)
lemma pow (h : Pure E l u f) (hl : l ≤ atTop) (j : ℕ) : Pure E l (u^j) (f^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact const 1
  | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul h hl
lemma sum {ι : Type} (A : Finset ι) {u : ι → D.Scalar} {f : ι → ℝ → ℝ}
    (hl : l ≤ atTop) (h : ∀ i∈A,Pure E l (u i) (f i)) :
    Pure E l (fun z => ∑ i∈A,u i z) (fun t => ∑ i∈A,f i t) := by
  classical
  induction A using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) hl
lemma order [l.NeBot] (h : Pure E l u f) (hl : l ≤ atTop) {G : D.Y → ℝ}
    (hg : D.Limits u G) {m : ℕ} (hm : analyticOrderAt f E.t < (m : ℕ∞)) : ∃ k < m,E.Order G k := by
  have he (k : ℕ) : iteratedDeriv k (E.profile G) E.t = iteratedDeriv k f E.t := by
    have hh := tendsto_nhds_unique ((hg.sample k E.dir).mono_left hl) (h.sample k)
    rw [← E.read_coords D.b,Axis.dir,E.axial_vertical] at hh
    exact hh
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hm)
  rw [← hk,ENat.natCast_lt_natCast] at hm
  refine ⟨k,hm,(analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (E.analytic_profile hg.ordinary)).mpr ?_⟩
  simp_rw [he]
  exact (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero h.analytic).mp hk.symm
end Pure
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Pure
section -- module Hilbert16.Insertion.JetTest.Ordinary
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {D : Box} {u v : D.Scalar} {E : D.Axis}
variable {l : Filter ℕ} {f g : ℝ → ℝ}
variable {G : D.Y → ℝ}
public def Germ (D : Box) (u v : D.Scalar) := ∀ᶠ i in atTop,u =ᶠ[𝓝 (D.atHit i)] v
lemma Germ.sample (h : Germ D u v) (k : ℕ) (a : D.Y) :
    D.sampleJet u k a =ᶠ[atTop] D.sampleJet v k a := by
  filter_upwards [h] with i hi
  let p := fun t:ℝ => (D.x i,D.y i+t • a)
  have hp : ContinuousAt p 0 := by unfold p; fun_prop
  have ht : p 0 = D.atHit i := by simp [p,atHit]
  rw [← ht] at hi
  exact (hi.comp_tendsto hp.tendsto).iteratedDeriv_eq k
lemma Germ.smooth (h : Germ D u v) (hv : Smooth D v) : Smooth D u :=
  (h.and hv).mono (fun _ hi => hi.2.congr hi.1.symm)
public structure Ordinary (D : Box) (u : D.Scalar) (G : D.Y → ℝ) : Prop where
  smooth : Smooth D u
  analytic : AnalyticAt ℝ G D.b
  sample : ∀ k a,Tendsto (D.sampleJet u k a) atTop (𝓝 (axial G k a D.b))
namespace Ordinary
lemma of_limits (h : D.Limits u G) : Ordinary D u G :=
  ⟨D.hits.eventually h.analytic,h.ordinary,h.sample⟩
lemma congr (h : Ordinary D v G) (he : Germ D u v) : Ordinary D u G :=
  ⟨he.smooth h.smooth,h.analytic,fun k a => (h.sample k a).congr' (he.sample k a).symm⟩
lemma lift (h : AnalyticAt ℝ G D.b) : Ordinary D (G ∘ Prod.snd) G :=
  ⟨(D.hy.eventually h.eventually_analyticAt).mono fun i hi => hi.comp_of_eq (analyticAt_snd (p:=D.atHit i)) rfl,h,
    fun k a => (axial_analytic h k a).continuousAt.tendsto.comp D.hy⟩
lemma controlled (h : Ordinary D u G) : Controlled D u :=
  ⟨h.smooth,fun k a => ⟨_,(h.sample k a).norm.eventually (eventually_le_nhds (lt_add_one _))⟩⟩
lemma pure (h : Ordinary D u G) (hl : l≤atTop) : Pure E l u (E.profile G) := by
  refine ⟨h.smooth,E.analytic_profile h.analytic,fun k => ?_⟩
  have he := (h.sample k E.dir).mono_left hl
  rw [← E.read_coords D.b,Axis.dir,E.axial_vertical] at he
  exact he
lemma independent (h : Ordinary D u G) {c : ℝ} (he : E.profile G =ᶠ[𝓝 E.t] fun _ => c) :
    Independent E u := by
  intro k hk
  have ht := (h.pure (E:=E) le_rfl).sample k
  simpa [jet,he.iteratedDeriv_eq,iteratedDeriv_const,Nat.ne_of_gt hk] using ht
end Ordinary
public def coord (E : D.Axis) (y : D.Y) := (E.coords y).2
public def Transverse (E : D.Axis) (u : D.Scalar) := Germ D u (coord E ∘ Prod.snd)
lemma Transverse.ordinary (h : Transverse E u) : Ordinary D u (coord E) := by
  have ha : AnalyticAt ℝ (coord E) D.b :=
    analyticAt_snd.comp ((E.e.symm.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  exact (Ordinary.lift ha).congr h
lemma Transverse.pure (h : Transverse E u) (hl : l≤atTop) : Pure E l u id := by
  have he : E.profile (coord E)=id := by funext t; simp [coord,Axis.profile]
  rw [← he]; exact h.ordinary.pure hl
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Ordinary
section -- module Hilbert16.Insertion.JetTest.Compared
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
variable {E : D.Axis} {l : Filter ℕ}
public structure Compared : Prop where
  coeff : ∀ j≤ m,Controlled D (divided R j)
  argument : Controlled D (argument R)
  error : D.JetZero (R.field-model R)
namespace Compared
variable {R} (h : Compared R)
include h
lemma controlled : Controlled D (model R) := by
  unfold model table; simp only [div_eq_mul_inv]
  refine Controlled.sum _ (fun j hj => ?_)
  exact ((h.coeff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mul (h.argument.pow j)).mul
    (Controlled.const (j.factorial:ℝ)⁻¹)
lemma smooth (ha : Smooth D R.field) : Smooth D (R.field-model R) :=
  (ha.and h.controlled.smooth).mono (fun _ hi => hi.1.sub hi.2)
theorem bound (ha : Smooth D R.field) : D.JetBound R.field := by
  have ht := (Controlled.null (h.smooth ha) h.error).add h.controlled
  rw [sub_add_cancel] at ht
  exact ht.bound
lemma subseq : ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ),StrictMono φ ∧
    ∀ j≤ m,Tendsto (fun i => divided R j (D.atHit (φ i))) atTop (𝓝 (c j)) := by
  let u := fun (i : ℕ) (j : Fin (m+1)) => divided R j (D.atHit i)
  have hb (j : Fin (m+1)) : ∃ M : ℝ,∀ᶠ i in atTop,|u i j|≤M := by
    simpa only [sample_zero,Real.norm_eq_abs] using (h.coeff j (Nat.lt_succ_iff.mp j.isLt)).bound 0 0
  choose M hM using hb
  have ht : ∀ᶠ i in atTop,u i ∈ Icc (-M) M := by
    filter_upwards [eventually_all.mpr hM] with i hi
    exact ⟨fun j => (abs_le.mp (hi j)).1,fun j => (abs_le.mp (hi j)).2⟩
  obtain ⟨v,_,φ,hφ,hv⟩ := isCompact_Icc.tendsto_subseq' ht.frequently
  let c := fun j => if h : j < m+1 then v ⟨j,h⟩ else 0
  refine ⟨φ,c,hφ,fun j hj => ?_⟩
  have hn := Nat.lt_succ_of_le hj
  simpa [c,hj,u] using (tendsto_pi_nhds.mp hv ⟨j,hn⟩)
theorem pure (hl : l≤atTop) {c : ℕ → ℝ} (ha : Smooth D R.field)
    (hi : ∀ j≤ m,Independent E (divided R j)) (hu : Transverse E (JetTest.argument R))
    (ht : ∀ j≤ m,Tendsto (divided R j ∘ D.atHit) l (𝓝 (c j))) :
    Pure E l R.field (table m c) := by
  have hp : Pure E l (model R) (table m c) := by
    unfold model table; simp only [div_eq_mul_inv]
    refine Pure.sum _ hl (fun j hj => ?_)
    have he := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hh := Pure.fixed (h.coeff j he).smooth (hi j he) hl (ht j he)
    exact (hh.mul ((hu.pure hl).pow hl j) hl).mul (Pure.const (j.factorial:ℝ)⁻¹) hl
  have he := (Pure.null (h.smooth ha) h.error hl).add hp hl
  change Pure E l (R.field-model R+model R) (0+table m c) at he
  rwa [sub_add_cancel,zero_add] at he
end Compared
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Compared
section -- module Hilbert16.Insertion.JetTest.Remainder
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
theorem remainder (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F)
    (hr : Tendsto (scale R) atTop (𝓝 0)) (v : ℝ) :
    Tendsto (fun i => C.divided (param R i) (scale R i) v -
      table m (fun j => divided R j (D.atHit i)) v) atTop (𝓝 0) := by
  classical
  let g := F ∘ realize C
  let p := param R
  let r := scale R
  let f := fun i t => g (p i,t)
  let y := fun i => r i*v
  have hy : Tendsto y atTop (𝓝 0) := by simpa using hr.mul_const v
  have ht := analytic_segment (Core.realize C hk hf).analytic (large R) tendsto_const_nhds hy
  have he : ∀ i,∃ t,AnalyticOnNhd ℝ (f i) (uIcc 0 (y i)) → t∈uIcc 0 (y i) ∧
      f i (y i) - table m (jet (f i) 0) (y i) = jet (f i) t (m+1) * (y i)^(m+1) / (m+1).factorial := by
    intro i; by_cases hh : AnalyticOnNhd ℝ (f i) (uIcc 0 (y i))
    · obtain ⟨t,hu,hv⟩ := expansion hh m; exact ⟨t,fun _ => ⟨hu,hv⟩⟩
    exact ⟨0,fun h => (hh h).elim⟩
  choose t he using he
  have hv := ht.mono fun i hi => he i hi
  have hu := (large R).prodMk (between_tendsto tendsto_const_nhds hy (hv.mono fun _ h => h.1))
  obtain ⟨M,hM⟩ := (core_iterate C hk hf (m+1)).value
  have hh : ∀ᶠ i in atTop,‖jet (f i) (t i) (m+1)‖ ≤ M := by
    filter_upwards [hu.eventually (change hk hf),((realize_limit C).comp hu).eventually hM] with i hi hM
    change ‖vertical g (m+1) (p i,t i)‖ ≤ M
    rw [hi]; exact hM
  have hd := (hr.zero_mul_isBoundedUnder_le (show IsBoundedUnder (·≤·) atTop
    (fun i => ‖jet (f i) (t i) (m+1)‖) from ⟨M,hh⟩)).mul_const (v^(m+1)/(m+1).factorial)
  rw [zero_mul] at hd
  refine hd.congr' ?_
  filter_upwards [hv,unit R,((large R).prodMk tendsto_const_nhds).eventually (change hk hf)] with i hi hn ha
  have hb : quotients m (jet (f i) 0) (r i) = fun j => divided R j (D.atHit i) := by
    funext j; exact congrArg (· / r i ^ (m-j)) (ha j)
  change r i*jet (f i) (t i) (m+1)*_ = f i (y i)/r i^m - _
  rw [← hb,← scaled m _ v (r i) hn,← sub_div,hi.2]
  dsimp only [y]; rw [mul_pow,pow_succ (r i)]
  change r i ≠ 0 at hn
  field_simp
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Remainder
section -- module Hilbert16.Insertion.JetTest.Drop
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
    {D : Chart} {E : D.box.Axis} {K : GraphRules} {R : Axis.Calibrated C D.box}
public def mass (R : Axis.Calibrated C D.box) (i : ℕ) := C.H (param R i) / scale R i ^ (2*m.factorial)
namespace Compared
variable (h : Compared R) (s : K.Signed D R.field)
include h s
theorem bounded : D.box.BoundedValues R.field :=
  s.bounded_of_jets (h.bound (D.box.hits.eventually s.differentiated.analytic))
theorem stable {v : ℝ} (hv : v≠0) (hu : Tendsto (D.values (JetTest.argument R)) atTop (𝓝 v))
    (hm : Tendsto (mass R) atTop (𝓝 0)) : D.box.Stable R.field := by
  have ht : Tendsto (R.forward ∘ D.box.atHit) atTop (A.rest.ranges ×ˢ 𝓝 0) :=
    ((A.rest.hits.prodMk (A.w_limit C)).comp R.inc.tendsto_atTop).congr' (R.hit.mono fun _ h => h.symm)
  let T := C.along (large R) (C.chart.limit.comp ht)
  have he : Tendsto (fun i => T.w i / scale R i) atTop (𝓝 v) := by
    refine hu.congr' ?_
    filter_upwards [ht.eventually C.chart.large] with i hi
    exact congrArg (· / scale R i) (C.chart.apply_restore hi).symm
  have hc : Tendsto (D.values R.field) atTop (𝓝 (T.principal v)) := T.dominant he hm
  have hh := s.limit_of_jets (h.bound (D.box.hits.eventually s.differentiated.analytic)) hc
  exact ⟨_,T.principal_nonzero hv,hh.comp (D.box.slice_limit _)⟩
theorem smaller (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F)
    (hi : ∀ j≤ m,Independent E (divided R j)) (hu : Transverse E (JetTest.argument R))
    (hr : Tendsto (scale R) atTop (𝓝 0)) {a b : ℝ} (ha : 0 < a)
    (hm : ∀ᶠ i in atTop,a ≤ mass R i ∧ mass R i ≤ b) :
    ∃ g k,k< m ∧ D.box.Limits R.field g ∧ E.Order g k := by
  have hx := D.box.hits.eventually s.differentiated.analytic
  obtain ⟨g,_,hg⟩ := s.limits_of_jets (h.bound hx)
  obtain ⟨φ,c,hφ,hc⟩ := h.subseq
  have ht := hφ.tendsto_atTop
  have hv (v : ℝ) : Tendsto (fun i => C.divided (param R (φ i)) (scale R (φ i)) v) atTop (𝓝 (table m c v)) := by
    have hw : Tendsto (fun i => table m (fun j => divided R j (D.box.atHit (φ i))) v) atTop (𝓝 (table m c v)) :=
      tendsto_finsetSum _ (fun j hj => ((hc j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mul_const (v^j)).div_const _)
    simpa only [comp_apply,sub_add_cancel,zero_add] using ((remainder R hk hf hr v).comp ht).add hw
  have ho := C.product_drop (u:=E.t) ((large R).comp ht) (hr.comp ht) ha (ht.eventually hm) (.of_forall hv)
  have hp : Pure E (map φ atTop) R.field (table m c) :=
    h.pure ht hx hi hu (fun j hj => tendsto_map'_iff.mpr (hc j hj))
  obtain ⟨k,hk,he⟩ := hp.order ht hg ho
  exact ⟨g,k,hk,hg,he⟩
end Compared
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Drop
section -- module Hilbert16.Insertion.JetTest.Regular
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
open Implicit Flags TrialSegment
variable {U : ℕ → ℝ}
public def axis (z : D.X × D.Y) := ((R.forward z).1,(0:ℝ))
public def height (z : D.X × D.Y) := (R.forward z).2
public def trial : Reexpansion.Segment (D.X × D.Y) ((B.X × A.E) × ℝ) ℝ :=
  ⟨axis R,height R,(0,1),F ∘ realize C⟩
lemma trial_eq (t : ℝ) (z : D.X × D.Y) :
    (trial R).path (t,z) = ((R.forward z).1,t*height R z) := by
  simp [trial,Reexpansion.Segment.path,axis]
lemma axis_limit : Tendsto (axis R ∘ D.atHit) atTop (A.rest.ranges ×ˢ 𝓝 0) :=
  (large R).prodMk tendsto_const_nhds
lemma trial_limit : Tendsto ((trial R).path ∘ sample D.atHit) (zone atTop) (A.rest.ranges ×ˢ 𝓝 0) := by
  have hh : Tendsto (height R ∘ D.atHit) atTop (𝓝 0) :=
    ((A.w_limit C).comp R.inc.tendsto_atTop).congr' (R.hit.mono fun _ hi => (congrArg Prod.snd hi).symm)
  have ht : Tendsto (fun p : ℕ × ℝ => p.2 * height R (D.atHit p.1)) (zone atTop) (𝓝 0) := by
    have hz : Tendsto (fun p : ℕ × ℝ => height R (D.atHit p.1)) (zone atTop) (𝓝 0) := hh.comp tendsto_fst
    refine squeeze_zero_norm' ?_ (by simpa using hz.norm)
    filter_upwards [tendsto_snd.eventually (mem_principal_self (Icc (0:ℝ) 1))] with p hp
    rw [norm_mul,Real.norm_of_nonneg hp.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hp.2
  exact (((large R).comp tendsto_fst).prodMk ht).congr' (.of_forall fun p => (trial_eq R p.2 _).symm)
public structure Regular (U : ℕ → ℝ) : Prop where
  time : Tendsto U atTop atTop
  analytic : ∀ᶠ i in atTop,AnalyticAt ℝ R.forward (D.atHit i)
  smooth : Smooth D R.width
  speed : Rates atTop U D.atHit 0 (fderiv ℝ R.forward)
  size : Rates atTop U D.atHit 1 R.width
  inv : Rates atTop U D.atHit (-1) R.width⁻¹
  ratio : Rates atTop U D.atHit 0 (argument R)
namespace Regular
variable {R} (h : Regular R U)
include h
lemma motion : Motion atTop U D.atHit R.forward :=
  ⟨h.analytic.mono fun _ hi => hi.eventually_analyticAt.mono fun _ he => he.differentiableAt,h.speed⟩
lemma base : Motion atTop U D.atHit (axis R) :=
  h.motion.post (Y:=(B.X × A.E) × ℝ) h.time ((ContinuousLinearMap.fst ℝ (B.X × A.E) ℝ).prod 0)
lemma centre : ∀ᶠ i in atTop,AnalyticAt ℝ (axis R) (D.atHit i) :=
  h.analytic.mono (fun _ hi => (analyticAt_fst.comp hi).prod analyticAt_const)
lemma pivot_rate : Rates atTop U D.atHit 1 (height R) := by
  intro k
  have ht := (h.ratio k).bilin (h.size k) h.time (ContinuousLinearMap.mul ℝ ℝ)
  rw [zero_add] at ht
  exact ht.congr (R.unit.mono fun i hi => hi.mono fun z hz => div_mul_cancel₀ _ hz)
lemma valid (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F) :
    ∀ᶠ i in zone atTop,(trial R).Valid (sample D.atHit i) := by
  filter_upwards [tendsto_fst.eventually h.centre,tendsto_fst.eventually h.analytic,
    (trial_limit R).eventually (Core.realize C hk hf).analytic] with i hi hj he
  exact ⟨hi,analyticAt_snd.comp hj,he⟩
theorem estimate (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F) (N : ℕ) :
    Rates atTop U D.atHit N ((trial R).goal-(trial R).approximation N) := by
  intro k
  let S := trial R
  have hh := path_motion S h.time h.base (fun j => (h.pivot_rate j).weaken zero_le_one)
  have hu : Tendsto (U ∘ Prod.fst) (zone atTop) atTop := h.time.comp tendsto_fst
  have hp : Bounds atTop U D.atHit k 0 (S.derivative N ∘ S.path) :=
    rate_comp hu hh.near (hh.speed k) (Core.tower (S:=S) (Core.realize C hk hf) (trial_limit R) hu N)
  have ht := Reexpansion.Segment.estimate (h.valid hk hf) h.time (constantAlong_bound h.time (h.pivot_rate k))
    le_rfl hp
  simpa only [mul_one,add_zero,mul_zero,sub_zero] using ht
end Regular
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Regular
section -- module Hilbert16.Insertion.JetTest.Error
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
open Implicit Flags TrialSegment
variable {U : ℕ → ℝ}
lemma trial_target (z : D.X × D.Y) : (trial R).goal z = F (R.project z) := by
  rw [Reexpansion.Segment.target]
  change (F ∘ realize C) (axis R z + height R z • (0,1)) = (F ∘ realize C) (R.forward z)
  simp [axis,height]
lemma trial_tower (j : ℕ) : (trial R).derivative j = (reverse (F ∘ realize C)).derivative j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Reexpansion.Segment.derivative,Reexpansion.Segment.derivative,ih]; rfl
namespace Regular
variable {R} (h : Regular R U)
include h
variable (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F)
include hk hf
lemma within : ∀ᶠ i in atTop,∀ᶠ z in 𝓝 (D.atHit i),
    axis R z ∈ C.chart.U ∧ AnalyticAt ℝ (pivot C) (realize C (axis R z)) ∧
      AnalyticAt ℝ F (realize C (axis R z)) := by
  have ht := (realize_limit C).comp (axis_limit R)
  filter_upwards [h.centre,(axis_limit R).eventually C.chart.large,ht.eventually hk.analytic,ht.eventually hf.analytic]
    with i ha hi hp hq
  have he := ((realize_analytic C hi).comp_of_eq ha rfl).continuousAt
  exact (ha.continuousAt.eventually (C.chart.box.openSet.eventually_mem hi)).and
    (he.eventually (hp.eventually_analyticAt.and hq.eventually_analyticAt))
lemma remainder_eq : Germ D
    (((trial R).goal-(trial R).approximation (m+1))*(R.width⁻¹)^m) (R.field-model R) := by
  filter_upwards [h.within hk hf,R.unit] with i hi hu
  filter_upwards [hi,hu] with z hz hw
  let c := fun j => iterate C F j (realize C (axis R z))
  have ha : (trial R).approximation (m+1) z = table m c (height R z) := by
    rw [Reexpansion.Segment.coefficients,table]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [trial_tower]
    change ((height R z)^j/_) * (reverse (F ∘ realize C)).derivative j (axis R z)=_
    rw [derivative_tower C j hz.1 hz.2.1 hz.2.2]; unfold c; ring
  have he : table m c (height R z) / R.width z^m = model R z := by
    rw [show height R z = R.width z*argument R z from (mul_div_cancel₀ _ hw).symm,scaled _ _ _ _ hw]
    rfl
  change ((trial R).goal z-(trial R).approximation (m+1) z)*(R.width z)⁻¹^m=R.field z-model R z
  rw [ha,inv_pow,← div_eq_mul_inv,sub_div,he,trial_target]; rfl
theorem error : D.JetZero (R.field-model R) := by
  apply jet_decay h.time one_pos
  intro k
  have hp := Reexpansion.power h.time (h.inv k) m
  have he := (h.estimate hk hf (m+1) k).bilin hp h.time (ContinuousLinearMap.mul ℝ ℝ)
  rw [show ((↑(m+1):ℝ)+m*(-1))=1 by push_cast; ring] at he
  exact he.congr (h.remainder_eq hk hf)
theorem compared (hc : ∀ j≤ m,Controlled D (divided R j)) (hu : Controlled D (argument R)) : Compared R :=
  ⟨hc,hu,h.error hk hf⟩
end Regular
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Error
section -- module Hilbert16.Insertion.JetTest.Chain
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
open Implicit Flags TrialSegment
variable {U : ℕ → ℝ}
public def absolute (j : ℕ) (z : D.X × D.Y) := C.coeff (R.forward z).1 j / R.width z^(m-j)
public def correction (j : ℕ) (z : D.X × D.Y) := R.width z^(j-1) * vertical C.chart.box.root j (axis R z)
lemma powers {j : ℕ} (p : OrderedFinpartition j) (a : ℝ) :
    (∏ i,a^(p.partSize i-1)) * a^p.length = a^j := by
  have hh := p.prod_sigma_eq_prod (fun _ => a)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  rw [← hh,show a^p.length=∏ _i : Fin p.length,a by simp,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← pow_succ,Nat.sub_add_cancel (p.partSize_pos i)]
lemma pay {j : ℕ} (p : OrderedFinpartition j) (hj : j≤ m) {a : ℝ} (ha : a≠0) (v : ℝ) (w : Fin p.length → ℝ) :
    (v * ∏ i,w i) / a^(m-j) = (v / a^(m-p.length)) * ∏ i, (a^(p.partSize i-1)*w i) := by
  have hh : a^(m-p.length)=a^(m-j)*(∏ i,a^(p.partSize i-1)) := by
    apply mul_right_cancel₀ (pow_ne_zero p.length ha)
    rw [← pow_add,Nat.sub_add_cancel (p.length_le.trans hj),mul_assoc,powers,← pow_add,Nat.sub_add_cancel hj]
  have hk : (∏ i,a^(p.partSize i-1))≠0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ha
  rw [Finset.prod_mul_distrib,hh]; field_simp
public def expression (j : ℕ) (z : D.X × D.Y) :=
  ∑ p : OrderedFinpartition j,absolute R p.length z * ∏ i,correction R (p.partSize i) z
namespace Regular
variable {R} (h : Regular R U)
include h
variable (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F)
include hk hf
theorem chain {j : ℕ} (hj : j≤ m) : Germ D (divided R j) (expression R j) := by
  filter_upwards [h.within hk hf,R.unit] with i hi hu
  filter_upwards [hi,hu] with z hz hw
  let p := (R.forward z).1
  let f := fun t => A.field F (p,t)
  let g := fun t => C.chart.box.root (p,t)
  have ha : AnalyticAt ℝ g 0 := (C.chart.box.analytic_root _ hz.1).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hb : AnalyticAt ℝ f (g 0) := (hz.2.2.comp_of_eq (A.analytic (p,g 0)) rfl).comp_of_eq
    (analyticAt_const.prod analyticAt_id) rfl
  have hh := iteratedDeriv_comp_eq_sum_orderedFinpartition (i:=j) hb.contDiffAt ha.contDiffAt le_rfl
  have hc : iteratedDeriv j (f ∘ g) 0 = iterate C F j (StateGraph.embed C p) := by
    change vertical (F ∘ realize C) j (axis R z) = _
    rw [tower (hz.2.2.comp (realize_analytic C hz.1)),derivative_tower C j hz.1 hz.2.1 hz.2.2]; rfl
  change iterate C F j (StateGraph.embed C p) / _ = _
  rw [← hc,hh,Finset.sum_div]
  exact Finset.sum_congr rfl (fun c _ => pay c hj hw _ _)
end Regular
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Chain
section -- module Hilbert16.Insertion.JetTest.Correction
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
open Implicit Flags TrialSegment
variable {U : ℕ → ℝ}
lemma top_limit : Tendsto (absolute R m ∘ D.atHit) atTop (𝓝 C.g) := by
  have he := C.top.comp ((large R).prodMk (C.base_limit.comp (large R)))
  refine he.congr' (.of_forall fun i => ?_)
  simp only [comp_apply,absolute,tsub_self,pow_zero,div_one]; rfl
lemma top_eq (p : B.X × A.E) (h : DifferentiableAt ℝ (pivot C) (StateGraph.embed C p)) :
    jacobian C (StateGraph.embed C p) = C.coeff p m := by
  rw [jacobian,← Scales.jet_one_eq_diff h]
  have he := congrFun (A.jets (F:=pivot C) 1) (p,C.base p)
  change Scales.jet (pivot C) 1 A.dir (StateGraph.embed C p) = _ at he
  rw [he,show A.field (pivot C)=vertical (A.field F) (m-1) from A.jets _]
  change iteratedDeriv 1 (iteratedDeriv (m-1) (fun t => A.field F (p,t))) (C.base p) = _
  rw [iteratedDeriv_one,← iteratedDeriv_succ,show m-1+1=m by have := C.order; omega]; rfl
namespace Regular
variable {R} (h : Regular R U)
include h
variable (hk : Core B.ranges (pivot C))
include hk
lemma first (hf : Core B.ranges F) : Germ D (correction R 1) (absolute R m)⁻¹ := by
  filter_upwards [h.within hk hf] with i hi
  filter_upwards [hi] with z hz
  have he := jacobian_inverse C hz.1 hz.2.1.differentiableAt
  have hh := top_eq (C:=C) (R.forward z).1 hz.2.1.differentiableAt
  change jacobian C (realize C (axis R z)) = _ at hh
  rw [hh] at he
  simp only [correction,absolute,Pi.inv_apply,tsub_self,pow_zero,one_mul,div_one]
  rw [show vertical C.chart.box.root 1 (axis R z) =
      fderiv ℝ C.chart.box.root (axis R z) (0,1) by
        simpa using vertical_succ (m:=0) (by rw [vertical_zero]; exact (C.chart.box.analytic_root _ hz.1).differentiableAt)]
  exact eq_inv_of_mul_eq_one_left he
omit h in
lemma root_core : Core (A.rest.ranges ×ˢ 𝓝 0) C.chart.box.root := by
  apply Core.coordinate C.chart
  rw [← A.jets]
  exact hk.put
lemma vertical_rate (j : ℕ) : Rates atTop U D.atHit 0 (vertical C.chart.box.root j ∘ axis R) := by
  let S := reverse C.chart.box.root
  have hp : Germ D (S.derivative j ∘ axis R) (vertical C.chart.box.root j ∘ axis R) := by
    filter_upwards [h.centre,(axis_limit R).eventually (root_core hk).analytic] with i hi ha
    exact (hi.continuousAt.eventually ha.eventually_analyticAt).mono fun _ he => (tower he j).symm
  intro k
  exact (rate_comp h.time h.base.near (h.base.speed k) (Core.tower (S:=S) (root_core hk) (axis_limit R) h.time j)).congr hp
lemma higher {j : ℕ} (hj : 1<j) : D.JetZero (correction R j) := by
  refine jet_decay h.time (show 0 < (↑(j-1):ℝ) by exact_mod_cast (show 0<j-1 by omega)) (fun k => ?_)
  have he := (Reexpansion.power h.time (h.size k) (j-1)).bilin (h.vertical_rate hk j k) h.time
    (ContinuousLinearMap.mul ℝ ℝ)
  rw [mul_one,add_zero] at he
  exact he
lemma smooth_correction (j : ℕ) : Smooth D (correction R j) := by
  filter_upwards [h.smooth,h.centre,(axis_limit R).eventually (root_core hk).analytic] with i hi ha hw
  exact (hi.pow _).mul ((analytic_vertical hw j).comp_of_eq ha rfl)
end Regular
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Correction
section -- module Hilbert16.Insertion.JetTest.Fixed
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {D : Box} {u v : D.Scalar} {E : D.Axis}
variable {L : Set D.Axis}
public structure Fixed (L : Set D.Axis) (u : D.Scalar) : Prop extends Controlled D u where
  independent : ∀ E∈L,Independent E u
namespace Fixed
variable (h : Fixed L u) (g : Fixed L v)
lemma of_bound (h : Controlled D u) : Fixed ∅ u := ⟨h,by simp⟩
lemma of_pure (h : Controlled D u) (hi : Independent E u) : Fixed {E} u := ⟨h,by simpa⟩
lemma null (h : Smooth D u) (hi : D.JetZero u) : Fixed L u :=
  ⟨Controlled.null h hi,fun E _ k _ => hi k E.dir⟩
lemma const (a : ℝ) : Fixed L (fun _ => a) := by
  refine ⟨Controlled.const a,fun E _ k hk => ?_⟩
  simpa [jet,iteratedDeriv_const,hk.ne'] using (Pure.const (l:=atTop) (E:=E) a).sample k
include h in
lemma congr (he : Germ D v u) : Fixed L v := by
  refine ⟨⟨he.smooth h.smooth,fun k a => ?_⟩,fun E hE k hk =>
    (h.independent E hE k hk).congr' (he.sample k E.dir).symm⟩
  obtain ⟨M,hM⟩ := h.bound k a
  refine ⟨M,?_⟩
  filter_upwards [hM,he.sample k a] with i hi hj
  rwa [hj]
include h g in
lemma add : Fixed L (u+v) := by
  refine ⟨h.toControlled.add g.toControlled,fun E hE k hk => ?_⟩
  have ht := (h.independent E hE k hk).add (g.independent E hE k hk)
  rw [zero_add] at ht
  exact ht.congr' (sample_add h.smooth g.smooth k E.dir).symm
include h g in
lemma mul : Fixed L (u*v) := by
  refine ⟨h.toControlled.mul g.toControlled,fun E hE k hk => ?_⟩
  have ht (j : ℕ) : Tendsto (fun i => (k.choose j:ℝ)*D.sampleJet u j E.dir i*D.sampleJet v (k-j) E.dir i)
      atTop (𝓝 0) := by
    have hh : Tendsto (fun i => D.sampleJet u j E.dir i*D.sampleJet v (k-j) E.dir i) atTop (𝓝 0) := by
      by_cases hj : j=0
      · exact isBoundedUnder_le_mul_tendsto_zero (h.bound _ _) (g.independent E hE _ (by omega))
      exact (h.independent E hE _ (by omega)).zero_mul_isBoundedUnder_le (g.bound _ _)
    simpa only [mul_zero,mul_assoc] using hh.const_mul (k.choose j:ℝ)
  have he := tendsto_finsetSum (Finset.range (k+1)) (fun j _ => ht j)
  rw [Finset.sum_const_zero] at he
  exact he.congr' (sample_mul h.smooth g.smooth k E.dir).symm
lemma sum {ι : Type} (A : Finset ι) {f : ι → D.Scalar} (h : ∀ i∈A,Fixed L (f i)) :
    Fixed L (fun z => ∑ i∈A,f i z) := by
  classical
  induction A using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma prod {ι : Type} (A : Finset ι) {f : ι → D.Scalar} (h : ∀ i∈A,Fixed L (f i)) :
    Fixed L (fun z => ∏ i∈A,f i z) := by
  classical
  induction A using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end Fixed
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Fixed
section -- module Hilbert16.Insertion.JetTest.Operation
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {D : Box} {u v : D.Scalar} {E : D.Axis}
variable {L : Set D.Axis}
variable {f : ℝ → ℝ} {x : ℝ}
public def pull (u : D.Scalar) (f : ℝ → ℝ) (a : D.Y) {k : ℕ} (p : OrderedFinpartition k) (i : ℕ) :=
  iteratedDeriv p.length f (u (D.atHit i)) * ∏ j,D.sampleJet u (p.partSize j) a i
lemma sample_comp (h : Smooth D u) (hf : AnalyticAt ℝ f x) (hx : Tendsto (u ∘ D.atHit) atTop (𝓝 x)) (a : D.Y) (k : ℕ) :
    D.sampleJet (f ∘ u) k a =ᶠ[atTop] fun i => ∑ p : OrderedFinpartition k,pull u f a p i := by
  filter_upwards [h.line a,hx.eventually hf.eventually_analyticAt] with i hi hj
  have he : line u a i 0=u (D.atHit i) := sample_zero _ _ _
  have hh : AnalyticAt ℝ f (line u a i 0) := he ▸ hj
  have ht := iteratedDeriv_comp_eq_sum_orderedFinpartition (i:=k) hh.contDiffAt hi.contDiffAt le_rfl
  rw [he] at ht
  exact ht
namespace Fixed
variable (h : Fixed L u) (hf : AnalyticAt ℝ f x) (hx : Tendsto (u ∘ D.atHit) atTop (𝓝 x))
include h hf hx
lemma pull_bound {k : ℕ} (a : D.Y) (p : OrderedFinpartition k) :
    ∃ M:ℝ,∀ᶠ i in atTop,‖pull u f a p i‖ ≤ M := by
  choose M hM using fun j => h.bound (p.partSize j) a
  have hp := ((analytic_derivative hf p.length).continuousAt.tendsto.comp hx).norm
  let K := ‖iteratedDeriv p.length f x‖+1
  refine ⟨K*(∏ j,M j),?_⟩
  filter_upwards [hp.eventually_le_const (lt_add_one _),eventually_all.mpr hM] with i hi hj
  unfold pull; rw [norm_mul,norm_prod]
  exact mul_le_mul hi (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hj j))
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by unfold K; positivity)
lemma pull_zero {k : ℕ} (hk : 0<k) (hE : E∈L) (p : OrderedFinpartition k) :
    Tendsto (pull u f E.dir p) atTop (𝓝 0) := by
  have hp := (analytic_derivative hf p.length).continuousAt.tendsto.comp hx
  have ht := tendsto_finsetProd Finset.univ (fun j _ => h.independent E hE _ (p.partSize_pos j))
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,zero_pow (p.length_pos hk).ne'] at ht
  have hh := hp.mul ht
  rw [mul_zero] at hh
  exact hh
theorem composition : Fixed L (f ∘ u) := by
  have ha : Smooth D (f ∘ u) := (h.smooth.and (hx.eventually hf.eventually_analyticAt)).mono
    fun _ hi => hi.2.comp_of_eq hi.1 rfl
  refine ⟨⟨ha,fun k a => ?_⟩,fun E hE k hk => ?_⟩
  · choose M hM using fun p : OrderedFinpartition k => h.pull_bound hf hx a p
    refine ⟨∑ p,M p,?_⟩
    filter_upwards [sample_comp h.smooth hf hx a k,eventually_all.mpr hM] with i hi hj
    rw [hi]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => hj p))
  have ht := tendsto_finsetSum Finset.univ (fun p _ => h.pull_zero hf hx hk hE p)
  rw [Finset.sum_const_zero] at ht
  exact ht.congr' (sample_comp h.smooth hf hx E.dir k).symm
omit hf in
theorem inverse (hn : x≠0) : Fixed L u⁻¹ :=
  h.composition (analyticAt_id.inv hn) hx
end Fixed
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Operation
section -- module Hilbert16.Insertion.JetTest.Absolute
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
open Implicit Flags TrialSegment
variable {U : ℕ → ℝ}
namespace Regular
variable {R} (h : Regular R U)
include h
variable (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F) {L : Set D.Axis}
include hk hf
lemma fixed_correction (hm : Fixed L (absolute R m)) {j : ℕ} (hj : 0<j) : Fixed L (correction R j) := by
  by_cases he : j=1
  · subst j; exact (hm.inverse (top_limit R) C.nonzero).congr (h.first hk hf)
  exact .null (h.smooth_correction hk j) (h.higher hk (by omega))
theorem fixed (hm : ∀ j≤ m,Fixed L (absolute R j)) {j : ℕ} (hj : j≤ m) : Fixed L (divided R j) := by
  have hh : Fixed L (expression R j) :=
    Fixed.sum _ fun p _ => (hm _ (p.length_le.trans hj)).mul
      (Fixed.prod _ fun i _ => h.fixed_correction hk hf (hm _ le_rfl) (p.partSize_pos i))
  exact hh.congr (h.chain hk hf hj)
theorem comparison (hm : ∀ j≤ m,Controlled D (absolute R j)) (hu : Controlled D (argument R)) : Compared R :=
  h.compared hk hf (fun _ hj => (h.fixed hk hf (fun j he => Fixed.of_bound (hm j he)) hj).toControlled) hu
end Regular
end Hilbert16.Insertion.JetTest
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
    {D : Chart} {E : D.box.Axis} {K : GraphRules} {R : Axis.Calibrated C D.box}
variable {U : ℕ → ℝ}
namespace Regular
variable (h : Regular R U) (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F) (s : K.Signed D R.field)
  (hb : ∀ j≤ m,Controlled D.box (absolute R j))
include h hk hf s hb
theorem stable {v : ℝ} (hu : Controlled D.box (argument R)) (hv : v≠0)
    (ht : Tendsto (D.values (argument R)) atTop (𝓝 v)) (hm : Tendsto (mass R) atTop (𝓝 0)) :
    D.box.Stable R.field :=
  (h.comparison hk hf hb hu).stable s hv ht hm
theorem smaller (hi : ∀ j≤ m,Independent E (absolute R j)) (hu : Transverse E (argument R))
    (hr : Tendsto (scale R) atTop (𝓝 0)) {a b : ℝ} (ha : 0 < a)
    (hm : ∀ᶠ i in atTop,a ≤ mass R i ∧ mass R i ≤ b) :
    ∃ g k,k< m ∧ D.box.Limits R.field g ∧ E.Order g k := by
  refine (h.comparison hk hf hb hu.ordinary.controlled).smaller s hk hf ?_ hu hr ha hm
  intro j hj
  exact (h.fixed hk hf (fun i he => Fixed.of_pure (hb i he) (hi i he)) hj).independent E (by simp)
end Regular
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Absolute
section -- module Hilbert16.Insertion.JetTest.Argument
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
open Implicit Flags TrialSegment
variable {U : ℕ → ℝ}
variable {E : D.Axis} {u : D.Scalar} {c : ℝ}
lemma transverse_rate (hu : Transverse E u) (ht : Tendsto U atTop atTop) : Rates atTop U D.atHit 0 u := by
  have ha : AnalyticAt ℝ (coord E) D.b := hu.ordinary.analytic
  have he : Core (𝓝 D.b) (coord E) := by
    refine ⟨ha.eventually_analyticAt,fun j => ?_⟩
    have hh : ContinuousAt (iteratedFDeriv ℝ j (coord E)) D.b := ha.contDiffAt.continuousAt_iteratedFDeriv le_rfl
    exact ⟨_,hh.tendsto.norm.eventually (eventually_le_nhds (lt_add_one _))⟩
  have hv : Core D.ranges (coord E ∘ Prod.snd) := he.pre (ContinuousLinearMap.snd ℝ D.X D.Y) tendsto_snd
  exact fun _ => (hv.rate D.hits ht).congr (hu.mono fun _ hi => hi.symm)
lemma constant_rate (hu : Germ D u (fun _ => c)) (ht : Tendsto U atTop atTop) : Rates atTop U D.atHit 0 u :=
  fun _ => (JetRate.const ht c).congr (hu.mono fun _ hi => hi.symm)
lemma ratio_eq {v : D.Scalar} (he : Germ D (height R) (R.width*v)) : Germ D (argument R) v := by
  filter_upwards [he,R.unit] with i hi hu
  filter_upwards [hi,hu] with z hz hw
  change height R z / R.width z=v z
  rw [hz,Pi.mul_apply,mul_div_cancel_left₀ _ hw]
lemma Regular.small {R : Axis.Calibrated C D} (h : Regular R U) : Tendsto (scale R) atTop (𝓝 0) :=
  rate_zero (h.size 0).value h.time one_pos
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Argument
section -- module Hilbert16.Insertion.JetTest.Samples
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
open Implicit Flags TrialSegment
variable {U : ℕ → ℝ}
namespace Regular
variable {R} (h : Regular R U)
include h
lemma smooth_absolute (j : ℕ) : Smooth D (absolute R j) := by
  have ht := (large R).prodMk (C.base_limit.comp (large R))
  filter_upwards [ht.eventually C.analytic,h.centre,h.analytic,(axis_limit R).eventually C.chart.large,h.smooth,unit R]
    with i hf ha hv hw hr hn
  have hy := (C.chart.box.analytic_root _ hw).comp_of_eq ha rfl
  exact ((analytic_vertical hf j).comp_of_eq ((analyticAt_fst.comp hv).prod hy) rfl).div (hr.pow _) (pow_ne_zero _ hn)
lemma absent {L : Set D.Axis} : Fixed L (absolute R (m-1)) := by
  refine (Fixed.const 0).congr ?_
  filter_upwards [h.centre,(axis_limit R).eventually C.chart.large] with i hi hu
  filter_upwards [hi.continuousAt.eventually (C.chart.box.openSet.eventually_mem hu)] with z hz
  have hh : C.coeff (R.forward z).1 (m-1) = 0 := C.chart.apply_restore hz
  simp only [absolute,hh,zero_div]
lemma coefficients {L : Set D.Axis} (hl : ∀ j< m-1,Fixed L (absolute R j)) (hm : Fixed L (absolute R m)) :
    ∀ j≤ m,Fixed L (absolute R j) := by
  intro j hj
  rcases lt_trichotomy j (m-1) with h₁|h₁|h₁
  · exact hl j h₁
  · rw [h₁]; exact h.absent
  rw [show j=m by omega]; exact hm
end Regular
variable {u v : D.Scalar} {x : ℕ → D.X × D.Y} {G : D.Y → ℝ}
lemma ordinary_of_jets (hu : Smooth D u) (hG : AnalyticAt ℝ G D.b) (ht : Tendsto U atTop atTop)
    (hx : ∀ k a,Tendsto (fun i => axial v k (0,a) (x i)) atTop (𝓝 (axial G k a D.b)))
    (he : ∀ k,∃ b>0,Implicit.Jets atTop U b D.atHit x k u v) :
    Ordinary D u G := by
  refine ⟨hu,hG,fun k a => ?_⟩
  obtain ⟨b,hb,he⟩ := he k
  have hh := rate_zero (axial_gap he ht (0,a)) ht hb
  have hd := hh.add (hx k a)
  simp only [sub_add_cancel,zero_add] at hd
  exact hd.congr' (.of_forall fun i => (sample_full _ _ _ _).symm)
end Hilbert16.Insertion.JetTest
end
end -- module Hilbert16.Insertion.JetTest.Samples
section -- module Hilbert16.Insertion.JetTest
end -- module Hilbert16.Insertion.JetTest
section -- module Hilbert16.Insertion.First.Transport
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace JetTest
variable {B D : Box} {f : B.Scalar} {g : B.Y → ℝ} (Q : D.Y →L[ℝ] B.Y)
    {u v : D.Scalar} {p : ℕ → B.X × B.Y} {x : ℕ → D.X × D.Y}
public def transferred (Q : D.Y →L[ℝ] B.Y) (g : B.Y → ℝ) (y : D.Y) := g (B.b + Q (y-D.b))
theorem transferred_axial (k : ℕ) (a : D.Y) :
    axial (transferred Q g) k a D.b = axial g k (Q a) B.b := by
  simp only [axial,transferred,add_sub_cancel_left,map_smul]
theorem transferred_profile {E : D.Axis} (h : Q E.dir = 0) :
    E.profile (transferred Q g) = fun _ => g B.b := by
  funext t
  have he : E.read (E.b,t) - D.b = (t-E.t) • E.dir := by
    rw [← E.read_coords D.b]
    change E.origin + E.e (E.b,t) - (E.origin + E.e (E.b,E.t)) = (t-E.t) • E.e (0,1)
    rw [add_sub_add_left_eq_sub,← map_sub,← map_smul]
    simp
  change g (B.b + Q (E.read (E.b,t) - D.b)) = _
  rw [he,map_smul,h,smul_zero,add_zero]
theorem ordinary_of_compare (h : B.Limits f g) (hp : Tendsto p atTop B.ranges) (hu : Smooth D u)
    (hd : ∀ k a, Tendsto (fun i => D.sampleJet u k a i - axial f k (0,Q a) (p i)) atTop (𝓝 0)) :
    Ordinary D u (transferred Q g) := by
  have he : AnalyticAt ℝ (fun y => B.b + Q (y-D.b)) D.b :=
    analyticAt_const.add ((Q.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  refine ⟨hu,h.ordinary.comp_of_eq he (by simp),fun k a => ?_⟩
  rw [transferred_axial]
  have ht : Tendsto (fun i => axial f k (0,Q a) (p i)) atTop (𝓝 (axial g k (Q a) B.b)) := by
    refine ((h.jets k (Q a)).comp hp).congr' (.of_forall fun i => ?_)
    change axial (fun y => f ((p i).1,y)) k (Q a) (p i).2 = axial f k (0,Q a) (p i)
    rcases p i with ⟨z,y⟩
    unfold axial
    congr 2
    funext t; simp
  simpa only [sub_add_cancel,zero_add] using (hd k a).add ht
theorem Ordinary.fixed {L : Set D.Axis} (h : Ordinary D u (transferred Q g))
    (hz : ∀ E ∈ L, Q E.dir = 0) : Fixed L u :=
  ⟨h.controlled,fun E hE => h.independent (.of_forall (congrFun (transferred_profile Q (hz E hE))))⟩
theorem ordinary_of_affine_jets {U : ℕ → ℝ} (ht : Tendsto U atTop atTop) (h : B.Limits f g)
    (hp : Tendsto p atTop B.ranges) (hu : Smooth D u)
    (hl : ∀ a, ∀ᶠ i in atTop, (fun t : ℝ => v (x i + t • (0,a))) =ᶠ[𝓝 0]
      fun t => f (p i + t • (0,Q a)))
    (he : ∀ k,∃ b > 0, Implicit.Jets atTop U b D.atHit x k u v) :
    Ordinary D u (transferred Q g) := by
  apply ordinary_of_compare Q h hp hu
  intro k a
  obtain ⟨b,hb,he⟩ := he k
  refine (rate_zero (axial_gap he ht (0,a)) ht hb).congr' ?_
  filter_upwards [hl a] with i hi
  rw [sample_full]
  exact congrArg (_ - ·) (hi.iteratedDeriv_eq k)
end JetTest
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Transport
section -- module Hilbert16.Insertion.First.Comparison
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace JetTest
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
    {D : Chart} {E : D.box.Axis} {K : GraphRules} {R : Axis.Calibrated C D.box}
theorem Pure.agrees {l : Filter ℕ} [l.NeBot] {u : D.box.Scalar} {p : ℝ → ℝ}
    {g : D.box.Y → ℝ} (h : Pure E l u p) (hl : l ≤ atTop) (hg : D.box.Limits u g) :
    E.profile g =ᶠ[𝓝 E.t] p := by
  have ha := E.analytic_profile hg.ordinary
  have he (k : ℕ) : iteratedDeriv k (E.profile g - p) E.t = 0 := by
    have hh := tendsto_nhds_unique ((hg.sample k E.dir).mono_left hl) (h.sample k)
    rw [← E.read_coords D.box.b,Axis.dir,E.axial_vertical] at hh
    rw [iteratedDeriv_sub ha.contDiffAt h.analytic.contDiffAt,sub_eq_zero]
    exact hh
  have ht : analyticOrderAt (E.profile g - p) E.t = ⊤ := by
    by_contra h'
    obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp h'
    exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (ha.sub h.analytic)).mp hk.symm).2 (he k)
  exact (analyticOrderAt_eq_top.mp ht).mono fun _ hz => sub_eq_zero.mp hz
theorem Compared.reference (h : Compared R) (s : K.Signed D R.field)
    (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F)
    (hi : ∀ j ≤ m, Independent E (divided R j)) (hu : Transverse E (JetTest.argument R))
    (hr : Tendsto (scale R) atTop (𝓝 0)) {a b : ℝ} (ha : 0 < a)
    (hm : ∀ᶠ i in atTop, a ≤ mass R i ∧ mass R i ≤ b)
    {g : D.box.Y → ℝ} (hg : D.box.Converges R.field g) :
    Nonempty (Axis.Comparison C E R.field g) := by
  have hx := D.box.hits.eventually s.differentiated.analytic
  obtain ⟨G,hG,hl⟩ := s.limits_of_jets (h.bound hx)
  obtain ⟨φ,c,hφ,hc⟩ := h.subseq
  have ht := hφ.tendsto_atTop
  have hv (v : ℝ) : Tendsto (fun i => C.divided (param R (φ i)) (scale R (φ i)) v) atTop (𝓝 (table m c v)) := by
    have hw : Tendsto (fun i => table m (fun j => divided R j (D.box.atHit (φ i))) v) atTop (𝓝 (table m c v)) :=
      tendsto_finsetSum _ (fun j hj => ((hc j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mul_const (v^j)).div_const _)
    simpa only [comp_apply,sub_add_cancel,zero_add] using ((remainder R hk hf hr v).comp ht).add hw
  have hp : Pure E (map φ atTop) R.field (table m c) :=
    h.pure ht hx hi hu (fun j hj => tendsto_map'_iff.mpr (hc j hj))
  refine ⟨param R ∘ φ,scale R ∘ φ,a,b,ha,(large R).comp ht,hr.comp ht,ht.eventually hm,hg.line E,?_⟩
  filter_upwards [hG.line E,hp.agrees ht hl] with v hv' he
  rw [he] at hv'
  simpa only [comp_apply,sub_self] using hv'.sub (hv v)
theorem Regular.reference {U : ℕ → ℝ} (h : Regular R U) (s : K.Signed D R.field)
    (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F)
    (hi : ∀ j ≤ m, Fixed {E} (absolute R j)) (hu : Transverse E (JetTest.argument R))
    {a b : ℝ} (ha : 0 < a) (hm : ∀ᶠ i in atTop, a ≤ mass R i ∧ mass R i ≤ b)
    {g : D.box.Y → ℝ} (hg : D.box.Converges R.field g) :
    Nonempty (Axis.Comparison C E R.field g) :=
  (h.comparison hk hf (fun j hj => (hi j hj).toControlled) hu.ordinary.controlled).reference s hk hf
    (fun _ hj => (h.fixed hk hf hi hj).independent E (by simp)) hu h.small ha hm hg
end JetTest
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Comparison
section -- module Hilbert16.Insertion.UpperWorkspace
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
theorem same_free : C.H.free = X.graph.free := by
  let p := ContinuousLinearMap.fst ℝ X.box.X A.E
  let a := C.H.free.toContinuousLinearMap.comp p
  let b := X.graph.free.toContinuousLinearMap.comp p
  have h : a =ᶠ[A.rest.nearby] b := C.agree.fun_comp Prod.fst
  obtain ⟨_,hu⟩ := (A.rest.hits.eventually (eventually_bind.mp h)).exists
  have he := EventuallyEq.fderiv_eq (𝕜 := ℝ) hu
  rw [a.fderiv,b.fderiv] at he
  exact ContinuousLinearEquiv.ext <| funext fun v => DFunLike.congr_fun he (v,0)
variable (W : Workspace C.lower D)
public abbrev upper : Workspace X D := ⟨W.slots,W.widths,W.tower,W.P⟩
theorem same_project : (C.upper W).project = W.project := by
  change X.graph.free.symm.toContinuousLinearMap.comp W.slots.first = C.H.free.symm.toContinuousLinearMap.comp W.slots.first
  rw [C.same_free]
theorem upper_free : (C.upper W).free = W.free := by
  unfold Workspace.free
  rw [C.same_project W]
public def raise (q : W.Inputs × ℝ) : (C.upper W).Inputs := (q.1.1,A.read (q.1.2.1,q.2),q.1.2.2)
theorem raise_original (q : W.Inputs × ℝ) : (C.upper W).original (C.raise W q) = A.put (W.original q.1,q.2) :=
  Prod.ext (DFunLike.congr_fun (C.same_project W) q.1.1) rfl
public def axisEquiv : (W.Ord × ℝ) ≃ₗ[ℝ] (C.upper W).Ord where
  toFun q := (A.e (q.1.1,q.2),q.1.2)
  invFun q := (((A.e.symm q.1).1,q.2),(A.e.symm q.1).2)
  left_inv q := by simp
  right_inv q := by simp
  map_add' u v := Prod.ext (A.e.map_add (u.1.1,u.2) (v.1.1,v.2)) rfl
  map_smul' r v := Prod.ext (A.e.map_smul r (v.1.1,v.2)) rfl
variable {W} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
  (h : Tendsto p atTop (W.ranges c))
public abbrev raisedBox : Box where
  X := D.box.X
  freeX := D.box.freeX
  Y := (C.upper W).Ord
  free := W.free
  x := Prod.fst ∘ p
  hx := tendsto_fst.comp h
  b := (X.box.b,c)
  y := fun _ => (X.box.b,c)
  hy := tendsto_const_nhds
public abbrev raisedAxis : (C.raisedBox h).Axis := ⟨W.Ord,(C.axisEquiv W).toContinuousLinearEquiv,(A.origin,0)⟩
theorem raised_time : (C.raisedAxis h).t = A.t := rfl
theorem raised_base : (C.raisedAxis h).b = (A.b,c) := Prod.ext rfl (sub_zero _)
theorem raised_put (q : W.Inputs × ℝ) : (C.raisedAxis h).put q = C.raise W q :=
  Prod.ext rfl (Prod.ext rfl (zero_add _))
theorem raised_ranges : (C.raisedBox h).ranges = (C.upper W).ranges c :=
  congrArg (fun l => l ×ˢ 𝓝 (X.box.b,c)) (C.upper_free W).symm
theorem rest_ranges : (C.raisedAxis h).rest.ranges = W.ranges c :=
  congrArg (fun b => W.free ×ˢ 𝓝 b) (C.raised_base h)
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.UpperWorkspace
section -- module Hilbert16.Insertion.UpperContact
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
  (h : Tendsto p atTop (W.ranges c))
public abbrev Raised := (C.raisedAxis h).Contacts (F ∘ (C.upper W).original) m
theorem original_goes : Tendsto W.original (C.raisedAxis h).rest.ranges A.rest.ranges := by
  rw [C.rest_ranges h]
  exact W.goes c
theorem original_near : Tendsto W.original (C.raisedAxis h).rest.nearby A.rest.nearby :=
  Box.nearby_map (C.original_goes h) (Eventually.of_forall fun _ => W.original.continuous.continuousAt)
theorem raised_field : (C.raisedAxis h).field (F ∘ (C.upper W).original) =
    A.field F ∘ (W.original.prodMap (ContinuousLinearMap.id ℝ ℝ)) := by
  funext q
  change F ((C.upper W).original ((C.raisedAxis h).put q)) = _
  rw [C.raised_put h,C.raise_original]
  rfl
theorem raised_vertical (k : ℕ) : vertical ((C.raisedAxis h).field (F ∘ (C.upper W).original)) k =
    vertical (A.field F) k ∘ (W.original.prodMap (ContinuousLinearMap.id ℝ ℝ)) := by
  rw [C.raised_field h]; rfl
theorem raised_contact : Nonempty (C.Raised h) := by
  let u := W.original.prodMap (ContinuousLinearMap.id ℝ ℝ)
  have ht : Tendsto u ((C.raisedAxis h).rest.ranges ×ˢ 𝓝 (C.raisedAxis h).t) (A.rest.ranges ×ˢ 𝓝 A.t) :=
    ((C.original_goes h).comp tendsto_fst).prodMk tendsto_snd
  refine exists_contact C.C.order C.C.nonzero ?_ ?_ ?_
  · rw [C.raised_field h]
    exact (ht.eventually C.C.analytic).mono fun z hz => hz.comp (u.analyticAt _)
  · rw [C.raised_vertical h]
    exact C.C.top.comp ht
  intro j hj
  rw [C.raised_vertical h]
  exact (C.C.low _ hj).comp ht
theorem raised_jet (j) : Scales.jet (F ∘ (C.upper W).original) j (C.raisedAxis h).dir =
    Scales.jet F j A.dir ∘ (C.upper W).original := by
  funext z
  rw [← (C.raisedAxis h).put_unpack z]
  let q := (C.raisedAxis h).unpack z
  have he := congrFun ((C.raisedAxis h).jets (F := F ∘ (C.upper W).original) j) q
  rw [C.raised_vertical h,← A.jets] at he
  refine he.trans ?_
  change _ = Scales.jet F j A.dir ((C.upper W).original ((C.raisedAxis h).put q))
  rw [C.raised_put h,C.raise_original]
  rfl
variable (T : C.Raised h)
theorem raised_pivot : pivot T = pivot C.C ∘ (C.upper W).original := C.raised_jet h _
theorem centre_time : T.base =ᶠ[(C.raisedAxis h).rest.nearby] C.C.base ∘ W.original := by
  have hv := (C.raisedAxis h).root_contact T
  have hu : ∀ᶠ q in A.rest.nearby, (q,0) ∈ C.C.chart.U := by
    apply eventually_bind.mpr
    filter_upwards [(tendsto_id.prodMk tendsto_const_nhds).eventually C.C.chart.large] with z hz
    exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (C.C.chart.box.openSet.eventually_mem hz)
  filter_upwards [(C.original_near h).eventually hu,hv.near_limit.eventually (Metric.ball_mem_nhds _ C.C.chart.pos),
    hv.zero] with z hz ht he
  apply Eq.symm
  refine congrArg Prod.snd (C.C.chart.recover hz (Metric.ball_subset_closedBall ht) ?_)
  have hp := congrFun ((C.raisedAxis h).jets (F := F ∘ (C.upper W).original) (m-1)) (z,T.base z)
  rw [C.raised_vertical h] at hp
  exact hp.symm.trans he
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.UpperContact
section -- module Hilbert16.Insertion.CarrySlots
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {α β γ : Type} {D : System α} {E : System β} {F : System γ}
  {B : Box} {I : D.Copy} {S : Slots D E} {K : GraphRules}
  {U : Set (Space E.f → ℝ)} {G : StateGraph I.sys B} {p : ℕ → Space E.f}
namespace Slots.Transport
variable (P : S.Transport K U G p)
public def output (R : Set B.Scalar) := pulled R P.proj.old ∪ pulled U P.H.push
public def Carries (hg : K.good G) := ∀ (L : HitFloor) (R : Set B.Scalar),
  (∀ u ∈ U, L.Visible (u ∘ p)) →
    Program K (Vertex.of hg) L R (Vertex.of P.good) (P.output R) P.σ P.proj.old
end Slots.Transport
public def Slots.Transferable (S : Slots D E) (K : GraphRules) (U : Set (Space E.f → ℝ)) :=
  ∀ {I : D.Copy} {B : Box} (G : StateGraph I.sys B) (hg : K.good G) p, E.Vicinity p atTop →
    (∀ i, S.old (p i) = G.push (B.atHit i)) → ∃ P : S.Transport K U G p, P.Carries hg ∧
      (Tendsto G.free B.free D.box.drift → Tendsto P.H.free P.box.free E.box.drift)
theorem Slots.transfer_empty (K : GraphRules) : (Slots.empty D).Transferable K ∅ := by
  intro I B G hg p _ he
  let R := Graph.vacuous G
  have hold : (R.old : _ → _) = id := funext Graph.vacuous_old
  let P : (Slots.empty D).Transport K ∅ G p :=
    ⟨id,strictMono_id,I,B,G,hg,R,(fun i => (he i).symm),
      (fun _ => Graph.vacuous_old _),by rw [hold]; exact fun _ h => h,by simp⟩
  refine ⟨P,fun L V _ => ?_,id⟩
  have hV : P.output V = V := by
    change pulled V R.old ∪ pulled ∅ G.push = V
    simp [pulled,hold]
  rw [hV]
  exact (Program.evaluate (Vertex.of hg) L V V fun _ h => .input h).germ
    (Eventually.of_forall fun _ => (Graph.vacuous_old _).symm)
theorem GraphLift.transferable {B : Box} {G : StateGraph D B} {L : HitFloor}
    (P : GraphLift G (clock L)) (W : K.WidthRules) : P.slots.Transferable K {P.T.width} := by
  intro I C H hg p t hp
  have hl := (P.T.grows ((Reexpansion.time L).comp P.R.inc.tendsto_atTop) P.E.box.b).comp P.E.box.hits
  have hs := t.grows P.T.log_form hl
  let A : Addition I.sys.f P.E.f := P.T.add
  obtain ⟨J⟩ := transport_lift H A p P.graph.total t hp hs
  let Q := J.lift A
  obtain ⟨hq,hw,hf⟩ := W.insert H hg J.L Q
  let R : P.slots.Graph H (J := J.newPoint.copy) Q.graph :=
    { split := ContinuousLinearEquiv.refl ℝ Q.box.Y
      states q := Prod.ext (A.project_fill _ _) (A.take_fill _ _)
      goes := Q.goes }
  have he : Q.T.width = P.T.width :=
    congrArg (fun f : Space P.E.f → ℝ => Real.exp ∘ (-f)) (J.width A)
  have ha (i) := (Q.at_state i).trans (J.hit A i)
  let M : P.slots.Transport K {P.T.width} H p := ⟨Q.σ,Q.inc,J.newPoint.copy,Q.box,Q.graph,hq,R,
    ha,Q.hit,hf,by rintro _ rfl; rw [← he]; exact hw⟩
  have hd : Tendsto M.H.free M.box.free P.E.box.drift := by
    change Tendsto id (map Q.box.x atTop) P.E.box.drift
    rw [tendsto_map'_iff]
    exact ((P.E.box.translates t.far t.drift).comp Q.inc.tendsto_atTop).congr'
      (Eventually.of_forall fun i => congrArg Prod.fst (J.hit A i).symm)
  refine ⟨M,fun L U h => ?_,fun _ => hd⟩
  have hv : (L.pull Q.inc.tendsto_atTop).Visible (Q.graph.chart.values Q.liftWidth) := by
    refine ((h P.T.width rfl).pull Q.inc.tendsto_atTop).congr (Eventually.of_forall fun i => ?_)
    change P.T.width (p (Q.σ i)) = Q.T.width (Q.push (Q.box.atHit i))
    rw [he,ha]
  refine (Program.slot (Vertex.of hg) L U Q hq hv).restrict ?_
  rintro _ (hu|⟨_,rfl,rfl⟩)
  · exact .inr hu
  exact .inl (congrArg (· ∘ Q.push) he.symm)
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.CarrySlots
section -- module Hilbert16.Insertion.CarryTower
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {α β γ : Type} {D : System α} {E : System β} {F : System γ}
  {B : Box} {I : D.Copy} {S : Slots D E} {K : GraphRules}
  {U : Set (Space E.f → ℝ)} {G : StateGraph I.sys B} {p : ℕ → Space E.f}
namespace Slots
variable {T : Slots E F} {V : Set (Space F.f → ℝ)}
theorem Transferable.append (h : S.Transferable K U) (k : T.Transferable K V) :
    (S.append T).Transferable K (T.extended U V) := by
  intro I B G hg p t he
  obtain ⟨P,hP,hD⟩ := h G hg (T.old ∘ p) (T.vicinity t).some he
  obtain ⟨Q,hQ,hE⟩ := k P.H P.good (p ∘ P.σ) (t.comp P.inc.tendsto_atTop) (fun i => (P.hit i).symm)
  let J := P.proj.append Q.proj
  have self : (J.old : _ → _) = P.proj.old ∘ Q.proj.old := funext (P.proj.append_old Q.proj)
  have maps (u : Space E.f → ℝ) : (u ∘ T.old) ∘ Q.H.push = (u ∘ P.H.push) ∘ Q.proj.old :=
    funext fun q => congrArg u (Q.proj.square q)
  let M : (S.append T).Transport K (T.extended U V) G p :=
    { σ := P.σ ∘ Q.σ, inc := P.inc.comp Q.inc,J := Q.J,box := Q.box,H := Q.H,good := Q.good,
      proj := J, hit := Q.hit,
      previous := fun i => (congrFun self _).trans ((congrArg P.proj.old (Q.previous i)).trans (P.previous _)),
      pull := by
        intro f hf
        rw [self]
        exact Q.pull _ (P.pull f hf)
      widths := by
        rintro _ (⟨u,hu,rfl⟩|hu)
        · rw [maps]; exact Q.pull _ (P.widths _ hu)
        exact Q.widths _ hu }
  refine ⟨M,fun L R hl => ?_,fun d => hE (hD d)⟩
  have h₁ := hP L R (fun u hu => hl (u ∘ T.old) (.inl ⟨u,hu,rfl⟩))
  have h₂ := hQ (L.pull P.inc.tendsto_atTop) (P.output R)
    (fun u hu => (hl u (.inr hu)).pull P.inc.tendsto_atTop)
  have hp := (Program.append P.inc h₁ h₂).germ (Eventually.of_forall (congrFun self.symm))
  refine hp.restrict ?_
  rintro f (⟨u,hu,rfl⟩ | ⟨u,(⟨v,hv,rfl⟩|hu),rfl⟩)
  · exact .inl ⟨_,.inl ⟨_,hu,rfl⟩,congrArg (u ∘ ·) self.symm⟩
  · exact .inl ⟨_,.inr ⟨_,hv,rfl⟩,(maps v).symm⟩
  exact .inr ⟨u,hu,rfl⟩
end Slots
theorem SlotTower.transferable (s : SlotTower S U) (w : K.WidthRules) : S.Transferable K U := by
  induction s with
  | empty => exact Slots.transfer_empty _
  | one P => exact P.transferable w
  | append _ _ ih ik => exact ih.append ik
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.CarryTower
section -- module Hilbert16.Insertion.AddParams
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {K : GraphRules}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ℕ → V} {hg : K.good G}
public structure AddParams (G : StateGraph D B) (hg : K.good G) (a : ℕ → V) where
  box : Box
  H : StateGraph D box
  good : K.good H
  free : box.X ≃L[ℝ] B.X
  split : box.Y ≃L[ℝ] B.Y × V
  old : box.X × box.Y →L[ℝ] B.X × B.Y
  exact_old : ∀ z, old z = (free z.1,(split z.2).1)
  agree : ∀ z, H.push z = G.push (old z)
  hit : ∀ i, old (box.atHit i) = B.atHit i
  extra : ∀ i, (split (box.y i)).2 = a i
  program : ∀ L U, Program K (Vertex.of hg) L U (Vertex.of good) (pulled U old) id old
namespace AddParams
variable (P : AddParams G hg a)
omit [FiniteDimensional ℝ V] in
theorem goes : Tendsto P.old P.box.ranges B.ranges := by
  let L : HitFloor := ⟨fun i => 1/((i:ℝ)+1),Eventually.of_forall (fun _ => by positivity),
    tendsto_one_div_add_atTop_nhds_zero_nat⟩
  exact (P.program L ∅).reads.goes
public def empty [Subsingleton V] (hg : K.good G) (a : ℕ → V) : AddParams G hg a := by
  letI : Unique V := ⟨⟨0⟩,fun _ => Subsingleton.elim _ _⟩
  refine ⟨B,G,hg,ContinuousLinearEquiv.refl ℝ _,(ContinuousLinearEquiv.prodUnique ℝ _ _).symm,
    ContinuousLinearMap.id ℝ _,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => Subsingleton.elim _ _,?_⟩
  intro L U
  exact Program.evaluate (Vertex.of hg) L U _ (by rintro _ ⟨_,h,rfl⟩; exact .input h)
public def change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : V ≃L[ℝ] E) {b : ℕ → E} (h : ∀ i, e (a i) = b i) : AddParams G hg b where
  box := P.box
  H := P.H
  good := P.good
  free := P.free
  split := P.split.trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr e)
  old := P.old
  exact_old := P.exact_old
  agree := P.agree
  hit := P.hit
  extra i := (congrArg e (P.extra i)).trans (h i)
  program := P.program
end AddParams
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.AddParams
section -- module Hilbert16.Insertion.ParamBlock
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {K : GraphRules}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ℕ → V} {hg : K.good G}
namespace AddParams
variable (P : AddParams G hg a) (h : K.Parameters)
public def append (u : ℕ → ℝ) {c : ℝ} (hu : Tendsto u atTop (𝓝 c)) : AddParams G hg (fun i => (a i,u i)) := by
  let R : Parameter := ⟨id,strictMono_id,u,c,hu⟩
  let H := R.graph P.H
  have hh := (h P.H P.good R).1
  let s := (P.split.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)
  let q := P.old.comp (R.old P.box)
  refine ⟨R.box P.box,H,hh,P.free,s,q,fun z => P.exact_old _,fun z => P.agree (R.old P.box z),P.hit,
    fun i => Prod.ext (P.extra i) rfl,?_⟩
  intro L U
  have hp := P.program L U
  have ht := Program.param (Vertex.of P.good) L (pulled U P.old) R hh
  refine (Program.append strictMono_id hp ht).restrict ?_
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨_,⟨_,hu,rfl⟩,rfl⟩
include h
theorem exists_dim (hg : K.good G) (n : ℕ) :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = n → ∀ (a : ℕ → V) (v : V), Tendsto a atTop (𝓝 v) → Nonempty (AddParams G hg a) := by
  induction n with
  | zero =>
    intro V _ _ _ hdim a v _
    have : Subsingleton V := Module.finrank_zero_iff.mp hdim
    exact ⟨empty hg a⟩
  | succ n ih =>
    intro V _ _ _ hd a v hv
    let e : V ≃L[ℝ] (Fin n → ℝ) × ℝ := ContinuousLinearEquiv.ofFinrankEq (by
      rw [hd,Module.finrank_prod]; simp)
    have ht := (e.continuous.tendsto v).comp hv
    obtain ⟨P⟩ := ih (Fin n → ℝ) (by simp) _ _ ht.fst_nhds
    exact ⟨(P.append h _ ht.snd_nhds).change e.symm (fun i => e.symm_apply_apply _)⟩
theorem build (hg : K.good G) {v : V} (ha : Tendsto a atTop (𝓝 v)) : Nonempty (AddParams G hg a) :=
  exists_dim h hg _ V rfl a v ha
end AddParams
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ParamBlock
section -- module Hilbert16.Insertion.WorkspaceRead
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Workspace
open Elimination Box Flags
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
  {p : ℕ → W.Inputs} {σ : ℕ → ℕ} {hs : StrictMono σ}
  (T : W.slots.Transport (I := B.system.original) K W.widths (B.graph.sub σ hs) (W.physical ∘ p))
  (A : AddParams T.H T.good (fun i => (p (T.σ i)).2.2.2))
public def stateEquiv : A.box.Y ≃L[ℝ] W.Ord :=
  A.split.trans ((T.proj.split.prodCongr (ContinuousLinearEquiv.refl ℝ W.P)).trans (ContinuousLinearEquiv.prodAssoc ℝ _ _ _))
public def read : (A.box.X × A.box.Y) ≃L[ℝ] W.Inputs :=
  (A.free.trans T.H.free).prodCongr (W.stateEquiv T A)
theorem read_original (z) : W.original (W.read T A z) = T.proj.old (A.old z) := by
  rw [A.exact_old]
  rfl
theorem read_physical (z) : W.physical (W.read T A z) = A.H.push z := by
  rw [A.agree]
  refine Prod.ext ?_ ?_
  · rw [A.exact_old]; rfl
  apply W.slots.split.injective
  rw [show (W.physical _).2 = W.slots.split.symm _ from rfl,W.slots.split.apply_symm_apply]
  change _ = W.slots.split (T.H.state (A.old z))
  rw [T.proj.states,W.read_original,A.exact_old]
  rfl
theorem read_hit (he : ∀ i, W.original (p i) = B.box.atHit (σ i)) (i : ℕ) :
    W.read T A (A.box.atHit i) = p (T.σ i) := by
  have ht := W.read_physical T A (A.box.atHit i)
  rw [A.agree,A.hit,T.hit] at ht
  have hu := W.read_original T A (A.box.atHit i)
  rw [A.hit,T.previous] at hu
  have hg (q : W.Inputs) : (W.slots.split (W.physical q).2).2 = q.2.2.1 :=
    congrArg Prod.snd (W.slots.split.apply_symm_apply _)
  have hp := congrArg (fun q => (W.slots.split q.2).2) ht
  simp only [comp_apply,hg] at hp
  have h₁ := congrArg Prod.fst ht
  have h₂ := congrArg Prod.snd (hu.trans (he _).symm)
  exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext hp (A.extra i)))
theorem read_goes {c} (hx : Tendsto p atTop (W.ranges c)) (he : ∀ i, W.original (p i) = B.box.atHit (σ i))
    (hd : Tendsto T.H.free T.box.free D.box.drift) :
    Tendsto (W.read T A) A.box.ranges (W.ranges c) := by
  let q := W.read T A
  have h₁ : Tendsto (Prod.fst ∘ q) A.box.ranges D.box.drift :=
    (hd.comp (tendsto_fst.comp A.goes)).congr' (Eventually.of_forall fun z => by
      change T.H.free (A.old z).1 = _; rw [A.exact_old]; rfl)
  have h₂ : Tendsto (Prod.fst ∘ q) A.box.ranges (comap W.project B.box.free) := by
    apply tendsto_comap_iff.mpr
    exact (tendsto_fst.comp (T.proj.goes.comp A.goes)).congr' (Eventually.of_forall fun z =>
      congrArg Prod.fst (W.read_original T A z).symm)
  have ht : Tendsto (W.stateEquiv T A ∘ A.box.y) atTop (𝓝 (B.box.b,c)) :=
    ((tendsto_snd.comp hx).comp T.inc.tendsto_atTop).congr'
      (Eventually.of_forall fun i => congrArg Prod.snd (W.read_hit T A he i).symm)
  have hv := (W.stateEquiv T A).continuous.tendsto A.box.b
  rw [tendsto_nhds_unique (hv.comp A.box.hy) ht] at hv
  exact (tendsto_inf.mpr ⟨h₁,h₂⟩).prodMk (hv.comp tendsto_snd)
end Hilbert16.Insertion.Workspace
end
end -- module Hilbert16.Insertion.WorkspaceRead
section -- module Hilbert16.Insertion.WorkspaceProgram
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Workspace
open Elimination Box Flags
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
  {p : ℕ → W.Inputs} {σ : ℕ → ℕ} {hs : StrictMono σ}
  (T : W.slots.Transport (I := B.system.original) K W.widths (B.graph.sub σ hs) (W.physical ∘ p))
  (A : AddParams T.H T.good (fun i => (p (T.σ i)).2.2.2))
variable (L : HitFloor) (U : B.fields)
theorem read_calc (f) (hf : f ∈ W.inputs U) :
    Calculated A.H.chart L (pulled (T.output U) A.old) (f ∘ W.read T A) := by
  rcases hf with (((⟨u,hu,rfl⟩ | ⟨b,rfl⟩) | ⟨u,hu,rfl⟩) | ⟨a,ha,rfl⟩)
  · exact .input ⟨_,.inl ⟨u,hu,rfl⟩,funext fun z => congrArg u (W.read_original T A z).symm⟩
  · exact Calculated.ordinary (D := A.H.chart) (b.comp (W.stateEquiv T A).toContinuousLinearMap)
  · exact .input ⟨_,.inr ⟨u,hu,rfl⟩,funext fun z => congrArg u ((W.read_physical T A z).trans (A.agree z)).symm⟩
  have he : A.H.W.monomial a = (D.W.monomial a ∘ W.physical) ∘ W.read T A := by
    rw [A.H.mono,T.J.mono]
    exact funext fun z => congrArg (D.W.monomial a) (W.read_physical T A z).symm
  rw [← he]; exact Calculated.weight (D := A.H.chart) a ha
theorem read_program (hc : T.Carries (B.sub σ hs).good)
    (hu : ∀ u ∈ W.widths, (L.pull hs.tendsto_atTop).Visible (u ∘ W.physical ∘ p)) :
    Program K B L U (Vertex.of A.good) (pulled (W.inputs U) (W.read T A)) (σ ∘ T.σ) (W.original ∘ W.read T A) := by
  let M := L.pull hs.tendsto_atTop
  let N := M.pull T.inc.tendsto_atTop
  have h := Program.append hs (Program.sub B L U σ hs) (hc M U hu)
  have k := Program.append (hs.comp T.inc) h (A.program N (T.output U))
  have he : (id ∘ T.proj.old) ∘ A.old =ᶠ[A.box.nearby] W.original ∘ W.read T A :=
    Eventually.of_forall fun z => (W.read_original T A z).symm
  refine (k.germ he).after (hs.comp T.inc) ?_
  rintro _ ⟨f,hf,rfl⟩
  exact W.read_calc T A N U f hf
end Hilbert16.Insertion.Workspace
end
end -- module Hilbert16.Insertion.WorkspaceProgram
section -- module Hilbert16.Insertion.WorkspaceActive
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Workspace
open Elimination Box Flags
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
  (c : W.slots.V × W.P) (σ : ℕ → ℕ) (hs : StrictMono σ) (p : ℕ → W.Inputs)
public structure Active where
  τ : ℕ → ℕ
  inc : StrictMono τ
  I : D.Copy
  box : Box
  G : StateGraph I.sys box
  good : K.good G
  free : box.X ≃L[ℝ] Insertion.X D.f
  ordinary : box.Y ≃L[ℝ] W.Ord
  hit : ∀ i, free.prodCongr ordinary (box.atHit i) = p (τ i)
  goes : Tendsto (free.prodCongr ordinary) box.ranges (W.ranges c)
  physical : ∀ z, W.physical (free.prodCongr ordinary z) = G.push z
  program : ∀ (L : HitFloor) (U : B.fields),
    (∀ u ∈ W.widths, (L.pull hs.tendsto_atTop).Visible (u ∘ W.physical ∘ p)) →
      Program K B L U (Vertex.of good) (pulled (W.inputs U) (free.prodCongr ordinary))
        (σ ∘ τ) (W.original ∘ free.prodCongr ordinary)
variable {σ p c}
theorem activate_all (w : K.WidthRules) (a : K.Parameters)
    (hx : Tendsto p atTop (W.ranges c)) (he : ∀ i, W.original (p i) = B.box.atHit (σ i)) :
    Nonempty (W.Active c σ hs p) := by
  have ht := (W.approach _).comp hx
  let G := B.graph.sub σ hs
  have hu := (B.sub σ hs).good
  obtain ⟨T,hT,hD⟩ := W.tower.transferable w (I := B.system.original) G hu _
    (D.in_vicinity ht).some (fun i => (W.square _).trans (congrArg B.graph.push (he i)))
  have hh : Tendsto (fun i => (p (T.σ i)).2.2.2) atTop (𝓝 c.2) :=
    (tendsto_snd.comp (hx.comp T.inc.tendsto_atTop)).snd_nhds.snd_nhds
  obtain ⟨A⟩ := AddParams.build a T.good hh
  refine ⟨T.σ,T.inc,T.J,A.box,A.H,A.good,A.free.trans T.H.free,W.stateEquiv T A,W.read_hit T A he,
    W.read_goes T A hx he (hD (G.inputs.mono_right B.system.box.thick.hx)),W.read_physical T A,?_⟩
  exact fun L U hv => W.read_program T A L U hT hv
theorem activate (w : K.WidthRules) (a : K.Parameters)
    (hx : Tendsto p atTop (W.ranges c)) (he : ∀ᶠ i in atTop, W.original (p i) = B.box.atHit (σ i)) :
    Nonempty (W.Active c σ hs p) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  let r := fun i => k+i
  have hr : StrictMono r := fun _ _ hi => Nat.add_lt_add_left hi k
  obtain ⟨P⟩ := W.activate_all (hs.comp hr) w a (hx.comp hr.tendsto_atTop) (fun i => hk _ (Nat.le_add_right k i))
  refine ⟨r ∘ P.τ,hr.comp P.inc,P.I,P.box,P.G,P.good,P.free,P.ordinary,P.hit,P.goes,P.physical,fun L U hv => ?_⟩
  exact P.program L U (fun u hu => (hv u hu).pull hr.tendsto_atTop)
end Hilbert16.Insertion.Workspace
end
end -- module Hilbert16.Insertion.WorkspaceActive
section -- module Hilbert16.Insertion.First.Axis
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)
public abbrev Start := (C.upper W).Active c σ hs x
namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)
public abbrev top := Vertex.of P.good
public abbrev read := P.free.prodCongr P.ordinary
public abbrev map : P.top.points →L[ℝ] X.points := (C.upper W).original.comp P.read.toContinuousLinearMap
public abbrev field := F ∘ P.map
public abbrev axis : P.box.Axis :=
  ⟨W.Ord,(C.axisEquiv W).toContinuousLinearEquiv.trans P.ordinary.symm,P.ordinary.symm (A.origin,0)⟩
public abbrev lower := P.free.prodCongr (ContinuousLinearEquiv.refl ℝ W.Ord)
public abbrev old := W.original.comp P.lower.toContinuousLinearMap
theorem signed (w : K.WidthRules) (a : K.Parameters) (J : HitFloor)
    (hv : ∀ u ∈ W.widths, (J.pull hs.tendsto_atTop).Visible (u ∘ (C.upper W).physical ∘ x)) :
    P.field ∈ K.algebra P.top.chart :=
  (P.program J {F} hv).pull w a _ C.field
theorem centre : P.ordinary P.box.b = (X.box.b,c) :=
  tendsto_nhds_unique ((P.ordinary.continuous.tendsto _).comp P.box.hy)
    ((tendsto_snd.comp P.goes).comp P.box.hits)
theorem coords (y) : P.axis.coords y =
    (((A.coords (P.ordinary y).1).1,(P.ordinary y).2),(A.coords (P.ordinary y).1).2) := by
  change (C.axisEquiv W).symm (P.ordinary (y-P.ordinary.symm (A.origin,0))) = _
  rw [map_sub,P.ordinary.apply_symm_apply]
  exact Prod.ext (Prod.ext rfl (sub_zero _)) rfl
theorem time : P.axis.t = A.t := by
  unfold Axis.t
  rw [P.coords,P.centre]
theorem base : P.axis.b = (A.b,c) := by
  unfold Axis.b
  rw [P.coords,P.centre]
theorem put (q) : P.read (P.axis.put q) = C.raise W (P.lower q.1,q.2) := by
  refine Prod.ext rfl ?_
  change P.ordinary (P.ordinary.symm (A.origin,0) + P.ordinary.symm (C.axisEquiv W (q.1.2,q.2))) = _
  rw [map_add,P.ordinary.apply_symm_apply,P.ordinary.apply_symm_apply]
  exact Prod.ext rfl (zero_add _)
theorem recover (q) : P.map (P.axis.put q) = A.put (P.old q.1,q.2) := by
  change (C.upper W).original (P.read (P.axis.put q)) = _
  rw [P.put,C.raise_original]
  rfl
theorem inner : Tendsto P.lower P.axis.rest.ranges (W.ranges c) := by
  have hv : Tendsto P.free P.box.free (C.upper W).free :=
    (tendsto_fst.comp P.goes).comp (tendsto_id.prodMk tendsto_const_nhds)
  rw [C.upper_free] at hv
  change Tendsto P.lower (P.box.free ×ˢ 𝓝 P.axis.b) (W.free ×ˢ 𝓝 (A.b,c))
  rw [P.base]
  exact (hv.comp tendsto_fst).prodMk tendsto_snd
end Start
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Axis
section -- module Hilbert16.Insertion.First.Contacts
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)
namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)
public abbrev arrow := P.old.prodMap (ContinuousLinearMap.id ℝ ℝ)
theorem field_eq : P.axis.field P.field = A.field F ∘ P.arrow :=
  funext fun q => congrArg F (P.recover q)
theorem vertical_eq (j : ℕ) : vertical (P.axis.field P.field) j =
    vertical (A.field F) j ∘ P.arrow := by
  rw [P.field_eq]; rfl
theorem jets (j : ℕ) : Scales.jet P.field j P.axis.dir = Scales.jet F j A.dir ∘ P.map := by
  funext z
  rw [← P.axis.put_unpack z]
  let q := P.axis.unpack z
  have he := congrFun (P.axis.jets (F := P.field) j) q
  rw [P.vertical_eq,← A.jets] at he
  exact he.trans (congrArg (Scales.jet F j A.dir) (P.recover q).symm)
theorem exists_contacts : Nonempty (P.axis.Contacts P.field m) := by
  have ht : Tendsto P.arrow (P.axis.rest.ranges ×ˢ 𝓝 P.axis.t) (A.rest.ranges ×ˢ 𝓝 A.t) := by
    rw [P.time]
    exact (((W.goes c).comp P.inner).comp tendsto_fst).prodMk tendsto_snd
  refine exists_contact C.C.order C.C.nonzero ?_ ?_ ?_
  · rw [P.field_eq]
    exact (ht.eventually C.C.analytic).mono fun z hz => hz.comp (P.arrow.analyticAt _)
  · rw [P.vertical_eq]
    exact C.C.top.comp ht
  intro j hj
  rw [P.vertical_eq]
  exact (C.C.low _ hj).comp ht
public def contacts := P.exists_contacts.some
public abbrev residual := pivot C.C ∘ P.map
theorem pivot_eq : pivot P.contacts = P.residual := P.jets _
theorem calculated {J : HitFloor} {S : P.top.fields}
    (ha : P.field ∈ K.algebra P.top.chart) (hf : Calculated P.top.chart J S P.field) :
    Calculated P.top.chart J S P.residual := by
  rw [← P.pivot_eq]
  exact hf.pivot _ (K.analytic P.G P.good ha)
end Start
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Contacts
section -- module Hilbert16.Insertion.First.Return
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)
namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)
public abbrev Return := OuterSolve P.top P.contacts
theorem state_core (h : Core X.box.ranges X.graph.state) : Core P.box.ranges P.G.state := by
  have he : P.G.state = (C.upper W).state ∘ P.read := funext fun z => congrArg Prod.snd (P.physical z).symm
  rw [he]
  exact ((C.upper W).state_core h c).pre P.read.toContinuousLinearMap P.goes
theorem monomial (e : Exponent (D.n+1)) :
    P.top.chart.W.monomial e = (D.W.monomial e ∘ (C.upper W).physical) ∘ P.read := by
  rw [P.G.mono,P.I.mono]
  exact funext fun z => congrArg _ (P.physical z).symm
namespace Return
variable {P} (S : P.Return)
public abbrev free : S.Y.box.X →L[ℝ] Insertion.X D.f := P.free.toContinuousLinearMap.comp S.first
theorem onto : Surjective S.free := P.free.surjective.comp S.surj
public abbrev p : S.Y.points → (C.upper W).Inputs := P.read ∘ S.project
public abbrev rest : S.Y.points →L[ℝ] W.Inputs := P.lower.toContinuousLinearMap.comp S.lift
public abbrev height := P.residual ∘ S.project
public def input (z : S.Y.points) := (S.rest z,S.height z)
theorem rest_eq (z) : S.rest z = (S.free z.1,(S.ordinary z.2).1) := rfl
theorem factor (z) : S.p z = C.raise W (S.rest z,(P.axis.unpack (S.project z)).2) := by
  have ht := P.put (P.axis.unpack (S.project z))
  rw [P.axis.put_unpack,S.unpack] at ht
  exact ht
theorem split {q : ℕ → W.Inputs} (h : Tendsto q atTop (W.ranges c)) (z) :
    ((C.raisedAxis h).unpack (S.p z)).1 = S.rest z := by
  rw [S.factor,← C.raised_put h]
  exact congrArg Prod.fst ((C.raisedAxis h).injective ((C.raisedAxis h).put_unpack _))
theorem equation : S.height =ᶠ[S.Y.box.nearby] fun z => S.width z * S.ratio z := by
  change (P.residual ∘ S.project) =ᶠ[_] _
  rw [← P.pivot_eq]
  exact S.value
theorem arrives : Tendsto S.p S.Y.box.ranges ((C.upper W).ranges c) := P.goes.comp S.goes
theorem presence : AffineCore S.Y.box.ranges S.p := S.affine.post P.read.toContinuousLinearMap
theorem anchor : ∀ᶠ i in atTop, S.p (S.Y.box.atHit i) = x (P.τ (S.τ i)) :=
  S.hit.mono fun _ h => (congrArg P.read h).trans (P.hit _)
theorem forward_eq : S.input = (P.lower.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) ∘
    changePivot P.contacts ∘ S.project := by
  funext z
  change _ = (P.lower (P.axis.unpack (S.project z)).1,pivot P.contacts (S.project z))
  rw [S.unpack,P.pivot_eq]
  rfl
theorem forward_goes : Tendsto S.input S.Y.box.ranges (W.ranges c ×ˢ 𝓝 0) := by
  rw [S.forward_eq]
  have ht := (change_goes P.contacts).comp S.goes
  exact ((P.inner.comp tendsto_fst).prodMk tendsto_snd).comp ht
theorem program {J : HitFloor} {T : P.top.fields}
    (hf : Calculated P.top.chart J T P.residual)
    (hv : (J.pull S.inc.tendsto_atTop).Visible (S.width ∘ S.Y.box.atHit)) :
    Program K P.top J T S.Y (insert S.width (pulled T S.project)) S.τ S.project := by
  rw [← P.pivot_eq] at hf
  exact S.record hf hv
end Return
end Start
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Return
section -- module Hilbert16.Insertion.First.Rates
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}
theorem Core.germ [CompleteSpace E] {h : V → E} (hf : Core l f)
    (he : ∀ᶠ z in l, f =ᶠ[𝓝 z] h) : Core l h := by
  refine .of_rates ((he.and hf.analytic).mono fun _ hi => hi.2.congr hi.1) ?_
  exact fun _ hp _ hu _ => (hf.rate (tendsto_id'.mpr hp) hu).congr (he.filter_mono hp)
variable {ι : Type} {r : Filter ι} {U : ι → ℝ} {z : ι → V} {a : ℝ} {u : V → ℝ}
theorem BoundedRoots.rates (h : BoundedRoots l u) (hz : Tendsto z r l) (hu : Tendsto U r atTop)
    (hv : Sharp r U a (u ∘ z)) : JetTest.Rates r U z a u ∧ JetTest.Rates r U z (-a) u⁻¹ := by
  have he (k) : ∀ n : ℕ, 0 < n → ∃ g : V → ℝ, g^n = u ∧ JetRate r U z 0 k 0 g := by
    intro n hn
    obtain ⟨g,hg,ht⟩ := h n hn
    exact ⟨g,hg,ht.rate hz hu⟩
  exact ⟨fun k => many_roots hu hv.rate (he k),fun k => inverse_roots hu hv.nonzero hv.inverse (he k)⟩
theorem Floor.sharp_clock (M : Floor r) : Sharp r (clock M) 1 M.r :=
  sharp_of_log (time M) M.pos (tendsto_const_nhds.congr'
    (((time M).eventually_gt_atTop 0).mono fun _ hi => (div_self hi.ne').symm))
end Hilbert16.Insertion
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)
namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)
namespace Return
variable {P} (S : P.Return)
variable {ι : Type} {r : Filter ι} {U : ι → ℝ} {z : ι → S.Y.points} {b : ℝ}
theorem height_core : Core S.Y.box.ranges S.height :=
  (S.roots.core.smul S.ratio_core).germ (eventually_bind.mp S.equation.symm)
theorem input_affine : AffineCore S.Y.box.ranges S.input := .block S.rest S.height_core
theorem height_rates (hz : Tendsto z r S.Y.box.ranges) (hu : Tendsto U r atTop)
    (hv : Sharp r U b (S.width ∘ z)) : JetTest.Rates r U z b S.height := by
  intro k
  have ht := ((S.roots.rates hz hu hv).1 k).bilin (S.ratio_core.rate hz hu) hu (ContinuousLinearMap.mul ℝ ℝ)
  rw [add_zero] at ht
  exact ht.congr (hz.eventually (eventually_bind.mp S.equation.symm))
theorem ratio_eq : (S.height / S.width) =ᶠ[S.Y.box.nearby] S.ratio := by
  filter_upwards [S.equation] with z hz
  rw [Pi.div_apply,hz,mul_div_cancel_left₀ _ (S.pos z).ne']
public def floor : HitFloor := ⟨S.width ∘ S.Y.box.atHit,Eventually.of_forall fun _ => S.pos _,S.small.comp S.Y.box.hits⟩
theorem width_rates :
    JetTest.Rates atTop (clock S.floor) S.Y.box.atHit 1 S.width ∧
      JetTest.Rates atTop (clock S.floor) S.Y.box.atHit (-1) S.width⁻¹ :=
  S.roots.rates S.Y.box.hits (Reexpansion.time _) (Floor.sharp_clock S.floor)
end Return
end Start
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Rates
section -- module Hilbert16.Insertion.First.Cost
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)
namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)
public abbrev turn := P.lower.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
public def restore := realize P.contacts ∘ P.turn.symm
theorem pivot_core (d : K.Differential) (w : K.WidthRules) : Core P.box.ranges (pivot P.contacts) := by
  rw [P.pivot_eq]
  exact (C.pivot_core d w).pre P.map (((C.upper W).goes c).comp P.goes)
namespace Return
variable {P} (S : P.Return)
variable (d : K.Differential) (w : K.WidthRules)
include d w
theorem restore_eq : P.restore ∘ S.input =ᶠ[S.Y.box.nearby] S.project := by
  rw [S.forward_eq]
  filter_upwards [S.nearby.eventually (change_recover P.contacts (P.pivot_core d w))] with z hz
  change realize P.contacts (P.turn.symm (P.turn (changePivot P.contacts (S.project z)))) = _
  rw [P.turn.symm_apply_apply]
  exact hz.2
theorem restore_slope : BoundedSlope (Filter.map S.input S.Y.box.ranges) P.restore := by
  have he : P.turn.symm ∘ S.input = changePivot P.contacts ∘ S.project := by
    rw [S.forward_eq]
    exact funext fun _ => P.turn.symm_apply_apply _
  have ht : Tendsto P.turn.symm (Filter.map S.input S.Y.box.ranges)
      (P.axis.rest.ranges ×ˢ 𝓝 0) := by
    rw [tendsto_map'_iff,he]
    exact (change_goes P.contacts).comp S.goes
  exact (realize_slope P.contacts (P.pivot_core d w).slope).comp
    (BoundedSlope.linear P.turn.symm.toContinuousLinearMap) ht
theorem input_controls {L : HitFloor} (hv : L.Visible (S.width ∘ S.Y.box.atHit)) :
    Controls L (fderiv ℝ S.input ∘ S.Y.box.atHit) (fun _ => ContinuousLinearMap.id ℝ S.Y.points) := by
  have ht : Tendsto (S.input ∘ S.Y.box.atHit) atTop (Filter.map S.input S.Y.box.ranges) :=
    tendsto_map.comp S.Y.box.hits
  have ha := S.restore_slope d w
  refine (((Controls.refl _).post (ha.moderate ht)).congr .rfl ?_).trans (S.controls hv)
  filter_upwards [ht.eventually ha.diff,S.Y.box.hits.eventually S.input_affine.analytic,
    S.Y.box.hits.eventually (eventually_bind.mp (S.restore_eq d w).symm)] with i hi hu he
  exact ((hi.hasFDerivAt.comp (S.Y.box.atHit i) hu.differentiableAt.hasFDerivAt).congr_of_eventuallyEq he).fderiv.symm
omit d w in
theorem width_visible {L : HitFloor} (hv : L.Visible (S.height ∘ S.Y.box.atHit)) :
    L.Visible (S.width ∘ S.Y.box.atHit) := by
  obtain ⟨b,hb⟩ := S.ratio_core.value
  refine hv.factor (Floor.moderate_of_bounded (S.Y.box.hits.eventually hb)) ?_
  exact (S.Y.box.hits.eventually (S.equation.filter_mono S.Y.box.ranges_le_nearby)).mono
    fun _ hi => hi.trans (mul_comm _ _)
theorem height_controls {L : HitFloor} (hv : L.Visible (S.height ∘ S.Y.box.atHit)) :
    Controls L (fderiv ℝ S.input ∘ S.Y.box.atHit) (fun _ => ContinuousLinearMap.id ℝ S.Y.points) :=
  S.input_controls d w (S.width_visible hv)
end Return
end Start
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Cost
section -- module Hilbert16.Insertion.First.Rank
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}
theorem AffineCore.slope (h : AffineCore l f) : BoundedSlope l f := by
  obtain ⟨L,u,hu,rfl⟩ := h
  exact ((BoundedSlope.linear L).pair hu.slope).map
    (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)
theorem extends_floor (L : HitFloor) {σ : ℕ → ℕ} (hs : StrictMono σ) :
    ∃ J : HitFloor, (J.pull hs.tendsto_atTop).Visible L.r := by
  classical
  let p := fun i => if i ∈ Set.range σ then invFun σ i else i
  have hi (i) : p (σ i) = i := by
    unfold p
    rw [if_pos (mem_range_self _),leftInverse_invFun hs.injective]
  have ht : Tendsto p atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (σ b)] with i hb hh
    by_cases h : i ∈ Set.range σ
    · obtain ⟨j,rfl⟩ := h
      rw [hi]
      exact hs.le_iff_le.mp hh
    simpa only [p,if_neg h] using hb
  let J := L.pull ht
  exact ⟨J,(J.pull hs.tendsto_atTop).visible_r.congr (Eventually.of_forall fun i => congrArg L.r (hi i))⟩
end Hilbert16.Insertion
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)
namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)
theorem signed_of_widths (w : K.WidthRules) (a : K.Parameters) (J : HitFloor)
    (hv : ∀ u ∈ W.widths, J.Visible (u ∘ (C.upper W).physical ∘ x)) :
    P.field ∈ K.algebra P.top.chart := by
  obtain ⟨L,hL⟩ := extends_floor J hs
  exact P.signed w a L fun u hu => (hv u hu).transfer hL
namespace Return
variable {P} (S : P.Return)
theorem rank_eq : rank S.Y.box = Module.finrank ℝ (W.Inputs × ℝ) := by
  rw [S.dim,← rank_axis P.axis,← P.turn.toLinearEquiv.finrank_eq]
  simp only [rank,Module.finrank_prod,Module.finrank_self]
theorem dimension : S.Y.box.dim ≤ Module.finrank ℝ W.Ord + 1 := by
  have ht := S.free.toLinearMap.finrank_le_finrank_of_surjective S.onto
  have h := S.rank_eq
  simp only [rank,Workspace.Inputs,Module.finrank_prod,Module.finrank_self] at h
  change Module.finrank ℝ S.Y.box.Y ≤ Module.finrank ℝ (A.E × W.slots.V × W.P) + 1
  rw [Module.finrank_prod,Module.finrank_prod]
  omega
theorem regular (d : K.Differential) (w : K.WidthRules) :
    ∀ᶠ i in atTop, Bijective (fderiv ℝ S.input (S.Y.box.atHit i)) := by
  filter_upwards [(S.input_controls d w (S.floor.visible_r)).injective] with i hi
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank S.rank_eq
    (f := (fderiv ℝ S.input (S.Y.box.atHit i)).toLinearMap)).mp hi⟩
end Return
end Start
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Rank
section -- module Hilbert16.Insertion.Plan.Inherits
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}
namespace Surface
variable {s : u.Surface} {t : v.Surface} {r : w.Surface}
public structure Inherits (s : u.Surface) (t : v.Surface) (g : Y.points → X.points) where
  project : Project u v g
  More : Type
  [grp : NormedAddCommGroup More]
  [sp : NormedSpace ℝ More]
  [fin : FiniteDimensional ℝ More]
  rows : t.E ≃L[ℝ] s.E × More
  old : ∀ z,(rows (t.F z)).1 = s.F (project.proj.drop z)
public instance (h : Inherits s t g) : NormedAddCommGroup h.More := h.grp
public instance (h : Inherits s t g) : NormedSpace ℝ h.More := h.sp
public instance (h : Inherits s t g) : FiniteDimensional ℝ h.More := h.fin
namespace Inherits
variable (a : s.Inherits t g)
public def append (b : t.Inherits r q) : s.Inherits r (g ∘ q) where
  project := a.project.append b.project
  More := a.More × b.More
  rows := (b.rows.trans (a.rows.prodCongr (ContinuousLinearEquiv.refl ℝ _))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)
  old z := (congrArg (fun y => (a.rows y).1) (b.old z)).trans (a.old _)
public def germ {p : Y.points → X.points} (he : g =ᶠ[Y.box.nearby] p) : s.Inherits t p :=
  ⟨a.project.germ he,a.More,a.rows,a.old⟩
end Inherits
public abbrev Empty := Fin 0 → ℝ
variable (s)
public def inherits_same {T : X.fields} (h : ∀ f∈T,Cleared (D:=X.chart) (u.W.ring S) L u.p f) :
    s.Inherits (s.same h) id where
  project := ⟨.same u.W,tendsto_id,.rfl,fun _ _ h => h⟩
  More := Empty
  rows := (ContinuousLinearEquiv.prodUnique ℝ s.E Empty).symm
  old _ := rfl
public def inherits_sub (σ : ℕ → ℕ) (hi : StrictMono σ) : s.Inherits (s.sub σ hi) id where
  project :=
    let hr := (Program.sub X L U σ hi).reads
    ⟨.same u.W,hr.nearby,.rfl,hr.preserves (L.pull hi.tendsto_atTop).visible_r⟩
  More := Empty
  rows := (ContinuousLinearEquiv.prodUnique ℝ s.E Empty).symm
  old _ := rfl
variable (hb hs)
public def inherits_parameter (P : Parameter) (hp : K.good (P.graph X.graph)) :
    s.Inherits (s.parameter hb hs P hp) (P.old X.box) where
  project :=
    let hr := (Program.param X L U P hp).reads
    ⟨u.W.param,hr.nearby,.rfl,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  More := Empty
  rows := (ContinuousLinearEquiv.prodUnique ℝ s.E Empty).symm
  old _ := rfl
public def inherits_slot {M : HitFloor} (P : GraphLift X.graph (clock M)) (hp : K.good P.graph)
    (hv : (L.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth)) :
    s.Inherits (s.slot hb hs P hp hv) P.old where
  project :=
    let hr := (Program.slot X L U P hp hv).reads
    ⟨u.W.slot (.one P),hr.nearby,u.slot_drop P hp hv,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  More := Empty
  rows := (ContinuousLinearEquiv.prodUnique ℝ s.E Empty).symm
  old _ := rfl
public def inherits_solve {F : X.box.Scalar} {C : X.box.Axis} {z : C.rest.Scalar}
    (ht : C.RootGraph F z) {H : StateGraph X.system C.rest} (hh : K.good H)
    (he : H.push =ᶠ[C.rest.nearby] X.graph.push ∘ C.plan z)
    (hf : Cleared (D:=X.chart) (u.W.ring S) L u.p F)
    (hd : Cleared.Preserves (u.W.ring S) X.chart H.chart L L u.p (C.plan z))
    {T : (Vertex.of hh).fields}
    (hT : ∀ f∈T,Cleared (D:=H.chart) (u.W.ring S) L (u.p ∘ C.plan z) f)
    (e : u.Equation F) : s.Inherits (s.solve hb hs ht hh he hf hd hT e) (C.plan z) where
  project := ⟨.same u.W,ht.nearby,.rfl,hd⟩
  More := ℝ
  rows := ContinuousLinearEquiv.refl ℝ (s.E × ℝ)
  old _ := rfl
end Surface
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Inherits
section -- module Hilbert16.Insertion.Plan.Kernel
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}
namespace Surface
variable {s : u.Surface} {t : v.Surface} {r : w.Surface}
variable (s)
public def recoverD (u : View B S X L U) : u.W.Inputs →L[ℝ] X.points :=
  X.graph.free.symm.toContinuousLinearMap.prodMap u.recover
theorem kernel : ∀ᶠ z in X.box.ranges, ∀ a, fderiv ℝ s.F (u.p z) a=0 → fderiv ℝ u.p z (recoverD u a) = a := by
  filter_upwards [s.flat,s.tangent,u.tangent] with z hz ht hu
  have h₁ (a) : recoverD u (fderiv ℝ u.p z a) = a :=
    Prod.ext ((congrArg X.graph.free.symm (hu a).1).trans (X.graph.free.symm_apply_apply _)) (hu a).2
  have h₂ (a) : recoverD u (s.normal z a) = 0 := Prod.ext (map_zero X.graph.free.symm) (ht a).1
  let I := s.matrix (recoverD u) (u.p z)
  have hf : Surjective I := by
    rintro ⟨a,b⟩
    refine ⟨fderiv ℝ u.p z a+s.normal z b,?_⟩
    change (recoverD u _,fderiv ℝ s.F (u.p z) _) = _
    rw [map_add,map_add,h₁,h₂,hz,add_zero,zero_add]
    exact Prod.ext rfl (ht b).2
  have hd : Module.finrank ℝ u.W.Inputs = Module.finrank ℝ (X.points × s.E) := by rw [s.rank,Module.finrank_prod (M:=X.points)]
  have he := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f:=I.toLinearMap)).mpr hf
  exact fun a ha => he (Prod.ext (h₁ _) ((hz _).trans ha.symm))
namespace Inherits
variable {s} (a : s.Inherits t g)
public def prior := (ContinuousLinearMap.fst ℝ s.E a.More).comp a.rows.toContinuousLinearMap
public def added := (ContinuousLinearMap.snd ℝ s.E a.More).comp a.rows.toContinuousLinearMap
theorem prior_diff {z : v.W.Inputs} (ht : DifferentiableAt ℝ t.F z)
    (hs : DifferentiableAt ℝ s.F (a.project.proj.drop z)) (w : v.W.Inputs) :
    a.prior (fderiv ℝ t.F z w) = fderiv ℝ s.F (a.project.proj.drop z) (a.project.proj.drop w) := by
  have h : a.prior ∘ t.F = s.F ∘ a.project.proj.drop := funext a.old
  have he := congrArg (fun f => fderiv ℝ f z w) h
  rw [fderiv_comp z a.prior.differentiableAt ht,a.prior.fderiv,
    fderiv_comp z hs a.project.proj.drop.differentiableAt,a.project.proj.drop.fderiv] at he
  exact he
end Inherits
end Surface
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Kernel
section -- module Hilbert16.Insertion.Plan.Lift
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}
namespace Surface
variable {s : u.Surface} {t : v.Surface} {r : w.Surface}
namespace Inherits
variable (a : s.Inherits t g)
public abbrev drop := a.project.proj.drop
public def upward (y : Y.points) (j : X.points →L[ℝ] Y.points) : u.W.Inputs × a.More →L[ℝ] v.W.Inputs :=
  let k := (fderiv ℝ s.F (u.p (g y))).prodMap (ContinuousLinearMap.id ℝ a.More)
  let n := (t.normal y).comp (a.rows.symm.toContinuousLinearMap.comp k)
  let c := ContinuousLinearMap.fst ℝ u.W.Inputs a.More - a.drop.comp n
  (fderiv ℝ v.p y).comp (j.comp ((recoverD u).comp c)) + n
lemma drop_tangent (hg : Tendsto g Y.box.ranges X.box.ranges)
    (hd : ∀ᶠ y in Y.box.ranges,DifferentiableAt ℝ g y) :
    ∀ᶠ y in Y.box.ranges,∀ d,a.drop (fderiv ℝ v.p y d) = fderiv ℝ u.p (g y) (fderiv ℝ g y d) := by
  filter_upwards [eventually_bind.mp a.project.square,hg.eventually (u.trace.analytic.filter_mono X.box.ranges_le_nearby),
    v.trace.analytic.filter_mono Y.box.ranges_le_nearby,hd] with y he hu hv hd d
  have h := EventuallyEq.fderiv_eq (𝕜:=ℝ) he
  rw [fderiv_comp y a.project.proj.drop.differentiableAt hv.differentiableAt,a.project.proj.drop.fderiv,
    fderiv_comp y hu.differentiableAt hd] at h
  exact congrArg (fun k : Y.points →L[ℝ] u.W.Inputs => k d) h
theorem upward_spec (hg : Tendsto g Y.box.ranges X.box.ranges)
    (hd : ∀ᶠ y in Y.box.ranges,DifferentiableAt ℝ g y) :
    ∀ᶠ y in Y.box.ranges,∀ j : X.points →L[ℝ] Y.points, RightInverse j (fderiv ℝ g y) → ∀ x,
      a.drop (a.upward y j x) = x.1 ∧
        a.rows (fderiv ℝ t.F (v.p y) (a.upward y j x)) = (fderiv ℝ s.F (u.p (g y)) x.1,x.2) := by
  filter_upwards [a.drop_tangent hg hd,a.project.square.filter_mono Y.box.ranges_le_nearby,
    hg.eventually s.kernel,t.tangent,t.flat,v.goes.eventually t.core.analytic,(u.goes.comp hg).eventually s.core.analytic]
    with y hy he hk ht hf ha hb j hj x
  let A := fderiv ℝ s.F (u.p (g y))
  let e := a.rows.symm (A x.1,x.2)
  let n := t.normal y e
  let c := x.1 - a.drop n
  have h₀ : fderiv ℝ t.F (v.p y) n = e := (ht e).2
  have h₁ : a.rows e = (A x.1,x.2) := a.rows.apply_symm_apply _
  have h₂ : a.drop (v.p y) = u.p (g y) := he
  have h₃ : A (a.drop n) = A x.1 := by
    have hh := a.prior_diff ha.differentiableAt (by change DifferentiableAt ℝ s.F (a.drop (v.p y)); rw [h₂]; exact hb.differentiableAt) n
    rw [h₀,show a.project.proj.drop (v.p y) = u.p (g y) from h₂] at hh
    exact hh.symm.trans (congrArg Prod.fst h₁)
  have hc : A c = 0 := by rw [show c = _-_ from rfl,map_sub,h₃,sub_self]
  have hl : a.upward y j x = fderiv ℝ v.p y (j (recoverD u c)) + n := rfl
  rw [hl,map_add,hy,hj,hk _ hc,map_add,hf,h₀,zero_add,h₁]
  exact ⟨sub_add_cancel _ _,rfl⟩
end Inherits
end Surface
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Lift
section -- module Hilbert16.Insertion.Plan.RowSplit
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
public structure RowSplit (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Exact : Type
  Extra : Type
  [exGroup : NormedAddCommGroup Exact]
  [exSpace : NormedSpace ℝ Exact]
  [exFin : FiniteDimensional ℝ Exact]
  [extraGroup : NormedAddCommGroup Extra]
  [extraSpace : NormedSpace ℝ Extra]
  [extraFin : FiniteDimensional ℝ Extra]
  eqv : E ≃L[ℝ] Exact × Extra
public instance {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : RowSplit E) : NormedAddCommGroup R.Exact := R.exGroup
public instance {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : RowSplit E) : NormedSpace ℝ R.Exact := R.exSpace
public instance {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : RowSplit E) : FiniteDimensional ℝ R.Exact := R.exFin
public instance {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : RowSplit E) : NormedAddCommGroup R.Extra := R.extraGroup
public instance {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : RowSplit E) : NormedSpace ℝ R.Extra := R.extraSpace
public instance {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : RowSplit E) : FiniteDimensional ℝ R.Extra := R.extraFin
namespace RowSplit
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : RowSplit E)
public def keep : E →L[ℝ] r.Exact := (ContinuousLinearMap.fst ℝ _ _).comp r.eqv.toContinuousLinearMap
public def omitRow : E →L[ℝ] r.Extra := (ContinuousLinearMap.snd ℝ _ _).comp r.eqv.toContinuousLinearMap
public def all (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : RowSplit E where
  Exact := E
  Extra := Fin 0 → ℝ
  eqv := (ContinuousLinearEquiv.prodUnique ℝ E _).symm
public def omitLast : RowSplit (E × ℝ) where
  Exact := r.Exact
  Extra := r.Extra × ℝ
  eqv := (r.eqv.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)
variable {H V : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
public def extend (a : V ≃L[ℝ] E × H) : RowSplit V where
  Exact := r.Exact × H
  Extra := r.Extra
  eqv := (((a.trans (r.eqv.prodCongr (ContinuousLinearEquiv.refl ℝ H))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)).trans
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr (ContinuousLinearEquiv.prodComm ℝ _ _))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm
end RowSplit
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}
namespace Surface
variable {s : u.Surface} {t : v.Surface} {r : w.Surface}
variable (s) (a : RowSplit s.E)
public def exactMatrix (p : u.W.Inputs) := u.W.original.prod (a.keep.comp (fderiv ℝ s.F p))
public def Regular := ∃ j : ℕ → (B.points × a.Exact) →L[ℝ] u.W.Inputs,
  L.Moderate j ∧ ∀ᶠ i in atTop,LeftInverse (j i) (s.exactMatrix a (u.p (X.box.atHit i))) ∧
    RightInverse (j i) (s.exactMatrix a (u.p (X.box.atHit i)))
theorem Regular.all (h : s.Square (D:=B.box) u.W.original) : s.Regular (.all s.E) := h
theorem Regular.rank (h : s.Regular a) :
    Module.finrank ℝ u.W.Inputs = Module.finrank ℝ (B.points × a.Exact) := by
  obtain ⟨i,hi,hj⟩ := h.choose_spec.2.exists
  exact (LinearEquiv.ofBijective (s.exactMatrix a (u.p (X.box.atHit i))).toLinearMap ⟨hi.injective,hj.surjective⟩).finrank_eq
end Surface
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.RowSplit
section -- module Hilbert16.Insertion.First.Perturb
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}
variable {ι : Type} {r : Filter ι} {L : Floor r} {A : ι → V →L[ℝ] E}
namespace Controls
theorem from_inverse {B : ι → E →L[ℝ] V} (hb : L.Moderate B)
    (hi : ∀ᶠ i in r, LeftInverse (B i) (A i)) :
    Controls L A (fun _ => ContinuousLinearMap.id ℝ V) :=
  ((refl A).post hb).congr .rfl (hi.mono fun _ h => ContinuousLinearMap.ext h)
theorem perturb (h : Controls L A (fun _ => ContinuousLinearMap.id ℝ V)) :
    ∃ k : ℕ, 0 < k ∧ ∀ (B : ι → V →L[ℝ] E) (c : ℝ),
      (∀ᶠ i in r, ∀ v, ‖A i v‖ ≤ ‖B i v‖ + c * L.r i ^ k * ‖v‖) →
        Controls L B (fun _ => ContinuousLinearMap.id ℝ V) := by
  obtain ⟨M,hM,h⟩ := h
  obtain ⟨n,hn⟩ := hM.coeff_one
  refine ⟨n+1,Nat.succ_pos _,fun B c he => ⟨_,(Floor.moderate_const 2).mul hM,?_⟩⟩
  have ht : Tendsto (fun i => |c| * L.r i) r (𝓝 0) := by simpa only [mul_zero] using L.zero.const_mul |c|
  filter_upwards [h,hn,he,L.pos,ht.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/2))]
    with i hi hn he hp ht
  have hc : M i * (c * L.r i ^ (n+1)) ≤ 1/2 := by
    rw [Real.norm_of_nonneg hi.1] at hn
    calc
      _ ≤ M i * (|c| * L.r i ^ (n+1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hi.1
      _ = (M i * L.r i ^ n) * (|c| * L.r i) := by rw [pow_succ]; ring
      _ ≤ _ := (mul_le_of_le_one_left (by positivity) hn).trans ht
  refine ⟨mul_nonneg zero_le_two hi.1,fun v => ?_⟩
  have h' := (hi.2 v).trans (mul_le_mul_of_nonneg_left (he v) hi.1)
  have h'' := mul_le_mul_of_nonneg_right hc (norm_nonneg v)
  simp only [ContinuousLinearMap.id_apply] at h' ⊢
  linarith
end Controls
variable {K : GraphRules} {B X : Vertex K} {S : B.fields} {U : X.fields} {M : HitFloor}
    {v : View B S X M U} {s : v.Surface} {b : RowSplit s.E} {τ : ι → ℕ}
theorem View.Surface.Regular.control (h : s.Regular b) (ht : Tendsto τ r atTop) (hv : L.Visible (M.r ∘ τ)) :
    Controls L (s.exactMatrix b ∘ v.p ∘ X.box.atHit ∘ τ) (fun _ => ContinuousLinearMap.id ℝ _) := by
  obtain ⟨j,hj,hi⟩ := h
  exact Controls.from_inverse ((hj.pull ht).transfer hv) ((ht.eventually hi).mono fun _ h => h.1)
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Perturb
section -- module Hilbert16.Insertion.First.Derivative
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}
variable {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type} {r : Filter ι} {L : Floor r} {x : ι → V}
    {a : V → E} {b : E → H} {c : V → Z} {J : ι → V →L[ℝ] Z}
namespace Controls
theorem germ {u : V → E} (h : Controls L J (fderiv ℝ a ∘ x))
    (hu : ∀ᶠ i in r, a =ᶠ[𝓝 (x i)] u) : Controls L J (fderiv ℝ u ∘ x) :=
  h.congr .rfl (hu.mono fun _ hi => hi.fderiv_eq)
theorem forward (h : Controls L J (fderiv ℝ a ∘ x))
    (ha : ∀ᶠ i in r, DifferentiableAt ℝ a (x i)) (hb : ∀ᶠ i in r, DifferentiableAt ℝ b (a (x i)))
    (hc : L.Moderate (fderiv ℝ b ∘ a ∘ x)) : Controls L J (fderiv ℝ (b ∘ a) ∘ x) :=
  (h.post hc).congr .rfl ((ha.and hb).mono fun i hi => (hi.2.hasFDerivAt.comp (x i) hi.1.hasFDerivAt).fderiv.symm)
theorem backward (h : Controls L J (fderiv ℝ (b ∘ a) ∘ x))
    (ha : ∀ᶠ i in r, DifferentiableAt ℝ a (x i)) (hb : ∀ᶠ i in r, DifferentiableAt ℝ b (a (x i)))
    (hc : Controls L (fderiv ℝ b ∘ a ∘ x) (fun _ => ContinuousLinearMap.id ℝ E)) :
    Controls L J (fderiv ℝ a ∘ x) :=
  hc.recover (h.congr .rfl ((ha.and hb).mono fun i hi => (hi.2.hasFDerivAt.comp (x i) hi.1.hasFDerivAt).fderiv))
theorem section_zero (p : E →L[ℝ] Z) (q : H →L[ℝ] W)
    (ha : ∀ᶠ i in r, DifferentiableAt ℝ a (x i)) (hb : ∀ᶠ i in r, DifferentiableAt ℝ b (a (x i)))
    (hz : ∀ᶠ i in r, q ∘ b ∘ a =ᶠ[𝓝 (x i)] 0)
    (hc : Controls L (fun i => p.prod (q.comp (fderiv ℝ b (a (x i))))) (fun _ => ContinuousLinearMap.id ℝ E)) :
    Controls L (fderiv ℝ (p ∘ a) ∘ x) (fderiv ℝ a ∘ x) := by
  apply hc.recover
  apply ((Controls.refl (fderiv ℝ (p ∘ a) ∘ x)).linear (ContinuousLinearMap.inl ℝ Z W)).congr .rfl
  filter_upwards [ha,hb,hz] with i hi hj hk
  have he := (q.hasFDerivAt.comp (x i) (hj.hasFDerivAt.comp (x i) hi.hasFDerivAt)).fderiv
  have hh : fderiv ℝ (q ∘ b ∘ a) (x i) = 0 := (hk.fderiv_eq).trans (fderiv_const_apply _)
  rw [hh] at he
  exact ContinuousLinearMap.ext fun v =>
    Prod.ext (DFunLike.congr_fun (p.hasFDerivAt.comp _ hi.hasFDerivAt).fderiv v) (DFunLike.congr_fun he v)
theorem post_equiv (Q : E ≃L[ℝ] H) (h : Controls L (fderiv ℝ a ∘ x) (fun _ => ContinuousLinearMap.id ℝ V))
    (ha : ∀ᶠ i in r, DifferentiableAt ℝ a (x i)) :
    Controls L (fderiv ℝ (Q ∘ a) ∘ x) (fun _ => ContinuousLinearMap.id ℝ V) := by
  let J := fderiv ℝ (Q ∘ a) ∘ x
  refine (((Controls.refl J).linear Q.symm.toContinuousLinearMap).congr .rfl ?_).trans h
  filter_upwards [ha] with i hi
  dsimp only [J,comp_apply]
  rw [(Q.hasFDerivAt.comp _ hi.hasFDerivAt).fderiv]
  exact ContinuousLinearMap.ext fun v => Q.symm_apply_apply _
end Controls
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Derivative
section -- module Hilbert16.Insertion.First.Parameters
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}
variable {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type} {r : Filter ι} {L : Floor r} {x : ι → V}
    {a : V → E} {b : E → H} {c : V → Z} {J : ι → V →L[ℝ] Z}
theorem Core.power {u : V → ℝ} (hu : Core l u) (k : ℕ) : Core l (u^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Core.const 1
  | succ k ih => rw [pow_succ]; exact ih.smul hu
theorem Controls.weighted {u : V → ℝ} {v : V → E}
    (hu : ∀ᶠ i in r, DifferentiableAt ℝ u (x i)) (hv : ∀ᶠ i in r, DifferentiableAt ℝ v (x i))
    (hw : L.Visible (u ∘ x)) (hb : L.Moderate (v ∘ x))
    (hf : Controls L J (fderiv ℝ (u • v) ∘ x)) (hd : Controls L J (fderiv ℝ u ∘ x)) :
    Controls L J (fderiv ℝ v ∘ x) := by
  let B := fun i => (ContinuousLinearMap.id ℝ ℝ).smulRight (v (x i))
  have hB : L.Moderate B := (Floor.moderate_const (ContinuousLinearMap.id ℝ ℝ)).product hb
    (.of_forall fun _ => (ContinuousLinearMap.norm_smulRight_apply _ _).le)
  refine ((hf.sub (hd.post hB)).scalar hw.inverse).congr .rfl ?_
  filter_upwards [hu,hv,hw.nonzero] with i hi hj hk
  change (u (x i))⁻¹ • (fderiv ℝ (u • v) (x i) - (fderiv ℝ u (x i)).smulRight (v (x i))) = _
  rw [(hi.hasFDerivAt.smul hj.hasFDerivAt).fderiv,add_sub_cancel_right,inv_smul_smul₀ (show u (x i) ≠ 0 from hk)]
  rfl
namespace AddParams
variable {K : GraphRules} {X : Vertex K} {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {y : ℕ → P} (T : AddParams X.graph X.good y)
public abbrev all := (T.free.prodCongr T.split).trans (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm
public abbrev control := (ContinuousLinearMap.snd ℝ X.points P).comp T.all.toContinuousLinearMap
theorem all_eq (z) : T.all z = (T.old z,T.control z) :=
  Prod.ext (T.exact_old z).symm rfl
variable {p : V → T.box.X × T.box.Y}
theorem recover (hp : ∀ᶠ i in r, DifferentiableAt ℝ p (x i))
    (ho : Controls L J (fderiv ℝ (T.old ∘ p) ∘ x)) (hc : Controls L J (fderiv ℝ (T.control ∘ p) ∘ x)) :
    Controls L J (fderiv ℝ p ∘ x) := by
  refine ((ho.pair hc).linear T.all.symm.toContinuousLinearMap).congr .rfl ?_
  filter_upwards [hp] with i hi
  simp only [comp_apply,(T.old.hasFDerivAt.comp _ hi.hasFDerivAt).fderiv,
    (T.control.hasFDerivAt.comp _ hi.hasFDerivAt).fderiv]
  refine ContinuousLinearMap.ext fun z => ?_
  change T.all.symm (T.old _,T.control _) = _
  rw [← T.all_eq,T.all.symm_apply_apply]
  rfl
theorem rescaled [FiniteDimensional ℝ P] {v : X.points → P} {u : X.box.Scalar} (k : ℕ)
    (hl : Tendsto (p ∘ x) r T.box.ranges) (hp : ∀ᶠ i in r, DifferentiableAt ℝ p (x i))
    (hu : Core X.box.ranges u) (hv : Core X.box.ranges v) (hw : L.Visible (u ∘ T.old ∘ p ∘ x))
    (he : ∀ᶠ i in r, v ∘ T.old ∘ p =ᶠ[𝓝 (x i)] fun z => u (T.old (p z)) ^ k • T.control (p z))
    (hc : Controls L J (fderiv ℝ (T.old ∘ p) ∘ x)) :
    Controls L J (fderiv ℝ p ∘ x) := by
  have ht := T.goes.comp hl
  have hd := hp.mono fun _ h => T.old.differentiableAt.comp _ h
  have hb : L.Moderate (T.control ∘ p ∘ x) :=
    Floor.moderate_of_limit (v := (T.split T.box.b).2) ((continuous_snd.tendsto (T.split T.box.b)).comp
      ((T.split.continuous.tendsto _).comp (tendsto_snd.comp hl)))
  have hh := (hu.power k).slope
  have h₁ := hc.forward hd (ht.eventually hv.slope.diff) (hv.slope.moderate ht)
  have h₂ := hc.forward hd (ht.eventually hh.diff) (hh.moderate ht)
  apply T.recover hp hc
  apply Controls.weighted (u := (u^k) ∘ T.old ∘ p) _ (hp.mono fun _ h => T.control.differentiableAt.comp _ h)
    (hw.pow k) hb (h₁.germ he) h₂
  filter_upwards [hd,ht.eventually hh.diff] with i hi hj
  change DifferentiableAt ℝ (u^k) ((T.old ∘ p) (x i)) at hj
  exact hj.comp _ hi
end AddParams
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Parameters
section -- module Hilbert16.Insertion.First.Bounded
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace OuterSolve
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : A.Contacts F m)
variable (d : K.Differential) (w : K.WidthRules) (u : K.Parameters)
    (hf : F ∈ K.algebra X.chart) {a : Exponent X.chart.n} (ha : 0 < a)
include d w in
theorem weight_roots (ha : 0 < a) : BoundedRoots X.box.ranges (X.chart.W.monomial a) := by
  intro n hn
  let b := Scales.fraction a n
  have hp := Scales.fraction_pos ha hn
  refine ⟨X.chart.W.monomial b,funext fun z => fraction_power X.chart.W a hn z,?_⟩
  exact d.core w (.intro X.graph X.good (K.weight X.good b)) (bounded_of_limit (X.chart.W.small hp _))
include d w u hf ha in
set_option maxHeartbeats 900000 in
theorem bounded {M : ℝ}
    (hr : ∃ᶠ i in atTop, |pivot C (X.box.atHit i) / X.chart.W.monomial a (X.box.atHit i)| ≤ M) :
    ∃ S : OuterSolve X C, S.Bounded a := by
  let r := fun i => pivot C (X.box.atHit i) / X.chart.W.monomial a (X.box.atHit i)
  have hm : ∃ᶠ i in atTop, r i ∈ Icc (-M) M := hr.mono fun _ hi => abs_le.mp hi
  obtain ⟨y,_,τ,ht,hv⟩ := isCompact_Icc.tendsto_subseq' hm
  let P : Parameter := ⟨τ,ht,r ∘ τ,y,hv⟩
  have hy : ∀ᶠ i in atTop, P.u i = A.w F m (P.σ i) / X.graph.W.monomial a (X.box.atHit (P.σ i)) :=
    Eventually.of_forall fun i => congrArg (· / _) (read_pivot C (τ i))
  obtain ⟨V,hg,hz,hp⟩ := P.solve_full X.graph a C w u X.good hf ha hy
  let Y := Vertex.of hg
  have he : AffineCore Y.box.ranges V.project :=
    .projection (X := X) (Y := Y) d w hp V.goes (.id ℝ _) (fun _ => rfl)
  have hh := w.slope (GraphRules.Signed.pivot C (.intro X.graph X.good hf))
    (bounded_of_limit (A.root_contact C).base)
  let S : OuterSolve X C := {
    Y := Y, τ := P.σ, inc := P.inc
    project := V.project, hit := V.hit, goes := V.goes, affine := he, dim := V.rank_eq
    first := ContinuousLinearMap.id ℝ _, surj := surjective_id
    Extra := ℝ, ordinary := ContinuousLinearEquiv.refl ℝ _
    unpack := by
      intro z
      change (A.unpack (A.put (P.lower A z,V.Z.box.root (z,0)))).1 = _
      rw [A.injective (A.put_unpack (A.put _))]
      rfl
    width := V.width, pos := V.positive, small := V.small
    roots := (weight_roots d w ha).along he V.goes
    joint := (JointFactor.weight (D := Y.chart) a).congr ((V.mono a).filter_mono Y.box.ranges_le_nearby)
    shift := 0, coord := .id ℝ ℝ
    value := (eventually_bind.mpr V.same).mono fun z hz =>
      hz.trans ((V.height_eq z).trans (congrArg (V.width z * ·) (zero_add _).symm))
    controls := fun hv => V.inverse_bound (w.tame X.graph X.good) hh hv
    record := by
      intro L T hc _
      apply (V.program u X.good hg hz T hc).after P.inc
      rintro _ (rfl | ht)
      · exact (Calculated.weight (D := Y.chart) a ha.le).germ (V.mono a)
      exact .input ht }
  exact ⟨S,rfl,rfl,bijective_id,bijective_id⟩
end OuterSolve
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Bounded
section -- module Hilbert16.Insertion.ProgramSimple
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis}
  {L : HitFloor} {P : GraphLift X.graph (clock L)} (V : GraphSolution P A F)
theorem GraphSolution.width_visible {U : HitFloor}
    (hv : (U.pull P.inc.tendsto_atTop).Visible (F ∘ V.project ∘ (P.axis A).rest.atHit)) :
    (U.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth) := by
  refine hv.factor (Floor.moderate_const V.ε) ?_
  filter_upwards [(P.axis A).rest.hits.eventually V.same,ZeroGraph.anchor V.C V.equation] with i hi he
  have ht := hi.self_of_nhds
  change F (V.project _) = V.ε * P.liftWidth (ZeroGraph.embed V.C _) at ht
  rwa [he] at ht
namespace Vertex
variable (W : K.WidthRules)
include W
theorem simple (hf : F ∈ K.algebra X.chart) {g : X.box.Y → ℝ} (hl : X.box.Limits F g)
    (ho : A.Order g 1) (hn : ∀ᶠ i in atTop, X.chart.values F i ≠ 0)
    (hz : Tendsto F X.box.ranges (𝓝 0)) : Nonempty (X.Result F) := by
  let L : HitFloor := ⟨fun i => |X.chart.values F i|, hn.mono fun _ hi => abs_pos.mpr hi,
    by simpa only [abs_zero,Chart.values] using (hz.comp X.box.hits).abs⟩
  obtain ⟨P,ε,hε,hs⟩ := X.graph.select (X.chart.values F) L .rfl
  obtain ⟨V,hg,ht,hk⟩ := W.solution_full X.good hf P hz (ho.data hl).1 (A.vertical_limit hl 1) hε hs
  have hV := V.valid (W.tame X.graph X.good) (W.slope (.intro X.graph X.good hf) (Box.bounded_of_limit hz))
  refine ⟨of hg,V.change,⟨hV.1,fun U hu => ⟨hV.2 U hu,hk⟩⟩,?_,?_⟩
  · refine V.monomial.congr ?_
    exact (((P.axis A).rest.slice_limit _).eventually V.same).mono fun _ he => he.self_of_nhds.symm
  intro U hu
  have hw := V.width_visible (X := X) ((hu.pull P.inc.tendsto_atTop).congr
    (V.hit.mono fun _ hi => congrArg F hi.symm))
  exact (V.program W X.good hg ht {F} (.input rfl) hw).restrict (empty_subset _)
end Vertex
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ProgramSimple
section -- module Hilbert16.Insertion.First.Inserted
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace GraphSolution
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis}
    {L : HitFloor} {P : GraphLift X.graph (clock L)} (V : GraphSolution P A F)
    (d : K.Differential) (w : K.WidthRules) (hg : K.good V.H) (hz : K.Section P.graph V.H V.C)
public abbrev width := P.liftWidth ∘ V.embed
theorem width_hit : V.width ∘ (P.axis A).rest.atHit =ᶠ[atTop] L.r ∘ P.σ :=
  ((ZeroGraph.anchor V.C V.equation).and P.insert.hit).mono fun _ h => (congrArg _ h.1).trans h.2.2
include d w hg hz in
theorem embed_affine : AffineCore (P.axis A).rest.ranges V.embed :=
  AffineCore.projection (X := Vertex.of (w.insert X.graph X.good L P).1) (Y := Vertex.of hg)
    d w hz.pull (ZeroGraph.goes V.C) (.id ℝ _) (fun _ => rfl)
include w hg hz in
theorem width_joint : JointFactor V.H.chart V.width := by
  have hu := (w.insert X.graph X.good L P).2.1
  have hv := (ZeroGraph.compatible V.C V.equation P.graph V.H V.nearby).pull P.insert.mono
  exact JointFactor.of_signed hv (.intro V.H hg (hz.pull _ hu))
include w hg hz in
set_option maxHeartbeats 600000 in
theorem program_width {J : HitFloor} {S : X.fields} (hf : Calculated X.chart J S F)
    (hw : (J.pull P.inc.tendsto_atTop).Visible (V.width ∘ (P.axis A).rest.atHit)) :
    Program K X J S (Vertex.of hg) (insert V.width (pulled S V.project)) P.σ V.project := by
  have ht := hw.congr ((ZeroGraph.anchor V.C V.equation).mono fun _ h => congrArg P.liftWidth h)
  let T := insert F S
  let Q := insert P.liftWidth (pulled T P.old)
  let D := J.pull P.inc.tendsto_atTop
  have hp := (w.insert X.graph X.good L P).1
  have ha : Calculated P.graph.chart D Q (F ∘ P.old) := .input (Or.inr ⟨F,Or.inl rfl,rfl⟩)
  have hb : Calculated P.graph.chart D Q P.liftWidth := .input (Or.inl rfl)
  have he : Calculated P.graph.chart D Q (P.variableTarget F V.ε) :=
    (Calculated.ring _ _ _).ring.sub_mem ha ((Calculated.constant V.ε).mul hb)
  have h₁ := Program.slot X J T P hp ht
  have h₂ := Program.root (Vertex.of hp) D Q he hz.solves (ZeroGraph.anchor V.C V.equation)
    hg (eventually_bind.mpr V.nearby) hz.pull
  have h₃ := Program.append P.inc h₁ h₂
  refine (h₃.restrict (Y := Vertex.of hg) (V := insert V.width (pulled S V.project)) ?_).before ?_
  · rintro f (rfl|⟨u,hu,rfl⟩)
    · exact ⟨P.liftWidth,Or.inl rfl,rfl⟩
    exact ⟨u ∘ P.old,Or.inr ⟨u,Or.inr hu,rfl⟩,rfl⟩
  rintro f (rfl|hu)
  · exact hf
  exact .input hu
end GraphSolution
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Inserted
section -- module Hilbert16.Insertion.First.Escape
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace OuterSolve
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : A.Contacts F m)
variable (d : K.Differential) (w : K.WidthRules)
    (hf : F ∈ K.algebra X.chart) (hb : Core X.box.ranges X.graph.state)
include d w hf hb
set_option maxHeartbeats 1200000 in
theorem escape (hn : ∀ᶠ i in atTop, pivot C (X.box.atHit i) ≠ 0) :
    ∃ S : OuterSolve X C, S.Escape := by
  have ht := A.root_contact C
  obtain ⟨c,hc,hd⟩ := ht.simple
  have hd' := hd.comp A.put_limit
  rw [A.jets] at hd'
  have hp := K.jet X.graph X.good hf (m-1) A.dir
  let L : HitFloor := ⟨fun i => |pivot C (X.box.atHit i)|,hn.mono fun _ h => abs_pos.mpr h,
    by simpa only [comp_apply,abs_zero] using (ht.base.comp X.box.hits).abs⟩
  obtain ⟨P,ε,hε,hs⟩ := X.graph.select (pivot C ∘ X.box.atHit) L .rfl
  obtain ⟨V,hg,hz,_⟩ := w.solution_full X.good hp P ht.base hc hd' hε hs
  let Y := Vertex.of hg
  have he := V.embed_affine d w hg hz
  have hh := w.slope (.intro X.graph X.good hp) (bounded_of_limit ht.base)
  let S : OuterSolve X C := {
    Y := Y, τ := P.σ, inc := P.inc
    project := V.project, hit := V.hit, goes := V.goes, affine := he.post P.old
    dim := P.solved_rank A
    first := P.fst, surj := P.onto
    Extra := P.T.add.Extra, ordinary := ContinuousLinearEquiv.refl ℝ _
    unpack := by
      intro z
      change (A.unpack (A.put (P.lower A z,V.C.box.root (z,0)))).1 = _
      rw [A.injective (A.put_unpack (A.put _))]
      rfl
    width := V.width
    pos := fun _ => Real.exp_pos _
    small := (P.width_small (Reexpansion.time L)).comp (ZeroGraph.goes V.C)
    roots := (P.width_roots hb).along he (ZeroGraph.goes V.C)
    joint := V.width_joint w hg hz
    shift := V.ε, coord := 0
    value := by
      filter_upwards [eventually_bind.mpr V.same] with z h
      change pivot C (V.project z) = V.width z * (V.ε+0)
      rw [add_zero,mul_comm]
      exact h
    controls := by
      intro J hj
      refine V.controls (w.tame X.graph X.good) hh Y.box.hits ?_
      exact ((Floor.visible_of_limit tendsto_const_nhds V.sign).mul hj).congr
        ((Y.box.hits.eventually V.same).mono fun _ h => h.self_of_nhds.symm)
    record := fun hc hv => V.program_width w hg hz hc hv }
  exact ⟨S,V.sign,rfl,V.width_hit⟩
end OuterSolve
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Escape
section -- module Hilbert16.Insertion.First.Cases
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)
namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)
variable (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hf : P.field ∈ K.algebra P.top.chart) {e : Exponent (D.n+1)}
theorem at_pivot (i) : pivot P.contacts (P.box.atHit i) = pivot C.C ((C.upper W).original (x (P.τ i))) := by
  rw [P.pivot_eq]
  exact congrArg (pivot C.C ∘ (C.upper W).original) (P.hit i)
include d w a hf in
theorem bounded (he : 0 < e) {M : ℝ} (hr : ∀ᶠ i in atTop,
    |pivot C.C ((C.upper W).original (x i)) / D.W.monomial e ((C.upper W).physical (x i))| ≤ M) :
    ∃ S : P.Return, S.Bounded e := by
  apply OuterSolve.bounded P.contacts d w a hf he (M := M)
  apply Eventually.frequently
  filter_upwards [P.inc.tendsto_atTop.eventually hr] with i hi
  change |pivot P.contacts (P.box.atHit i) / P.top.chart.W.monomial e (P.box.atHit i)| ≤ M
  rw [P.at_pivot,P.monomial]
  change |pivot C.C _ / D.W.monomial e ((C.upper W).physical (P.read (P.box.atHit i)))| ≤ M
  rw [show P.read (P.box.atHit i) = _ from P.hit i]
  exact hi
include d w hf in
theorem escape (hb : Core X.box.ranges X.graph.state)
    (hn : ∀ᶠ i in atTop, pivot C.C ((C.upper W).original (x i)) ≠ 0) :
    ∃ S : P.Return, S.Escape := by
  apply OuterSolve.escape P.contacts d w hf (P.state_core hb)
  exact (P.inc.tendsto_atTop.eventually hn).mono fun i hi => (P.at_pivot i).symm ▸ hi
namespace Return
variable {P} (S : P.Return)
theorem direct_width (h : S.Bounded e) : S.width = D.W.monomial e ∘ (C.upper W).physical ∘ S.p := by
  rw [h.1,P.monomial]; rfl
theorem const_ratio (h : S.Escape) : S.ratio = fun _ => S.shift := by
  funext z
  simp only [OuterSolve.ratio,h.2.1,zero_apply,add_zero]
theorem escape_width (h : S.Escape) :
    S.width ∘ S.Y.box.atHit =ᶠ[atTop] fun i => |pivot C.C ((C.upper W).original (x (P.τ (S.τ i))))| :=
  h.2.2.mono fun _ hi => hi.trans (congrArg abs (P.at_pivot _))
end Return
end Start
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Cases
section -- module Hilbert16.Insertion.First.Direction
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)
namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)
namespace Return
variable {P} (S : P.Return)
variable {b : Exponent (D.n+1)} (h : S.Bounded b)
public abbrev transverse : S.Y.box.Axis :=
  ⟨W.Ord,(S.ordinary.trans ((ContinuousLinearEquiv.refl ℝ W.Ord).prodCongr
    (LinearEquiv.ofBijective S.coord.toLinearMap h.2.2.1).toContinuousLinearEquiv)).symm,0⟩
theorem transverse_coords (y) : (S.transverse h).coords y = ((S.ordinary y).1,S.coord (S.ordinary y).2) := by
  unfold Axis.coords
  change (S.transverse h).e.symm (y - 0) = _
  rw [sub_zero]
  rfl
theorem transverse_ratio : S.ratio = JetTest.coord (S.transverse h) ∘ Prod.snd := by
  funext z
  change S.shift + S.coord (S.ordinary z.2).2 = ((S.transverse h).coords z.2).2
  rw [S.transverse_coords,h.2.1,zero_add]
theorem transverse_height : JetTest.Transverse (S.transverse h) (S.height / S.width) := by
  have he := S.ratio_eq
  rw [S.transverse_ratio h] at he
  exact S.Y.box.hits.eventually (eventually_bind.mp he)
theorem rest_dir : S.rest (0,(S.transverse h).dir) = 0 := by
  rw [S.rest_eq]
  refine Prod.ext (map_zero S.free) ?_
  have ht := congrArg Prod.fst (S.transverse_coords h ((S.transverse h).e (0,1)))
  change ((S.transverse h).e.symm ((S.transverse h).e (0,1)-0)).1 = _ at ht
  rw [sub_zero,(S.transverse h).e.symm_apply_apply] at ht
  exact ht.symm
theorem escape_height (hs : S.Escape) : JetTest.Germ S.Y.box (S.height / S.width) (fun _ => S.shift) := by
  have he := S.ratio_eq
  rw [S.const_ratio hs] at he
  exact S.Y.box.hits.eventually (eventually_bind.mp he)
end Return
end Start
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Direction
section -- module Hilbert16.Insertion.AxisReadJets
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis
open Reexpansion
variable {B : Box} (A : B.Axis) {ι : Type} {l : Filter ι}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def plane (t : ℝ) (u : A.rest.X × A.rest.Y) := A.put (u,t)
public def horizontalD := A.turn.comp (ContinuousLinearMap.inl ℝ (A.rest.X × A.rest.Y) ℝ)
theorem plane_deriv (u) (t) : HasFDerivAt (A.plane t) A.horizontalD u :=
  (A.has_put _).comp u ((hasFDerivAt_id u).prodMk (hasFDerivAt_const t u))
theorem plane_jets {D : Floor l} {q : ι → A.rest.X × A.rest.Y} {u : ι → ℝ}
    {f g : ι → B.X × B.Y → E} {k : ℕ}
    (h : Jets D (fun i => A.plane (u i) (q i)) (fun i => A.plane (u i) (q i)) k f g) :
    Jets D q q k (fun i => f i ∘ A.plane (u i)) (fun i => g i ∘ A.plane (u i)) := by
  let v := fun i => A.plane (u i)
  have ha : Near l q v := Eventually.of_forall fun _ => Eventually.of_forall fun _ => (A.plane_deriv _ _).differentiableAt
  have he : derivative v = fun _ _ => A.horizontalD := funext fun _ => funext fun _ => (A.plane_deriv _ _).fderiv
  cases k with
  | zero => exact h
  | succ k =>
    have hd : Jets D q q k (derivative v) (derivative v) := by rw [he]; exact Jets.const _
    exact Jets.comp_succ (f := v) (g := v) h ha ha hd
theorem freeze_plane {F : B.Scalar} {m : ℕ} (C : A.Contacts F m) (t) :
    Insertion.freeze C ∘ A.plane t = Insertion.StateGraph.embed C := by
  funext z
  change Insertion.StateGraph.embed C (z.1,(A.coords (A.read (z.2,t))).1) = _
  rw [A.coords_read]
end Hilbert16.Elimination.Box.Axis
end
end -- module Hilbert16.Insertion.AxisReadJets
section -- module Hilbert16.Insertion.UpperEmbedding
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
  (h : Tendsto p atTop (W.ranges c))
variable (T : C.Raised h)
theorem embed_original : (C.upper W).original ∘ StateGraph.embed T =ᶠ[(C.raisedAxis h).rest.nearby]
    StateGraph.embed C.C ∘ W.original := by
  filter_upwards [C.centre_time h T] with z he
  change (C.upper W).original ((C.raisedAxis h).put (z,T.base z)) = _
  rw [C.raised_put h,C.raise_original,he]; rfl
theorem embed_physical : (C.upper W).physical ∘ StateGraph.embed T =ᶠ[(C.raisedAxis h).rest.nearby]
    W.physical := by
  filter_upwards [C.embed_original h T,(C.original_near h).eventually C.agree] with z he hz
  refine Prod.ext rfl ?_
  have ha : X.graph.state ((C.upper W).original (StateGraph.embed T z)) = C.H.state (W.original z) :=
    (congrArg X.graph.state he).trans (congrArg Prod.snd hz).symm
  refine congrArg W.slots.split.symm (Prod.ext ha ?_)
  change ((C.raisedAxis h).put (z,T.base z)).2.2.1 = z.2.2.1
  rw [C.raised_put h]; rfl
public def seeds : X.fields := {pivot C.C,GraphRules.preMass (B := X.chart) C.C}
theorem seed_core (d : K.Differential) (w : K.WidthRules) : ∀ f ∈ C.seeds, Core X.box.ranges f := by
  rintro _ (rfl|rfl)
  · exact C.pivot_core d w
  exact C.premass_core d w
theorem seed_calc (L : HitFloor) : ∀ f ∈ C.seeds, Calculated X.chart L {F} f := by
  have hf : Calculated X.chart L {F} F := .input rfl
  have ha := K.analytic X.graph X.good C.field
  rintro _ (rfl|rfl)
  · exact hf.pivot C.C ha
  exact hf.mass C.C ha
theorem inputs_core (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state) :
    ∀ f ∈ (C.upper W).inputs C.seeds, Core (C.raisedBox h).ranges f := by
  rw [C.raised_ranges h]
  exact (C.upper W).core hb (C.seed_core d w) c
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.UpperEmbedding
section -- module Hilbert16.Insertion.UpperTerms
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
  (h : Tendsto p atTop (W.ranges c))
public abbrev UpTerm := Unscaled (C.raisedBox h).ranges ((C.upper W).inputs C.seeds)
variable (T : C.Raised h)
public def ExtendsTerm (f : W.Inputs → ℝ) :=
  ∃ g, C.UpTerm h g ∧ f =ᶠ[(C.raisedAxis h).rest.nearby] g ∘ StateGraph.embed T
theorem pivot_term : C.UpTerm h (pivot T) := by
  rw [C.raised_pivot h T]
  exact .input (.inl (.inl (.inl ⟨_,.inl rfl,rfl⟩)))
theorem input_term {f} (hf : f ∈ W.inputs {C.C.H}) : C.ExtendsTerm h T f := by
  rcases hf with (((⟨_,rfl,rfl⟩ | ⟨u,rfl⟩) | ⟨u,hu,rfl⟩) | ⟨a,ha,rfl⟩)
  · refine ⟨_,.input (.inl (.inl (.inl ⟨_,.inr rfl,rfl⟩))),?_⟩
    rw [← GraphRules.preMass_eq (B := X.chart) C.C]
    exact (C.embed_original h T).symm.fun_comp _
  · let V := C.raisedAxis h
    let b := (u.comp (ContinuousLinearMap.fst ℝ _ ℝ)).comp V.e.symm.toContinuousLinearMap
    have hu : C.UpTerm h (b ∘ Prod.snd) := .input (.inl (.inl (.inr ⟨_,rfl⟩)))
    refine ⟨_,hu.add (.constant (-b V.origin)),Eventually.of_forall fun z => ?_⟩
    change u z.2 = b (V.origin + V.e (z.2,T.base z)) + -(b V.origin)
    rw [map_add,add_comm (b V.origin),add_neg_cancel_right]
    exact congrArg (fun t => u t.1) (V.e.symm_apply_apply (z.2,T.base z)).symm
  · exact ⟨_,.input (.inl (.inr ⟨u,hu,rfl⟩)),(C.embed_physical h T).symm.fun_comp u⟩
  exact ⟨_,.input (.inr ⟨a,ha,rfl⟩),(C.embed_physical h T).symm.fun_comp _⟩
theorem extend_term (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
    {f} (hf : f ∈ W.ring {C.C.H}) : C.ExtendsTerm h T f := by
  change RawTerm (W.inputs {C.C.H}) f at hf
  induction hf with
  | input h' => exact C.input_term h T h'
  | const r => exact ⟨_,.constant r,.rfl⟩
  | add _ _ ih ik =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hf⟩ := ik
    exact ⟨_,ha.add hb,he.add hf⟩
  | neg _ ih =>
    obtain ⟨a,ha,he⟩ := ih
    exact ⟨_,ha.neg,he.neg⟩
  | mul _ _ ih ik =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hf⟩ := ik
    exact ⟨_,ha.mul hb,he.mul hf⟩
  | diff _ u ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨g,hg,ht⟩ := Unscaled.horizontal T (C.pivot_term h T) (C.inputs_core h d w hb) ha u
    refine ⟨_,hg,EventuallyEq.trans ?_ ht⟩
    apply eventually_bind.mpr
    filter_upwards [eventually_bind.mp he] with z hz
    filter_upwards [eventually_eventually_nhds.mpr hz] with y hy
    exact congrArg (fun k : W.Inputs →L[ℝ] ℝ => k u) (EventuallyEq.fderiv_eq hy)
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.UpperTerms
section -- module Hilbert16.Insertion.UpperJets
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
  (h : Tendsto p atTop (W.ranges c))
open Reexpansion
variable (T : C.Raised h) (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
    {ι : Type} {l : Filter ι} (L : Floor l)
    {x : ι → W.Inputs} {t : ι → ℝ} (hx : Tendsto x l (W.ranges c)) (ht : Tendsto t l (𝓝 A.t))
    {M : ℝ} (hm : ∀ᶠ i in l, |pivot C.C (A.put (W.original (x i),t i))| ≤ M * L.r i)
include d w hb hx ht hm
theorem upper_jets {a : W.Inputs → ℝ} {b : (C.upper W).Inputs → ℝ}
    (hu : C.UpTerm h b) (he : a =ᶠ[(C.raisedAxis h).rest.nearby] b ∘ StateGraph.embed T) (k : ℕ) :
    Reexpansion.Jets (lifts L) (x ∘ Prod.snd) (x ∘ Prod.snd) k (fun _ => a)
      (fun i => rebuild T b i.1 ∘ (C.raisedAxis h).plane (t i.2)) := by
  let R := C.raisedAxis h
  have hp := (C.pivot_term h T).core (C.inputs_core h d w hb)
  have hf := hu.core (C.inputs_core h d w hb)
  have hy : Tendsto x l R.rest.ranges := by rw [C.rest_ranges h]; exact hx
  have hz : Tendsto (fun i => R.plane (t i) (x i)) l (C.raisedBox h).ranges :=
    R.put_limit.comp (hy.prodMk ht)
  have hw : ∀ᶠ i in l, |pivot T (R.plane (t i) (x i))| ≤ M * L.r i := by
    filter_upwards [hm] with i hi
    rw [C.raised_pivot h T,comp_apply,Axis.plane,C.raised_put h,C.raise_original]
    exact hi
  have hh := rebuild_jets T L hp hf (x := fun _ i => R.plane (t i) (x i))
     (Eventually.of_forall fun _ => hz) (Eventually.of_forall fun _ => ⟨M,hw⟩) k
  have hv := R.plane_jets (q := x ∘ Prod.snd) (u := t ∘ Prod.snd) hh
  refine hv.congr ?_ (Eventually.of_forall fun _ => .rfl)
  filter_upwards [(hy.comp (anchors l)).eventually (eventually_bind.mp he)] with i hi
  change (b ∘ freeze T) ∘ R.plane (t i.2) =ᶠ[𝓝 (x i.2)] a
  rw [comp_assoc,R.freeze_plane]
  exact EventuallyEq.symm hi
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.UpperJets
section -- module Hilbert16.Insertion.UpperReplica
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
  (h : Tendsto p atTop (W.ranges c))
open Reexpansion
variable (T : C.Raised h) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : W.Inputs → E)
public structure Replica where
  term : Fin (Module.finrank ℝ E) → (C.upper W).Inputs → ℝ
  unit : ∀ i, C.UpTerm h (term i)
  eq : ∀ i, (Module.finBasis ℝ E).coord i ∘ f =ᶠ[(C.raisedAxis h).rest.nearby] term i ∘ StateGraph.embed T
variable (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
include d w hb in
theorem replica (hf : ∀ a : E →L[ℝ] ℝ, a ∘ f ∈ W.ring {C.C.H}) :
    Nonempty (C.Replica h T f) := by
  have hg i := C.extend_term h T d w hb (hf ((Module.finBasis ℝ E).coord i).toContinuousLinearMap)
  choose u hu he using hg
  exact ⟨u,hu,he⟩
namespace Replica
variable {C h T f} (r : C.Replica h T f)
public def value (n : ℕ) (z : (C.upper W).Inputs) := ∑ j, rebuild T (r.term j) n z • (Module.finBasis ℝ E) j
include d w hb
theorem computed (n : ℕ) (a : E →L[ℝ] ℝ) : C.UpTerm h (a ∘ r.value n) := by
  have he : a ∘ r.value n = ∑ j, rebuild T (r.term j) n * (fun _ => a ((Module.finBasis ℝ E) j)) := by
    funext z; simp [value,map_sum,map_smul]
  rw [he]
  exact (Unscaled.ring _ _).sum_mem fun i _ =>
    (Unscaled.computed T (C.pivot_term h T) (C.inputs_core h d w hb) (r.unit i) n).mul (.constant _)
variable {ι : Type} {l : Filter ι} (L : Floor l)
    {x : ι → W.Inputs} {t : ι → ℝ} (hx : Tendsto x l (W.ranges c)) (ht : Tendsto t l (𝓝 A.t))
    {M : ℝ} (hm : ∀ᶠ i in l, |pivot C.C (A.put (W.original (x i),t i))| ≤ M * L.r i)
include hx ht hm
theorem jets (k : ℕ) :
    Reexpansion.Jets (lifts L) (x ∘ Prod.snd) (x ∘ Prod.snd) k (fun _ => f)
      (fun i => r.value i.1 ∘ (C.raisedAxis h).plane (t i.2)) := by
  let b := Module.finBasis ℝ E
  let a := fun j (_ : ℕ × ι) z => b.coord j (f z) • b j
  let g := fun j (i : ℕ × ι) z => rebuild T (r.term j) i.1 ((C.raisedAxis h).plane (t i.2) z) • b j
  have hj (j) : Reexpansion.Jets (lifts L) (x ∘ Prod.snd) (x ∘ Prod.snd) k (a j) (g j) :=
    (C.upper_jets h T d w hb L hx ht hm (r.unit j) (r.eq j) k).linear
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (b j))
  have hi (s : Finset (Fin (Module.finrank ℝ E))) :
      Reexpansion.Jets (lifts L) (x ∘ Prod.snd) (x ∘ Prod.snd) k
        (fun i z => ∑ j ∈ s, a j i z) (fun i z => ∑ j ∈ s, g j i z) := by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact Reexpansion.Jets.const _
    | insert j s hi ih => simp only [Finset.sum_insert hi]; exact (hj _).add ih
  refine (hi Finset.univ).congr ?_ (Eventually.of_forall fun _ => .rfl)
  exact Eventually.of_forall fun i => Eventually.of_forall fun z => b.sum_repr (f z)
end Replica
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.UpperReplica
section -- module Hilbert16.Insertion.ReplicaTube
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
  (h : Tendsto p atTop (W.ranges c))
open Reexpansion
variable (T : C.Raised h) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : W.Inputs → E)
namespace Replica
variable {C h T f} (r : C.Replica h T f) (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
  {ι : Type} {l : Filter ι} (L : Floor l)
  {x : ι → W.Inputs} {t : ι → ℝ} (hx : Tendsto x l (W.ranges c)) (ht : Tendsto t l (𝓝 A.t))
  {M : ℝ} (hm : ∀ᶠ i in l, |pivot C.C (A.put (W.original (x i),t i))| ≤ M * L.r i)
public def trial (t : ι → ℝ) (i : ℕ × ι) := r.value i.1 ∘ (C.raisedAxis h).plane (t i.2)
include d w hb hx ht hm
theorem approaches (hz : ∀ᶠ i in l, f (x i) = 0) :
    W.Approaches (lifts L) (x ∘ Prod.snd) f (r.trial t) := by
  let U := W.tube L x
  let s := overFilter l U
  let R := overFloor L U
  have hM : ∀ᶠ j in s, |pivot C.C (A.put (W.original j.2,t j.1))| ≤ M * R.r j := by
    apply over_iff.mpr
    filter_upwards [hm] with i hi y hy
    change |pivot C.C (A.put (W.original y,t i))| ≤ M * L.r i
    rw [show W.original y = W.original (x i) from hy.2]
    exact hi
  have hj := (r.jets d w hb R (W.reaches hx L.zero) (ht.comp (Reexpansion.base l U)) hM 1).symm
  have he : Tendsto (fun j : (ℕ × ι) × W.Inputs => (j.1.1,j.1.2,j.2))
      (overFilter (depths l) (W.tube (lifts L) (x ∘ Prod.snd))) (depths s) := by
    intro V hV
    change ∀ᶠ j in overFilter (depths l) (W.tube (lifts L) (x ∘ Prod.snd)), (j.1.1,j.1.2,j.2) ∈ V
    apply over_iff.mpr
    apply (at_depth l).mpr
    exact ((at_depth s).mp hV).mono fun n h => over_iff.mp h
  refine ⟨?_,?_,?_⟩
  · have hd := he.eventually (hj.2.1.mono fun _ h => h.self_of_nhds)
    exact hd
  · intro n
    have hd := he.eventually (hj.2.2.2.value.error n)
    exact hd
  have hr := (r.jets d w hb L hx ht hm 0).symm.value.error
  refine hr.congr ?_
  filter_upwards [(anchors l).eventually hz] with i hi
  exact sub_eq_self.mpr hi
end Replica
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.ReplicaTube
section -- module Hilbert16.Insertion.ActiveTrials
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
open Reexpansion
variable {C} {B : Vertex K} {T : B.fields} {L : HitFloor}
    (v : View C.lower {C.C.H} B L T) (s : v.Surface)
public def input := v.p ∘ B.box.atHit
theorem input_goes : Tendsto (input v) atTop (v.W.ranges v.c) := v.goes.comp B.box.hits
public abbrev Trials (t : C.Raised (input_goes v)) := C.Replica (input_goes v) t s.F
theorem exists_trials (d : K.Differential) (w : K.WidthRules) (h : Core X.box.ranges X.graph.state)
    (t : C.Raised (input_goes v)) : Nonempty (Trials v s t) :=
  C.replica (input_goes v) t s.F d w h s.raw
variable {v s} {t : C.Raised (input_goes v)} (r : Trials v s t)
    (d : K.Differential) (w : K.WidthRules) (h : Core X.box.ranges X.graph.state)
    (sq : s.Square (D := A.rest) v.W.original)
    {σ τ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) (hτ : Tendsto τ atTop atTop)
    (orig : ∀ᶠ i in atTop, v.address (B.box.atHit (τ i)) = A.rest.atHit (σ i))
    {M : ℝ} {N : HitFloor} (hv : N.Visible (L.r ∘ τ))
    (hm : ∀ᶠ i in atTop, |C.site.w (σ i)| ≤ M * N.r i)
include d w h sq hσ hτ orig hv hm
theorem Trials.active :
    ∃ y : ℕ × ℕ → v.W.Inputs, (lifts N).Negligible (fun i => y i - input v (τ i.2)) ∧
      ∀ᶠ i in depths (atTop : Filter ℕ),
        v.W.original (y i) = A.rest.atHit (σ i.2) ∧
        (C.upper v.W).original (C.raise v.W (y i,A.z (σ i.2))) = X.box.atHit (σ i.2) ∧
        r.value i.1 (C.raise v.W (y i,A.z (σ i.2))) = 0 := by
  have he (i) : A.put (A.rest.atHit i,A.z i) = X.box.atHit i := Prod.ext rfl (A.read_coords _)
  have hx := (input_goes v).comp hτ
  have ht := A.z_limit.comp hσ
  have hw : ∀ᶠ i in atTop, |pivot C.C (A.put (v.W.original (input v (τ i)),A.z (σ i)))| ≤ M * N.r i := by
    filter_upwards [orig,hm] with i hi hm
    rw [show v.W.original (input v (τ i)) = _ from hi,he,read_pivot]
    exact hm
  have hz : ∀ᶠ i in atTop, s.F (input v (τ i)) = 0 :=
    (B.box.hits.comp hτ).eventually (s.zero.filter_mono B.box.ranges_le_nearby)
  have ha := r.approaches d w h N hx ht hw hz
  obtain ⟨y,hy,hj⟩ := s.correct sq (hτ.comp (anchors atTop)) (lifts N) (hv.pull (anchors atTop)) ha
  refine ⟨y,hy,?_⟩
  filter_upwards [hj,(anchors atTop).eventually orig] with i hi ho
  have hu : v.W.original (y i) = A.rest.atHit (σ i.2) := hi.1.trans ho
  refine ⟨hu,?_,?_⟩
  · rw [C.raise_original,hu,he]
  rw [← C.raised_put (input_goes v)]
  exact hi.2
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.ActiveTrials
section -- module Hilbert16.Insertion.HorizontalSlope
noncomputable section
open Set Filter Function Metric Topology
namespace Hilbert16.Insertion.BoundedSlope
variable {X Y Z E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : Filter X} {y : Y} {z : Z}
theorem horizontal {f : X × Y → E} (h : BoundedSlope (l ×ˢ 𝓝 y) f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ U ∈ l ×ˢ 𝓝 y, ∀ u ∈ U, ∀ v ∈ U, u.1 = v.1 →
      ‖f u - f v‖ ≤ M * ‖u - v‖ := by
  obtain ⟨M,hM,hb⟩ := h.bound
  obtain ⟨s,hs,t,ht,he⟩ := mem_prod_iff.mp (h.diff.and hb)
  obtain ⟨r,hr,hk⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨M,hM,_,prod_mem_prod hs (ball_mem_nhds _ hr),fun u hu v hv hh => ?_⟩
  let W := {u.1} ×ˢ ball y r
  have hd (w) (hw : w ∈ W) := he (a := w) ⟨(mem_singleton_iff.mp hw.1).symm ▸ hu.1,hk hw.2⟩
  exact ((convex_singleton u.1).prod (convex_ball y r)).norm_image_sub_le_of_norm_fderiv_le
    (fun w h => (hd w h).1) (fun w h => (hd w h).2) ⟨hh.symm,hv.2⟩ ⟨rfl,hu.2⟩
theorem horizontal_pair {f : (X × Y) × Z → E} (h : BoundedSlope ((l ×ˢ 𝓝 y) ×ˢ 𝓝 z) f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ U ∈ (l ×ˢ 𝓝 y) ×ˢ 𝓝 z, ∀ u ∈ U, ∀ v ∈ U, u.1.1 = v.1.1 →
      ‖f u - f v‖ ≤ M * ‖u - v‖ := by
  obtain ⟨M,hM,hb⟩ := h.bound
  obtain ⟨s,hs,t,ht,he⟩ := mem_prod_iff.mp (h.diff.and hb)
  obtain ⟨a,ha,b,hb,hh⟩ := mem_prod_iff.mp hs
  obtain ⟨r,hr,hk⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨u,hu,hj⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨M,hM,_,prod_mem_prod (prod_mem_prod ha (ball_mem_nhds _ hu)) (ball_mem_nhds _ hr),
    fun i hi j hx heq => ?_⟩
  let W := ({i.1.1} ×ˢ ball y u) ×ˢ ball z r
  have hd (w) (hw : w ∈ W) := he (a := w)
    ⟨hh ⟨(mem_singleton_iff.mp hw.1.1).symm ▸ hi.1.1,hj hw.1.2⟩,hk hw.2⟩
  exact (((convex_singleton i.1.1).prod (convex_ball y u)).prod (convex_ball z r)).norm_image_sub_le_of_norm_fderiv_le
    (fun w h => (hd w h).1) (fun w h => (hd w h).2) ⟨⟨heq.symm,hx.1.2⟩,hx.2⟩ ⟨⟨rfl,hi.1.2⟩,hi.2⟩
end Hilbert16.Insertion.BoundedSlope
end
end -- module Hilbert16.Insertion.HorizontalSlope
section -- module Hilbert16.Insertion.WalkWidths
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}
public def Widths (v : View B S X L U) := ∀ f ∈ v.W.widths, Divisor X.chart L (f ∘ X.graph.push)
theorem Walk.widths (d : K.WidthRules) (h : Walk B S hb hs u v σ g) : u.Widths → v.Widths := by
  induction h with
  | same => exact id
  | @sub X L U v σ hi =>
    intro h f hf
    exact (Program.sub X L U σ hi).reads.pull (h f hf) (L.pull hi.tendsto_atTop).visible_r
  | @param X L U v P hp =>
    intro h f hf
    exact (Program.param X L U P hp).reads.pull (h f hf) (L.pull P.inc.tendsto_atTop).visible_r
  | @slot X L U v J P hp hv =>
    rintro h f (⟨u,hu,rfl⟩ | rfl)
    · have he := (Program.slot X L U P hp hv).reads.pull (h u hu) (L.pull P.inc.tendsto_atTop).visible_r
      exact he.congr (Eventually.of_forall fun z => congrArg u (P.square z).symm)
    exact Divisor.of_signed (.intro P.graph hp (d.insert X.graph X.good J P).2.1) P.insert.mono hv
  | @solve X L U v A f t ht H hh he hf hd T hT =>
    intro h f ha
    have hu : f ∘ v.W.physical ∈ v.W.ring S := RawTerm.input (.inl (.inr ⟨f,ha,rfl⟩))
    have hm := hd _ hu ((h _ ha).congr (v.agree.symm.fun_comp f))
    exact hm.congr ((v.restrict hb hs ht hh he hf hd hT).agree.fun_comp f)
  | append _ _ ih ik => exact fun h => ik (ih h)
  | germ _ _ ih => exact ih
theorem Walk.starts_widths {L : HitFloor} {g : Y.points → B.points} (d : K.WidthRules)
    (h : Walk B S hb hs (start B S L) v σ g) : v.Widths := h.widths d (fun _ h => h.elim)
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.WalkWidths
section -- module Hilbert16.Insertion.MoveInputs
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
variable (W : Workspace C.lower D) {ι : Type} {l : Filter ι} {L : Floor l}
    {x y : ι → W.Inputs} {σ : ι → ℕ} (hσ : Tendsto σ l atTop) (d : K.Differential) (w : K.WidthRules)
    {M : ℝ} (hm : ∀ᶠ i in l, |C.site.w (σ i)| ≤ M * L.r i)
include d w hσ hm
theorem state_move :
    ∃ b : ℝ, ∀ᶠ i in l, ‖X.graph.state (X.box.atHit (σ i)) - C.H.state (A.rest.atHit (σ i))‖ ≤ b * L.r i := by
  have ht := (w.tame X.graph X.good).comp (realize_slope C.C (C.pivot_core d w).slope) (realize_limit C.C)
  obtain ⟨b,hb,U,hU,he⟩ := ht.horizontal_pair
  have hc := A.rest.hits.comp hσ
  have hu := hc.prodMk ((Axis.w_limit C.C).comp hσ)
  have hv := hc.prodMk (tendsto_const_nhds (x := (0:ℝ)))
  refine ⟨b*M,?_⟩
  filter_upwards [hu.eventually hU,hv.eventually hU,hm,hσ.eventually (realize_hit C.C),
    hc.eventually (C.agree.filter_mono A.rest.ranges_le_nearby)] with i ha ht hm hi heq
  have hh := he _ ha _ ht rfl
  change ‖X.graph.state (realize C.C (A.rest.atHit (σ i),A.w F m (σ i))) -
    X.graph.state (StateGraph.embed C.C (A.rest.atHit (σ i)))‖ ≤ b * ‖(_,_) - (_,_)‖ at hh
  rw [hi,← show C.H.state (A.rest.atHit (σ i)) = X.graph.state (StateGraph.embed C.C (A.rest.atHit (σ i))) from congrArg Prod.snd heq] at hh
  simp only [Prod.mk_sub_mk,sub_self,sub_zero,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hm hb).trans_eq (mul_assoc _ _ _).symm)
theorem physical_move (he : ∀ᶠ i in l, W.original (x i) = A.rest.atHit (σ i))
    (he' : ∀ᶠ i in l, (C.upper W).original (C.raise W (y i,A.z (σ i))) = X.box.atHit (σ i))
    (hd : ∀ᶠ i in l, ‖y i - x i‖ ≤ L.r i) :
    ∃ b : ℝ, ∀ᶠ i in l, ‖(C.upper W).physical (C.raise W (y i,A.z (σ i))) - W.physical (x i)‖ ≤ b * L.r i := by
  obtain ⟨b,hb⟩ := C.state_move hσ d w hm
  let J := W.slots.split.symm.toContinuousLinearMap
  refine ⟨max 1 (‖J‖ * max b 1),?_⟩
  filter_upwards [he,he',hb,hd,L.pos] with i hi hj hs hr hp
  have ht : ‖(y i).1 - (x i).1‖ ≤ L.r i := (norm_fst_le (y i-x i)).trans hr
  have hu : ‖(y i).2.2.1 - (x i).2.2.1‖ ≤ L.r i :=
    ((norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le (y i - x i)))).trans hr
  rw [Prod.norm_def,max_mul_of_nonneg _ _ hp.le,one_mul]
  refine max_le_max ht ?_
  change ‖J (X.graph.state ((C.upper W).original _),_) - J (C.H.state (W.original _),_)‖ ≤ _
  rw [hi,hj,← map_sub,mul_assoc]
  refine (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Prod.norm_def,max_mul_of_nonneg _ _ hp.le,one_mul]
  exact max_le_max hs hu
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.MoveInputs
section -- module Hilbert16.Insertion.LiftInputs
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
open Reexpansion
variable (W : Workspace C.lower D) {c : W.slots.V × W.P} {ι : Type} {l : Filter ι}
  {x y : ι → W.Inputs} {σ : ι → ℕ} (hσ : Tendsto σ l atTop) (hx : Tendsto x l (W.ranges c))
  (he : ∀ᶠ i in l, W.original (y i) = A.rest.atHit (σ i))
  (hd : Tendsto (fun i => y i - x i) l (𝓝 0))
include hσ hx he hd
theorem moves_to : Tendsto y l (W.ranges c) := by
  have hu := D.box.drift_add.comp (((tendsto_fst.comp hx).mono_right inf_le_left).prodMk hd.fst_nhds)
  have hv := (tendsto_snd.comp hx).add hd.snd_nhds
  rw [Prod.snd_zero,add_zero] at hv
  have ht : Tendsto (Prod.fst ∘ y) l (comap W.project A.rest.free) :=
    tendsto_comap_iff.mpr ((A.rest.hx.comp hσ).congr' (he.mono fun _ h => congrArg Prod.fst h.symm))
  exact (tendsto_inf.mpr ⟨hu.congr' (Eventually.of_forall fun i => add_sub_cancel (x i).1 (y i).1),ht⟩).prodMk
    (hv.congr' (Eventually.of_forall fun i => add_sub_cancel (x i).2 (y i).2))
theorem raise_to (he' : ∀ᶠ i in l, (C.upper W).original (C.raise W (y i,A.z (σ i))) = X.box.atHit (σ i)) :
    Tendsto (fun i => C.raise W (y i,A.z (σ i))) l ((C.upper W).ranges c) := by
  have hy := C.moves_to W hσ hx he hd
  have hu := tendsto_fst.comp hy
  rw [← C.upper_free W] at hu
  have ht : Tendsto (fun i => A.read ((y i).2.1,A.z (σ i))) l (𝓝 X.box.b) :=
    (X.box.hy.comp hσ).congr' (he'.mono fun _ h => congrArg Prod.snd h.symm)
  exact hu.prodMk (ht.prodMk_nhds (tendsto_snd.comp hy).snd_nhds)
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.LiftInputs
section -- module Hilbert16.Insertion.PlaceTrials
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
open Reexpansion
variable {C} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    (r : Trials v s t) {σ τ : ℕ → ℕ} (hσ : StrictMono σ) {N : HitFloor}
public structure Placement (τ : ℕ → ℕ) (N : HitFloor) (n k : ℕ) where
  p : ℕ → v.W.Inputs
  active : (C.upper v.W).Active v.c σ hσ (fun i => C.raise v.W (p i,A.z (σ i)))
  original : ∀ᶠ i in atTop, v.W.original (p i) = A.rest.atHit (σ i)
  location : ∀ᶠ i in atTop, ‖p i - input v (τ i)‖ ≤ N.r i^k
  exact_zero : ∀ᶠ i in atTop, r.value n (C.raise v.W (p i,A.z (σ i))) = 0
  small : ∃ b : ℝ, ∀ᶠ i in atTop,
    ‖(C.upper v.W).physical (C.raise v.W (p i,A.z (σ i))) - v.W.physical (input v (τ i))‖ ≤ b * N.r i
theorem Trials.place (d : K.Differential) (w : K.WidthRules) (a : K.Parameters) (h : Core X.box.ranges X.graph.state)
    (sq : s.Square (D := A.rest) v.W.original) (hτ : Tendsto τ atTop atTop)
    (orig : ∀ᶠ i in atTop, v.address (B.box.atHit (τ i)) = A.rest.atHit (σ i))
    {M : ℝ} (hv : N.Visible (L.r ∘ τ))
    (hm : ∀ᶠ i in atTop, |C.site.w (σ i)| ≤ M * N.r i) (k : ℕ) :
    ∀ᶠ n in atTop, Nonempty (Placement r hσ τ N n k) := by
  obtain ⟨y,hy,hj⟩ := r.active d w h sq hσ.tendsto_atTop hτ orig hv hm
  filter_upwards [(at_depth atTop).mp hj,(at_depth atTop).mp (hy k),(at_depth atTop).mp (hy 1)] with n hj hk hs
  let p := fun i => y (n,i)
  have hd : ∀ᶠ i in atTop, ‖p i - input v (τ i)‖ ≤ N.r i := by
    apply hs.mono; intro i hi; rw [pow_one] at hi; exact hi
  have he := hj.mono fun _ h => h.1
  have ht := hj.mono fun _ h => h.2.1
  have ha := C.raise_to v.W hσ.tendsto_atTop ((input_goes v).comp hτ) he (squeeze_zero_norm' hd N.zero) ht
  obtain ⟨V⟩ := (C.upper v.W).activate hσ w a ha ht
  exact ⟨p,V,he,hk,hj.mono fun _ h => h.2.2,C.physical_move v.W hσ.tendsto_atTop d w hm orig ht hd⟩
namespace Placement
variable {r hσ} {n k : ℕ} (P : Placement r hσ τ N n k)
  (hτ : Tendsto τ atTop atTop) (hv : N.Visible (L.r ∘ τ))
public def position := fun i => C.raise v.W (P.p i,A.z (σ i))
public abbrev top := Vertex.of P.active.good
public abbrev read := P.active.free.prodCongr P.active.ordinary
include hτ in
theorem ratio {f} (hf : B.system.Roots f) (hu : N.Visible (f ∘ B.graph.push ∘ B.box.atHit ∘ τ)) :
    Tendsto (fun i => f ((C.upper v.W).physical (P.position i)) / f (B.graph.push (B.box.atHit (τ i)))) atTop (𝓝 1) := by
  obtain ⟨b,hb⟩ := P.small
  have he := (B.box.hits.comp hτ).eventually (v.agree.filter_mono B.box.ranges_le_nearby)
  have ht := (v.W.approach v.c).comp ((input_goes v).comp hτ)
  have hh : (f ∘ B.graph.push ∘ B.box.atHit ∘ τ) =ᶠ[atTop] f ∘ v.W.physical ∘ input v ∘ τ :=
    he.mono fun _ h => congrArg f h.symm
  exact (hf.ratio ht hb (hu.congr hh)).congr' (hh.mono fun _ h => congrArg (fun u => _ / u) h.symm)
include hτ hv in
theorem widths (hu : v.Widths) (f) (hf : f ∈ v.W.widths) :
    N.Visible (f ∘ (C.upper v.W).physical ∘ P.position) := by
  have ht : N.Visible (f ∘ B.graph.push ∘ B.box.atHit ∘ τ) := ((hu f hf).visible.pull hτ).transfer hv
  exact ht.of_ratio (P.ratio hτ (v.W.tower.roots f hf) ht) one_ne_zero
end Placement
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.PlaceTrials
section -- module Hilbert16.Insertion.PlacementFormula
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
open Reexpansion
variable {C} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    (r : Trials v s t) {σ τ : ℕ → ℕ} (hσ : StrictMono σ) {N : HitFloor}
namespace Placement
variable {r hσ} {n k : ℕ} (P : Placement r hσ τ N n k)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters) (hb : Core X.box.ranges X.graph.state)
  (hτ : Tendsto τ atTop atTop) (hv : N.Visible (L.r ∘ τ)) (hu : v.Widths)
public abbrev map : P.top.points →L[ℝ] X.points := (C.upper v.W).original.comp P.read.toContinuousLinearMap
public abbrev index := σ ∘ P.active.τ
theorem inc : StrictMono P.index := hσ.comp P.active.inc
public def fields : P.top.fields :=
  insert (F ∘ P.map) (pulled {f | C.UpTerm (input_goes v) f} P.read)
theorem zero : ∀ᶠ i in atTop, r.value n (P.read (P.top.box.atHit i)) = 0 :=
  (P.active.inc.tendsto_atTop.eventually P.exact_zero).mono fun i h => (congrArg _ (P.active.hit i)).trans h
theorem monomial (e : Exponent (B.system.n+1)) :
    P.top.chart.W.monomial e = (B.system.W.monomial e ∘ (C.upper v.W).physical) ∘ P.read := by
  rw [P.active.G.mono,P.active.I.mono]
  exact funext fun z => congrArg _ (P.active.physical z).symm
include d w hb in
theorem computed (u : s.E →L[ℝ] ℝ) : (u ∘ r.value n) ∘ P.read ∈ P.fields :=
  .inr ⟨_,r.computed d w hb n u,rfl⟩
include d w hb hτ hv hu in
theorem program (J : HitFloor) (hj : (J.pull hσ.tendsto_atTop).Visible N.r) :
    Program K X J {F} P.top P.fields P.index P.map := by
  let U := insert F C.seeds
  have h : Program K X J U P.top (pulled ((C.upper v.W).inputs U) P.read) P.index P.map :=
    P.active.program J U (fun f hf => (P.widths hτ hv hu f hf).transfer hj)
  have h' : Program K X J {F} P.top _ P.index P.map := h.before (by
    rintro f (rfl|hf)
    · exact .input rfl
    exact C.seed_calc J _ hf)
  apply h'.after P.inc
  rintro _ (rfl | ⟨f,hf,rfl⟩)
  · exact .input ⟨_,.inl (.inl (.inl ⟨F,.inl rfl,rfl⟩)),rfl⟩
  have ht : Tendsto P.read P.top.box.ranges (C.raisedBox (input_goes v)).ranges := by
    rw [C.raised_ranges]; exact P.active.goes
  refine Unscaled.calculated (D := P.top.chart) hf P.read.toContinuousLinearMap P.read.surjective ht (C.inputs_core _ d w hb) ?_
  intro g hg
  refine .input ⟨g,?_,rfl⟩
  rcases hg with (((⟨f,hf,rfl⟩ | h) | h) | h)
  · exact .inl (.inl (.inl ⟨_,.inr hf,rfl⟩))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inr h
end Placement
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.PlacementFormula
section -- module Hilbert16.Insertion.First.Placement
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Placement
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ τ : ℕ → ℕ} {hσ : StrictMono σ} {N : HitFloor}
    {n k : ℕ} (P : Placement r hσ τ N n k)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hτ : Tendsto τ atTop atTop) (hv : N.Visible (L.r ∘ τ)) (hu : v.Widths)
public abbrev start : C.Start v.W v.c σ hσ P.position := P.active
theorem projects : ∀ᶠ i in atTop, (C.upper v.W).original (P.position i) = X.box.atHit (σ i) := by
  filter_upwards [P.original] with i hi
  rw [position,C.raise_original,hi]
  exact Prod.ext rfl (A.read_coords _)
theorem picked_pivot :
    (pivot C.C ∘ (C.upper v.W).original ∘ P.position) =ᶠ[atTop] C.site.w ∘ σ :=
  P.projects.mono fun _ hi => (congrArg _ hi).trans (read_pivot C.C _)
include w a hτ hv hu in
theorem signed : P.start.field ∈ K.algebra P.top.chart :=
  P.start.signed_of_widths w a N (P.widths hτ hv hu)
include d w a hτ hv hu in
theorem escaped (hb : Core X.box.ranges X.graph.state) (hn : ∀ᶠ i in atTop, C.site.w (σ i) ≠ 0) :
    ∃ S : P.start.Return, S.Escape := by
  apply P.start.escape d w (P.signed w a hτ hv hu) hb
  filter_upwards [P.picked_pivot,hn] with i hi hn
  exact fun he => hn (hi.symm.trans he)
variable {b : Exponent (B.system.n+1)}
include hτ in
theorem picked_width (he : 0 < b) (hμ : N.Visible (B.chart.values (B.chart.W.monomial b) ∘ τ)) :
    Tendsto (fun i => B.system.W.monomial b ((C.upper v.W).physical (P.position i)) /
      B.chart.W.monomial b (B.box.atHit (τ i))) atTop (𝓝 1) := by
  change N.Visible (B.graph.W.monomial b ∘ B.box.atHit ∘ τ) at hμ
  change Tendsto (fun i => _ / B.graph.W.monomial b (B.box.atHit (τ i))) _ _
  rw [B.graph.mono] at hμ ⊢
  exact P.ratio hτ (B.system.weight_roots he) hμ
include d w a hτ hv hu in
theorem bounded (he : 0 < b) (hμ : N.Visible (B.chart.values (B.chart.W.monomial b) ∘ τ)) {M : ℝ}
    (hr : ∀ᶠ i in atTop, |C.site.w (σ i)| ≤ M * B.chart.W.monomial b (B.box.atHit (τ i))) :
    ∃ S : P.start.Return, S.Bounded b := by
  apply P.start.bounded d w a (P.signed w a hτ hv hu) he (M := 2*|M|)
  filter_upwards [P.picked_pivot,hr,(P.picked_width hτ he hμ).eventually (eventually_ge_nhds (show (1/2:ℝ)<1 by norm_num))]
    with i hi hr ht
  let u := B.system.W.monomial b ((C.upper v.W).physical (P.position i))
  let q := B.chart.W.monomial b (B.box.atHit (τ i))
  have h₁ : 0 < u := B.system.W.pos _ _
  have h₂ : 0 < q := B.chart.W.pos _ _
  have hb : q ≤ 2*u := by
    have hh : (1/2:ℝ)*q ≤ u := (le_div_iff₀ h₂).mp ht
    linarith
  change |(pivot C.C ∘ (C.upper v.W).original ∘ P.position) i / u| ≤ _
  rw [hi,abs_div,abs_of_pos h₁,div_le_iff₀ h₁]
  calc
    _ ≤ M*q := hr
    _ ≤ |M| * (2*u) := mul_le_mul (le_abs_self M) hb h₂.le (abs_nonneg _)
    _ = _ := by ring
end Hilbert16.Insertion.Vertex.Centre.Placement
end
end -- module Hilbert16.Insertion.First.Placement
section -- module Hilbert16.Insertion.First.Combined
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Placement
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ τ : ℕ → ℕ} {hσ : StrictMono σ} {N : HitFloor}
    {n k : ℕ} (P : Placement r hσ τ N n k)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hτ : Tendsto τ atTop atTop) (hv : N.Visible (L.r ∘ τ)) (hu : v.Widths)
variable (S : P.start.Return)
public abbrev chosen := P.active.τ ∘ S.τ
theorem chosen_inc : StrictMono (P.chosen S) := P.active.inc.comp S.inc
theorem outer_hit : ∀ᶠ i in atTop, S.input (S.Y.box.atHit i) =
    (P.p (P.chosen S i),C.site.w (σ (P.chosen S i))) := by
  filter_upwards [S.anchor,(P.chosen_inc S).tendsto_atTop.eventually P.picked_pivot] with i hi hh
  have he := S.split (input_goes v) (S.Y.box.atHit i)
  rw [hi,position,← C.raised_put (input_goes v)] at he
  rw [(C.raisedAxis (input_goes v)).injective ((C.raisedAxis (input_goes v)).put_unpack
    ((C.raisedAxis (input_goes v)).put _))] at he
  exact Prod.ext he.symm ((congrArg (pivot C.C ∘ (C.upper v.W).original) hi).trans hh)
theorem outer_zero : ∀ᶠ i in atTop, r.value n (S.p (S.Y.box.atHit i)) = 0 :=
  (S.anchor.and ((P.chosen_inc S).tendsto_atTop.eventually P.exact_zero)).mono fun _ h =>
    (congrArg _ h.1).trans h.2
theorem outer_original : ∀ᶠ i in atTop, (C.upper v.W).original (S.p (S.Y.box.atHit i)) = X.box.atHit (σ (P.chosen S i)) :=
  (S.anchor.and ((P.chosen_inc S).tendsto_atTop.eventually P.projects)).mono fun _ h =>
    (congrArg _ h.1).trans h.2
theorem escape_width (h : S.Escape) :
    S.width ∘ S.Y.box.atHit =ᶠ[atTop] fun i => |C.site.w (σ (P.chosen S i))| :=
  (S.escape_width h).trans (((P.chosen_inc S).tendsto_atTop.eventually P.picked_pivot).mono fun _ hi => congrArg abs hi)
include hτ in
theorem width_ratio {e : Exponent (B.system.n+1)} (he : 0 < e) (h : S.Bounded e)
    (hμ : N.Visible (B.chart.values (B.chart.W.monomial e) ∘ τ)) :
    Tendsto (fun i => S.width (S.Y.box.atHit i) / B.chart.W.monomial e (B.box.atHit (τ (P.chosen S i)))) atTop (𝓝 1) := by
  rw [S.direct_width h]
  refine ((P.picked_width hτ he hμ).comp (P.chosen_inc S).tendsto_atTop).congr' ?_
  exact S.anchor.mono fun _ hi => congrArg (fun z => B.system.W.monomial e ((C.upper v.W).physical z) / _) hi.symm
public abbrev outer_fields := insert S.width (pulled P.fields S.project)
theorem outer_field : F ∘ (C.upper v.W).original ∘ S.p ∈ P.outer_fields S :=
  .inr ⟨_,.inl rfl,rfl⟩
include d w in
theorem outer_computed (hb : Core X.box.ranges X.graph.state) (q : s.E →L[ℝ] ℝ) :
    q ∘ r.value n ∘ S.p ∈ P.outer_fields S := .inr ⟨_,P.computed d w hb q,rfl⟩
include d w a hτ hv hu in
theorem outer_program (hb : Core X.box.ranges X.graph.state) (J : HitFloor)
    (hj : (J.pull hσ.tendsto_atTop).Visible N.r)
    (he : (J.pull (hσ.comp (P.chosen_inc S)).tendsto_atTop).Visible (S.width ∘ S.Y.box.atHit)) :
    Program K X J {F} S.Y (P.outer_fields S) (σ ∘ P.chosen S) ((C.upper v.W).original ∘ S.p) := by
  have ht := P.program d w hb hτ hv hu J hj
  have hs : Calculated P.top.chart (J.pull P.inc.tendsto_atTop) P.fields P.start.field := .input (.inl rfl)
  have hc := P.start.calculated (P.signed w a hτ hv hu) hs
  exact ht.append P.inc (S.program hc he)
end Hilbert16.Insertion.Vertex.Centre.Placement
end
end -- module Hilbert16.Insertion.First.Combined
section -- module Hilbert16.Insertion.First.Augment
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}
variable {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type} {r : Filter ι} {L : Floor r}
public abbrev turnEquiv {B : Box} (A : B.Axis) :=
  (ContinuousLinearEquiv.prodAssoc ℝ B.X A.E ℝ).trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr A.e)
theorem Controls.augment (J : (V × ℝ) ≃L[ℝ] H) (K : (W × ℝ) ≃L[ℝ] E)
    (old : H →L[ℝ] E) (lower : V →L[ℝ] W) (hs : ∀ v, old (J v) = K (lower v.1,v.2))
    (row : ι → H →L[ℝ] Z) (hor : ι → V →L[ℝ] Z)
    (hv : L.Moderate row) (hh : ∀ᶠ i in r, ∀ v, row i (J (v,0)) = hor i v)
    (ha : Controls L (fun i => lower.prod (hor i)) (fun _ => ContinuousLinearMap.id ℝ V)) :
    Controls L (fun i => old.prod (row i)) (fun _ => ContinuousLinearMap.id ℝ H) := by
  let a := (ContinuousLinearMap.fst ℝ V ℝ).comp J.symm.toContinuousLinearMap
  let t := (ContinuousLinearMap.snd ℝ V ℝ).comp J.symm.toContinuousLinearMap
  let d := J.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ V ℝ)
  let M := fun i => old.prod (row i)
  have he (v) : K.symm (old v) = (lower (a v), t v) := by
    have hu := hs (J.symm v)
    rw [J.apply_symm_apply] at hu
    rw [hu,K.symm_apply_apply]
    rfl
  have hj := (Controls.fst (L := L) (fun _ => old) row).linear K.symm.toContinuousLinearMap
  have hl : Controls L M (fun _ => lower.comp a) :=
    (hj.linear (ContinuousLinearMap.fst ℝ W ℝ)).congr .rfl
      (.of_forall fun _ => ContinuousLinearMap.ext fun v => congrArg Prod.fst (he v))
  have ht : Controls L M (fun _ => t) :=
    (hj.linear (ContinuousLinearMap.snd ℝ W ℝ)).congr .rfl
      (.of_forall fun _ => ContinuousLinearMap.ext fun v => congrArg Prod.snd (he v))
  have hu : Controls L M (fun i => (hor i).comp a) := by
    apply ((Controls.snd (fun _ => old) row).sub ((ht.linear d).post hv)).congr .rfl
    filter_upwards [hh] with i hi
    refine ContinuousLinearMap.ext fun v => ?_
    change row i v - row i (d (t v)) = hor i (a v)
    rw [← map_sub,← hi]
    congr 1
    change v - J (0,t v) = J (a v,0)
    rw [sub_eq_iff_eq_add,← map_add]
    simp only [Prod.mk_add_mk,add_zero,zero_add]
    exact (J.apply_symm_apply v).symm
  have hc : Controls L M (fun _ => a) := ha.recover (hl.pair hu)
  exact hc.reconstruct ht J.toContinuousLinearMap (.of_forall fun _ v => J.apply_symm_apply v)
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Augment
section -- module Hilbert16.Insertion.First.Region
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace Workspace
open Metric
variable {K : GraphRules} {B : Vertex K}
  {α : Type} {D : System α} (W : Workspace B D) {c : W.slots.V × W.P}
  {ι : Type} {l : Filter ι} {x y : ι → W.Inputs}
public def region (x : W.Inputs) (r : ℝ) := closedBall x r ∩ {y | W.project y.1 = W.project x.1}
theorem convex_region (x : W.Inputs) (r : ℝ) : Convex ℝ (W.region x r) :=
  (convex_closedBall _ _).inter ((convex_singleton _).linear_preimage
    (W.project.comp (ContinuousLinearMap.fst ℝ _ _)).toLinearMap)
theorem region_limit (hx : Tendsto x l (W.ranges c)) (hd : Tendsto (fun i => y i - x i) l (𝓝 0))
    (he : ∀ᶠ i in l, W.project (y i).1 = W.project (x i).1) : Tendsto y l (W.ranges c) := by
  have hu := D.box.drift_add.comp (((tendsto_fst.comp hx).mono_right inf_le_left).prodMk hd.fst_nhds)
  have hv := (tendsto_snd.comp hx).add hd.snd_nhds
  rw [Prod.snd_zero,add_zero] at hv
  have ht : Tendsto (Prod.fst ∘ y) l (comap W.project B.box.free) :=
    tendsto_comap_iff.mpr (((tendsto_fst.comp (W.goes c)).comp hx).congr' (he.mono fun _ h => h.symm))
  exact (tendsto_inf.mpr ⟨hu.congr' (Eventually.of_forall fun i => add_sub_cancel (x i).1 (y i).1),ht⟩).prodMk
    (hv.congr' (Eventually.of_forall fun i => add_sub_cancel (x i).2 (y i).2))
theorem region_reaches (hx : Tendsto x l (W.ranges c)) {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) :
    Tendsto Prod.snd (overFilter l (fun i => W.region (x i) (r i))) (W.ranges c) := by
  let s := fun i => W.region (x i) (r i)
  have hb : ∀ᶠ q in overFilter l s, q.2 ∈ s q.1 := over_iff.mpr (Eventually.of_forall fun _ _ h => h)
  apply W.region_limit (hx.comp (Reexpansion.base l s)) _ (hb.mono fun _ hi => hi.2)
  refine squeeze_zero_norm' ?_ (hr.comp (Reexpansion.base l s))
  exact hb.mono fun _ h => by rw [← dist_eq_norm]; exact h.1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : W.Inputs → E}
theorem region_slope (hx : Tendsto x l (W.ranges c)) {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (hf : BoundedSlope (W.ranges c) f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, ∀ y ∈ W.region (x i) (r i), ‖f y - f (x i)‖ ≤ M * ‖y - x i‖ := by
  obtain ⟨M,hM,hb⟩ := hf.bound
  refine ⟨M,hM,?_⟩
  filter_upwards [over_iff.mp ((W.region_reaches hx hr).eventually (hf.diff.and hb))] with i hi y hy
  have hz : x i ∈ W.region (x i) (r i) := ⟨mem_closedBall_self (dist_nonneg.trans hy.1),rfl⟩
  exact (W.convex_region _ _).norm_image_sub_le_of_norm_fderiv_le (fun _ hz => (hi _ hz).1)
    (fun _ hz => (hi _ hz).2) hz hy
end Workspace
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Region
section -- module Hilbert16.Insertion.First.Matrix
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {α : Type} {D : System α}
    {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : W.Inputs → E}
namespace Replica
variable (r : C.Replica h T f) (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
    {ι : Type} {l : Filter ι} (L : Floor l)
    {x : ι → W.Inputs} {t : ι → ℝ} (hx : Tendsto x l (W.ranges c)) (ht : Tendsto t l (𝓝 A.t))
include d w hb in
theorem core (n : ℕ) : Core ((C.upper W).ranges c) (r.value n) := by
  rw [← C.raised_ranges h]
  exact Core.of_coordinates fun a => (r.computed d w hb n a).core (C.inputs_core h d w hb)
public def horizontal (n : ℕ) (t : ℝ) (y : W.Inputs) := fderiv ℝ (r.value n ∘ (C.raisedAxis h).plane t) y
include d w hb hx ht in
theorem horizontal_error (hf : Core (W.ranges c) f) (M : ℝ) (k : ℕ) (hk : 0 < k) :
    ∃ b : ℝ, ∀ᶠ n in atTop, ∀ᶠ i in l, ∀ y ∈ W.region (x i) (L.r i ^ k),
      |pivot C.C (A.put (W.original y,t i))| ≤ M * L.r i →
        ‖r.horizontal n (t i) y - fderiv ℝ f (x i)‖ ≤ b * L.r i ^ k := by
  let U := fun i => W.region (x i) (L.r i ^ k)
  let V := fun i => U i ∩ {y | |pivot C.C (A.put (W.original y,t i))| ≤ M * L.r i}
  have hv : overFilter l V ≤ overFilter l U := by
    intro s hs
    exact over_iff.mpr ((over_iff.mp hs).mono fun _ h _ hy => h _ hy.1)
  have hm : ∀ᶠ j in overFilter l V, |pivot C.C (A.put (W.original j.2,t j.1))| ≤ M * (overFloor L V).r j :=
    over_iff.mpr (Eventually.of_forall fun _ _ h => h.2)
  have ha : Tendsto (fun i => L.r i ^ k) l (𝓝 0) := by
    simpa only [zero_pow hk.ne'] using L.zero.pow k
  have hs := W.region_reaches hx ha
  have he := (r.jets d w hb (overFloor L V) (hs.mono_left hv) (ht.comp (Reexpansion.base l V)) hm 1).symm
  obtain ⟨b,hb',hu⟩ := W.region_slope hx ha hf.diff.slope
  refine ⟨1+b,?_⟩
  filter_upwards [(at_depth (overFilter l V)).mp (he.2.2.2.value.error k)] with n he
  filter_upwards [over_iff.mp he,hu] with i he hu y hy ht'
  rw [add_mul,one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ f y) _).trans (add_le_add (he y ⟨hy,ht'⟩) ?_)
  exact (hu y hy).trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hy.1) hb')
end Replica
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Matrix
section -- module Hilbert16.Insertion.First.Horizontal
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {α : Type} {D : System α}
    {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : W.Inputs → E}
namespace Replica
variable (r : C.Replica h T f) (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
    {ι : Type} {l : Filter ι} (L : Floor l)
    {x : ι → W.Inputs} {t : ι → ℝ} (hx : Tendsto x l (W.ranges c)) (ht : Tendsto t l (𝓝 A.t))
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (q : E →L[ℝ] Z)
public def horizontalMatrix (n : ℕ) (t : ℝ) (z : W.Inputs) := W.original.prod (q.comp (r.horizontal n t z))
include d w hb hx ht in
theorem horizontal_control (hf : Core (W.ranges c) f) (M : ℝ)
    (hu : Controls L (fun i => W.original.prod (q.comp (fderiv ℝ f (x i))))
      (fun _ => ContinuousLinearMap.id ℝ W.Inputs)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ y : ι → W.Inputs,
      (∀ᶠ i in l, y i ∈ W.region (x i) (L.r i^k)) →
      (∀ᶠ i in l, |pivot C.C (A.put (W.original (y i),t i))| ≤ M * L.r i) →
      Controls L (fun i => r.horizontalMatrix q n (t i) (y i)) (fun _ => ContinuousLinearMap.id ℝ W.Inputs) := by
  obtain ⟨k,hk,hc⟩ := hu.perturb
  obtain ⟨b,he⟩ := r.horizontal_error d w hb L hx ht hf M k hk
  refine ⟨k,hk,?_⟩
  filter_upwards [he] with n he y hy hm
  apply hc _ (‖q‖ * |b|)
  filter_upwards [he,hy,hm,L.pos] with i hi hy hm hp v
  let D₁ := fderiv ℝ f (x i)
  let D₂ := r.horizontal n (t i) (y i)
  have hz : ‖q (D₁ v) - q (D₂ v)‖ ≤ (‖q‖ * |b|) * L.r i ^ k * ‖v‖ := by
    rw [← map_sub,← sub_apply]
    calc
      _ ≤ ‖q‖ * ‖(D₁-D₂) v‖ := q.le_opNorm _
      _ ≤ ‖q‖ * (‖D₁-D₂‖ * ‖v‖) := mul_le_mul_of_nonneg_left ((D₁-D₂).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖q‖ * ((|b| * L.r i ^ k) * ‖v‖) := by
        rw [norm_sub_rev]
        gcongr
        exact (hi _ hy hm).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      _ = _ := by ring
  change ‖(W.original v,q (D₁ v))‖ ≤ ‖(W.original v,q (D₂ v))‖ + _
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
    ((norm_le_norm_add_norm_sub' _ _).trans (add_le_add (le_max_right _ _) hz))
end Replica
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Horizontal
section -- module Hilbert16.Insertion.First.Inverse
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {α : Type} {D : System α}
    {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : W.Inputs → E}
namespace Replica
variable (r : C.Replica h T f) (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
    {ι : Type} {l : Filter ι} (L : Floor l)
    {x : ι → W.Inputs} {t : ι → ℝ} (hx : Tendsto x l (W.ranges c)) (ht : Tendsto t l (𝓝 A.t))
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (q : E →L[ℝ] Z)
public def jacobian (n : ℕ) (z : (C.upper W).Inputs) := (C.upper W).original.prod (q.comp (fderiv ℝ (r.value n) z))
include d w hb hx ht in
theorem horizontal_lift (n : ℕ) (ha : Controls L (fun i => r.horizontalMatrix q n (t i) (x i))
    (fun _ => ContinuousLinearMap.id ℝ W.Inputs)) :
    Controls L (fun i => r.jacobian q n (C.raise W (x i,t i)))
      (fun _ => ContinuousLinearMap.id ℝ (C.upper W).Inputs) := by
  let R := C.raisedAxis h
  let y := fun i => C.raise W (x i,t i)
  have hy : Tendsto y l ((C.upper W).ranges c) := by
    have hv := R.put_limit
    rw [C.rest_ranges h,C.raised_time,C.raised_ranges] at hv
    exact (hv.comp (hx.prodMk ht)).congr' (.of_forall fun i => C.raised_put h _)
  let u := fun i => q.comp (fderiv ℝ (r.value n) (y i))
  let v := fun i => q.comp (r.horizontal n (t i) (x i))
  have hc := r.core d w hb n
  have hs (z : W.Inputs × ℝ) : (C.upper W).original (turnEquiv R z) = turnEquiv A (W.original z.1,z.2) :=
    Prod.ext (DFunLike.congr_fun (C.same_project W) z.1.1) rfl
  have hu : L.Moderate u := (Floor.moderate_const q).product (hc.slope.moderate hy)
    (.of_forall fun _ => ContinuousLinearMap.opNorm_comp_le _ _)
  have he : ∀ᶠ i in l, ∀ a, u i (turnEquiv R (a,0)) = v i a := by
    filter_upwards [hy.eventually hc.analytic] with i hi z
    have hp : R.plane (t i) (x i) = y i := C.raised_put h _
    rw [← hp] at hi
    have hj := (hi.differentiableAt.hasFDerivAt.comp (x i) (R.plane_deriv _ _)).fderiv
    rw [hp] at hj
    exact congrArg q (DFunLike.congr_fun hj.symm z)
  exact Controls.augment (turnEquiv R) (turnEquiv A) (C.upper W).original W.original hs u v hu he ha
include d w hb hx ht in
theorem inverse (hf : Core (W.ranges c) f) (M : ℝ)
    (hu : Controls L (fun i => W.original.prod (q.comp (fderiv ℝ f (x i))))
      (fun _ => ContinuousLinearMap.id ℝ W.Inputs)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ y : ι → W.Inputs,
      (∀ᶠ i in l, ‖y i - x i‖ ≤ L.r i ^ k) →
      (∀ᶠ i in l, (W.original (y i)).1 = (W.original (x i)).1) →
      (∀ᶠ i in l, |pivot C.C (A.put (W.original (y i),t i))| ≤ M * L.r i) →
      Controls L (fun i => r.jacobian q n (C.raise W (y i,t i)))
        (fun _ => ContinuousLinearMap.id ℝ (C.upper W).Inputs) := by
  obtain ⟨k,hk,he⟩ := r.horizontal_control d w hb L hx ht q hf M hu
  refine ⟨k,hk,?_⟩
  filter_upwards [he] with n he y hy ho hm
  have hm' : ∀ᶠ i in l, y i ∈ W.region (x i) (L.r i^k) :=
    (hy.and ho).mono fun _ h => ⟨by rw [Metric.mem_closedBall,dist_eq_norm]; exact h.1,h.2⟩
  have ht' : Tendsto (fun i => L.r i ^ k) l (𝓝 0) := by
    simpa only [zero_pow hk.ne'] using L.zero.pow k
  exact r.horizontal_lift d w hb L (W.region_limit hx (squeeze_zero_norm' hy ht') ho) ht q n (he y hm' hm)
end Replica
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Inverse
section -- module Hilbert16.Insertion.First.Trials
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    (r : Trials v s t) {σ τ : ℕ → ℕ} {hσ : StrictMono σ} {N : HitFloor}
    (b : RowSplit s.E)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hτ : Tendsto τ atTop atTop) (hv : N.Visible (L.r ∘ τ)) (hu : v.Widths)
variable (hb : Core X.box.ranges X.graph.state) {M : ℝ}
include d w hτ hv hb
theorem Trials.control (hg : s.Regular b) (hσ : Tendsto σ atTop atTop)
    (hi : ∀ᶠ i in atTop, (v.address (B.box.atHit (τ i))).1 = X.box.x (σ i))
    (hm : ∀ᶠ i in atTop, |C.site.w (σ i)| ≤ M * N.r i) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ p : ℕ → v.W.Inputs,
      (∀ᶠ i in atTop, ‖p i - input v (τ i)‖ ≤ N.r i ^ k) →
      (∀ᶠ i in atTop, v.W.original (p i) = A.rest.atHit (σ i)) →
      Controls N (fun i => r.jacobian b.keep n (C.raise v.W (p i,A.z (σ i))))
        (fun _ => ContinuousLinearMap.id ℝ _) := by
  obtain ⟨k,hk,he⟩ := r.inverse d w hb N ((input_goes v).comp hτ) (A.z_limit.comp hσ) b.keep s.core M (hg.control hτ hv)
  refine ⟨k,hk,?_⟩
  filter_upwards [he] with n hn p hp he
  apply hn p hp
  · exact (he.and hi).mono fun _ h => (congrArg Prod.fst h.1).trans h.2.symm
  filter_upwards [he,hm] with i he hm
  rw [he,comp_apply,show A.put (A.rest.atHit (σ i),A.z (σ i)) = X.box.atHit (σ i) from Prod.ext rfl (A.read_coords _),
    read_pivot]
  exact hm
theorem Trials.placed_control (hσ : StrictMono σ) (hg : s.Square (D := A.rest) v.W.original)
    (hi : ∀ᶠ i in atTop, v.address (B.box.atHit (τ i)) = A.rest.atHit (σ i))
    (hm : ∀ᶠ i in atTop, |C.site.w (σ i)| ≤ M * N.r i) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ j ≥ k, ∀ P : Placement r hσ τ N n j,
      Controls N (r.jacobian (ContinuousLinearMap.id ℝ _) n ∘ P.position)
        (fun _ => ContinuousLinearMap.id ℝ _) := by
  obtain ⟨k,_,he⟩ := r.control (.all _) d w hτ hv hb (View.Surface.Regular.all s hg)
    hσ.tendsto_atTop (hi.mono fun _ h => congrArg Prod.fst h) hm
  refine ⟨k,?_⟩
  filter_upwards [he] with n hn j hj P
  exact hn P.p ((P.location.and N.valid).mono fun _ h =>
    h.1.trans (pow_le_pow_of_le_one h.2.1.le h.2.2 hj)) P.original
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Trials
section -- module Hilbert16.Insertion.First.Replayed
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)
namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)
namespace Return
variable {P} (S : P.Return)
variable {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type} {l : Filter ι} {U : Floor l} {z : ι → V} {τ : ι → ℕ}
    (hτ : Tendsto τ l atTop) {g : V → S.Y.points} {b : (C.upper W).Inputs → E}
    (q : E →L[ℝ] H)
include hτ in
theorem project_control {p : ι → S.Y.points} (hp : p =ᶠ[l] S.Y.box.atHit ∘ τ)
    (hv : U.Visible (S.width ∘ p)) :
    Controls U (fderiv ℝ S.p ∘ p) (fun _ => ContinuousLinearMap.id ℝ S.Y.points) := by
  have hw := (S.controls S.floor.visible_r).pull hτ
  have h' := (hw.transfer (hv.congr (hp.fun_comp S.width))).congr (hp.symm.fun_comp (fderiv ℝ S.project)) .rfl
  exact Controls.post_equiv P.read h'
    (((S.Y.box.hits.comp hτ).congr' hp.symm).eventually S.affine.slope.diff)
public abbrev index := P.τ ∘ S.τ
theorem index_inc : StrictMono S.index := P.inc.comp S.inc
include hτ in
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem project_anchor (hp : g ∘ z =ᶠ[l] S.Y.box.atHit ∘ τ) : S.p ∘ g ∘ z =ᶠ[l] x ∘ S.index ∘ τ :=
  (hp.fun_comp S.p).trans (hτ.eventually S.anchor)
public abbrev original := (C.upper W).original ∘ S.p
include hτ in
theorem replay_control {N : HitFloor}
    (hp : g ∘ z =ᶠ[l] S.Y.box.atHit ∘ τ) (hg : ∀ᶠ i in l, DifferentiableAt ℝ g (z i))
    (hv : U.Visible (S.width ∘ g ∘ z)) (hw : U.Visible (N.r ∘ S.index ∘ τ))
    (hb : Core ((C.upper W).ranges c) b)
    (hc : Controls N (fun i => (C.upper W).original.prod (q.comp (fderiv ℝ b (x i))))
      (fun _ => ContinuousLinearMap.id ℝ _))
    (hz : ∀ᶠ i in l, q ∘ b ∘ S.p ∘ g =ᶠ[𝓝 (z i)] 0) :
    Controls U (fderiv ℝ (S.original ∘ g) ∘ z) (fderiv ℝ g ∘ z) := by
  have ht := (S.Y.box.hits.comp hτ).congr' hp.symm
  have hd : ∀ᶠ i in l, DifferentiableAt ℝ S.p (g (z i)) := ht.eventually S.presence.slope.diff
  have hj := (S.arrives.comp ht).eventually hb.slope.diff
  have he := S.project_anchor hτ hp
  have ha : Controls U (fun i => (C.upper W).original.prod (q.comp (fderiv ℝ b (S.p (g (z i))))))
      (fun _ => ContinuousLinearMap.id ℝ _) := by
    apply ((hc.pull (S.index_inc.tendsto_atTop.comp hτ)).transfer hw).congr _ .rfl
    exact he.symm.fun_comp fun t => (C.upper W).original.prod (q.comp (fderiv ℝ b t))
  have hk : ∀ᶠ i in l, DifferentiableAt ℝ (S.p ∘ g) (z i) :=
    (hd.and hg).mono fun _ h => h.1.comp _ h.2
  have hu := Controls.section_zero (C.upper W).original q hk hj hz ha
  exact hu.backward hg hd (S.project_control hτ hp hv)
end Return
end Start
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Replayed
section -- module Hilbert16.Insertion.First.Narrow
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}
variable {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type} {r : Filter ι} {L : Floor r} {x : ι → V}
    {a : V → E} {b : E → H} {c : V → Z} {J : ι → V →L[ℝ] Z}
theorem Controls.affine_inverse {b : E →L[ℝ] V} {w : V} (h : Controls L J (fderiv ℝ a ∘ x))
    (ha : ∀ᶠ i in r, DifferentiableAt ℝ a (x i)) (he : ∀ᶠ i in r, b ∘ a =ᶠ[𝓝 (x i)] fun z => z+w) :
    Controls L J (fun _ => ContinuousLinearMap.id ℝ V) := by
  refine (h.linear b).congr .rfl ?_
  filter_upwards [ha,he] with i hi he
  exact ((b.hasFDerivAt.comp _ hi.hasFDerivAt).congr_of_eventuallyEq he.symm).unique ((hasFDerivAt_id _).add_const w)
end Hilbert16.Insertion
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)
namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)
namespace Return
variable {P} (S : P.Return)
variable {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type} {l : Filter ι} {U : Floor l} {z : ι → V} {τ : ι → ℕ}
    (hτ : Tendsto τ l atTop) {g : V → S.Y.points} {b : (C.upper W).Inputs → E}
    (q : E →L[ℝ] H)
variable (r : RowSplit E) {u : ℕ → r.Extra} (T : AddParams S.Y.graph S.Y.good u)
    {p : V → T.box.X × T.box.Y}
include hτ
set_option maxHeartbeats 700000 in
theorem narrow_control [CompleteSpace E] {N : HitFloor}
    (hp : p ∘ z =ᶠ[l] T.box.atHit ∘ τ) (hg : ∀ᶠ i in l, DifferentiableAt ℝ p (z i))
    (hv : U.Visible (S.width ∘ T.old ∘ p ∘ z)) (hw : U.Visible (N.r ∘ S.index ∘ τ))
    (hb : Core ((C.upper W).ranges c) b)
    (hc : Controls N (fun i => (C.upper W).original.prod (r.keep.comp (fderiv ℝ b (x i))))
      (fun _ => ContinuousLinearMap.id ℝ _))
    (hz : ∀ᶠ i in l, r.keep ∘ b ∘ S.p ∘ T.old ∘ p =ᶠ[𝓝 (z i)] 0)
    (k : ℕ) (he : ∀ᶠ i in l, r.omitRow ∘ b ∘ S.p ∘ T.old ∘ p =ᶠ[𝓝 (z i)]
      fun t => S.width (T.old (p t)) ^ k • T.control (p t)) :
    Controls U (fderiv ℝ (S.original ∘ T.old ∘ p) ∘ z) (fderiv ℝ p ∘ z) := by
  have ht := (T.box.hits.comp hτ).congr' hp.symm
  have hi : T.old ∘ p ∘ z =ᶠ[l] S.Y.box.atHit ∘ τ :=
    (hp.fun_comp T.old).trans (.of_forall fun _ => T.hit _)
  have hd : ∀ᶠ i in l,DifferentiableAt ℝ (T.old ∘ p) (z i) :=
    hg.mono fun _ h => T.old.differentiableAt.comp _ h
  have hj := S.replay_control (g := T.old ∘ p) hτ r.keep hi hd hv hw hb hc hz
  have hr : Core S.Y.box.ranges (r.omitRow ∘ b ∘ S.p) := (S.presence.along S.arrives hb).map r.omitRow
  exact T.rescaled k ht hg S.roots.core hr hv he hj
end Return
end Start
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Narrow
end
namespace H16_SM
open scoped Classical Topology
public def m18 : Prop := type_of% @Hilbert16.Insertion.Vertex.Centre.Start.Return.index_inc
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m18
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → H16_SM.m8 → H16_SM.m9 → H16_SM.m10 → H16_SM.m11 → H16_SM.m12 → H16_SM.m13 → H16_SM.m14 → H16_SM.m15 → H16_SM.m16 → H16_SM.m17 → H16_SM.m18 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 => h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
