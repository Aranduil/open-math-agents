import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[18] wrapped on R_A. -/
section
variable [_ca : H16CutA]
section
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Elimination
@[simp] private theorem axial_zero : ∀ {E : Type} [inst : AddCommGroup E] [inst_1 : Module Real E] (f : E → Real) (v b : E),Eq (axial f (0 : Nat) v b) (f b) := @H16CutA.t141 _ca
private theorem mass_rescale : ∀ (m : Nat) (c : Nat → Real) (s : Real),Eq (mass m (quotients m c s)) (HDiv.hDiv (mass m c) (HPow.hPow s (HMul.hMul (2 : Nat) (Nat.factorial m)))) := @H16CutA.t146 _ca
private theorem member_le_mass : ∀ {m j : Nat} {c : Nat → Real},LT.lt j (HSub.hSub m (1 : Nat)) → LE.le (HPow.hPow (abs (c j)) (power m j)) (mass m c) := @H16CutA.t147 _ca
@[simp] private theorem vertical_zero : ∀ {P : Type} (f : Prod P Real → Real),Eq (vertical f (0 : Nat)) f := @H16CutA.t150 _ca
end Hilbert16.Elimination
namespace Hilbert16.Elimination.Box
private theorem ranges_le_nearby : ∀ (B : Elimination.Box),LE.le (ranges B) (nearby B) := @H16CutA.t50 _ca
private theorem stable_of_limit : ∀ {B : Elimination.Box} {F : Scalar B} {c : Real},Filter.Tendsto F (ranges B) (nhds c) → Ne c (0 : Real) → Stable B F := @H16CutA.t53 _ca
end Hilbert16.Elimination.Box
namespace Hilbert16.Elimination.Box.Axis
private theorem dim : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B),Eq (HAdd.hAdd (Elimination.Box.dim (rest A)) (1 : Nat)) (Elimination.Box.dim B) := @H16CutA.t32 _ca
private theorem put_limit : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B),Filter.Tendsto (put A) (SProd.sprod (Elimination.Box.ranges (rest A)) (nhds (t A))) (Elimination.Box.ranges B) := @H16CutA.t33 _ca
private theorem vertical_limit : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B) {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real},Elimination.Box.Limits B F g → ∀ (k : Nat),Filter.Tendsto (Elimination.vertical (field A F) k) (SProd.sprod (Elimination.Box.ranges (rest A)) (nhds (t A))) (nhds (Elimination.jet (profile A g) (t A) k)) := @H16CutA.t34 _ca
end Hilbert16.Elimination.Box.Axis
namespace Hilbert16.Elimination.Box.Axis.CentreImage
private theorem boundedLift : ∀ {B D : Elimination.Box} {F : Elimination.Box.Scalar B} {A : Elimination.Box.Axis B} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} (R : Elimination.Box.Axis.CentreImage C D),Elimination.Box.Axis.Transverse C → Nonempty (BoundedLift R) := @H16CutA.t21 _ca
end Hilbert16.Elimination.Box.Axis.CentreImage
namespace Hilbert16.Elimination.Box.Axis.Order
private theorem contacts : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real} {A : Elimination.Box.Axis B} {m : Nat},Elimination.Box.Axis.Order A g m → Elimination.Box.Limits B F g → LE.le (2 : Nat) m → Nonempty (Elimination.Box.Axis.Contacts A F m) := @H16CutA.t24 _ca
private theorem data : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real} {A : Elimination.Box.Axis B} {m : Nat},Elimination.Box.Axis.Order A g m → Elimination.Box.Limits B F g → And (Ne (Elimination.jet (Elimination.Box.Axis.profile A g) (Elimination.Box.Axis.t A) m) (0 : Real)) (∀ (k : Nat),LT.lt k m → Filter.Tendsto (Elimination.vertical (Elimination.Box.Axis.field A F) k) (SProd.sprod (Elimination.Box.ranges (Elimination.Box.Axis.rest A)) (nhds (Elimination.Box.Axis.t A))) (nhds (0 : Real))) := @H16CutA.t25 _ca
end Hilbert16.Elimination.Box.Axis.Order
namespace Hilbert16.Elimination.Box.Axis.Transverse
private theorem visible : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {A : Elimination.Box.Axis B} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} (h : Elimination.Box.Axis.Transverse C),Elimination.Floor.Visible (floor h) (comp (Elimination.Contact.H C) (Elimination.Box.atHit (Elimination.Box.Axis.rest A))) := @H16CutA.t28 _ca
end Hilbert16.Elimination.Box.Axis.Transverse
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
end Hilbert16.Elimination.Centre
namespace Hilbert16.Elimination.Chart
private theorem monomial_of_stable : ∀ {B : Elimination.Chart} {F : Scalar B},Elimination.Box.Stable (box B) F → Monomial B F := @H16CutA.t70 _ca
end Hilbert16.Elimination.Chart
namespace Hilbert16.Elimination.Chart.Monomial
private theorem congr : ∀ {B : Elimination.Chart} {F G : Elimination.Chart.Scalar B},Elimination.Chart.Monomial B F → Filter.EventuallyEq (Elimination.Box.slices (Elimination.Chart.box B)) (comp F (Elimination.Box.slice (Elimination.Chart.box B))) (comp G (Elimination.Box.slice (Elimination.Chart.box B))) → Elimination.Chart.Monomial B G := @H16CutA.t63 _ca
private theorem mul : ∀ {B : Elimination.Chart} {F G : Elimination.Chart.Scalar B},Elimination.Chart.Monomial B F → Elimination.Chart.Monomial B G → Elimination.Chart.Monomial B (HMul.hMul F G) := @H16CutA.t64 _ca
private theorem pow : ∀ {B : Elimination.Chart} {F : Elimination.Chart.Scalar B},Elimination.Chart.Monomial B F → ∀ (k : Nat),Elimination.Chart.Monomial B (HPow.hPow F k) := @H16CutA.t65 _ca
end Hilbert16.Elimination.Chart.Monomial
namespace Hilbert16.Elimination.Floor
private theorem moderate_const : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] (c : E),Moderate D fun (x : ι) => c := @H16CutA.t103 _ca
private theorem moderate_of_bounded : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {B : Real},Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (f i)) B) l → Moderate D f := @H16CutA.t104 _ca
private theorem moderate_of_limit : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {v : E},Filter.Tendsto f l (nhds v) → Moderate D f := @H16CutA.t105 _ca
private theorem visible_of_limit : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {v : E},Filter.Tendsto f l (nhds v) → Ne v (0 : E) → Visible D f := @H16CutA.t108 _ca
private theorem visible_r : ∀ {ι : Type} {l : Filter ι} (D : Elimination.Floor l),Visible D (r D) := @H16CutA.t109 _ca
end Hilbert16.Elimination.Floor
namespace Hilbert16.Elimination.Floor.Moderate
private theorem add : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D g → Elimination.Floor.Moderate D fun (i : ι) => HAdd.hAdd (f i) (g i) := @H16CutA.t76 _ca
private theorem apply : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} [inst_2 : NormedSpace Real E] [inst_3 : NormedSpace Real F] {A : ι → ContinuousLinearMap (RingHom.id Real) E F},Elimination.Floor.Moderate D A → Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D fun (i : ι) => DFunLike.coe (A i) (f i) := @H16CutA.t77 _ca
private theorem congr : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Moderate D f → Filter.EventuallyEq l f g → Elimination.Floor.Moderate D g := @H16CutA.t78 _ca
private theorem prodMk : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {g : ι → F},Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D g → Elimination.Floor.Moderate D fun (i : ι) => (Prod.mk (f i) (g i)) := @H16CutA.t81 _ca
private theorem transfer : ∀ {ι : Type} {l : Filter ι} {D L : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E},Elimination.Floor.Moderate L f → Elimination.Floor.Visible D (Elimination.Floor.r L) → Elimination.Floor.Moderate D f := @H16CutA.t83 _ca
end Hilbert16.Elimination.Floor.Moderate
namespace Hilbert16.Elimination.Floor.Negligible
private theorem congr : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Negligible D f → Filter.EventuallyEq l f g → Elimination.Floor.Negligible D g := @H16CutA.t84 _ca
private theorem div : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f g : ι → Real},Elimination.Floor.Negligible D f → Elimination.Floor.Visible D g → Elimination.Floor.Negligible D fun (i : ι) => HDiv.hDiv (f i) (g i) := @H16CutA.t85 _ca
private theorem factor : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v w : ι → Real},Elimination.Floor.Negligible D u → Elimination.Floor.Visible D v → Filter.Eventually (fun (i : ι) => Eq (u i) (HMul.hMul (v i) (w i))) l → Elimination.Floor.Negligible D w := @H16CutA.t86 _ca
private theorem pull : ∀ {ι : Type} {κ : Type} {l : Filter ι} {k : Filter κ} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {s : κ → ι},Elimination.Floor.Negligible D f → ∀ (hs : Filter.Tendsto s k l),Elimination.Floor.Negligible (Elimination.Floor.pull D hs) (comp f s) := @H16CutA.t89 _ca
private theorem zero : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Negligible D f → Filter.Tendsto f l (nhds (0 : Real)) := @H16CutA.t90 _ca
end Hilbert16.Elimination.Floor.Negligible
namespace Hilbert16.Elimination.Floor.Visible
private theorem congr : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Visible D f → Filter.EventuallyEq l f g → Elimination.Floor.Visible D g := @H16CutA.t91 _ca
private theorem factor : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v w : ι → Real},Elimination.Floor.Visible D u → Elimination.Floor.Moderate D v → Filter.Eventually (fun (i : ι) => Eq (u i) (HMul.hMul (v i) (w i))) l → Elimination.Floor.Visible D w := @H16CutA.t92 _ca
private theorem inverse : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Visible D f → Elimination.Floor.Moderate D fun (i : ι) => Inv.inv (f i) := @H16CutA.t93 _ca
private theorem mul : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v : ι → Real},Elimination.Floor.Visible D u → Elimination.Floor.Visible D v → Elimination.Floor.Visible D fun (i : ι) => HMul.hMul (u i) (v i) := @H16CutA.t94 _ca
private theorem nonzero : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E},Elimination.Floor.Visible D f → Filter.Eventually (fun (i : ι) => Ne (f i) (0 : E)) l := @H16CutA.t95 _ca
private theorem not_negligible : ∀ {ι : Type} {l : Filter ι} {E : Type} [inst : NormedAddCommGroup E] {D : Elimination.Floor l} {f : ι → E} [Filter.NeBot l],Elimination.Floor.Visible D f → Not (Elimination.Floor.Negligible D f) := @H16CutA.t96 _ca
private theorem of_pow : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u : ι → Real} {n : Nat},(Elimination.Floor.Visible D fun (i : ι) => HPow.hPow (u i) n) → LT.lt (0 : Nat) n → Filter.Tendsto u l (nhds (0 : Real)) → Elimination.Floor.Visible D u := @H16CutA.t98 _ca
private theorem of_ratio : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v : ι → Real},Elimination.Floor.Visible D v → ∀ {c : Real},Filter.Tendsto (fun (i : ι) => HDiv.hDiv (u i) (v i)) l (nhds c) → Ne c (0 : Real) → Elimination.Floor.Visible D u := @H16CutA.t99 _ca
private theorem pow : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Visible D f → ∀ (k : Nat),Elimination.Floor.Visible D fun (i : ι) => HPow.hPow (f i) k := @H16CutA.t100 _ca
private theorem pull : ∀ {ι : Type} {κ : Type} {l : Filter ι} {k : Filter κ} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {s : κ → ι},Elimination.Floor.Visible D f → ∀ (hs : Filter.Tendsto s k l),Elimination.Floor.Visible (Elimination.Floor.pull D hs) (comp f s) := @H16CutA.t101 _ca
private theorem transfer : ∀ {ι : Type} {l : Filter ι} {D L : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E},Elimination.Floor.Visible L f → Elimination.Floor.Visible D (Elimination.Floor.r L) → Elimination.Floor.Visible D f := @H16CutA.t102 _ca
end Hilbert16.Elimination.Floor.Visible
namespace Hilbert16.Elimination.Scales
private theorem regular_const : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) (c : Real),Regular D fun (x : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => c := @H16CutA.t133 _ca
private theorem regular_ordinary : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) {f : Elimination.Box.Y B → Real},AnalyticAt Real f (Elimination.Box.b B) → Regular D fun (q : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => f (Prod.snd q) := @H16CutA.t135 _ca
private theorem same : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) (a : Flags.Exponent n) (F : Elimination.Box.Scalar B),Elimination.Box.SameZeros B F (normalize D a F) := @H16CutA.t136 _ca
end Hilbert16.Elimination.Scales
namespace Hilbert16.Elimination.Scales.Differentiated
private theorem bounded : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B},Elimination.Scales.Differentiated W F → Elimination.Box.BoundedValues B F → Exists fun (g : Elimination.Box.Y B → Real) => And (Elimination.Box.Converges B F g) (Elimination.Box.Limits B F g) := @H16CutA.t115 _ca
private theorem limits : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B},Elimination.Scales.Differentiated W F → ∀ {g : Elimination.Box.Y B → Real},AnalyticAt Real g (Elimination.Box.b B) → Elimination.Box.Converges B F g → Elimination.Box.Limits B F g := @H16CutA.t116 _ca
end Hilbert16.Elimination.Scales.Differentiated
namespace Hilbert16.Elimination.Scales.Regular
private theorem smul : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f : Elimination.Box.Scalar B},Elimination.Scales.Regular D f → ∀ (c : Real),Elimination.Scales.Regular D (HSMul.hSMul c f) := @H16CutA.t124 _ca
end Hilbert16.Elimination.Scales.Regular
namespace Hilbert16.JetPoly
private theorem quad : ∀ {E Z A B : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : FiniteDimensional Real E] [inst_3 : NormedAddCommGroup Z] [inst_4 : NormedSpace Real Z] [inst_5 : FiniteDimensional Real Z] [inst_6 : NormedAddCommGroup A] [inst_7 : NormedSpace Real A] [inst_8 : FiniteDimensional Real A] [inst_9 : NormedAddCommGroup B] [inst_10 : NormedSpace Real B] [inst_11 : FiniteDimensional Real B] {h : E → Z} {π : ContinuousLinearMap (RingHom.id Real) A E} {f : A → B},JetPoly h π f → JetPoly h π fun (z : A) => Domain.quad (f z) := @H16CutA.t436 _ca
end Hilbert16.JetPoly
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
end
section -- module Hilbert16.Insertion.ProgramScale
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
  (S : X.Centre F A m)
public structure Scale where
  Y : Vertex K
  R : Axis.Calibrated S.C Y.box
  range : R.Range
  E : Y.box.Axis
  reference : R.ReferenceComparison E
  bounded : Y.box.BoundedValues R.field
  normal : R.field ∈ K.algebra Y.chart
  compatible : X.chart.Compatible Y.chart range.change
  record : ∀ L : HitFloor, L.Visible S.site.mass ∨ L.Visible (X.chart.values F) →
    K.conditioned.records.holds X.chart Y.chart range.change L ∧
      Program K X L {F} Y {R.field} R.σ R.project
  mono : Y.chart.Monomial R.width
  small : Tendsto (Y.chart.values R.width) atTop (𝓝 0)
  mass : ∃ c : ℝ, 0 < c ∧ Tendsto (fun i => S.site.mass (R.σ i) / R.width (Y.box.atHit i)^(2*m.factorial))
    atTop (𝓝 c)
namespace Scale
variable {S} (T : S.Scale)
public abbrev data : K.conditioned.Rescaling S.site where
  D := T.Y.chart
  R := T.R
  range := T.range
  E := T.E
  reference := T.reference
  bounded := T.bounded
  expanded := (GraphRules.Signed.intro T.Y.graph T.Y.good T.normal).differentiated
  normal := GraphRules.Signed.intro T.Y.graph T.Y.good T.normal
  compatible := T.compatible
  record L h := (T.record L (.inl h)).1
  monomial := T.mono
  small := T.small
  mass := T.mass
  recordField L h := (T.record L (.inr h)).1
public def extend (U : T.Y.Result T.R.field) : X.Result F :=
  Result.extend T.range.change ⟨T.compatible,T.data.recordField⟩ (T.mono.pow m) T.data.moderate
    (Axis.Calibrated.factor T.mono) (fun L h => (T.record L (.inr h)).2) U
end Scale
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.ProgramScale
section -- module Hilbert16.Insertion.First.Finish
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)
public structure Finish (_C : X.Centre F A m) (Y : Vertex K) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  map : Y.points → X.points
  first : Y.box.X →L[ℝ] X.box.X
  free : ∀ z, (map z).1 = first z.1
  rank_eq : rank Y.box = rank X.box
  width : Y.box.Scalar
  pos : ∀ z, 0 < width z
  small : Tendsto width Y.box.ranges (𝓝 0)
  joint : JointFactor Y.chart width
  roots : BoundedRoots Y.box.ranges width
  floor : HitFloor
  program : Program K X floor {F} Y {F ∘ map,width} σ map
  visible : (floor.pull inc.tendsto_atTop).Visible (width ∘ Y.box.atHit)
  controls : Controls (floor.pull inc.tendsto_atTop) (fderiv ℝ map ∘ Y.box.atHit)
    (fun _ => ContinuousLinearMap.id ℝ Y.points)
namespace Finish
variable {C Y} (T : C.Finish Y) {L : HitFloor}
public structure Record (L : HitFloor) : Prop where
  program : Program K X L {F} Y {F ∘ T.map,T.width} T.σ T.map
  visible : (L.pull T.inc.tendsto_atTop).Visible (T.width ∘ Y.box.atHit)
  controls : Controls (L.pull T.inc.tendsto_atTop) (fderiv ℝ T.map ∘ Y.box.atHit)
    (fun _ => ContinuousLinearMap.id ℝ Y.points)
theorem record (h : L.Visible T.floor.r) : T.Record L :=
  ⟨T.program.transfer h,T.visible.transfer (h.pull T.inc.tendsto_atTop),T.controls.transfer (h.pull T.inc.tendsto_atTop)⟩
theorem hits : ∀ᶠ i in atTop, T.map (Y.box.atHit i) = X.box.atHit (T.σ i) := T.program.reads.hits
theorem goes : Tendsto T.map Y.box.ranges X.box.ranges := T.program.reads.goes
theorem smooth : ∀ᶠ z in Y.box.ranges, AnalyticAt ℝ T.map z := T.program.path.choose.smooth
theorem affine (d : K.Differential) (w : K.WidthRules) (a : K.Parameters) : AffineCore Y.box.ranges T.map :=
  .projection d w (T.program.pull w a) T.goes T.first T.free
theorem regular : ∀ᶠ i in atTop, Bijective (fderiv ℝ T.map (Y.box.atHit i)) := by
  filter_upwards [T.controls.injective] with i hi
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank T.rank_eq
    (f := (fderiv ℝ T.map (Y.box.atHit i)).toLinearMap)).mp hi⟩
theorem onto : Surjective T.first := by
  obtain ⟨i,hi,hj⟩ := (T.regular.and (Y.box.hits.eventually T.smooth)).exists
  let g := ContinuousLinearMap.fst ℝ X.box.X X.box.Y
  let f := T.first.comp (ContinuousLinearMap.fst ℝ Y.box.X Y.box.Y)
  have he : g ∘ T.map = f := funext T.free
  have hh := (g.hasFDerivAt.comp _ hj.differentiableAt.hasFDerivAt).fderiv
  rw [he,f.fderiv] at hh
  intro v
  obtain ⟨z,hz⟩ := hi.2 (v,0)
  exact ⟨z.1,(congrArg (fun M : Y.points →L[ℝ] X.box.X => M z) hh).trans (congrArg g hz)⟩
include T in
theorem dimension : Y.box.dim ≤ X.box.dim := by
  have ht := T.first.toLinearMap.finrank_le_finrank_of_surjective T.onto
  have h := T.rank_eq
  simp only [rank,Module.finrank_prod] at h
  change Module.finrank ℝ Y.box.Y ≤ Module.finrank ℝ X.box.Y
  omega
theorem unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 (Y.box.atHit i), T.map z = T.map (Y.box.atHit i) → z = Y.box.atHit i := by
  filter_upwards [T.regular,Y.box.hits.eventually T.smooth] with i hi hj
  let p := Y.box.atHit i
  let e := (LinearEquiv.ofBijective (fderiv ℝ T.map p).toLinearMap hi).toContinuousLinearEquiv
  have h : HasStrictFDerivAt T.map (e : Y.points →L[ℝ] X.points) p := hj.hasStrictFDerivAt
  filter_upwards [h.eventually_left_inverse] with z hz he
  rw [he,h.localInverse_apply_image] at hz
  exact hz.symm
end Finish
end Vertex.Centre
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Finish
section -- module Hilbert16.Insertion.First.Calibrate
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}
theorem AffineCore.comp [CompleteSpace E] [CompleteSpace H] (h : AffineCore q g)
    (hf : AffineCore l f) (ht : Tendsto f l q) : AffineCore l (g ∘ f) := by
  obtain ⟨J,u,hu,rfl⟩ := h
  obtain ⟨M,b,hb,he⟩ := hf.post J
  refine ⟨M,_,hb.add (hf.along ht hu),funext fun z => ?_⟩
  change (J ∘ f) z + u (f z) = M z + (b z + u (f z))
  rw [he,add_assoc]
namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)
namespace Finish
variable {C Y} (T : C.Finish Y) {L : HitFloor}
public abbrev forward := changePivot C.C ∘ T.map
theorem forward_hits : ∀ᶠ i in atTop, T.forward (Y.box.atHit i) = (A.rest.atHit (T.σ i),A.w F m (T.σ i)) := by
  filter_upwards [T.hits] with i hi
  rw [forward,comp_apply,hi,changePivot,read_pivot]
  rfl
theorem forward_goes : Tendsto T.forward Y.box.ranges (A.rest.ranges ×ˢ 𝓝 0) :=
  (change_goes C.C).comp T.goes
variable (d : K.Differential) (w : K.WidthRules)
include d w
theorem forward_affine (a : K.Parameters) : AffineCore Y.box.ranges T.forward :=
  AffineCore.comp (change_formula C.C (C.pivot_core d w)) (T.affine d w a) T.goes
theorem recover : realize C.C ∘ T.forward =ᶠ[Y.box.nearby] T.map :=
  (T.program.reads.nearby.eventually (change_recover C.C (C.pivot_core d w))).mono fun _ hz => hz.2
public def calibrated : Axis.Calibrated C.C Y.box where
  σ := T.σ
  inc := T.inc
  forward := T.forward
  width := T.width
  hit := T.forward_hits
  continuous := by
    have hc : AffineCore X.box.ranges (changePivot C.C) := change_formula C.C (C.pivot_core d w)
    exact (Y.box.hits.eventually ((T.goes.eventually hc.analytic).and T.smooth)).mono
      fun _ hz => (hz.1.comp hz.2).continuousAt
  unit := Eventually.of_forall fun _ => Eventually.of_forall fun z => (T.pos z).ne'
  unique := by
    filter_upwards [T.unique,Y.box.hits.eventually (eventually_bind.mp (T.recover d w))] with i hi he
    filter_upwards [hi,he] with z hz hu hv
    exact hz (hu.symm.trans ((congrArg (realize C.C) hv).trans he.self_of_nhds))
theorem same : (T.calibrated d w).project =ᶠ[Y.box.nearby] T.map := T.recover d w
theorem range : (T.calibrated d w).Range := by
  have h := T.forward_goes.comp (Y.box.slice_limit Y.box.b)
  refine ⟨T.dimension,?_,tendsto_snd.comp (tendsto_fst.comp h),tendsto_snd.comp h⟩
  filter_upwards [(show Tendsto Prod.fst Y.box.slices atTop from tendsto_fst).eventually T.hits] with u hu
  change (T.map (Y.box.slice u)).1 = X.box.x (T.σ u.1)
  exact (T.free _).trans ((T.free (Y.box.atHit u.1)).symm.trans (congrArg Prod.fst hu))
end Finish
end Vertex.Centre
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Calibrate
section -- module Hilbert16.Insertion.First.Complete
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)
namespace Finish
variable {C Y} (T : C.Finish Y) {L : HitFloor}
variable (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
theorem compatible : X.chart.Compatible Y.chart (T.range d w).change :=
  fun b => ((T.program.germ (T.same d w).symm).reads.joint b).monomial
include a in
theorem conditioned (h : T.Record L) : Conditioned (T.range d w).change L := by
  have he : ∀ᶠ z in Y.box.ranges,(T.calibrated d w).project =ᶠ[𝓝 z] T.map := eventually_bind.mp (T.same d w)
  have hp := h.program.germ (T.same d w).symm
  refine ⟨T.rank_eq,hp.reads.goes,⟨T.first,T.free⟩,hp.path.choose.smooth,(T.affine d w a).slope.germ he,?_⟩
  exact h.controls.congr ((Y.box.hits.eventually he).mono fun _ hz => hz.fderiv_eq.symm) .rfl
include a in
theorem holds (h : T.Record L) : K.conditioned.records.holds X.chart Y.chart (T.range d w).change L :=
  ⟨T.conditioned d w a h,fun {f} hf =>
    .intro Y.graph Y.good ((h.program.germ (T.same d w).symm).pull w a f hf.mem)⟩
theorem program_rescale (h : T.Record L) :
    Program K X L {F} Y {(T.calibrated d w).field} T.σ (T.calibrated d w).project := by
  let R := L.pull T.inc.tendsto_atTop
  let U : Y.fields := {F ∘ T.map,T.width}
  have hv : Divisor Y.chart R T.width := ⟨T.joint,h.visible,Eventually.of_forall fun z => (T.pos z).ne'⟩
  have hw : Calculated Y.chart R U T.width := .input (Or.inr rfl)
  have hf : Calculated Y.chart R U (F ∘ T.map) := .input (Or.inl rfl)
  have he := (hf.germ ((T.same d w).symm.fun_comp F)).mul ((hw.inv hv).pow m)
  have hk : Calculated Y.chart R U (T.calibrated d w).field := he.germ (Eventually.of_forall fun z => by
    change F ((T.calibrated d w).project z) * (T.width z)⁻¹^m = F ((T.calibrated d w).project z) / T.width z^m
    rw [inv_pow,div_eq_mul_inv])
  exact (h.program.after T.inc (V := {(T.calibrated d w).field}) (by rintro _ rfl; exact hk)).germ (T.same d w).symm
include a in
theorem signed : K.Signed Y.chart (T.calibrated d w).field := by
  have hp := T.program_rescale d w (T.record T.floor.visible_r)
  have hs : X.available {F} := by rintro _ rfl; exact C.field
  exact .intro Y.graph Y.good (hp.available d w a hs _ rfl)
end Finish
end Vertex.Centre
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Complete
section -- module Hilbert16.Insertion.First.Profile
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)
include C in
theorem field_core (d : K.Differential) (w : K.WidthRules) : Core X.box.ranges F := by
  have ht := A.jets_limit (C.C.low 0 (by have := C.C.order; omega))
  apply d.core w (.intro X.graph X.good C.field) (Box.bounded_of_limit (c := 0) ?_)
  exact ht.congr' (Eventually.of_forall fun p => by simp [Scales.jet])
namespace Finish
variable {C Y} (T : C.Finish Y) {L : HitFloor}
variable (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
variable {E : Y.box.Axis} {c : ℝ}
public abbrev size (i : ℕ) := T.width (Y.box.atHit i)
public abbrev mass (i : ℕ) := C.site.mass (T.σ i) / T.size i^(2*m.factorial)
public def scale : HitFloor := ⟨T.size,Eventually.of_forall fun _ => T.pos _,T.small.comp Y.box.hits⟩
public abbrev ratio : Y.box.Scalar := (pivot C.C ∘ T.map) / T.width
public abbrev absCoeff (j : ℕ) (z : Y.points) := C.C.coeff (A.unpack (T.map z)).1 j / T.width z^(m-j)
theorem mass_eq : JetTest.mass (D := Y.chart) (T.calibrated d w) =ᶠ[atTop] T.mass := by
  filter_upwards [T.forward_hits] with i hi
  change C.C.H (T.forward _).1 / _ = _
  rw [hi]
  rfl
include a in
theorem quantitative (h : JetTest.Rates atTop (clock T.scale) Y.box.atHit 0 T.ratio) :
    JetTest.Regular (T.calibrated d w) (clock T.scale) := by
  have hu := Reexpansion.time T.scale
  have hw := T.roots.rates Y.box.hits hu (Floor.sharp_clock T.scale)
  have hf := T.forward_affine d w a
  exact ⟨hu,Y.box.hits.eventually hf.analytic,Y.box.hits.eventually T.roots.core.analytic,
    (hf.motion Y.box.hits hu).speed,hw.1,hw.2,h⟩
include a in
theorem transversal (h : JetTest.Transverse E T.ratio) :
    JetTest.Regular (T.calibrated d w) (clock T.scale) :=
  T.quantitative d w a (JetTest.transverse_rate h (Reexpansion.time T.scale))
include a in
theorem constant (h : JetTest.Germ Y.box T.ratio (fun _ => c)) :
    JetTest.Regular (T.calibrated d w) (clock T.scale) :=
  T.quantitative d w a (JetTest.constant_rate h (Reexpansion.time T.scale))
end Finish
end Vertex.Centre
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Profile
section -- module Hilbert16.Insertion.First.Close
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)
namespace Finish
variable {C Y} (T : C.Finish Y) {L : HitFloor}
variable (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
variable {E : Y.box.Axis} {c : ℝ}
public def bounded (hv : ∀ L : HitFloor, L.Visible C.site.mass ∨ L.Visible (X.chart.values F) → T.Record L)
    (hu : JetTest.Transverse E T.ratio) (hi : ∀ j ≤ m, JetTest.Fixed {E} (T.absCoeff j))
    (hc : 0 < c) (hm : Tendsto T.mass atTop (𝓝 c)) : C.Scale := by
  let R := T.calibrated d w
  have hk := C.pivot_core d w
  have hf := C.field_core d w
  have h := T.transversal d w a hu
  have s := T.signed d w a
  have ht := hm.congr' (T.mass_eq d w).symm
  have hb := (ht.eventually (eventually_ge_nhds (half_lt_self hc))).and
    (ht.eventually (eventually_le_nhds (lt_add_one c)))
  have ref : R.ReferenceComparison E := ⟨fun hg => h.reference s hk hf hi hu (half_pos hc) hb hg⟩
  have hp := h.comparison hk hf (fun j hj => (hi j hj).toControlled) hu.ordinary.controlled
  exact ⟨Y,R,T.range d w,E,ref,hp.bounded s,s.mem,T.compatible d w,fun L hl =>
    ⟨T.holds d w a (hv L hl),T.program_rescale d w (hv L hl)⟩,
    T.joint.monomial,T.small.comp Y.box.hits,c,hc,hm⟩
include a in
theorem stable (hu : JetTest.Germ Y.box T.ratio (fun _ => c)) (hc : c ≠ 0)
    (hi : ∀ j ≤ m, JetTest.Controlled Y.box (T.absCoeff j)) (hm : Tendsto T.mass atTop (𝓝 0)) :
    Y.box.Stable (T.calibrated d w).field := by
  have hh : JetTest.Ordinary Y.box T.ratio (fun _ => c) :=
    (JetTest.Ordinary.lift (D := Y.box) analyticAt_const).congr hu
  have ht : Tendsto (Y.chart.values T.ratio) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' (hu.mono fun _ hi => hi.eq_of_nhds.symm)
  exact (T.constant d w a hu).stable (C.pivot_core d w) (C.field_core d w) (T.signed d w a) hi hh.controlled hc ht
    (hm.congr' (T.mass_eq d w).symm)
public def dominant (hv : ∀ L : HitFloor, L.Visible (X.chart.values F) → T.Record L)
    (hu : JetTest.Germ Y.box T.ratio (fun _ => c)) (hc : c ≠ 0)
    (hi : ∀ j ≤ m, JetTest.Controlled Y.box (T.absCoeff j)) (hm : Tendsto T.mass atTop (𝓝 0)) :
    X.Result F where
  Y := Y
  R := (T.range d w).change
  valid := ⟨T.compatible d w,fun L hl => T.holds d w a (hv L hl)⟩
  mono := ((T.joint.monomial.pow m).mul
    (Chart.monomial_of_stable (B := Y.chart) (T.stable d w a hu hc hi hm))).congr
    (Axis.Calibrated.factor (S := Y.chart) (R' := T.calibrated d w) T.joint.monomial)
  program L hl := (T.program_rescale d w (hv L hl)).restrict (empty_subset _)
end Finish
end Vertex.Centre
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Close
section -- module Hilbert16.Insertion.First.Setup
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
variable {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {u : ℕ → H} (T : AddParams S.Y.graph S.Y.good u)
public abbrev setup : W.Setup S.Y := ⟨S.Extra,S.free,S.ordinary⟩
public abbrev added : W.Setup (Vertex.of T.good) where
  Extra := S.Extra × H
  free := S.free.comp T.free.toContinuousLinearMap
  ordinary := (T.split.trans (S.ordinary.prodCongr (.refl ℝ H))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)
theorem setup_project : S.setup.project = S.rest := rfl
theorem added_project : (S.added T).project = S.rest.comp T.old := by
  refine ContinuousLinearMap.ext fun z => ?_
  rw [ContinuousLinearMap.comp_apply,T.exact_old]
  rfl
theorem added_extra (z) : (S.added T).extra z = (S.setup.extra (T.old z),T.control z) := by
  rw [T.exact_old]; rfl
theorem original_free (z : S.Y.points) : (S.original z).1 = W.project (S.free z.1) := by
  change ((C.upper W).original (S.p z)).1 = _
  rw [S.factor,C.raise_original]
  rfl
theorem original_rest (z : S.Y.points) : (A.unpack (S.original z)).1 = W.original (S.rest z) := by
  change (A.unpack ((C.upper W).original (S.p z))).1 = _
  rw [S.factor,C.raise_original]
  exact congrArg Prod.fst (A.injective (A.put_unpack _))
theorem outer_rank : Module.finrank ℝ S.Y.box.X + Module.finrank ℝ S.Extra = Module.finrank ℝ (Insertion.X D.f) + 1 := by
  have h := S.rank_eq
  have he : Module.finrank ℝ S.Y.box.Y = Module.finrank ℝ (W.Ord × S.Extra) :=
    S.ordinary.toLinearEquiv.finrank_eq
  change rank S.Y.box = Module.finrank ℝ ((Insertion.X D.f × W.Ord) × ℝ) at h
  simp only [rank,Module.finrank_prod,Module.finrank_self] at he h
  omega
theorem cursor_rank (Q : S.setup.Cursor V) :
    rank Q.Z.box = Module.finrank ℝ (Insertion.X D.f × V) + 1 := by
  have he : Module.finrank ℝ Q.Z.box.Y = Module.finrank ℝ (V × S.Extra) := Q.ordinary.toLinearEquiv.finrank_eq
  have hh := Q.first.toLinearEquiv.finrank_eq
  have hs := S.outer_rank
  simp only [rank,Module.finrank_prod] at he ⊢
  omega
theorem added_rank (Q : (S.added T).Cursor V) :
    rank Q.Z.box = Module.finrank ℝ (Insertion.X D.f × V) + Module.finrank ℝ H + 1 := by
  have he : Module.finrank ℝ Q.Z.box.Y = Module.finrank ℝ (V × S.Extra × H) := Q.ordinary.toLinearEquiv.finrank_eq
  have hh := (Q.first.trans T.free).toLinearEquiv.finrank_eq
  have hs := S.outer_rank
  simp only [rank,Module.finrank_prod] at he ⊢
  omega
end Return
end Start
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Setup
section -- module Hilbert16.Insertion.First.Transfer
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)
namespace Finish
variable {C Y} (T : C.Finish Y) {L : HitFloor}
variable (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
variable {μ : Y.box.Scalar} {c : ℝ}
public abbrev normalized (μ : Y.box.Scalar) (j : ℕ) (z : Y.points) := C.C.coeff (A.unpack (T.map z)).1 j / μ z^(m-j)
include d w a in
theorem width_signed : K.Signed Y.chart T.width := by
  have hs : X.available {F} := by rintro _ rfl; exact C.field
  exact .intro Y.graph Y.good (T.program.available d w a hs _ (.inr rfl))
include d w a in
theorem ratio_controlled (hμ : μ ∈ K.algebra Y.chart) (hm : Y.chart.Monomial μ)
    (ht : Tendsto (Y.chart.values (μ/T.width)) atTop (𝓝 c)) :
    JetTest.Controlled Y.box (μ/T.width) := by
  have he := (hm.div T.joint.monomial).slice_limit ht
  have hb := Y.box.bounded_slice (he.abs.eventually (eventually_le_nhds (lt_add_one _)))
  have hs : K.Signed Y.chart (μ/T.width) := by
    rw [div_eq_mul_inv]
    exact .intro Y.graph Y.good ((K.algebra Y.chart).mul_mem hμ (d.inverse (T.width_signed d w a) T.joint.monomial).mem)
  obtain ⟨_,_,hl⟩ := hs.differentiated.bounded hb
  exact (JetTest.Ordinary.of_limits hl).controlled
theorem normalize_eq (hμ : ∀ᶠ z in Y.box.nearby, μ z ≠ 0) (j : ℕ) :
    JetTest.Germ Y.box (T.absCoeff j) (T.normalized μ j * (μ/T.width)^(m-j)) := by
  filter_upwards [Y.box.hits.eventually (eventually_bind.mp hμ)] with i hi
  filter_upwards [hi] with z hz
  change _ / T.width z ^ _ = _ / μ z ^ _ * (μ z / T.width z)^_
  rw [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ hz)]
include d w a in
theorem controlled (hμ : μ ∈ K.algebra Y.chart) (hm : Y.chart.Monomial μ)
    (ht : Tendsto (Y.chart.values (μ/T.width)) atTop (𝓝 c)) {j}
    (hj : JetTest.Controlled Y.box (T.normalized μ j)) : JetTest.Controlled Y.box (T.absCoeff j) := by
  have h := hj.mul ((T.ratio_controlled d w a hμ hm ht).pow (m-j))
  have he := (GraphRules.Signed.intro Y.graph Y.good hμ).nonvanishing hm
  exact ((JetTest.Fixed.of_bound h).congr (T.normalize_eq he j)).toControlled
theorem lower_limit (hμ : ∀ᶠ z in Y.box.nearby, μ z ≠ 0)
    (ht : Tendsto (Y.chart.values (μ/T.width)) atTop (𝓝 0)) {j} (hj : j < m)
    (h : JetTest.Controlled Y.box (T.normalized μ j)) : Tendsto (Y.chart.values (T.absCoeff j)) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := h.bound 0 0
  simp only [JetTest.sample_zero] at hM
  have he := ht.pow (m-j)
  rw [zero_pow (by omega)] at he
  have hb := isBoundedUnder_le_mul_tendsto_zero (f := Y.chart.values (T.normalized μ j)) ⟨M,hM⟩ he
  exact hb.congr' ((T.normalize_eq hμ j).mono fun _ hi => hi.eq_of_nhds.symm)
theorem zero_mass (hi : ∀ j < m-1, Tendsto (Y.chart.values (T.absCoeff j)) atTop (𝓝 0)) :
    Tendsto T.mass atTop (𝓝 0) := by
  have he (j : ℕ) (hj : j ∈ Finset.range (m-1)) :
      Tendsto (fun i => T.absCoeff j (Y.box.atHit i) ^ power m j) atTop (𝓝 0) := by
    have hv := Finset.mem_range.mp hj
    have ht := (hi j hv).pow (power m j)
    rwa [zero_pow (power_pos (by omega)).ne'] at ht
  have ht := tendsto_finsetSum _ he
  rw [Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [T.forward_hits] with i hi
  change Elimination.mass m (quotients m (C.C.coeff (T.forward _).1) (T.size i)) = _
  rw [mass_rescale,hi]
  rfl
public def escape (hv : ∀ L : HitFloor, L.Visible (X.chart.values F) → T.Record L)
    (hu : JetTest.Germ Y.box T.ratio (fun _ => c)) (hc : c ≠ 0)
    (hμ : μ ∈ K.algebra Y.chart) (hm : Y.chart.Monomial μ)
    (ht : Tendsto (Y.chart.values (μ/T.width)) atTop (𝓝 0))
    (hi : ∀ j ≤ m, JetTest.Controlled Y.box (T.normalized μ j)) : X.Result F :=
  T.dominant d w a hv hu hc (fun j hj => T.controlled d w a hμ hm ht (hi j hj))
    (T.zero_mass (fun j hj => T.lower_limit ((GraphRules.Signed.intro Y.graph Y.good hμ).nonvanishing hm)
      ht (by omega) (hi j (by omega))))
end Finish
end Vertex.Centre
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Transfer
section -- module Hilbert16.Insertion.First.Output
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
variable {Z : Vertex K} {U : S.Y.fields} {L : HitFloor} {q : Z.points → S.Y.points}
public abbrev indices := σ ∘ S.index
theorem indices_inc : StrictMono S.indices := hs.comp S.index_inc
public abbrev next (L : HitFloor) := L.pull S.indices_inc.tendsto_atTop
public abbrev outputWidth (q : Z.points → S.Y.points) := S.width ∘ q
public abbrev outputMap (q : Z.points → S.Y.points) := S.original ∘ q
theorem output_hit (pr : Program K S.Y L U Z (pulled U q) id q) :
    S.outputWidth q ∘ Z.box.atHit =ᶠ[atTop] S.width ∘ S.Y.box.atHit :=
  pr.reads.hits.mono fun _ hi => congrArg _ hi
theorem output_program (hp : Program K X L {F} S.Y U S.indices S.original)
    (hq : Program K S.Y (S.next L) U Z (pulled U q) id q) (hw : S.width ∈ U) (hf : F ∘ S.original ∈ U) :
    Program K X L {F} Z {F ∘ S.outputMap q,S.outputWidth q} S.indices (S.outputMap q) := by
  refine (hp.append S.indices_inc hq).restrict ?_
  rintro _ (rfl|rfl)
  · exact ⟨_,hf,rfl⟩
  exact ⟨_,hw,rfl⟩
public def finish (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (p : Z.box.X →L[ℝ] S.Y.box.X) (he : ∀ z,(q z).1 = p z.1) (hr : rank Z.box = rank X.box)
    (hp : Program K X L {F} S.Y U S.indices S.original)
    (hq : Program K S.Y (S.next L) U Z (pulled U q) id q)
    (hw : S.width ∈ U) (hf : F ∘ S.original ∈ U) (hv : (S.next L).Visible (S.width ∘ S.Y.box.atHit))
    (hc : Controls (S.next L) (fderiv ℝ (S.outputMap q) ∘ Z.box.atHit) (fun _ => ContinuousLinearMap.id ℝ _)) :
    C.Finish Z where
  σ := S.indices
  inc := S.indices_inc
  map := S.outputMap q
  first := (W.project.comp S.free).comp p
  free z := (S.original_free _).trans (congrArg (W.project.comp S.free) (he z))
  rank_eq := hr
  width := S.outputWidth q
  pos _ := S.pos _
  small := S.small.comp hq.reads.goes
  joint := S.joint.pull hq.reads.goes hq.reads.joint
  roots := S.roots.along (.projection d w (hq.pull w a) hq.reads.goes p he) hq.reads.goes
  floor := L
  program := S.output_program hp hq hw hf
  visible := hv.congr (S.output_hit hq).symm
  controls := hc
theorem output_germ (pr : Program K S.Y L U Z (pulled U q) id q) :
    JetTest.Germ Z.box ((pivot C.C ∘ S.outputMap q) / S.outputWidth q) (S.ratio ∘ q) :=
  Z.box.hits.eventually (eventually_bind.mp (pr.reads.nearby.eventually S.ratio_eq))
theorem output_escape (h : S.Escape) (pr : Program K S.Y L U Z (pulled U q) id q) :
    JetTest.Germ Z.box ((pivot C.C ∘ S.outputMap q) / S.outputWidth q) (fun _ => S.shift) := by
  have ht := S.output_germ pr
  rw [S.const_ratio h] at ht
  exact ht
end Return
end Start
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Output
section -- module Hilbert16.Insertion.First.Cursor
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace Workspace.Setup.Cursor
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
    {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {M : W.Setup Y} (Q : M.Cursor V) {L : HitFloor} {U : Y.fields}
    {J : ℕ → Q.Z.points →L[ℝ] H}
theorem inverse (pr : Program K Y L U Q.Z (pulled U Q.forward) id Q.forward)
    (hc : Controls L J (fderiv ℝ Q.forward ∘ Q.Z.box.atHit)) :
    Controls L J (fun _ => ContinuousLinearMap.id ℝ Q.Z.points) := by
  refine hc.affine_inverse (b := Q.recover) (w := -Q.offset)
    ((Q.Z.box.hits.eventually pr.path.choose.smooth).mono fun _ hi => hi.differentiableAt) ?_
  exact .of_forall fun _ => .of_forall fun z => (eq_sub_iff_add_eq.mpr (Q.identity z)).trans (sub_eq_add_neg ..)
end Workspace.Setup.Cursor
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
variable {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {u : ℕ → H} (T : AddParams S.Y.graph S.Y.good u)
variable {b : Exponent (D.n+1)} (h : S.Bounded b) (Q : S.setup.Cursor V)
public abbrev finalAxis : Q.Z.box.Axis :=
  ⟨V,(Q.ordinary.trans ((ContinuousLinearEquiv.refl ℝ V).prodCongr
    (LinearEquiv.ofBijective S.coord.toLinearMap h.2.2.1).toContinuousLinearEquiv)).symm,0⟩
public abbrev background : Q.Z.box.Y →L[ℝ] V := (ContinuousLinearMap.fst ℝ V S.Extra).comp Q.ordinary.toContinuousLinearMap
theorem final_coords (y) : (S.finalAxis h Q).coords y = (S.background Q y,S.coord (Q.ordinary y).2) := by
  unfold Axis.coords
  change (S.finalAxis h Q).e.symm (y - 0) = _
  rw [sub_zero]
  rfl
theorem final_dir : S.background Q (S.finalAxis h Q).dir = 0 := by
  have ht := congrArg Prod.fst (S.final_coords h Q ((S.finalAxis h Q).e (0,1)))
  change ((S.finalAxis h Q).e.symm ((S.finalAxis h Q).e (0,1)-0)).1 = _ at ht
  rw [sub_zero,(S.finalAxis h Q).e.symm_apply_apply] at ht
  exact ht.symm
theorem final_ratio : S.ratio ∘ Q.forward = JetTest.coord (S.finalAxis h Q) ∘ Prod.snd := by
  funext z
  change S.shift + S.coord (S.setup.extra (Q.forward z)) = ((S.finalAxis h Q).coords z.2).2
  rw [S.final_coords,Q.extra,h.2.1,zero_add]
theorem output_transverse {L : HitFloor} {U : S.Y.fields}
    (pr : Program K S.Y L U Q.Z (pulled U Q.forward) id Q.forward) :
    JetTest.Transverse (S.finalAxis h Q) ((pivot C.C ∘ S.outputMap Q.forward) / S.outputWidth Q.forward) := by
  have ht := S.output_germ pr
  rw [S.final_ratio h Q] at ht
  exact ht
theorem final_rank {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hr : Module.finrank ℝ W.Inputs = Module.finrank ℝ (C.lower.points × E))
    (hd : Module.finrank ℝ W.Ord = Module.finrank ℝ V + Module.finrank ℝ E) :
    rank Q.Z.box = rank X.box := by
  change Module.finrank ℝ (Insertion.X D.f × W.Ord) = Module.finrank ℝ (C.lower.points × E) at hr
  rw [Module.finrank_prod,hd,Module.finrank_prod] at hr
  rw [S.cursor_rank Q,Module.finrank_prod,← rank_axis A]
  change _ = Module.finrank ℝ C.lower.points + 1
  omega
theorem final_added_rank {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : RowSplit E) {u : ℕ → r.Extra} (T : AddParams S.Y.graph S.Y.good u) (R : (S.added T).Cursor V)
    (hr : Module.finrank ℝ W.Inputs = Module.finrank ℝ (C.lower.points × r.Exact))
    (hd : Module.finrank ℝ W.Ord = Module.finrank ℝ V + Module.finrank ℝ E) :
    rank R.Z.box = rank X.box := by
  change Module.finrank ℝ (Insertion.X D.f × W.Ord) = Module.finrank ℝ (C.lower.points × r.Exact) at hr
  rw [Module.finrank_prod,hd,Module.finrank_prod,r.eqv.toLinearEquiv.finrank_eq,Module.finrank_prod] at hr
  rw [S.added_rank T R,Module.finrank_prod,← rank_axis A]
  change _ = Module.finrank ℝ C.lower.points + 1
  omega
end Return
end Start
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Cursor
section -- module Hilbert16.Insertion.Ordered
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
public def Vertex.native (X : Vertex K) := X.graph.free.prodCongr (ContinuousLinearEquiv.refl ℝ X.box.Y)
namespace View
variable {T : Y.fields} {J N : HitFloor} {g : Y.points → X.points}
  {v : View B S X L U} {w : View B S Y J T}
  {x : ℕ → X.points} {y : ℕ → Y.points}
public def states (v : View B S X L U) := Prod.snd ∘ v.p ∘ X.native.symm
theorem states_eq (v : View B S X L U) : v.W.trace v.states ∘ X.native =ᶠ[X.box.nearby] v.p := by
  filter_upwards [v.agree] with z hz
  have he := congrArg Prod.fst hz
  exact Prod.ext he.symm (congrArg (Prod.snd ∘ v.p) (X.native.symm_apply_apply z))
public structure Arrives (v : View B S X L U) (N : HitFloor) (x : ℕ → X.points) : Prop where
  limit : Tendsto x atTop X.box.ranges
  visible : ∀ f ∈ v.W.ring S, Divisor X.chart L (f ∘ v.p) → N.Visible (f ∘ v.p ∘ x)
theorem Arrives.hits (v : View B S X L U) : v.Arrives L X.box.atHit :=
  ⟨X.box.hits,fun _ _ h => h.visible⟩
theorem Project.arrives (h : Project v w g) (hg : Tendsto g Y.box.ranges X.box.ranges) (hy : w.Arrives N y) :
    v.Arrives N (g ∘ y) := by
  refine ⟨hg.comp hy.limit,fun f hf hv => ?_⟩
  have ht := hy.visible _ (h.proj.raw S hf) (h.divisor hf hv)
  exact ht.congr (hy.limit.eventually ((h.square.fun_comp f).filter_mono Y.box.ranges_le_nearby))
public def Surface.Ordered (s : v.Surface) := ∀ {N x}, v.Arrives N x → v.W.Stack s.F N v.states (X.native ∘ x)
theorem Surface.ordered_start (B : Vertex K) (S : B.fields) (L : HitFloor) : (Surface.start B S L).Ordered := by
  intro N x hx
  let : Unique ((Fin 0 → ℝ) × (Fin 0 → ℝ)) := ⟨⟨0⟩,fun _ => Subsingleton.elim _ _⟩
  let e : B.box.Y ≃L[ℝ] (View.start B S L).W.Ord := (ContinuousLinearEquiv.prodUnique ℝ B.box.Y ((Fin 0 → ℝ) × (Fin 0 → ℝ))).symm
  have he : (View.start B S L).states = e ∘ Prod.snd := by
    funext z; exact Prod.ext rfl (Subsingleton.elim (α := ((Fin 0 → ℝ) × (Fin 0 → ℝ))) _ _)
  rw [he]; exact .start e _
theorem Surface.Ordered.same {s : v.Surface} (h : s.Ordered) {T : X.fields}
    (ht : ∀ f ∈ T, Cleared (D := X.chart) (v.W.ring S) L v.p f) : (s.same ht).Ordered :=
  fun hx => h ⟨hx.limit,hx.visible⟩
theorem Surface.Ordered.sub {s : v.Surface} (h : s.Ordered) (σ) (hi : StrictMono σ) : (s.sub σ hi).Ordered := by
  intro N x hx
  have hr := (Program.sub X L U σ hi).reads
  let t : Project v (v.sub σ hi) id := ⟨.same v.W,hr.nearby,.rfl,hr.preserves (L.pull hi.tendsto_atTop).visible_r⟩
  exact h (t.arrives tendsto_id hx)
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Ordered
section -- module Hilbert16.Insertion.First.Shadow
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace Workspace.Setup.Cursor
variable {K : GraphRules} {X B Y : Vertex K} {S : X.fields} {U : B.fields} {L : HitFloor}
    {v : View X S B L U} {M : v.W.Setup Y} (Q : M.Cursor B.box.Y)
public abbrev old := B.native.symm.toContinuousLinearMap.comp Q.param
public abbrev originalAxis := (ContinuousLinearMap.fst ℝ B.box.Y M.Extra).comp Q.ordinary.toContinuousLinearMap
theorem old_snd (a) : Q.old (0,a) = (0,Q.originalAxis a) := by
  change (B.graph.free.symm (M.free (Q.first 0)),_) = _
  rw [map_zero,map_zero,map_zero]
  rfl
variable {ξ : ℕ → Y.points} {x : ℕ → B.points}
    (he : M.project ∘ ξ =ᶠ[atTop] v.W.trace v.states ∘ B.native ∘ x)
    (hx : Tendsto x atTop B.box.ranges)
include he
theorem old_eq : Q.old ∘ Q.shadow (B.native ∘ x) ξ =ᶠ[atTop] x := by
  filter_upwards [Q.matching v.states (B.native ∘ x) ξ he] with i hi
  exact (congrArg B.native.symm hi).trans (B.native.symm_apply_apply _)
include hx
theorem old_near : ∀ᶠ i in atTop, M.project ∘ Q.ref v.states =ᶠ[𝓝 (Q.shadow (B.native ∘ x) ξ i)] v.p ∘ Q.old := by
  have ht := hx.congr' (Q.old_eq he).symm
  rw [Q.proj_ref]
  filter_upwards [ht.eventually (eventually_bind.mp v.states_eq)] with i hi
  filter_upwards [(Q.old.continuous.tendsto _).eventually hi] with z hz
  exact (congrArg (v.W.trace v.states) (B.native.apply_symm_apply _).symm).trans hz
theorem old_line {f : v.W.Inputs → ℝ} {g : B.box.Scalar} (hg : f ∘ v.p =ᶠ[B.box.nearby] g)
    (a : Q.Z.box.Y) : ∀ᶠ i in atTop,
    (fun t : ℝ => (f ∘ M.project ∘ Q.ref v.states) (Q.shadow (B.native ∘ x) ξ i + t • (0,a))) =ᶠ[𝓝 0]
      fun t => g (x i + t • (0,Q.originalAxis a)) := by
  have ht := hx.congr' (Q.old_eq he).symm
  filter_upwards [Q.old_eq he,Q.old_near he hx,ht.eventually (eventually_bind.mp hg)] with i hi hj hk
  let z := Q.shadow (B.native ∘ x) ξ i
  have hy : Tendsto (fun t : ℝ => z + t • (0,a)) (𝓝 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add ((tendsto_id (x := 𝓝 (0:ℝ))).smul_const ((0,a) : Q.Z.points))
  filter_upwards [hy.eventually hj,((Q.old.continuous.tendsto z).comp hy).eventually hk] with t hj hk
  have hs : Q.old (z + t • (0,a)) = x i + t • (0,Q.originalAxis a) := by
    rw [map_add,map_smul,Q.old_snd,show Q.old z = _ from hi]
  exact (congrArg f hj).trans (hk.trans (congrArg g hs))
theorem transfer {f : v.W.Inputs → ℝ} {g : B.box.Scalar} {G : B.box.Y → ℝ} {u : Q.Z.box.Scalar}
    {N : HitFloor} (hg : f ∘ v.p =ᶠ[B.box.nearby] g) (hl : B.box.Limits g G) (hu : JetTest.Smooth Q.Z.box u)
    (hj : ∀ k,∃ b > 0, Implicit.Jets atTop (clock N) b Q.Z.box.atHit (Q.shadow (B.native ∘ x) ξ) k u
      (f ∘ M.project ∘ Q.ref v.states)) :
    JetTest.Ordinary Q.Z.box u (JetTest.transferred Q.originalAxis G) :=
  JetTest.ordinary_of_affine_jets Q.originalAxis (time N) hl hx hu (Q.old_line he hx hg) hj
end Workspace.Setup.Cursor
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Shadow
section -- module Hilbert16.Insertion.First.Smooth
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)
namespace Finish
variable {C Y} (T : C.Finish Y) {L : HitFloor}
variable {μ : Y.box.Scalar} (j : ℕ)
theorem coefficient_analytic : ∀ᶠ z in Y.box.ranges, AnalyticAt ℝ (fun u => C.C.coeff (A.unpack (T.map u)).1 j) z := by
  have ht := tendsto_fst.comp T.forward_goes
  filter_upwards [T.smooth,ht.eventually (C.signed_coeff j).differentiated.analytic] with z hz hj
  have he : AnalyticAt ℝ (fun u => (A.unpack (T.map u)).1) z := by
    change AnalyticAt ℝ (fun u => ((T.map u).1,(A.e.symm ((T.map u).2 - A.origin)).1)) z
    exact (analyticAt_fst.comp hz).prod (analyticAt_fst.comp
      ((A.e.symm.analyticAt _).comp ((analyticAt_snd.comp hz).sub analyticAt_const)))
  exact hj.comp_of_eq he rfl
theorem smooth_normalized (hs : JetTest.Smooth Y.box μ) (hn : ∀ᶠ i in atTop, μ (Y.box.atHit i) ≠ 0) :
    JetTest.Smooth Y.box (T.normalized μ j) := by
  filter_upwards [Y.box.hits.eventually (T.coefficient_analytic j),hs,hn] with i hi hj he
  exact hi.div (hj.pow _) (pow_ne_zero _ he)
theorem smooth_absolute : JetTest.Smooth Y.box (T.absCoeff j) :=
  T.smooth_normalized j (Y.box.hits.eventually T.roots.core.analytic) (.of_forall fun _ => (T.pos _).ne')
theorem smooth_weight (hμ : μ ∈ K.algebra Y.chart) (hm : Y.chart.Monomial μ) :
    JetTest.Smooth Y.box (T.normalized μ j) := by
  have hs := GraphRules.Signed.intro Y.graph Y.good hμ
  exact T.smooth_normalized j (Y.box.hits.eventually hs.differentiated.analytic)
    (Y.box.hits.eventually ((hs.nonvanishing hm).filter_mono Y.box.ranges_le_nearby))
end Finish
end Vertex.Centre
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Smooth
section -- module Hilbert16.Insertion.First.Weight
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
variable {Z : Vertex K} {U : S.Y.fields} {L : HitFloor} {q : Z.points → S.Y.points}
variable (e : Exponent (D.n+1))
public abbrev mu (q : Z.points → S.Y.points) := (C.upper W).factor e ∘ S.p ∘ q
theorem factor_exact :
    ∃ b, (C.upper W).factor e ∘ S.p =ᶠ[S.Y.box.nearby] S.Y.chart.W.monomial b := by
  obtain ⟨M,hM⟩ := extends_floor S.floor S.inc
  have hf : Calculated P.top.chart M {P.residual} P.residual := .input rfl
  have hp := S.program hf hM
  obtain ⟨b,hb⟩ := hp.path.choose.exact_weight e
  rw [P.monomial] at hb
  exact ⟨b,hb⟩
theorem mu_exact (pr : Program K S.Y L U Z (pulled U q) id q) :
    ∃ b, S.mu e q =ᶠ[Z.box.nearby] Z.chart.W.monomial b := by
  obtain ⟨a,ha⟩ := S.factor_exact e
  obtain ⟨b,hb⟩ := pr.path.choose.exact_weight a
  exact ⟨b,(ha.comp_tendsto pr.reads.nearby).trans hb⟩
theorem mu_joint (pr : Program K S.Y L U Z (pulled U q) id q) :
    JointFactor Z.chart (S.mu e q) := by
  obtain ⟨b,hb⟩ := S.mu_exact e pr
  exact (JointFactor.weight b).congr (hb.symm.filter_mono Z.box.ranges_le_nearby)
theorem mu_signed (w : K.WidthRules) (pr : Program K S.Y L U Z (pulled U q) id q) :
    S.mu e q ∈ K.algebra Z.chart := by
  obtain ⟨b,hb⟩ := S.mu_exact e pr
  exact w.germ (K.weight Z.good b) hb.symm
theorem mu_hit (pr : Program K S.Y L U Z (pulled U q) id q) :
    Z.chart.values (S.mu e q) =ᶠ[atTop] (C.upper W).factor e ∘ x ∘ S.index :=
  (pr.reads.hits.and S.anchor).mono fun _ h => congrArg _ ((congrArg S.p h.1).trans h.2)
theorem mu_width (h : S.Bounded e) : S.mu e q = S.outputWidth q := by
  change _ = S.width ∘ q
  rw [S.direct_width h]
  rfl
end Return
end Start
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Weight
section -- module Hilbert16.Insertion.First.Match
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)
variable {α : Type} {D : System α}
public abbrev oldCoefficient (W : Workspace C.lower D) (e : Exponent (D.n+1)) (j : ℕ) (z : W.Inputs) :=
  C.C.coeff (W.original z) j / W.factor e z^(m-j)
namespace Image
variable {C Y} (I : C.Image) {L N : HitFloor} {U : I.Y.fields}
    (v : View C.lower {C.C.H} I.Y L U)
    {e : Exponent (I.Y.system.n+1)} (hv : v.address =ᶠ[I.Y.box.nearby] I.lift.forward)
    (hw : I.lift.width = I.Y.chart.W.monomial e)
include hv hw
theorem coefficient_eq (j : ℕ) :
    C.oldCoefficient v.W e j ∘ v.p =ᶠ[I.Y.box.nearby] I.coeff j := by
  have hg : v.W.factor e ∘ v.p =ᶠ[I.Y.box.nearby] I.lift.width := by
    rw [hw,I.Y.graph.mono]
    exact v.agree.fun_comp _
  filter_upwards [hv,hg] with z hz he
  exact congrArg₂ (fun p μ => C.C.coeff p j / μ^(m-j)) hz he
variable {M : v.W.Setup Y} (Q : M.Cursor I.Y.box.Y) {ξ : ℕ → Y.points} {x : ℕ → I.Y.points}
    (he : M.project ∘ ξ =ᶠ[atTop] v.W.trace v.states ∘ I.Y.native ∘ x) (hx : Tendsto x atTop I.Y.box.ranges)
    (hs : ∃ H : HitFloor, H.Visible C.site.mass) (T : C.Finish Q.Z)
    {μ : Q.Z.box.Scalar} {j : ℕ} (hj : j ≤ m)
include he hx hs hj
theorem reference_jets (hu : JetTest.Smooth Q.Z.box (T.normalized μ j))
    (hb : ∀ k,∃ b > 0, Implicit.Jets atTop (clock N) b Q.Z.box.atHit (Q.shadow (I.Y.native ∘ x) ξ) k (T.normalized μ j)
      (C.oldCoefficient v.W e j ∘ M.project ∘ Q.ref v.states)) :
    ∃ G : I.Y.box.Y → ℝ, JetTest.Ordinary Q.Z.box (T.normalized μ j) (JetTest.transferred Q.originalAxis G) := by
  obtain ⟨g,hg⟩ := I.coefficient_limits hs j hj
  exact ⟨g,Q.transfer he hx (I.coefficient_eq v hv hw j) hg hu hb⟩
theorem fixed_jets {E : Q.Z.box.Axis} (hz : Q.originalAxis E.dir = 0)
    (hb : ∀ k,∃ b > 0, Implicit.Jets atTop (clock N) b Q.Z.box.atHit (Q.shadow (I.Y.native ∘ x) ξ) k (T.absCoeff j)
      (C.oldCoefficient v.W e j ∘ M.project ∘ Q.ref v.states)) :
    JetTest.Fixed {E} (T.absCoeff j) := by
  obtain ⟨g,hg⟩ := I.reference_jets v hv hw Q he hx hs T hj (T.smooth_absolute j) hb
  exact hg.fixed _ (by simpa)
end Image
end Vertex.Centre
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Match
section -- module Hilbert16.Insertion.First.Recover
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
variable {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {u : ℕ → H} (T : AddParams S.Y.graph S.Y.good u)
variable {L N : HitFloor} {U : S.Y.fields} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b : (C.upper W).Inputs → E}
omit [FiniteDimensional ℝ V] in
theorem final_inverse (Q : S.setup.Cursor V)
    (pr : Program K S.Y L U Q.Z (pulled U Q.forward) id Q.forward)
    (hv : L.Visible (S.width ∘ S.Y.box.atHit)) (hw : L.Visible (N.r ∘ S.index))
    (hb : Core ((C.upper W).ranges c) b)
    (hc : Controls N (fun i => (C.upper W).original.prod (fderiv ℝ b (x i)))
      (fun _ => ContinuousLinearMap.id ℝ _))
    (hz : b ∘ S.p ∘ Q.forward =ᶠ[Q.Z.box.nearby] 0) :
    Controls L (fderiv ℝ (S.outputMap Q.forward) ∘ Q.Z.box.atHit) (fun _ => ContinuousLinearMap.id ℝ _) := by
  apply Q.inverse pr
  exact S.replay_control tendsto_id (ContinuousLinearMap.id ℝ E) pr.reads.hits
    ((Q.Z.box.hits.eventually pr.path.choose.smooth).mono fun _ hi => hi.differentiableAt)
    (hv.congr (S.output_hit pr).symm) hw hb hc (Q.Z.box.hits.eventually (eventually_bind.mp hz))
variable (r : RowSplit E) {u : ℕ → r.Extra} (T : AddParams S.Y.graph S.Y.good u)
    (Q : (S.added T).Cursor V)
public abbrev widened := T.old ∘ Q.forward
public abbrev widenedFree := (Q.first.trans T.free).toContinuousLinearMap
omit [FiniteDimensional ℝ V] in
theorem widened_free (z) : (S.widened r T Q z).1 = S.widenedFree r T Q z.1 := by
  change (T.old (Q.forward z)).1 = _
  rw [T.exact_old,Q.linear]
  rfl
omit [FiniteDimensional ℝ V] in
theorem widened_program {R : (Vertex.of T.good).fields}
    (hp : Program K S.Y L U (Vertex.of T.good) R id T.old)
    (hq : Program K (Vertex.of T.good) L R Q.Z (pulled R Q.forward) id Q.forward)
    (he : pulled U T.old ⊆ R) : Program K S.Y L U Q.Z (pulled U (S.widened r T Q)) id (S.widened r T Q) := by
  refine (hp.append strictMono_id hq).restrict ?_
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨_,he ⟨_,hf,rfl⟩,rfl⟩
omit [FiniteDimensional ℝ V] in
theorem narrow_inverse [CompleteSpace E] {R : (Vertex.of T.good).fields}
    (pr : Program K (Vertex.of T.good) L R Q.Z (pulled R Q.forward) id Q.forward)
    (hv : L.Visible (S.width ∘ S.Y.box.atHit)) (hw : L.Visible (N.r ∘ S.index))
    (hb : Core ((C.upper W).ranges c) b)
    (hc : Controls N (fun i => (C.upper W).original.prod (r.keep.comp (fderiv ℝ b (x i))))
      (fun _ => ContinuousLinearMap.id ℝ _))
    (hz : r.keep ∘ b ∘ S.p ∘ T.old ∘ Q.forward =ᶠ[Q.Z.box.nearby] 0)
    (k : ℕ) (he : r.omitRow ∘ b ∘ S.p ∘ T.old ∘ Q.forward =ᶠ[Q.Z.box.nearby]
      fun z => S.width (T.old (Q.forward z)) ^ k • T.control (Q.forward z)) :
    Controls L (fderiv ℝ (S.outputMap (S.widened r T Q)) ∘ Q.Z.box.atHit)
      (fun _ => ContinuousLinearMap.id ℝ _) := by
  have ha : S.width ∘ T.old ∘ Q.forward ∘ Q.Z.box.atHit =ᶠ[atTop] S.width ∘ S.Y.box.atHit :=
    pr.reads.hits.mono fun _ hi => congrArg _ ((congrArg T.old hi).trans (T.hit _))
  apply Q.inverse pr
  exact S.narrow_control tendsto_id r T pr.reads.hits
    ((Q.Z.box.hits.eventually pr.path.choose.smooth).mono fun _ hi => hi.differentiableAt)
    (hv.congr ha.symm) hw hb hc (Q.Z.box.hits.eventually (eventually_bind.mp hz)) k
    (Q.Z.box.hits.eventually (eventually_bind.mp he))
end Return
end Start
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Recover
section -- module Hilbert16.Insertion.Certificate.Basic
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable (K : GraphRules) {X : Type} (R : Subring (X → ℝ)) {D : Chart} (L : HitFloor) (p : D.box.X × D.box.Y → X)
public def Certified (f : D.Scalar) :=
  ∃ u ∈ R, ∃ w ∈ R, Divisor D L (w ∘ p) ∧ w ∘ p ∈ K.algebra D ∧ f =ᶠ[D.box.nearby] (u/w) ∘ p
namespace Certified
variable {K R L p} {f g : D.Scalar}
theorem from_base {u : X → ℝ} (h : u ∈ R) : Certified (D := D) K R L p (u ∘ p) :=
  ⟨u,h,1,R.one_mem,Divisor.unit,(K.algebra D).one_mem,by rw [div_one]⟩
theorem congr (h : Certified K R L p f) (he : f =ᶠ[D.box.nearby] g) : Certified K R L p g := by
  obtain ⟨u,hu,w,hw,hd,hW,he'⟩ := h
  exact ⟨u,hu,w,hw,hd,hW,he.symm.trans he'⟩
theorem add (h : Certified K R L p f) (k : Certified K R L p g) : Certified K R L p (f+g) := by
  obtain ⟨u,hu,w,hw,hd,hW,he⟩ := h
  obtain ⟨v,hv,t,ht,hb,hT,ha⟩ := k
  refine ⟨u*t + v*w,R.add_mem (R.mul_mem hu ht) (R.mul_mem hv hw),w*t,R.mul_mem hw ht,hd.mul hb,(K.algebra D).mul_mem hW hT,?_⟩
  filter_upwards [he,ha,hd.nonzero,hb.nonzero] with z hz hh hi hj
  dsimp only [comp_apply,Pi.add_apply,Pi.mul_apply,Pi.div_apply] at *
  rw [hz,hh]
  field_simp
theorem neg (h : Certified K R L p f) : Certified K R L p (-f) := by
  obtain ⟨u,hu,w,hw,hd,hW,he⟩ := h
  refine ⟨-u,R.neg_mem hu,w,hw,hd,hW,?_⟩
  filter_upwards [he] with z hz
  rw [Pi.neg_apply,hz]
  exact (neg_div _ _).symm
theorem mul (h : Certified K R L p f) (k : Certified K R L p g) : Certified K R L p (f*g) := by
  obtain ⟨u,hu,w,hw,hd,hW,he⟩ := h
  obtain ⟨v,hv,t,ht,hb,hT,ha⟩ := k
  refine ⟨u*v,R.mul_mem hu hv,w*t,R.mul_mem hw ht,hd.mul hb,(K.algebra D).mul_mem hW hT,?_⟩
  filter_upwards [he,ha] with z hz hh
  rw [Pi.mul_apply,hz,hh]
  exact div_mul_div_comm _ _ _ _
theorem inv (h : Certified K R L p f) (hf : Divisor D L f) (hs : f ∈ K.algebra D)
    (W : K.WidthRules) : Certified K R L p f⁻¹ := by
  obtain ⟨u,hu,w,hw,hd,hW,he⟩ := h
  have hh : f*(w ∘ p) =ᶠ[D.box.nearby] u ∘ p := by
    filter_upwards [he,hd.nonzero] with z hz hq
    rw [Pi.mul_apply,hz]
    exact div_mul_cancel₀ _ hq
  refine ⟨w,hw,u,hu,(hf.mul hd).congr hh,W.germ ((K.algebra D).mul_mem hs hW) hh,?_⟩
  filter_upwards [he] with z hz
  rw [Pi.inv_apply,hz]
  exact inv_div _ _
public def ring (K : GraphRules) (R : Subring (X → ℝ)) (L : HitFloor) (p : D.box.X × D.box.Y → X) : Subring D.Scalar where
  carrier := {f | Certified K R L p f}
  zero_mem' := from_base R.zero_mem
  one_mem' := from_base R.one_mem
  neg_mem' := neg
  add_mem' := add
  mul_mem' := mul
theorem cleared (h : Certified K R L p f) : Cleared R L p f := by
  obtain ⟨u,hu,w,hw,hd,_,he⟩ := h
  exact ⟨u,hu,w,hw,hd,he⟩
end Certified
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Certificate.Basic
section -- module Hilbert16.Insertion.Certificate.Derivative
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Certified
open Elimination Box Scales
variable {K : GraphRules} {X : Type} {R : Subring (X → ℝ)} {D : Chart} {L : HitFloor} {p : D.box.X × D.box.Y → X}
  {f : D.Scalar}
theorem derivative (hf : Certified K R L p f) (v : D.box.X × D.box.Y)
    (ha : ∀ u ∈ R, ∀ᶠ z in D.box.nearby, DifferentiableAt ℝ (u ∘ p) z)
    (hd : ∀ u ∈ R, Certified K R L p (diff (u ∘ p) v)) :
    Certified K R L p (diff f v) := by
  obtain ⟨u,hu,w,hw,hb,hW,he⟩ := hf
  let a := u ∘ p
  let b := w ∘ p
  have hinv : Certified K R L p (w ∘ p)⁻¹ := ⟨1,R.one_mem,w,hw,hb,hW,by rw [one_div]; rfl⟩
  have hv := ((hd u hu).add (((from_base hu).mul (hd w hw)).mul hinv).neg).mul
    hinv
  apply hv.congr
  have hm : ∀ᶠ z in D.box.nearby, f =ᶠ[𝓝 z] a/b := by
    apply eventually_bind.mpr
    exact (eventually_bind.mp he).mono fun _ h => eventually_eventually_nhds.mpr h
  filter_upwards [ha u hu,ha w hw,hb.nonzero,hm] with z hu hw hn hh
  have hr : (a/b) * b =ᶠ[𝓝 z] a :=
    (hw.continuousAt.tendsto.eventually_ne hn).mono fun _ h => div_mul_cancel₀ _ h
  have hx := congrArg (fun q : D.box.X × D.box.Y →L[ℝ] ℝ => q v) (hr.fderiv_eq (𝕜 := ℝ))
  have hd' : DifferentiableAt ℝ (a/b) z := by rw [div_eq_mul_inv]; exact hu.mul (hw.inv hn)
  rw [fderiv_mul hd' hw,add_apply,smul_apply,smul_apply,← hh.fderiv_eq] at hx
  change a z / b z * diff b v z + b z * diff f v z = diff a v z at hx
  change (diff a v z + -(a z * diff b v z * (b z)⁻¹)) * (b z)⁻¹ = diff f v z
  change b z ≠ 0 at hn
  field_simp at hx ⊢
  linear_combination -hx
end Hilbert16.Insertion.Certified
end
end -- module Hilbert16.Insertion.Certificate.Derivative
section -- module Hilbert16.Insertion.Certificate.Model
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Certified
open Elimination Box Scales
variable {K : GraphRules} {X : Type} {R : Subring (X → ℝ)} {D : Chart} {L : HitFloor} {p : D.box.X × D.box.Y → X}
  {f : D.Scalar}
public structure Model (K : GraphRules) (R : Subring (X → ℝ)) (D : Chart) (L : HitFloor) (p : D.box.X × D.box.Y → X) : Prop where
  constants : ∀ c, (fun _ => c) ∈ R
  analytic : ∀ u ∈ R, ∀ᶠ z in D.box.nearby, AnalyticAt ℝ (u ∘ p) z
  fields : ∀ v u, u ∈ R → Certified K R L p (diff (u ∘ p) v)
namespace Model
variable (h : Model K R D L p)
public def germs : D.box.GermRing where
  ring := ring K R L p
  germ := congr
  constants c := from_base (h.constants c)
include h
theorem cleared : Cleared.Model R D L p :=
  ⟨h.constants,h.analytic,fun v _ hu => (h.fields v _ hu).cleared⟩
theorem smooth (hf : Certified K R L p f) : ∀ᶠ z in D.box.nearby, AnalyticAt ℝ f z :=
  h.cleared.smooth hf.cleared
theorem diff (hf : Certified K R L p f) (v) : Certified K R L p (Scales.diff f v) :=
  hf.derivative v (fun u hu => (h.analytic u hu).mono fun _ hs => hs.differentiableAt) (h.fields v)
theorem full (hf : Certified K R L p f) : f ∈ h.germs.full := by
  intro k
  induction k generalizing f with
  | zero => exact ⟨hf,h.smooth hf⟩
  | succ _ ih => exact ⟨ih hf,fun v => ih (h.diff hf v)⟩
theorem jet (hf : Certified K R L p f) (k : ℕ) (v : D.box.Y) :
    Certified K R L p (Scales.jet f k v) := (GermRing.jet (h.full hf) k v 0).1
theorem mass (hf : Certified K R L p f) {A : D.box.Axis} {m} (C : A.Contacts f m) :
    Certified K R L p (GraphRules.preMass C) :=
  (ring K R L p).sum_mem fun j _ => (ring K R L p).pow_mem (h.jet hf j A.dir) (power m j)
end Model
theorem pull {E : Chart} {U : HitFloor} {g : E.box.X × E.box.Y → D.box.X × D.box.Y}
    (hf : Certified K R L p f) (ht : Tendsto g E.box.nearby D.box.nearby)
    (hd : Cleared.Preserves R D E L U p g)
    (hk : ∀ f ∈ K.algebra D, f ∘ g ∈ K.algebra E) : Certified K R U (p ∘ g) (f ∘ g) := by
  obtain ⟨u,hu,w,hw,hb,hW,he⟩ := hf
  exact ⟨u,hu,w,hw,hd w hw hb,hk _ hW,ht.eventually he⟩
end Hilbert16.Insertion.Certified
end
end -- module Hilbert16.Insertion.Certificate.Model
section -- module Hilbert16.Insertion.Certificate.Calculation
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Calculated
open Elimination Flags
variable {D : Chart} {L : HitFloor} {S : Set D.Scalar} {f : D.Scalar} (h : Calculated D L S f)
include h
theorem certificate {K : GraphRules} (d : K.Differential) (w : K.WidthRules)
    {g} (hg : K.Signed D g) (hs : ∀ u ∈ S,K.Signed D u) {X : Type} {R : Subring (X → ℝ)} {p : D.box.X × D.box.Y → X}
    (H : Certified.Model K R D L p) (hi : ∀ u ∈ S, Certified K R L p u)
    (ho : ∀ u : D.box.Y →L[ℝ] ℝ, Certified K R L p (u ∘ Prod.snd))
    (hw : ∀ a, 0 ≤ a → Certified K R L p (D.W.monomial a)) :
    Certified K R L p f := by
  induction h with
  | input hu => exact hi _ hu
  | constant r => exact Certified.from_base (p := p) (H.constants r)
  | ordinary u => exact ho u
  | weight a ha => exact hw a ha
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.neg
  | mul _ _ ih ik => exact ih.mul ik
  | inv hf k ih => exact ih.inv k (hf.signed d w hg hs).mem w
  | diff _ v ih => exact H.diff ih v
  | germ _ he ih => exact ih.congr he
end Hilbert16.Insertion.Calculated
end
end -- module Hilbert16.Insertion.Certificate.Calculation
section -- module Hilbert16.Insertion.Certificate.Trace
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Certified
open Elimination Box Flags
open Cleared (velocity)
variable {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {K : GraphRules} {D : Chart} {L : HitFloor} {R : Subring (X → ℝ)} {p : D.box.X × D.box.Y → X}
public structure Trace (K : GraphRules) (R : Subring (X → ℝ)) (D : Chart) (L : HitFloor)
    (p : D.box.X × D.box.Y → X) : Prop where
  analytic : ∀ᶠ z in D.box.nearby, AnalyticAt ℝ p z
  coordinates : ∀ a v, Certified K R L p (velocity p a v)
namespace Trace
variable (h : Trace K R D L p)
include h
omit [FiniteDimensional ℝ X] in
theorem cleared : Cleared.ChartTrace R D L p :=
  ⟨h.analytic,fun a v => (h.coordinates a v).cleared⟩
theorem model (hc : ∀ c, (fun _ => c) ∈ R)
    (ha : ∀ f ∈ R, ∀ᶠ z in D.box.nearby, AnalyticAt ℝ f (p z))
    (hd : ∀ f ∈ R, ∀ v, Scales.diff f v ∈ R) : Model K R D L p := by
  refine ⟨hc,fun f hf => ((ha _ hf).and h.analytic).mono fun _ ht => ht.1.comp ht.2,?_⟩
  intro v f hf
  let b := Module.finBasis ℝ X
  let a := fun i => (b.coord i).toContinuousLinearMap
  let q := fun i => velocity p (a i) v * (Scales.diff f (b i) ∘ p)
  have hm : Certified K R L p (∑ i, q i) := (ring K R L p).sum_mem fun i _ =>
    (h.coordinates _ _).mul (from_base (hd _ hf (b i)))
  refine hm.congr ?_
  filter_upwards [ha f hf,h.analytic] with z hz hu
  rw [Scales.diff,fderiv_comp z hz.differentiableAt hu.differentiableAt,ContinuousLinearMap.comp_apply,Finset.sum_apply]
  change (∑ i, b.repr (fderiv ℝ p z v) i • fderiv ℝ f (p z) (b i)) = _
  simp only [← map_smul,← map_sum,b.sum_repr]
omit h [FiniteDimensional ℝ X]
theorem initial (hc : ∀ c, (fun _ => c) ∈ R) (q : D.box.X × D.box.Y →L[ℝ] X) :
    Trace K R D L q := by
  refine ⟨Eventually.of_forall q.analyticAt,fun a v => ?_⟩
  refine (from_base (p := q) (hc (a (q v)))).congr (Eventually.of_forall fun z => ?_)
  simp [velocity]
end Trace
theorem Trace.raw {S : Set (X → ℝ)} (ht : Trace K (RawTerm.ring S) D L p)
    {l : Filter X} (hp : Tendsto p D.box.ranges l) (hi : ∀ f ∈ S,Core l f) :
    Model K (RawTerm.ring S) D L p := by
  refine ht.model (fun c => RawTerm.const c) ?_ (fun _ h v => RawTerm.diff h v)
  intro u hu
  apply eventually_bind.mpr
  filter_upwards [hp.eventually (RawTerm.core hu hi).analytic,ht.analytic.filter_mono D.box.ranges_le_nearby] with z hy hx
  exact hx.continuousAt.eventually hy.eventually_analyticAt
end Hilbert16.Insertion.Certified
end
end -- module Hilbert16.Insertion.Certificate.Trace
section -- module Hilbert16.Insertion.Certificate.View
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U)
public structure Certified : Prop where
  available : X.available U
  terms : ∀ f ∈ U,Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p f
  trace : Insertion.Certified.Trace K (v.W.ring S) X.chart L v.p
theorem certified_ordinary (a : X.box.Y →L[ℝ] ℝ) :
    Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p (a ∘ Prod.snd) := by
  have h : (a.comp v.recover) ∘ Prod.snd ∈ v.W.ring S :=
    RawTerm.input (.inl (.inl (.inr ⟨_,rfl⟩)))
  have ht := (Insertion.Certified.from_base (D:=X.chart) (K:=K) (L:=L) (p:=v.p) h).add
    (Insertion.Certified.from_base (RawTerm.const (S:=v.W.inputs S) (a v.offset)))
  exact ht.congr (Eventually.of_forall fun z => (map_add a _ _).symm.trans (congrArg a (v.restored z)))
theorem certified_weight (a : Exponent X.chart.n) (ha : 0 ≤ a) :
    Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p (X.graph.W.monomial a) := by
  have h : X.system.W.monomial a ∘ v.W.physical ∈ v.W.ring S := RawTerm.input (.inr ⟨a,ha,rfl⟩)
  rw [X.graph.mono]
  exact (Insertion.Certified.from_base h).congr (v.agree.fun_comp _)
theorem certified_equation {F : X.box.Scalar} (h : Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p F) :
    ∃ e : v.Equation F,e.den ∘ v.p ∈ K.algebra X.chart := by
  obtain ⟨a,ha,b,hb,hd,hb',he⟩ := h
  refine ⟨⟨a,b,ha,hb,hd,?_⟩,hb'⟩
  filter_upwards [hd.nonzero,he] with z hz he
  rw [Pi.mul_apply,he]
  exact (div_mul_cancel₀ _ hz).symm
variable (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S,Core B.box.ranges f)
    (d : K.Differential) (w : K.WidthRules) (h : v.Certified)
include h hb hs in
theorem certified_model : Insertion.Certified.Model K (v.W.ring S) X.chart L v.p :=
  h.trace.raw v.goes (v.W.core hb hs v.c)
include d w h in
theorem certified_signed {f} (hf : Calculated X.chart L U f) : K.Signed X.chart f :=
  hf.signed d w (.intro X.graph X.good (K.algebra X.chart).zero_mem)
    (fun _ hu => .intro X.graph X.good (h.available _ hu))
include hb hs d w h
theorem certificate {f} (hf : Calculated X.chart L U f) :
    Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p f :=
  hf.certificate d w (.intro X.graph X.good (K.algebra X.chart).zero_mem)
    (fun _ hu => .intro X.graph X.good (h.available _ hu)) (v.certified_model hb hs h)
    h.terms v.certified_ordinary v.certified_weight
theorem equation {f} (hf : Calculated X.chart L U f) :
    ∃ e : v.Equation f,e.den ∘ v.p ∈ K.algebra X.chart :=
  v.certified_equation (v.certificate hb hs d w h hf)
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Certificate.View
section -- module Hilbert16.Insertion.Certificate.Equation
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U)
namespace Equation
variable {v} {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar} (e : v.Equation F)
    (hd : e.den ∘ v.p ∈ K.algebra X.chart) (hf : F∈K.algebra X.chart)
    (d : K.Differential) (w : K.WidthRules)
theorem row_certificate (u : v.W.Ord) :
    Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p (fun z => e.row z u) :=
  Insertion.Certified.from_base (R:=v.W.ring S) (p:=v.p) (D:=X.chart) (L:=L) (RawTerm.diff e.nh (0,u))
include hd in
theorem certifies : Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p F := by
  refine ⟨_,e.nh,_,e.dh,e.vis,hd,?_⟩
  filter_upwards [e.eq,e.vis.nonzero] with z hz hn
  exact (eq_div_iff hn).mpr hz.symm
include hd hf d in
theorem diagonal_signed (A : X.box.Axis) : e.diagonal A ∈ K.algebra X.chart :=
  (K.algebra X.chart).mul_mem hd (d.partials (.intro X.graph X.good hf) (0,A.dir)).mem
include hd hf d w in
theorem certified_inverse (hb : Core B.box.ranges B.graph.state) (hs : ∀ f∈S,Core B.box.ranges f)
    (h : v.Certified) (ht : A.RootGraph F t) :
    Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p (e.diagonal A)⁻¹ :=
  ((Insertion.Certified.from_base e.dh).mul ((v.certified_model hb hs h).diff (e.certifies hd) _)).inv
    (e.diagonal_divisor hb hs ht) (e.diagonal_signed hd hf d A) w
end Equation
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Certificate.Equation
section -- module Hilbert16.Insertion.Certificate.Carry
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
  (w : K.WidthRules) (hk : ∀ f ∈ K.algebra X.chart,f ∘ q ∈ K.algebra Y.chart)
include hr h hp w hk
theorem certified_carry {f} (hf : Insertion.Certified (D := X.chart) K (v.W.ring S) L v.p f) :
    Insertion.Certified (D := Y.chart) K (W.ring S) (L.pull hr.inc.tendsto_atTop) p (f ∘ q) := by
  obtain ⟨a,ha,b,hb,hd,hW,he⟩ := hf
  refine ⟨_,h.raw S ha,_,h.raw S hb,?_,w.germ (hk _ hW) (hp.symm.fun_comp b),?_⟩
  · exact (hr.pull hd (L.pull hr.inc.tendsto_atTop).visible_r).congr (hp.symm.fun_comp b)
  exact EventuallyEq.trans (hr.nearby.eventually he) (hp.symm.fun_comp (a/b))
theorem certified_carry_trace (hv : v.Certified) (g : Y.points × v.W.Inputs →L[ℝ] W.Inputs) (he : p = fun z => g (z,v.p (q z))) :
    Insertion.Certified.Trace K (W.ring S) Y.chart (L.pull hr.inc.tendsto_atTop) p := by
  have ht := hr.nearby.eventually v.trace.analytic
  refine ⟨?_,fun a u => ?_⟩
  · rw [he]
    exact ht.mono fun z hz => (g.analyticAt _).comp (analyticAt_id.prod (hz.comp (q.analyticAt _)))
  let t := a.comp g
  let b := t.comp (ContinuousLinearMap.inr ℝ Y.points v.W.Inputs)
  have hx := v.certified_carry hr h hp w hk (hv.trace.coordinates b (q u))
  have hc : Insertion.Certified (D := Y.chart) K (W.ring S) (L.pull hr.inc.tendsto_atTop) p (fun _ => t (u,0)) :=
    Insertion.Certified.from_base (K := K) (R := W.ring S) (D := Y.chart) (L := L.pull hr.inc.tendsto_atTop) (p := p) (RawTerm.const (t (u,0)))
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
end -- module Hilbert16.Insertion.Certificate.Carry
section -- module Hilbert16.Insertion.Certificate.Extend
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U)
namespace Certified
variable {v} (h : v.Certified) (w : K.WidthRules)
include h w
theorem parameter (a : K.Parameters) (P : Parameter) (hp : K.good (P.graph X.graph)) :
    (v.parameter P hp).Certified := by
  have hr := (Program.param X L U P hp).reads
  have hk := (a X.graph X.good P).2
  refine ⟨?_,?_,v.certified_carry_trace hr v.W.param .rfl w hk h (v.paramInputs P hp) rfl⟩
  · rintro _ ⟨f,hf,rfl⟩; exact hk f (h.available f hf)
  rintro _ ⟨f,hf,rfl⟩
  exact v.certified_carry hr v.W.param .rfl w hk (h.terms f hf)
theorem slot {J : HitFloor} (P : GraphLift X.graph (clock J))
    (hp : K.good P.graph) (hv : (L.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth)) :
    (v.slot P hp hv).Certified := by
  have hr := (Program.slot X L U P hp hv).reads
  obtain ⟨_,hw,hk⟩ := w.insert X.graph X.good J P
  refine ⟨?_,?_,v.certified_carry_trace hr (v.W.slot (.one P)) (v.slot_drop P hp hv) w hk h (v.slotInputs P hp) rfl⟩
  · rintro _ (rfl|⟨f,hf,rfl⟩)
    · exact hw
    exact hk f (h.available f hf)
  rintro _ (rfl|⟨f,hf,rfl⟩)
  · have hu : P.T.width ∘ (v.slotW P).physical ∈ (v.slotW P).ring S :=
      RawTerm.input (.inl (.inr ⟨P.T.width,.inr rfl,rfl⟩))
    exact (Insertion.Certified.from_base hu).congr ((v.slot_agree P hp hv).fun_comp P.T.width)
  exact v.certified_carry hr (v.W.slot (.one P)) (v.slot_drop P hp hv) w hk (h.terms f hf)
end Certified
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Certificate.Extend
section -- module Hilbert16.Insertion.Certificate.TraceRoot
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Certified
open Elimination Box
variable {K : GraphRules} {X : Type} {D : Chart} {L U : HitFloor} {R : Subring (X → ℝ)}
    {p : D.box.X × D.box.Y → X} {A : D.box.Axis} {t : A.rest.Scalar} {n : ℕ}
    (V : Scales A.rest n) {f : D.Scalar} (d : K.Differential) (w : K.WidthRules)
    (ht : A.RootGraph f t) (hd : Cleared.Preserves R D ⟨A.rest,n,V⟩ L U p (A.plan t))
    (hp : ∀ g ∈ K.algebra D, g ∘ A.plan t ∈ K.algebra ⟨A.rest,n,V⟩)
    (hm : Model K R D L p) (hf : Certified K R L p f) (hs : K.Signed D f)
include d w ht hd hp hm hf hs
theorem restriction (v : A.rest.X × A.rest.Y) :
    Certified (D:=⟨A.rest,n,V⟩) K R U (p ∘ A.plan t) (Scales.diff t v) := by
  have ha := (hm.smooth hf).filter_mono D.box.ranges_le_nearby
  obtain ⟨c,hc,hu⟩ := ht.derivative_limit ha
  let J := Scales.diff f (0,A.dir)
  have hv := stable_of_limit (hu.mono_left D.box.ranges_le_nearby) hc
  have hi : Certified K R L p J⁻¹ :=
    (hm.diff hf _).inv ⟨JointFactor.of_limit hc (hu.mono_left D.box.ranges_le_nearby),hv.visible L,hu.eventually_ne hc⟩
      (d.partials hs _).mem w
  exact (((hm.diff hf (A.flat v)).neg.mul hi).pull ht.nearby hd hp).congr (ht.derivative ha v).symm
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem Trace.root (h : Trace K R D L p) : Trace K R ⟨A.rest,n,V⟩ U (p ∘ A.plan t) := by
  have ha : ∀ᶠ z in A.rest.nearby, AnalyticAt ℝ (A.plan t) z :=
    eventually_bind.mpr (ht.plan_analytic.mono fun _ hz => hz.eventually_analyticAt)
  have hb := ht.nearby.eventually h.analytic
  refine ⟨(ha.and hb).mono (fun _ hz => hz.2.comp hz.1),fun a v => ?_⟩
  have hx := (h.coordinates a (A.flat v)).pull ht.nearby hd hp
  have hy := (h.coordinates a (0,A.dir)).pull ht.nearby hd hp
  have he := restriction V d w ht hd hp hm hf hs v
  refine (hx.add (he.mul hy)).congr ?_
  filter_upwards [ht.near_analytic,ha,hb] with z hz ha hb
  rw [Cleared.velocity,fderiv_comp z hb.differentiableAt ha.differentiableAt,ContinuousLinearMap.comp_apply,
    A.plan_diff hz.differentiableAt]
  simp only [map_add,map_smul,smul_eq_mul,Pi.add_apply,Pi.mul_apply,comp_apply,Cleared.velocity]
end Hilbert16.Insertion.Certified
end
end -- module Hilbert16.Insertion.Certificate.TraceRoot
section -- module Hilbert16.Insertion.Certificate.Root
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U)
namespace Certified
variable {v} (h : v.Certified) (hb : Core B.box.ranges B.graph.state) (hs : ∀ f∈S,Core B.box.ranges f)
    (d : K.Differential) (w : K.WidthRules)
    {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
    (ht : A.RootGraph F t) {H : StateGraph X.system A.rest} (hh : K.good H)
    (he : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ A.plan t)
include h hb hs d w
theorem restrict (hf : Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p F)
    (hf' : F∈K.algebra X.chart)
    (hd : Cleared.Preserves (v.W.ring S) X.chart H.chart L L v.p (A.plan t))
    (hp : ∀ u ∈ K.algebra X.chart,u ∘ A.plan t ∈ K.algebra H.chart)
    {T : (Vertex.of hh).fields} (ha : (Vertex.of hh).available T)
    (hT : ∀ f ∈ T, Insertion.Certified (D:=H.chart) K (v.W.ring S) L (v.p ∘ A.plan t) f) :
    (v.restrict hb hs ht hh he hf.cleared hd (T:=T) (fun _ hu => (hT _ hu).cleared)).Certified :=
  ⟨ha,hT,h.trace.root (A:=A) (D:=X.chart) (n:=H.chart.n) (U:=L) H.W d w ht hd hp (v.certified_model hb hs h) hf (.intro X.graph X.good hf')⟩
theorem root (hf : Calculated X.chart L U F)
    (hr : ReadsDivisors X.chart H.chart (A.plan t) id)
    (hp : ∀ u ∈ K.algebra X.chart,u ∘ A.plan t ∈ K.algebra H.chart) :
    (v.root hb hs ht hh he hf hr).Certified := by
  have hd := hr.preserves (R:=v.W.ring S) (L:=L) (p:=v.p) L.visible_r
  refine h.restrict hb hs d w ht hh he (v.certificate hb hs d w h hf) (v.certified_signed d w h hf).mem hd hp
    (T:=pulled U (A.plan t)) ?_ ?_
  · rintro _ ⟨f,hf,rfl⟩
    exact hp f (h.available f hf)
  rintro _ ⟨f,hf,rfl⟩
  exact (h.terms f hf).pull hr.nearby hd hp
theorem centre {m : ℕ} (T : X.Centre F A m)
    (hf : Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p F)
    {N : ℝ} (hm : ∀ᶠ i in atTop,|T.site.w i| ≤ N * L.r i) :
    (v.centre hb hs T w hf.cleared hm).Certified := by
  have hF : K.Signed X.chart F := .intro X.graph X.good T.field
  have hd := Cleared.preserves_centre (p:=v.p) (R:=v.W.ring S) T.C w X.good hF hm T.agree
  have H := v.certified_model hb hs h
  refine h.restrict hb hs d w (A.root_contact T.C) T.good T.agree (H.jet hf (m-1) A.dir)
    (GraphRules.Signed.pivot T.C hF).mem hd T.pull (T:={T.C.H}) ?_ ?_
  · rintro _ rfl; exact T.mass
  rintro _ rfl
  rw [← GraphRules.preMass_eq (B:=X.chart) T.C]
  exact (H.mass hf T.C).pull (A.root_contact T.C).nearby hd T.pull
end Certified
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Certificate.Root
section -- module Hilbert16.Insertion.Certificate.Start
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U)
namespace Certified
variable {v}
theorem start (h : B.available S) : (View.start B S L).Certified := by
  refine ⟨h,?_,Insertion.Certified.Trace.initial (D:=B.chart) (K:=K) (L:=L) (R:=(Workspace.start B).ring S) (fun c => RawTerm.const c) (includeStart B)⟩
  intro f hf
  have hp : f ∘ (Workspace.start B).original ∈ (Workspace.start B).ring S :=
    RawTerm.input (.inl (.inl (.inl ⟨f,hf,rfl⟩)))
  exact (Insertion.Certified.from_base hp).congr (Eventually.of_forall fun z => congrArg f (include_project B z))
variable (h : v.Certified)
include h
theorem same {T : X.fields} (hc : ∀ f ∈ T,Cleared (D:=X.chart) (v.W.ring S) L v.p f)
    (ha : X.available T) (hv : ∀ f ∈ T,Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p f) :
    ({v with terms:=hc} : View B S X L T).Certified := ⟨ha,hv,h.trace⟩
theorem evaluate (hb : Core B.box.ranges B.graph.state) (hs : ∀ f∈S,Core B.box.ranges f)
    (d : K.Differential) (w : K.WidthRules) {T : X.fields} (he : ∀ f ∈ T,Calculated X.chart L U f) :
    (v.evaluate hb hs he).Certified :=
  ⟨fun _ ht => (v.certified_signed d w h (he _ ht)).mem,fun _ ht => v.certificate hb hs d w h (he _ ht),h.trace⟩
theorem sub (σ : ℕ → ℕ) (hs : StrictMono σ) : (v.sub σ hs).Certified := by
  have hr := (Program.sub X L U σ hs).reads
  have hp : ∀ f∈K.algebra X.chart, f ∘ id ∈ K.algebra (X.sub σ hs).chart :=
    fun _ h => ((GraphRules.Signed.intro X.graph X.good h).sub σ hs).mem
  have hu {f} (hf : Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p f) :
      Insertion.Certified (D:=(X.sub σ hs).chart) K (v.W.ring S) (L.pull hs.tendsto_atTop) v.p f :=
    hf.pull hr.nearby (hr.preserves (L.pull hs.tendsto_atTop).visible_r) hp
  exact ⟨fun _ hf => hp _ (h.available _ hf),fun _ hf => hu (h.terms _ hf),
    ⟨h.trace.analytic,fun a u => hu (h.trace.coordinates a u)⟩⟩
end Certified
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Certificate.Start
section -- module Hilbert16.Insertion.Certificate.Steps
end -- module Hilbert16.Insertion.Certificate.Steps
section -- module Hilbert16.Insertion.OrderedExtra
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {T : Y.fields} {J N : HitFloor} {g : Y.points → X.points}
  {v : View B S X L U} {w : View B S Y J T}
  {x : ℕ → X.points} {y : ℕ → Y.points}
namespace Surface.Ordered
variable {s : v.Surface} (h : s.Ordered) (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
include h
theorem parameter (P : Parameter) (hp : K.good (P.graph X.graph)) : (s.parameter hb hs P hp).Ordered := by
  intro N x hx
  let M := v.W.paramExtra
  let Y := Vertex.of hp
  have hr := (Program.param X L U P hp).reads
  let k : Project v (v.parameter P hp) (P.old X.box) := ⟨v.W.param,hr.nearby,.rfl,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  have hh := h (k.arrives (P.goes X.box) hx)
  have he : M.prev X.box.Y ∘ Y.native ∘ x =ᶠ[atTop] X.native ∘ P.old X.box ∘ x := .rfl
  exact hh.lift M he
theorem slot {I : HitFloor} (P : GraphLift X.graph (clock I)) (hp : K.good P.graph)
    (hv : (L.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth)) :
    (s.slot hb hs P hp hv).Ordered := by
  intro N x hx
  let M := v.W.slotExtra (.one P)
  let Y := Vertex.of hp
  have hr := (Program.slot X L U P hp hv).reads
  let k : Project v (v.slot P hp hv) P.old :=
    ⟨v.W.slot (.one P),hr.nearby,v.slot_drop P hp hv,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  have hh := h (k.arrives P.goes hx)
  have he : M.prev X.box.Y ∘ Y.native ∘ x =ᶠ[atTop] X.native ∘ P.old ∘ x :=
    Eventually.of_forall fun i => Prod.ext (X.graph.free.apply_symm_apply _).symm rfl
  exact hh.lift M he
end Surface.Ordered
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.OrderedExtra
section -- module Hilbert16.Insertion.OrderedFactor
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {T : Y.fields} {J N : HitFloor} {g : Y.points → X.points}
  {v : View B S X L U} {w : View B S Y J T}
  {x : ℕ → X.points} {y : ℕ → Y.points}
variable {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
    (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
    (d : K.Differential) (w' : K.WidthRules) (e : v.Equation F)
    (hf : F ∈ K.algebra X.chart) (he : e.den ∘ v.p ∈ K.algebra X.chart)
theorem factor_eq (v : View B S X L U) (a : Exponent X.chart.n) :
    v.W.factor a ∘ v.p =ᶠ[X.box.nearby] X.graph.W.monomial a := by
  rw [X.graph.mono]
  exact v.agree.fun_comp _
include hb hs he d w' in
theorem Equation.normalizer :
    ∃ a : Exponent X.chart.n, 0 ≤ a ∧ (∃ c : ℝ, c ≠ 0 ∧
      Tendsto (X.graph.W.normalize a (e.den ∘ v.p)) X.box.ranges (𝓝 c)) ∧
      Core X.box.ranges (X.graph.W.normalize a (e.den ∘ v.p)) ∧
      Divisor X.chart L (v.W.factor a ∘ v.p) := by
  obtain ⟨a,c,hc,ht⟩ := e.vis.joint
  let g := X.graph.W.normalize a (e.den ∘ v.p)
  have hg := d.core w' ((GraphRules.Signed.intro X.graph X.good he).normalize a) (bounded_of_limit ht)
  have ha : 0 ≤ a := by
    by_contra! hn
    have ht' := tendsto_inv_atTop_zero.comp (X.graph.W.large hn X.box.b)
    obtain ⟨b,hh⟩ := (RawTerm.core e.dh (v.W.core hb hs v.c)).value
    have hd : Tendsto g X.box.ranges (𝓝 0) := by
      change Tendsto ((e.den ∘ v.p) / X.graph.W.monomial a) _ _
      rw [div_eq_inv_mul]
      exact ht'.zero_mul_isBoundedUnder_le ⟨b,v.goes.eventually hh⟩
    exact hc (tendsto_nhds_unique (ht.comp X.box.hits) (hd.comp X.box.hits))
  have hv : L.Visible (X.chart.values (X.graph.W.monomial a)) := by
    have hi : Tendsto (g ∘ X.box.atHit) atTop (𝓝 c) := ht.comp X.box.hits
    have hl := (Floor.visible_of_limit (D := L) (hi.inv₀ hc) (inv_ne_zero hc)).mul e.vis.visible
    refine hl.congr ?_
    filter_upwards [e.vis.visible.nonzero] with i hi
    change (_ / _)⁻¹ * e.den (v.p (X.box.atHit i)) = _
    rw [inv_div]
    exact div_mul_cancel₀ _ hi
  exact ⟨a,ha,⟨c,hc,ht⟩,hg,(Divisor.weight a hv).congr (v.factor_eq a).symm⟩
theorem Equation.quotient (a : Exponent X.chart.n) :
    (e.num / v.W.factor a) ∘ v.p =ᶠ[X.box.nearby] F * (X.graph.W.normalize a (e.den ∘ v.p)) := by
  filter_upwards [e.eq,v.factor_eq a] with z hz he
  change (e.num ∘ v.p) z / (v.W.factor a ∘ v.p) z = _
  rw [hz,he,Pi.mul_apply,mul_div_assoc]
  rfl
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.OrderedFactor
section -- module Hilbert16.Insertion.OrderedRegular
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {T : Y.fields} {J N : HitFloor} {g : Y.points → X.points}
  {v : View B S X L U} {w : View B S Y J T}
  {x : ℕ → X.points} {y : ℕ → Y.points}
variable {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
    (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
    (d : K.Differential) (w' : K.WidthRules) (e : v.Equation F)
    (hf : F ∈ K.algebra X.chart) (he : e.den ∘ v.p ∈ K.algebra X.chart)
include hb hs d w' hf he in
theorem Equation.regular (ht : A.RootGraph F t) {z : ℕ → A.rest.X × A.rest.Y}
    (hz : Tendsto z atTop A.rest.ranges) (h : v.Arrives N (A.plan t ∘ z)) :
    ∃ a : Exponent X.chart.n, 0 ≤ a ∧ N.Visible (v.W.factor a ∘ v.p ∘ A.plan t ∘ z) ∧
      (Split.of A).Regular z ((e.num / v.W.factor a) ∘ v.p) t := by
  obtain ⟨a,ha,⟨c,hc,hg⟩,hg',hv⟩ := e.normalizer hb hs d w' he
  let g := X.graph.W.normalize a (e.den ∘ v.p)
  have hv' := h.visible _ (RawTerm.input (.inr ⟨a,ha,rfl⟩)) hv
  have hk : Core X.box.ranges F := d.core w' (.intro X.graph X.good hf) (bounded_of_limit ht.base)
  have hr := solves_at ht hk.analytic hz
  obtain ⟨b,hb,hj⟩ := hr.slope
  have he' : (Split.of A).Regular z (F*g) t := by
    refine ⟨⟨A.t,ht.limit.comp hz⟩,hr.root,?_,(hk.smul hg').refine h.limit,c*b,mul_ne_zero hc hb,?_⟩
    · filter_upwards [hr.eqn] with i hi
      filter_upwards [hi] with p hp
      exact mul_eq_zero_of_left hp _
    refine ((hg.comp h.limit).mul hj).congr' ?_
    filter_upwards [hr.eqn,hr.field,h.limit.eventually hg'.analytic] with i hz hf hg
    have he : F (A.plan t (z i)) = 0 := hz.eq_of_nhds
    change g (A.plan t (z i)) * fderiv ℝ F (A.plan t (z i)) (0,A.dir) = fderiv ℝ (F*g) (A.plan t (z i)) (0,A.dir)
    change AnalyticAt ℝ g (A.plan t (z i)) at hg
    rw [fderiv_mul hf.differentiableAt hg.differentiableAt,he,zero_smul,zero_add]; rfl
  exact ⟨a,ha,hv',he'.congr (h.limit.eventually (eventually_bind.mp (e.quotient a).symm))⟩
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.OrderedRegular
section -- module Hilbert16.Insertion.OrderedSolve
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {T : Y.fields} {J N : HitFloor} {g : Y.points → X.points}
  {v : View B S X L U} {w : View B S Y J T}
  {x : ℕ → X.points} {y : ℕ → Y.points}
variable {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
    (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
    (d : K.Differential) (w' : K.WidthRules) (e : v.Equation F)
    (hf : F ∈ K.algebra X.chart) (he : e.den ∘ v.p ∈ K.algebra X.chart)
variable {H : StateGraph X.system A.rest} (hh : K.good H)
    (hp : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ A.plan t)
include hp in
theorem root_free : H.free = X.graph.free := by
  let p := ContinuousLinearMap.fst ℝ X.box.X A.E
  let a := H.free.toContinuousLinearMap.comp p
  let b := X.graph.free.toContinuousLinearMap.comp p
  have h : a =ᶠ[A.rest.nearby] b := hp.fun_comp Prod.fst
  obtain ⟨_,hu⟩ := (A.rest.hits.eventually (eventually_bind.mp h)).exists
  have he := EventuallyEq.fderiv_eq (𝕜 := ℝ) hu
  rw [a.fderiv,b.fderiv] at he
  exact ContinuousLinearEquiv.ext <| funext fun v => DFunLike.congr_fun he (v,0)
namespace Surface.Ordered
variable {s : v.Surface} (ho : s.Ordered)
    (ht : A.RootGraph F t) (hf' : Cleared (D := X.chart) (v.W.ring S) L v.p F)
    (hd : Cleared.Preserves (v.W.ring S) X.chart H.chart L L v.p (A.plan t))
    {M : (Vertex.of hh).fields}
    (hT : ∀ f ∈ M, Cleared (D := H.chart) (v.W.ring S) L (v.p ∘ A.plan t) f)
include ho d w' hf he
set_option maxHeartbeats 800000 in
theorem solve : (s.solve hb hs ht hh hp hf' hd hT e).Ordered := by
  intro N z hz
  let Y := Vertex.of hh
  let C := Split.of A
  let u := t ∘ Y.native.symm
  let q := Y.native ∘ z
  let V := v.restrict hb hs ht hh hp hf' hd hT
  let E := s.solve hb hs ht hh hp hf' hd hT e
  let p : Project v V (A.plan t) := ⟨.same v.W,ht.nearby,.rfl,hd⟩
  have hv := p.arrives ht.plan_goes hz
  obtain ⟨a,ha,hb',hr⟩ := e.regular hb hs d w' hf he ht hz.limit hv
  have hA : X.native.symm ∘ C.plan u = A.plan t ∘ Y.native.symm := by
    funext z
    refine Prod.ext ?_ rfl
    change X.graph.free.symm z.1 = H.free.symm z.1
    rw [root_free hp]
  have hq : Y.native.symm ∘ q =ᶠ[atTop] z := Eventually.of_forall fun i => Y.native.symm_apply_apply _
  have hx : C.plan u ∘ q =ᶠ[atTop] X.native ∘ A.plan t ∘ z := by
    filter_upwards [hq] with i hi
    apply X.native.symm.injective
    exact (congrFun hA _).trans ((congrArg (A.plan t) hi).trans (X.native.symm_apply_apply _).symm)
  have ht' := hr.pre (A := C) (C := C) (s := t) X.native.symm.toContinuousLinearMap Y.native.symm.toContinuousLinearMap hq hA
    (show X.native.symm (0,C.dir) = (0,C.dir) from Prod.ext (map_zero X.graph.free.symm) rfl)
  have he' : Implicit.NearEq atTop (C.plan u ∘ q) (v.p ∘ X.native.symm) (v.W.trace v.states) := by
    filter_upwards [hx,hv.limit.eventually (eventually_bind.mp v.states_eq)] with i hi hg
    rw [hi]
    have hj := X.native.symm.continuous.tendsto (X.native ((A.plan t ∘ z) i))
    rw [X.native.symm_apply_apply] at hj
    filter_upwards [hj.eventually hg] with r hr
    exact hr.symm.trans (congrArg _ (X.native.apply_symm_apply _))
  have hv' : N.Visible (v.W.factor a ∘ v.W.trace v.states ∘ C.plan u ∘ q) := by
    refine hb'.congr ?_
    filter_upwards [he',hx] with i he hx
    apply congrArg (v.W.factor a)
    change v.p _ = v.W.trace v.states ((C.plan u ∘ q) i)
    rw [← he.eq_of_nhds,hx]
    exact congrArg v.p (X.native.symm_apply_apply _).symm
  have head : v.W.Stack E.F N v.states (C.plan u ∘ q) :=
    ((ho hv).extend (G := E.F) (ContinuousLinearMap.fst ℝ s.E ℝ) rfl).germ (Eventually.of_forall fun _ => .rfl) hx.symm
  let a' := ContinuousLinearMap.snd ℝ s.E ℝ
  have hm : C.Regular q (v.W.row E.F a' a ∘ v.W.trace v.states) u :=
    ht'.congr (he'.mono fun _ h => h.fun_comp (e.num / v.W.factor a))
  have hs' := Workspace.Stack.solve C u v.states q head a' a ha hv' hm
  have hf' : v.states ∘ C.plan u = V.states := funext fun z => congrArg (Prod.snd ∘ v.p) (congrFun hA z)
  rw [hf'] at hs'
  exact hs'
end Surface.Ordered
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.OrderedSolve
section -- module Hilbert16.Insertion.OrderedProgram
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
variable {T : Y.fields} {σ : ℕ → ℕ} {g : Y.points → X.points}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
include hb hs d w a
set_option maxHeartbeats 1200000 in
theorem Program.ordered (p : Program K X L U Y T σ g) {v : View B S X L U} {s : v.Surface}
    (hv : v.Certified) (ho : s.Ordered) :
    ∃ v' : View B S Y (L.pull p.reads.inc.tendsto_atTop) T, ∃ t : v'.Surface,
      View.Walk B S hb hs v v' σ g ∧ v'.Certified ∧ t.Ordered ∧ Nonempty (s.Inherits t g) := by
  induction p with
  | evaluate _ _ _ _ he =>
    exact ⟨v.evaluate hb hs he,_,.same _ _,hv.evaluate hb hs d w he,ho.same _,⟨s.inherits_same _⟩⟩
  | sub _ _ _ σ hi => exact ⟨_,_,.sub _ _ _,hv.sub σ hi,ho.sub σ hi,⟨s.inherits_sub σ hi⟩⟩
  | param _ _ _ P hp => exact ⟨_,_,.param _ _ _,hv.parameter w a P hp,ho.parameter hb hs P hp,⟨s.inherits_parameter hb hs P hp⟩⟩
  | slot _ _ _ P hp hm => exact ⟨_,_,.slot _ _ _ _,hv.slot w P hp hm,ho.slot hb hs P hp hm,⟨s.inherits_slot hb hs P hp hm⟩⟩
  | root X L U hf ht hit hh he pull =>
    have hr := (Program.root X L U hf ht hit hh he pull).reads
    have hd := hr.preserves (R := v.W.ring S) (p := v.p) L.visible_r
    obtain ⟨e,hg⟩ := v.equation hb hs d w hv hf
    have hf' := v.clears hb hs hf
    let v' := v.root hb hs ht hh he hf hr
    refine ⟨v',s.solve hb hs ht hh he hf' hd v'.terms e,.solve v ht hh he hf' hd _,
      hv.root hb hs d w ht hh he hf hr pull,?_,⟨s.inherits_solve hb hs ht hh he hf' hd v'.terms e⟩⟩
    exact ho.solve hb hs d w e (v.certified_signed d w hv hf).mem hg hh he ht hf' hd v'.terms
  | append _ _ _ ih ik =>
    obtain ⟨v',t,hv',ht,ho,⟨i⟩⟩ := ih hv ho
    obtain ⟨v'',r,hw',hr,ho,⟨j⟩⟩ := ik ht ho
    exact ⟨v'',r,hv'.append hw',hr,ho,⟨i.append j⟩⟩
  | germ _ he ih =>
    obtain ⟨v',t,hv',ht,ho,⟨i⟩⟩ := ih hv ho
    exact ⟨v',t,hv'.germ he,ht,ho,⟨i.germ he⟩⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.OrderedProgram
section -- module Hilbert16.Insertion.OrderedImage
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace Vertex.Centre
variable {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ} {C : X.Centre F A m}
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
include d w a
theorem Image.ordered_square (I : C.Image) (h : L.Visible C.site.mass)
    (hb : Core X.box.ranges X.graph.state) :
    ∃ v : View C.lower {C.C.H} I.result.Y (L.pull I.result.R.inc.tendsto_atTop) ∅, ∃ s : v.Surface,
      v.address =ᶠ[I.result.Y.box.nearby] I.lift.forward ∧ s.Square (D := A.rest) v.W.original ∧ v.Widths ∧ s.Ordered := by
  have hG := C.graph_core d w hb
  have hH : ∀ f ∈ ({C.C.H} : C.lower.fields), Core A.rest.ranges f := by rintro _ rfl; exact C.mass_core d w
  have hm : C.lower.available {C.C.H} := by rintro _ rfl; exact C.mass
  have p := I.result.program L h
  obtain ⟨v,s,hv,_,ho,_⟩ := p.ordered hG hH d w a (View.Certified.start hm) (View.Surface.ordered_start C.lower _ L)
  have he : v.address =ᶠ[I.result.Y.box.nearby] I.result.R.map := by
    simpa only [View.start_address,id_comp] using hv.projects.2
  rw [I.forward]
  refine ⟨v,s,he,s.square hG hH (D := A.rest) _ (I.result.valid.2 L h).1 (L.pull I.result.R.inc.tendsto_atTop).visible_r 0 ?_,
    hv.starts_widths w,ho⟩
  exact he.mono fun _ h => (add_zero _).trans h
end Vertex.Centre
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.OrderedImage
section -- module Hilbert16.Insertion.First.Replay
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
variable (S : P.start.Return) (e : Exponent (B.system.n+1))
public abbrev budget := N.pull S.index_inc.tendsto_atTop
public abbrev shadowHits := B.native ∘ B.box.atHit ∘ τ ∘ S.index
public def Accurate := Tendsto (fun i => S.width (S.Y.box.atHit i) / N.r (S.index i)) atTop (𝓝 1)
public structure Replay where
  Q : S.setup.Cursor B.box.Y
  ξ : ℕ → S.Y.points
  matched : S.setup.project ∘ ξ =ᶠ[atTop] v.W.trace v.states ∘ P.shadowHits S
  path : Program K S.Y (P.budget S) (P.outer_fields S) Q.Z (pulled (P.outer_fields S) Q.forward) id Q.forward
  zero : r.value n ∘ S.p ∘ Q.forward =ᶠ[Q.Z.box.nearby] 0
  jets : ∀ j ≤ m, ∀ k, ∃ b > 0, Implicit.Jets atTop (clock (P.budget S)) b
    (Q.shadow (P.shadowHits S) ξ) Q.Z.box.atHit k
    (C.oldCoefficient v.W e j ∘ S.setup.project ∘ Q.ref v.states)
    (fun z => C.C.coeff (v.W.original (S.rest (Q.forward z))) j / S.mu e Q.forward z^(m-j))
end Hilbert16.Insertion.Vertex.Centre.Placement
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
public def Replays (K : GraphRules) : Prop :=
  ∀ {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ} {C : X.Centre F A m}
    {B : Vertex K} {T : B.fields} {L : HitFloor} {v : View C.lower {C.C.H} B L T} {s : v.Surface}
    {t : C.Raised (input_goes v)} (r : Trials v s t) {σ τ : ℕ → ℕ} (hσ : StrictMono σ) (N : HitFloor)
    {e : Exponent (B.system.n+1)} {M : ℝ},
    Core X.box.ranges X.graph.state → StrictMono τ → 0 < e →
    (∀ j ≤ m, Core B.box.ranges (C.oldCoefficient v.W e j ∘ v.p)) →
    s.Ordered → s.Square (D := A.rest) v.W.original → v.Widths →
    N.Visible (L.r ∘ τ) → N.Visible (B.chart.values (B.chart.W.monomial e) ∘ τ) →
    (∀ᶠ i in atTop, v.address (B.box.atHit (τ i)) = A.rest.atHit (σ i)) →
    (∀ᶠ i in atTop, |C.site.w (σ i)| ≤ M * N.r i) →
    ∀ᶠ k in atTop, ∀ᶠ n in atTop, ∀ (P : Placement r hσ τ N n k) (S : P.start.Return),
      P.Accurate S → Nonempty (P.Replay S e)
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Replay
section -- module Hilbert16.Insertion.First.Ready
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Placement
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ τ : ℕ → ℕ} {hσ : StrictMono σ} {N : HitFloor}
    {n k : ℕ} (P : Placement r hσ τ N n k)
public structure Ready : Prop where
  base : Core X.box.ranges X.graph.state
  seq : Tendsto τ atTop atTop
  inherited : N.Visible (L.r ∘ τ)
  widths : v.Widths
  square : s.Square (D := A.rest) v.W.original
  inverse : Controls N (r.jacobian (ContinuousLinearMap.id ℝ _) n ∘ P.position)
    (fun _ => ContinuousLinearMap.id ℝ _)
variable (S : P.start.Return)
theorem Accurate.visible {P : Placement r hσ τ N n k} {S : P.start.Return} (h : P.Accurate S) : (P.budget S).Visible (S.width ∘ S.Y.box.atHit) :=
  (P.budget S).visible_r.of_ratio h one_ne_zero
public def source (_P : Placement r hσ τ N n k) := (extends_floor N hσ).choose
theorem source_visible : (P.source.pull hσ.tendsto_atTop).Visible N.r := (extends_floor N hσ).choose_spec
namespace Replay
variable {P S} {e : Exponent (B.system.n+1)} (R : P.Replay S e)
    (h : P.Ready) (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (ha : P.Accurate S) {J : HitFloor}
public abbrev Z := R.Q.Z
public abbrev output := S.outputMap R.Q.forward
public abbrev weight := S.mu e R.Q.forward
include h in
theorem rank_eq : rank R.Z.box = rank X.box :=
  S.final_rank R.Q (View.Surface.Regular.rank s (.all _) (View.Surface.Regular.all s h.square)) s.dim
include h d w ha in
theorem controls : Controls (P.budget S) (fderiv ℝ R.output ∘ R.Z.box.atHit)
    (fun _ => ContinuousLinearMap.id ℝ _) :=
  S.final_inverse R.Q R.path ha.visible (P.budget S).visible_r (r.core d w h.base n) h.inverse R.zero
include h d w a ha in
theorem ready (hj : (J.pull hσ.tendsto_atTop).Visible N.r) :
    Program K X J {F} S.Y (P.outer_fields S) S.indices S.original :=
  P.outer_program d w a h.seq h.inherited h.widths S h.base J hj
    (ha.visible.transfer (hj.pull S.index_inc.tendsto_atTop))
public def completion : C.Finish R.Z :=
  S.finish d w a R.Q.first.toContinuousLinearMap R.Q.linear (R.rank_eq h)
    (ready h d w a ha P.source_visible) (R.path.transfer (P.source_visible.pull S.index_inc.tendsto_atTop))
    (.inl rfl) (P.outer_field S) (ha.visible.transfer (P.source_visible.pull S.index_inc.tendsto_atTop))
    ((R.controls h d w ha).transfer (P.source_visible.pull S.index_inc.tendsto_atTop))
theorem record (hj : (J.pull hσ.tendsto_atTop).Visible N.r) : (R.completion h d w a ha).Record J := by
  have he := hj.pull S.index_inc.tendsto_atTop
  exact ⟨S.output_program (ready h d w a ha hj) (R.path.transfer he) (.inl rfl) (P.outer_field S),
    (ha.visible.transfer he).congr (S.output_hit R.path).symm,(R.controls h d w ha).transfer he⟩
end Replay
end Hilbert16.Insertion.Vertex.Centre.Placement
end
end -- module Hilbert16.Insertion.First.Ready
section -- module Hilbert16.Insertion.First.Choice
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Image
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} (I : C.Image)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hr : Replays K)
variable {τ : ℕ → ℕ} {e : Exponent (I.Y.system.n+1)} {L N : HitFloor}
theorem width_order (he : I.lift.width = I.Y.chart.W.monomial e) : 0 < e := by
  have ht := I.lift.small.comp I.Y.box.hits
  rw [he] at ht
  rcases lt_trichotomy e 0 with hn|rfl|hp
  · exact (not_tendsto_nhds_of_tendsto_atTop ((I.Y.chart.W.large hn _).comp I.Y.box.hits) _ ht).elim
  · rw [Scales.one] at ht
    exact (one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℝ))) ht)).elim
  exact hp
public structure Choice (hτ : StrictMono τ) (e : Exponent (I.Y.system.n+1)) (N : HitFloor) where
  L : HitFloor
  v : View C.lower {C.C.H} I.Y L ∅
  align : v.address =ᶠ[I.Y.box.nearby] I.lift.forward
  s : v.Surface
  t : C.Raised (input_goes v)
  r : Trials v s t
  n : ℕ
  k : ℕ
  P : Placement r (I.lift.inc.comp hτ) τ N n k
  ready : P.Ready
  replay : ∀ S : P.start.Return, P.Accurate S → Nonempty (P.Replay S e)
include d w a hb hr in
theorem choose (hτ : StrictMono τ) (he : I.lift.width = I.Y.chart.W.monomial e) (hL : L.Visible C.site.mass)
    (hs : N.Visible (L.r ∘ I.lift.σ ∘ τ)) (hμ : N.Visible (I.lift.widths ∘ τ)) {M : ℝ}
    (hm : ∀ᶠ i in atTop, |I.lift.heights (τ i)| ≤ M * N.r i) : Nonempty (I.Choice hτ e N) := by
  let J := L.pull I.result.R.inc.tendsto_atTop
  have hv : N.Visible (J.r ∘ τ) := by
    rw [I.index] at hs
    exact hs
  have hu : N.Visible (I.Y.chart.values (I.Y.chart.W.monomial e) ∘ τ) := by rwa [← he]
  obtain ⟨v,s,hv',sq,hW,ord⟩ := I.ordered_square d w a hL hb
  obtain ⟨t⟩ := C.raised_contact (input_goes v)
  obtain ⟨r⟩ := exists_trials v s d w hb t
  have hi : ∀ᶠ i in atTop, v.address (I.Y.box.atHit (τ i)) = A.rest.atHit (I.lift.σ (τ i)) :=
    hτ.tendsto_atTop.eventually (((I.Y.box.hits.eventually (hv'.filter_mono I.Y.box.ranges_le_nearby)).and I.lift.hit).mono
      fun _ h => h.1.trans h.2)
  have hf (j : ℕ) (hj : j ≤ m) : Core I.Y.box.ranges (C.oldCoefficient v.W e j ∘ v.p) :=
    (I.coefficient_core ⟨L,hL⟩ d w j hj).germ (eventually_bind.mp (I.coefficient_eq v hv' he j).symm)
  have ht := I.lift.inc.comp hτ
  obtain ⟨k₀,hk⟩ := r.placed_control d w hτ.tendsto_atTop hv hb ht sq hi hm
  have h := hr r ht N hb hτ (I.width_order he) hf ord sq hW hv hu hi hm
  obtain ⟨k,hk₀,hn⟩ := ((eventually_ge_atTop k₀).and h).exists
  obtain ⟨n,hp,hc,⟨P⟩⟩ := (hn.and (hk.and (r.place ht d w a hb sq hτ.tendsto_atTop hi hv hm k))).exists
  exact ⟨J,v,hv',s,t,r,n,k,P,⟨hb,hτ.tendsto_atTop,hv,hW,sq,hc k hk₀ P⟩,hp P⟩
end Hilbert16.Insertion.Vertex.Centre.Image
end
end -- module Hilbert16.Insertion.First.Choice
section -- module Hilbert16.Insertion.First.Compare
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Image
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} (I : C.Image)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hr : Replays K)
variable {L N : HitFloor} {τ : ℕ → ℕ} {e : Exponent (I.Y.system.n+1)}
    {v : View C.lower {C.C.H} I.Y L ∅} {s : v.Surface} {t : C.Raised (input_goes v)} {r : Trials v s t}
    (hτ : StrictMono τ) {n k : ℕ} {P : Placement r (I.lift.inc.comp hτ) τ N n k}
    {S : P.start.Return} (R : P.Replay S e) (h : P.Ready) (ha : P.Accurate S)
    (hu : ∃ J : HitFloor,J.Visible C.site.mass)
    (hv : v.address =ᶠ[I.Y.box.nearby] I.lift.forward) (hw : I.lift.width = I.Y.chart.W.monomial e)
theorem replay_eq (j : ℕ) : (R.completion h d w a ha).normalized R.weight j =
    (fun z => C.C.coeff (v.W.original (S.rest (R.Q.forward z))) j / S.mu e R.Q.forward z^(m-j)) := by
  funext z
  change C.C.coeff (A.unpack (S.original (R.Q.forward z))).1 j / _ = _
  rw [S.original_rest]
include hu hv hw in
theorem replay_ordinary (j : ℕ) (hj : j ≤ m) :
    ∃ G : I.Y.box.Y → ℝ, JetTest.Ordinary R.Z.box ((R.completion h d w a ha).normalized R.weight j)
      (JetTest.transferred R.Q.originalAxis G) := by
  have ht := (I.Y.box.hits.comp hτ.tendsto_atTop).comp S.index_inc.tendsto_atTop
  have hs := (R.completion h d w a ha).smooth_weight j (S.mu_signed e w R.path) (S.mu_joint e R.path).monomial
  refine I.reference_jets (N := P.budget S) v hv hw R.Q R.matched ht hu _ hj hs ?_
  rw [I.replay_eq d w a hτ R h ha j]
  intro k
  obtain ⟨b,hb,hk⟩ := R.jets j hj k
  exact ⟨b,hb,jets_symm hk⟩
include hu hv hw in
theorem replay_fixed (he : S.Bounded e) (j : ℕ) (hj : j ≤ m) :
    JetTest.Fixed {S.finalAxis he R.Q} ((R.completion h d w a ha).absCoeff j) := by
  obtain ⟨g,hg⟩ := I.replay_ordinary d w a hτ R h ha hu hv hw j hj
  have ht : R.weight = (R.completion h d w a ha).width := S.mu_width e he
  rw [ht] at hg
  exact hg.fixed R.Q.originalAxis (by rintro _ rfl; exact S.final_dir he R.Q)
include hu hv hw in
theorem replay_controlled (j : ℕ) (hj : j ≤ m) :
    JetTest.Controlled R.Z.box ((R.completion h d w a ha).normalized R.weight j) :=
  (I.replay_ordinary d w a hτ R h ha hu hv hw j hj).choose_spec.controlled
end Hilbert16.Insertion.Vertex.Centre.Image
end
end -- module Hilbert16.Insertion.First.Compare
section -- module Hilbert16.Insertion.First.Mass
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Image
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} (I : C.Image)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hr : Replays K)
variable {L N : HitFloor} {τ : ℕ → ℕ} {e : Exponent (I.Y.system.n+1)}
    {v : View C.lower {C.C.H} I.Y L ∅} {s : v.Surface} {t : C.Raised (input_goes v)} {r : Trials v s t}
    (hτ : StrictMono τ) {n k : ℕ} {P : Placement r (I.lift.inc.comp hτ) τ N n k}
    {S : P.start.Return} (R : P.Replay S e) (h : P.Ready) (ha : P.Accurate S)
    (hu : ∃ J : HitFloor,J.Visible C.site.mass)
    (hv : v.address =ᶠ[I.Y.box.nearby] I.lift.forward) (hw : I.lift.width = I.Y.chart.W.monomial e)
theorem replay_width : Tendsto (fun i => (R.completion h d w a ha).size i / N.r (S.index i)) atTop (𝓝 1) :=
  ha.congr' ((S.output_hit R.path).mono fun _ hi => congrArg (· / _) hi.symm)
theorem replay_mass (hN : N.r = I.lift.widths ∘ τ) :
    Tendsto (R.completion h d w a ha).mass atTop (𝓝 I.lift.limit) := by
  let Z := R.completion h d w a ha
  let l := 2*m.factorial
  have hu := I.lift.unit_ratio.comp (hτ.comp S.index_inc).tendsto_atTop
  have ht := I.replay_width d w a hτ R h ha
  rw [hN] at ht
  have hg := hu.div (ht.pow l) (by simp)
  rw [one_pow,div_one] at hg
  refine hg.congr' (Eventually.of_forall fun i => ?_)
  have hn : I.lift.widths (τ (S.index i)) ≠ 0 := (I.lift.width_pos _).ne'
  change (C.site.mass (S.indices i) / I.lift.widths (τ (S.index i))^l) /
    (Z.size i / I.lift.widths (τ (S.index i)))^l = _
  rw [div_pow,div_div_div_cancel_right₀ (pow_ne_zero _ hn)]
  rfl
include hw in
theorem replay_relative (hn : N.Visible (I.lift.widths ∘ τ))
    (hz : Tendsto (fun i => I.lift.widths (τ i) / N.r i) atTop (𝓝 0)) :
    Tendsto (R.Z.chart.values (R.weight / (R.completion h d w a ha).width)) atTop (𝓝 0) := by
  have he := I.width_order hw
  have hm : N.Visible (I.Y.chart.values (I.Y.chart.W.monomial e) ∘ τ) := by rwa [← hw]
  have hg := P.picked_width hτ.tendsto_atTop he hm
  rw [← hw] at hg
  have ht := ((hg.mul hz).comp S.index_inc.tendsto_atTop).div (I.replay_width d w a hτ R h ha) one_ne_zero
  rw [mul_zero,zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [S.mu_hit e R.path,S.index_inc.tendsto_atTop.eventually N.pos] with i hi hp
  let u := (C.upper v.W).factor e (P.position (S.index i))
  let y := I.lift.widths (τ (S.index i))
  have hy : y ≠ 0 := (I.lift.width_pos _).ne'
  change (u / y * (y / N.r (S.index i))) / ((R.completion h d w a ha).size i / N.r (S.index i)) = _
  rw [div_mul_div_cancel₀ hy,div_div_div_cancel_right₀ hp.ne']
  exact congrArg (· / _) hi.symm
end Hilbert16.Insertion.Vertex.Centre.Image
end
end -- module Hilbert16.Insertion.First.Mass
section -- module Hilbert16.Insertion.First.Visibility
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)
variable {J L : HitFloor}
theorem height_of_visible (hn : ∀ᶠ i in atTop,C.site.w i ≠ 0)
    (hm : Tendsto (fun i => C.site.mass i / C.site.w i^(2*m.factorial)) atTop (𝓝 0))
    (hv : J.Visible (X.chart.values F)) : J.Visible C.site.w := by
  have hu : Tendsto (fun i => C.site.w i / C.site.w i) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (hn.mono fun _ hi => (div_self hi).symm)
  have ht := C.site.along.dominant hu hm
  rw [C.site.along_field] at ht
  have he : J.Visible (fun i => C.site.w i ^ m) :=
    hv.factor (Floor.moderate_of_limit ht) (hn.mono fun _ hi => (div_mul_cancel₀ _ (pow_ne_zero _ hi)).symm)
  exact he.of_pow (by have := C.C.order; omega) (A.w_limit C.C)
theorem narrow_cost (hw : L.Visible C.site.w) (hm : (C.site.floor hw).Negligible C.site.mass)
    (hv : J.Visible (X.chart.values F)) : J.Visible (C.site.floor hw).r :=
  C.site.visible_floor (C.height_of_visible hw.nonzero (hm.div ((C.site.floor_w hw).pow _)).zero hv)
namespace Image
variable {C} (I : C.Image)
theorem escaped_cost (hw : L.Visible C.site.w) (h : I.lift.Escapes) (hv : J.Visible (X.chart.values F)) :
    (J.pull I.lift.inc.tendsto_atTop).Visible ((C.site.floor hw).r ∘ I.lift.σ) := by
  let P := C.sub I.lift.σ I.lift.inc
  have he := P.height_of_visible (I.lift.inc.tendsto_atTop.eventually hw.nonzero) (I.lift.escapes_mass h)
    (hv.pull I.lift.inc.tendsto_atTop)
  exact P.site.visible_floor he
variable (V : I.lift.BoundedLift)
public def tolerance : HitFloor := ⟨I.lift.widths ∘ V.φ,Eventually.of_forall fun _ => I.lift.width_pos _,
  (I.lift.small.comp I.Y.box.hits).comp V.inc.tendsto_atTop⟩
theorem bounded_cost (hu : ∃ H : HitFloor,H.Visible C.site.mass)
    (hv : J.Visible C.site.mass ∨ J.Visible (X.chart.values F)) :
    (J.pull (I.lift.inc.comp V.inc).tendsto_atTop).Visible (I.tolerance V).r := by
  rcases hv with hm|hf
  · exact (I.lift.width_visible hm).pull V.inc.tendsto_atTop
  exact Product.field_cost I.data V (Lower.localChart I.data hu C.placed) hf
theorem bounded_inherited (hu : ∃ H : HitFloor,H.Visible C.site.mass) :
    (I.tolerance V).Visible ((Lower.massFloor hu).r ∘ I.lift.σ ∘ V.φ) := by
  have hr := Lower.reads_mass I.data hu V.inc.tendsto_atTop (I.tolerance V).visible_r
  change (I.tolerance V).Visible ((Lower.massFloor hu).r ∘ I.result.R.σ ∘ V.φ) at hr
  rwa [← I.index] at hr
theorem bounded_height : ∀ᶠ i in atTop, |I.lift.heights (V.φ i)| ≤ (|V.u|+1) * (I.tolerance V).r i := by
  filter_upwards [V.lim.abs.eventually_le_const (lt_add_one _)] with i hi
  have hp := I.lift.width_pos (I.Y.box.atHit (V.φ i))
  change |I.lift.heights (V.φ i) / I.lift.width (I.Y.box.atHit (V.φ i))| ≤ _ at hi
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at hi
  exact hi
end Image
end Vertex.Centre
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.First.Visibility
section -- module Hilbert16.Insertion.First.Promote
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Image
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} (I : C.Image)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hr : Replays K)
variable {L : HitFloor} (hw : L.Visible C.site.w)
    (hm : (C.site.floor hw).Visible C.site.mass) (hh : I.lift.Escapes)
public abbrev high := (C.site.floor hw).pull I.lift.inc.tendsto_atTop
include hh in
theorem high_ratio : Tendsto (fun i => I.lift.widths i / (I.high hw).r i) atTop (𝓝 0) := by
  have h := hh.relative.abs
  rw [abs_zero] at h
  refine h.congr' (.of_forall fun i => ?_)
  have hp : 0 < I.lift.widths i := I.lift.width_pos _
  rw [abs_div,abs_of_pos hp]
  rfl
include d w a hb hr hm hh in
set_option maxHeartbeats 900000 in
theorem promote : Nonempty (X.Result F) := by
  obtain ⟨e,he⟩ := I.width
  let N := I.high hw
  have hn : N.Visible I.lift.widths := I.lift.width_visible hm
  have hv : ∀ᶠ i in atTop, |I.lift.heights i| ≤ 1 * N.r i := .of_forall fun _ => by rw [one_mul]; rfl
  obtain ⟨p⟩ := I.choose d w a hb hr strictMono_id he hm N.visible_r hn hv
  have h := p.ready
  obtain ⟨S,hS⟩ := p.P.escaped d w a h.seq h.inherited h.widths hb
    (I.lift.inc.tendsto_atTop.eventually hw.nonzero)
  have ha : p.P.Accurate S := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [p.P.escape_width S hS,S.index_inc.tendsto_atTop.eventually N.pos] with i hi hu
    change 1 = (S.width ∘ S.Y.box.atHit) i / _
    rw [hi]
    exact (div_self hu.ne').symm
  obtain ⟨R⟩ := p.replay S ha
  let T := R.completion h d w a ha
  have hj (J : HitFloor) (hv : J.Visible (X.chart.values F)) : T.Record J :=
    R.record h d w a ha (I.escaped_cost hw hh hv)
  have ht : JetTest.Germ R.Z.box T.ratio (fun _ => S.shift) := S.output_escape hS R.path
  have hf : ∀ j ≤ m, JetTest.Controlled R.Z.box (T.normalized R.weight j) :=
    I.replay_controlled d w a strictMono_id R h ha ⟨_,hm⟩ p.align he
  exact ⟨T.escape d w a hj ht hS.1 (S.mu_signed e w R.path) (S.mu_joint e R.path).monomial
    (I.replay_relative d w a strictMono_id R h ha he hn (I.high_ratio hw hh)) hf⟩
end Hilbert16.Insertion.Vertex.Centre.Image
end
end -- module Hilbert16.Insertion.First.Promote
section -- module Hilbert16.Insertion.RebuiltRates
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}
variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m) {u : B.Scalar}
  (hp : Core B.ranges (pivot C))
  {p : V → B.X × B.Y} (hx : Tendsto (p ∘ x) l B.ranges)
variable (hu : Tendsto U l atTop) (hf : ∀ j, JetRate l U (p ∘ x) 0 j a u)
include hp hx hu hf
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem iterate_rate (n : ℕ) : JetRate l U (p ∘ x) 0 k a (iterate C u n) := by
  let S : Set B.Scalar := {v | Core B.ranges v}
  have hj := (Unscaled.inv_jacobian C (S := S) (.input hp) (fun _ h => h)).core (fun _ h => h)
  induction n generalizing k with
  | zero => exact hf k
  | succ n ih =>
    have hd := (ih (k := k+1)).2.2
    rw [sub_zero] at hd
    have he := (hd.linear hu (ContinuousLinearMap.apply ℝ ℝ (0,A.dir))).bilin (hj.rate hx hu) hu (ContinuousLinearMap.mul ℝ ℝ)
    rw [add_zero] at he
    rw [iterate,div_eq_mul_inv]
    exact he
variable (hd : NearDiff l x p) (ht : JetRate l U x 0 k 0 (fderiv ℝ p))
    (hw : JetRate l U x 0 k 1 (pivot C ∘ p))
include hd ht hw
theorem relative_rebuild (n : ℕ) :
    JetRate l U x 0 k (a+1) ((rebuild C u (n+1) - u) ∘ p) := by
  induction n with
  | zero =>
    have he : rebuild C u (0+1) = u := funext fun z => by simp [rebuild,iterate]
    rw [he,sub_self]
    exact JetRate.zero
  | succ n ih =>
    have hg := rate_comp hu hd ht (iterate_rate C hp hx hu hf (n+1))
    have he := Reexpansion.power hu (hw.neg hu) (n+1)
    let T := ContinuousLinearMap.mul ℝ ℝ
    have hj := (he.bilin (JetRate.const hu ((n+1).factorial:ℝ)⁻¹) hu T).bilin hg hu T
    rw [mul_one,add_zero] at hj
    have ha : a+1 ≤ ↑(n+1) + a := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (ih.add (hj.weaken ha) hu).congr (Eventually.of_forall fun _ => Eventually.of_forall fun z => ?_)
    change rebuild C u (n+1) (p z) - u (p z) + (-pivot C (p z))^(n+1) * _ * iterate C u (n+1) (p z) =
      rebuild C u (n+1+1) (p z) - u (p z)
    conv_rhs => rw [rebuild,Finset.sum_range_succ]
    simp only [rebuild,div_eq_mul_inv]
    abel
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.RebuiltRates
section -- module Hilbert16.Insertion.RebuiltUnit
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}
variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m) {u : B.Scalar}
  (hp : Core B.ranges (pivot C))
  {p : V → B.X × B.Y} (hx : Tendsto (p ∘ x) l B.ranges)
variable (L : Floor l) (hf : ∀ j, Dampens l (clock L) (p ∘ x) j u)
    (hd : NearDiff l x p) (ht : JetRate l (clock L) x 0 k 0 (fderiv ℝ p))
    (hw : JetRate l (clock L) x 0 k 1 (pivot C ∘ p))
    {N : ℕ} (hv : IntervalPower L N (u ∘ p ∘ x)) (hz : ∀ z, u z ≠ 0)
include hp hx hf hd ht hw hv hz in
theorem rebuilt_unit (n : ℕ) :
    JetRate l (clock L) x 0 k 1 (((rebuild C u (n+1) / u) - 1) ∘ p) := by
  have he : (rebuild C u (n+1) / u) - 1 = (rebuild C u (n+1) - u) * u⁻¹ := by
    funext z
    simp only [Pi.sub_apply,Pi.one_apply,Pi.mul_apply,Pi.inv_apply,sub_mul,
      mul_inv_cancel₀ (hz _),div_eq_mul_inv]
  rw [he]
  have hh : Implicit.Jets l (clock L) 1 x x k (((rebuild C u (n+1) - u) * u⁻¹) ∘ p) (fun _ => 0) := by
    apply jets_descent
    intro t h
    have hs : Tendsto id (t : Filter ι) l := tendsto_id.mono_left h
    have hu := (time L).mono_left h
    obtain ⟨a,_,ha⟩ := hv.sharp t h
    have h₁ (j) : JetRate t (clock L) (p ∘ x) 0 j a u := many_roots hu ha.rate ((hf j).pull hs)
    have h₂ : JetRate t (clock L) (p ∘ x) 0 k (-a) u⁻¹ := inverse_roots hu ha.nonzero ha.inverse ((hf k).pull hs)
    have hb := relative_rebuild C hp (hx.mono_left h) hu h₁ (hd.filter_mono h) (rate_pull ht hs) (rate_pull hw hs) n
    have hc := rate_comp hu (hd.filter_mono h) (rate_pull ht hs) h₂
    have hh := hb.bilin hc hu (ContinuousLinearMap.mul ℝ ℝ)
    rw [show a+1+-a = 1 by ring] at hh
    exact hh.jets zero_le_one
  have hs := JetRate.of_comparison hh
  simp only [sub_zero] at hs
  exact hs
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.RebuiltUnit
section -- module Hilbert16.Insertion.CursorAxis
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V T : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
namespace Workspace.Setup.Cursor
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
    {M : W.Setup Y} (Q : M.Cursor V) (A : Split V T)
public abbrev axis : Q.Z.box.Axis :=
  ⟨T × M.Extra,(A.extend M.Extra).e.trans Q.ordinary.symm,Q.ordinary.symm (A.origin,0)⟩
public def part : (Q.axis A).rest.X × (Q.axis A).rest.Y →L[ℝ] X D.f × T :=
  (M.free.comp Q.first.toContinuousLinearMap).prodMap (ContinuousLinearMap.fst ℝ _ _)
public def forget : Q.Z.points →L[ℝ] (Q.axis A).rest.X × (Q.axis A).rest.Y :=
  (ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.fst ℝ _ _).comp (Q.axis A).e.symm.toContinuousLinearMap)
public def centre : Q.Z.points := (0,(Q.axis A).origin)
theorem forget_plan (s : (Q.axis A).rest.Scalar) (z) :
    Q.forget A ((Q.axis A).plan s z - Q.centre A) = z := by
  refine Prod.ext (sub_zero _) ?_
  let R := Q.axis A
  change (R.e.symm (R.origin + R.e (z.2,s z) - R.origin)).1 = _
  rw [add_sub_cancel_left,R.e.symm_apply_apply]
theorem ordinary_plan (s : (Q.axis A).rest.Scalar) (z) :
    Q.ordinary ((Q.axis A).plan s z).2 = (A.read (z.2.1,s z),z.2.2) := by
  change Q.ordinary (Q.ordinary.symm (A.origin,0) + Q.ordinary.symm ((A.extend M.Extra).e (z.2,s z))) = _
  rw [← map_add,Q.ordinary.apply_symm_apply]
  exact A.extend_read _ _ _
theorem commute (s : X D.f × T → ℝ) : Q.param ∘ (Q.axis A).plan (s ∘ Q.part A) = A.plan s ∘ Q.part A :=
  funext fun z => Prod.ext rfl (congrArg Prod.fst (Q.ordinary_plan A (s ∘ Q.part A) z))
theorem turn : Q.param (0,(Q.axis A).dir) = (0,A.dir) :=
  Prod.ext (map_zero (M.free.comp Q.first.toContinuousLinearMap))
    (congrArg Prod.fst (Q.ordinary.apply_symm_apply ((A.extend M.Extra).dir)))
variable (s : (Q.axis A).rest.Scalar) {H : StateGraph Q.Z.system (Q.axis A).rest} (hh : K.good H)
public abbrev next : M.Cursor T where
  Z := Vertex.of hh
  first := Q.first
  ordinary := .refl ℝ _
  forward := Q.forward ∘ (Q.axis A).plan s
  linear z := Q.linear _
  extra z := (Q.extra _).trans (congrArg Prod.snd (Q.ordinary_plan A s z))
  recover := (Q.forget A).comp Q.recover
  offset := Q.forget A (Q.offset - Q.centre A)
  identity z := by
    change Q.forget A (Q.recover (Q.forward ((Q.axis A).plan s z))) + _ = _
    rw [← map_add,← add_sub_assoc,Q.identity,Q.forget_plan]
theorem ref_next (p : X D.f × V → W.Ord) (t : X D.f × T → ℝ) :
    (Q.next A s hh).ref (p ∘ A.plan t) = Q.ref p ∘ (Q.axis A).plan (t ∘ Q.part A) := by
  funext z
  refine Prod.ext rfl (congrArg M.ordinary.symm (Prod.ext ?_ ?_))
  · exact congrArg p (congrFun (Q.commute A t) z).symm
  exact congrArg (fun r : V × M.Extra => r.2) (Q.ordinary_plan A (t ∘ Q.part A) z).symm
end Workspace.Setup.Cursor
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.CursorAxis
section -- module Hilbert16.Insertion.CursorPoints
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V T : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
namespace Workspace.Setup.Cursor
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
    {M : W.Setup Y} (Q : M.Cursor V) (A : Split V T)
variable (x : ℕ → X D.f × T) (ξ : ℕ → Y.points) (t : X D.f × T → ℝ)
public def below (i : ℕ) : (Q.axis A).rest.X × (Q.axis A).rest.Y := (Q.first.symm (ξ i).1,(x i).2,M.extra (ξ i))
theorem read_below (he : ∀ᶠ i in atTop, M.free (ξ i).1 = (x i).1) :
    Q.part A ∘ Q.below A x ξ =ᶠ[atTop] x :=
  he.mono fun _ hi => Prod.ext ((congrArg M.free (Q.first.apply_symm_apply _)).trans hi) rfl
theorem shadow_plan (he : ∀ᶠ i in atTop, M.free (ξ i).1 = (x i).1) :
    (Q.axis A).plan (t ∘ Q.part A) ∘ Q.below A x ξ =ᶠ[atTop] Q.shadow (A.plan t ∘ x) ξ := by
  filter_upwards [Q.read_below A x ξ he] with i hi
  refine Prod.ext rfl ?_
  apply Q.ordinary.injective
  rw [comp_apply,Q.ordinary_plan,shadow,Q.ordinary.apply_symm_apply]
  exact Prod.ext (congrArg (fun z => A.read ((x i).2,t z)) hi) rfl
public def heightMap : Q.Z.points →L[ℝ] ℝ :=
  ((ContinuousLinearMap.snd ℝ _ _).comp (Q.axis A).e.symm.toContinuousLinearMap).comp (ContinuousLinearMap.snd ℝ _ _)
theorem height_plan (s : (Q.axis A).rest.Scalar) (z) : Q.heightMap A ((Q.axis A).plan s z - Q.centre A) = s z := by
  let R := Q.axis A
  change (R.e.symm (R.origin + R.e (z.2,s z) - R.origin)).2 = _
  rw [add_sub_cancel_left,R.e.symm_apply_apply]
variable {U : ℕ → ℝ} (hu : Tendsto U atTop atTop) {a : ℝ}
  (he : ∀ᶠ i in atTop, M.free (ξ i).1 = (x i).1)
  (hc : Implicit.Rate atTop U a (fun i => Q.shadow (A.plan t ∘ x) ξ i - Q.Z.box.atHit i))
  (s : (Q.axis A).rest.Scalar) (hs : (Q.axis A).plan s ∘ (Q.axis A).rest.atHit =ᶠ[atTop] Q.Z.box.atHit)
include hu he hc hs
theorem shadows_close : Implicit.Rate atTop U a (fun i => Q.below A x ξ i - (Q.axis A).rest.atHit i) := by
  refine (hc.linear hu (Q.forget A)).congr ?_
  filter_upwards [Q.shadow_plan A x ξ t he,hs] with i ht hs
  rw [← ht,← hs,← sub_sub_sub_cancel_right _ _ (Q.centre A),map_sub,comp_apply,comp_apply,Q.forget_plan,Q.forget_plan]
theorem heights_close : Implicit.Rate atTop U a (fun i => (t ∘ Q.part A) (Q.below A x ξ i) - s ((Q.axis A).rest.atHit i)) := by
  refine (hc.linear hu (Q.heightMap A)).congr ?_
  filter_upwards [Q.shadow_plan A x ξ t he,hs] with i ht hs
  rw [← ht,← hs,← sub_sub_sub_cancel_right _ _ (Q.centre A),map_sub,comp_apply,comp_apply,Q.height_plan,Q.height_plan]
end Workspace.Setup.Cursor
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.CursorPoints
section -- module Hilbert16.Insertion.ReplayRows
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Box} (F : B.X × B.Y → E)
public def zeroRows : Submodule ℝ (StrongDual ℝ E) where
  carrier := {v | ∀ᶠ z in B.nearby, v (F z) = 0}
  zero_mem' := by simp
  add_mem' h k := by
    simp only [mem_ofPred_eq] at h k ⊢
    filter_upwards [h,k] with z h k; rw [add_apply,h,k,zero_add]
  smul_mem' a b h := by
    simp only [mem_ofPred_eq] at h ⊢
    filter_upwards [h] with z h; rw [smul_apply,h,smul_zero]
variable {A : B.Axis} {t : A.rest.Scalar} {g : B.Scalar}
theorem more_rows (r : E →L[ℝ] ℝ) (h : A.RootGraph ((r ∘ F)/g) t)
    (hg : ∀ᶠ z in B.nearby, g z ≠ 0) :
    Module.finrank ℝ (zeroRows (B := B) F) < Module.finrank ℝ (zeroRows (B := A.rest) (F ∘ A.plan t)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (fun _ hu => h.nearby.eventually hu) ?_
  intro he
  have hh : r ∈ zeroRows (B := A.rest) (F ∘ A.plan t) := by
    filter_upwards [h.zero,h.nearby.eventually hg] with z hz hg
    exact (div_eq_zero_iff.mp hz).resolve_right hg
  rw [← he] at hh
  change ∀ᶠ z in B.nearby, r (F z) = 0 at hh
  have hf : (r ∘ F)/g =ᶠ[B.nearby] 0 := hh.mono fun z hy => by change r (F z) / g z = 0; rw [hy,zero_div]
  obtain ⟨d,hd,hs⟩ := h.simple
  have ht : ∀ᶠ z in B.ranges, Scales.jet ((r ∘ F)/g) 1 A.dir z = 0 := by
    filter_upwards [eventually_bind.mp hf] with z hz
    have hc : DifferentiableAt ℝ ((r ∘ F)/g) z := (differentiableAt_const (0:ℝ)).congr_of_eventuallyEq hz
    rw [Scales.jet_one_eq_diff hc,Scales.diff,EventuallyEq.fderiv_eq (𝕜 := ℝ) hz]
    simp
  exact hd (tendsto_nhds_unique (hs.comp B.hits) (tendsto_const_nhds.congr' ((B.hits.eventually ht).mono fun _ hi => hi.symm)))
theorem rows_vanish (h : Module.finrank ℝ E ≤ Module.finrank ℝ (zeroRows (B := B) F)) :
    F =ᶠ[B.nearby] 0 := by
  have he : zeroRows (B := B) F = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm
    (Submodule.finrank_le _) (by rwa [finrank_strongDual]))
  let b := Module.finBasis ℝ E
  have hc i : ∀ᶠ z in B.nearby, b.coord i (F z) = 0 := by
    change (b.coord i).toContinuousLinearMap ∈ zeroRows (B := B) F
    rw [he]; trivial
  filter_upwards [eventually_all.mpr hc] with z hz
  apply b.repr.injective
  ext i
  simpa using hz i
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ReplayRows
section -- module Hilbert16.Insertion.Execution
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
namespace Workspace.Setup
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  (M : W.Setup Y) (N : HitFloor) (ξ : ℕ → Y.points) (F : W.Inputs → E) (G : Y.points → E) (U : Y.fields)
public structure Matches (b : ℝ) : Prop where
  fields : Y.available U
  near : Implicit.Rate atTop (clock N) b (fun i => ξ i - Y.box.atHit i)
  zero : ∀ᶠ i in atTop, G (Y.box.atHit i) = 0
  row : ∀ u : E →L[ℝ] ℝ, u ∘ G ∈ U
  num : ∀ (u : E →L[ℝ] ℝ) k,
    Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (u ∘ F ∘ M.project) (u ∘ G)
  weight : ∀ a : Exponent (D.n+1), 0 ≤ a → N.Visible (W.factor a ∘ M.project ∘ ξ) →
    (∀ k, Dampens atTop (clock N) ξ k (W.factor a ∘ M.project)) ∧
      ∃ g ∈ U, Divisor Y.chart N g ∧
        ∀ k, Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (W.factor a ∘ M.project) g
public structure Execution (p : X D.f × V → W.Ord) (x : ℕ → X D.f × V) (b : ℝ) where
  Q : M.Cursor V
  path : Program K Y N U Q.Z (pulled U Q.forward) id Q.forward
  near : Implicit.Rate atTop (clock N) b (fun i => Q.shadow x ξ i - Q.Z.box.atHit i)
  rows : Module.finrank ℝ W.Ord ≤ Module.finrank ℝ V + Module.finrank ℝ (zeroRows (B := Q.Z.box) (G ∘ Q.forward))
  pull : ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {f g : Y.points → H} {c k}, c ≤ b →
    Implicit.Jets atTop (clock N) c ξ Y.box.atHit k f g →
      Implicit.Jets atTop (clock N) c (Q.shadow x ξ) Q.Z.box.atHit k (f ∘ Q.ref p) (g ∘ Q.forward)
variable {M N ξ F G U} {p : X D.f × V → W.Ord} {x : ℕ → X D.f × V} {b c : ℝ}
public def Execution.weaken (s : M.Execution N ξ G U p x b) (h : c ≤ b) : M.Execution N ξ G U p x c :=
  ⟨s.Q,s.path,s.near.weaken h,s.rows,fun ht => s.pull (ht.trans h)⟩
theorem Execution.zero (s : M.Execution N ξ G U p x b)
    (h : Module.finrank ℝ W.Ord = Module.finrank ℝ V + Module.finrank ℝ E) :
    G ∘ s.Q.forward =ᶠ[s.Q.Z.box.nearby] 0 := by
  have hr := s.rows
  apply rows_vanish; omega
omit [FiniteDimensional ℝ E] in
theorem Execution.dampens (s : M.Execution N ξ G U p x b) (hb : 0 ≤ b)
    {k : ℕ} {f : Y.box.Scalar} (hf : Dampens atTop (clock N) ξ k f) :
    Dampens atTop (clock N) (s.Q.shadow x ξ) k (f ∘ s.Q.ref p) := by
  intro n hn
  obtain ⟨g,he,hg⟩ := hf n hn
  have ht : Implicit.Jets atTop (clock N) 0 ξ Y.box.atHit k g (fun _ => 0) :=
    jets_trans (hg.jets le_rfl) (Implicit.Jets.const (time N) _) (time N)
  exact ⟨_,congrArg (· ∘ s.Q.ref p) he,JetRate.of_jets (s.pull hb ht)⟩
end Workspace.Setup
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Execution
section -- module Hilbert16.Insertion.ExecutionStart
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Workspace.Setup
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  (M : W.Setup Y) (N : HitFloor) (ξ : ℕ → Y.points) (F : W.Inputs → E) (G : Y.points → E) (U : Y.fields)
variable {M N ξ F G U} {p q : X D.f × V → W.Ord} {x y : ℕ → X D.f × V} {b c : ℝ}
theorem initial_ref (M : W.Setup Y) (e : V ≃L[ℝ] W.Ord) : (M.initial e).ref (e ∘ Prod.snd) = id := by
  funext z
  refine Prod.ext rfl ?_
  change M.ordinary.symm (e (e.symm (M.ordinary z.2).1),(M.ordinary z.2).2) = z.2
  rw [e.apply_symm_apply]
  exact M.ordinary.symm_apply_apply _
theorem Matches.start (h : M.Matches N ξ F G U b) (e : V ≃L[ℝ] W.Ord)
    (hx : M.project ∘ ξ =ᶠ[atTop] W.trace (e ∘ Prod.snd) ∘ x) :
    Nonempty (M.Execution N ξ G U (e ∘ Prod.snd) x b) := by
  let Q := M.initial e
  have hy := Q.aligned _ _ _ hx
  rw [M.initial_ref e] at hy
  change Q.shadow x ξ =ᶠ[atTop] ξ at hy
  refine ⟨Q,Program.evaluate _ _ _ _ ?_,h.near.congr (hy.symm.sub (EventuallyEq.rfl (f := Y.box.atHit))),?_,?_⟩
  · rintro _ ⟨_,hf,rfl⟩; exact .input hf
  · rw [← e.toLinearEquiv.finrank_eq]; exact Nat.le_add_right _ _
  intro H _ _ f g c k _ hg
  rw [M.initial_ref e]
  exact jets_points hg hy.symm .rfl
theorem Execution.germ (s : M.Execution N ξ G U p x b)
    (hx : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ x) (he : Implicit.NearEq atTop x p q) (hy : x =ᶠ[atTop] y) :
    Nonempty (M.Execution N ξ G U q y b) := by
  have ht : s.Q.shadow x ξ =ᶠ[atTop] s.Q.shadow y ξ :=
    hy.mono fun i hi => by unfold Cursor.shadow; rw [hi]
  refine ⟨s.Q,s.path,s.near.congr (ht.sub .rfl),s.rows,?_⟩
  intro H _ _ f g c k hc hg
  have h : Implicit.NearEq atTop (s.Q.shadow x ξ) (f ∘ s.Q.ref p) (f ∘ s.Q.ref q) := by
    filter_upwards [he,s.Q.matching p x ξ hx] with i hi hj
    change s.Q.param (s.Q.shadow x ξ i) = x i at hj
    rw [← hj] at hi
    filter_upwards [(s.Q.param.continuous.tendsto _).eventually hi] with z hz
    unfold comp Cursor.ref
    rw [hz]
  exact jets_points ((s.pull hc hg).congr h (Eventually.of_forall fun _ => .rfl)) ht .rfl
end Workspace.Setup
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ExecutionStart
section -- module Hilbert16.Insertion.ExecutionRow
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E T : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
namespace Workspace.Setup
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  (M : W.Setup Y) (N : HitFloor) (ξ : ℕ → Y.points) (F : W.Inputs → E) (G : Y.points → E) (U : Y.fields)
variable {M N ξ F G U} {p : X D.f × V → W.Ord} {x : ℕ → X D.f × T} {b : ℝ}
  {A : Split V T} {t : X D.f × T → ℝ} (s : M.Execution N ξ G U p (A.plan t ∘ x) b)
  {a : Exponent (D.n+1)} {u : E →L[ℝ] ℝ}
  (hx : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ A.plan t ∘ x)
  (hr : A.Regular x (W.row F u a ∘ W.trace p) t)
namespace Execution
public abbrev stage := s.Q.axis A
public abbrev target := s.Q.below A x ξ
public abbrev point := s.Q.shadow (A.plan t ∘ x) ξ
public abbrev timeRef := t ∘ s.Q.part A
public abbrev ideal (F : W.Inputs → E) (u : E →L[ℝ] ℝ) (a : Exponent (D.n+1)) :=
  W.row F u a ∘ M.project ∘ s.Q.ref p
include hx in
theorem aligned_stage : s.stage.plan s.timeRef ∘ s.target =ᶠ[atTop] s.point :=
  s.Q.shadow_plan A x ξ t (hx.mono fun _ h => congrArg Prod.fst h)
variable [FiniteDimensional ℝ V]
include hx hr in
theorem regular : (Split.of s.stage).Regular s.target (s.ideal F u a) s.timeRef := by
  have h := hr.pre (C := Split.of s.stage) s.Q.param (s.Q.part A)
    (s.Q.read_below A x ξ (hx.mono fun _ h => congrArg Prod.fst h)) (s.Q.commute A t) (s.Q.turn A)
  unfold ideal
  rw [s.Q.proj_ref]
  exact h
include hx hr in
theorem core : Core (map s.point atTop) (s.ideal F u a) := by
  rw [← map_congr (s.aligned_stage hx)]
  exact (s.regular hx hr).core
variable (h : M.Matches N ξ F G U b) (ha : 0 ≤ a) {q : ℕ}
  (hpow : IntervalPower N q (W.factor a ∘ M.project ∘ ξ)) (hq : (q:ℝ) < b)
include hx hr h ha hpow hq
theorem matched_row : ∃ g ∈ U, Divisor Y.chart N g ∧
    ∀ k, Implicit.Jets atTop (clock N) (b-q) s.point s.Q.Z.box.atHit k
      (s.ideal F u a) (((u ∘ G)/g) ∘ s.Q.forward) := by
  have hv : N.Visible (W.factor a ∘ M.project ∘ ξ) :=
    ⟨q,1,one_pos,hpow.mono fun i hi => (one_mul _).le.trans (hi.1.trans (le_abs_self _))⟩
  obtain ⟨hd,g,hg,hd',hp⟩ := h.weight a ha hv
  refine ⟨g,hg,hd',fun k => ?_⟩
  have he := s.pull le_rfl (h.num u k)
  have ht := s.pull le_rfl (hp k)
  have hc : IntervalPower N q (((W.factor a ∘ M.project) ∘ s.Q.ref p) ∘ s.point) := by
    filter_upwards [hpow,s.Q.aligned p _ ξ hx] with i hi h
    change N.r i^q ≤ (W.factor a ∘ M.project) ((s.Q.ref p ∘ s.point) i) ∧ (W.factor a ∘ M.project) ((s.Q.ref p ∘ s.point) i) ≤ 1
    rw [h]; exact hi
  exact normalized_jets hq hc (s.dampens ((Nat.cast_nonneg q).trans hq.le) (hd k))
    ((s.core hx hr).rate tendsto_map (time N)) he ht
end Execution
end Workspace.Setup
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ExecutionRow
section -- module Hilbert16.Insertion.ExecutionRoot
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E T : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
namespace Workspace.Setup
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  (M : W.Setup Y) (N : HitFloor) (ξ : ℕ → Y.points) (F : W.Inputs → E) (G : Y.points → E) (U : Y.fields)
variable {M N ξ F G U} {p : X D.f × V → W.Ord} {x : ℕ → X D.f × T} {b : ℝ}
  {A : Split V T} {t : X D.f × T → ℝ} (s : M.Execution N ξ G U p (A.plan t ∘ x) b)
  {a : Exponent (D.n+1)} {u : E →L[ℝ] ℝ}
  (hx : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ A.plan t ∘ x)
  (hr : A.Regular x (W.row F u a ∘ W.trace p) t)
namespace Execution
public abbrev actual (u : E →L[ℝ] ℝ) (g : Y.box.Scalar) := ((u ∘ G)/g) ∘ s.Q.forward
variable (h : M.Matches N ξ F G U b) {g : Y.box.Scalar} (hg : g ∈ U) (hd : Divisor Y.chart N g)
include h hg hd in
theorem admissible : Calculated s.Q.Z.chart N (pulled U s.Q.forward) (s.actual u g) := by
  have h₁ : Calculated s.Q.Z.chart N (pulled U s.Q.forward) ((u ∘ G) ∘ s.Q.forward) := .input ⟨_,h.row u,rfl⟩
  have h₂ : Calculated s.Q.Z.chart N (pulled U s.Q.forward) (g ∘ s.Q.forward) := .input ⟨g,hg,rfl⟩
  change Calculated s.Q.Z.chart N (pulled U s.Q.forward) (((u ∘ G) ∘ s.Q.forward)/(g ∘ s.Q.forward))
  rw [div_eq_mul_inv]
  exact h₁.mul (h₂.inv (s.path.reads.pull hd N.visible_r))
include h in
theorem row_zero : ∀ᶠ i in atTop, s.actual u g (s.Q.Z.box.atHit i) = 0 := by
  filter_upwards [s.path.path.choose.hit,h.zero] with i hi hz
  change u (G (s.Q.forward (s.Q.Z.box.atHit i))) / g (s.Q.forward (s.Q.Z.box.atHit i)) = 0
  rw [hi,id_eq,hz,map_zero,zero_div]
variable (w : K.WidthRules) (d : K.Differential) (m : K.Parameters)
include h hg hd w d m in
theorem actual_signed : K.Signed s.Q.Z.chart (s.actual u g) :=
  (s.admissible h hg hd).signed d w (.intro s.Q.Z.graph s.Q.Z.good (K.algebra s.Q.Z.chart).zero_mem)
    (fun f hf => .intro s.Q.Z.graph s.Q.Z.good (s.path.available d w m h.fields f hf))
variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ T] {c : ℝ} (hc : 0 < c)
  (hj : ∀ k, Implicit.Jets atTop (clock N) c s.point s.Q.Z.box.atHit k (s.ideal F u a) (s.actual u g))
include hx hr h hg hd w d m hc hj in
theorem find_root : ∃ (C : s.stage.Simple (s.actual u g)) (H : StateGraph s.Q.Z.system s.stage.rest),
    K.good H ∧ K.Section s.Q.Z.graph H C ∧ H.push =ᶠ[s.stage.rest.nearby] s.Q.Z.graph.push ∘ ZeroGraph.embed C := by
  have hf := s.core hx hr
  have hb := sample_bound (time N) hc hj (fun k v => hf.axial_bound (0,v) k)
  obtain ⟨r,hr',ht⟩ := (s.regular hx hr).slope
  apply sample_simple w (s.actual_signed h hg hd w d m).mem hb (s.row_zero h) hr'
  apply sample_limit (time N) hc hj
  refine ht.congr' ?_
  filter_upwards [s.aligned_stage hx,tendsto_map.eventually hf.analytic] with i hi hi'
  change Scales.diff (s.ideal F u a) (0,s.stage.dir) ((s.stage.plan s.timeRef ∘ s.target) i) = _
  rw [hi,axial_diff (hi'.eventually_analyticAt.mono fun _ he => he.differentiableAt) _ 0,axial_zero]
end Execution
end Workspace.Setup
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ExecutionRoot
section -- module Hilbert16.Insertion.ExecutionPull
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E T : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
namespace Workspace.Setup
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  (M : W.Setup Y) (N : HitFloor) (ξ : ℕ → Y.points) (F : W.Inputs → E) (G : Y.points → E) (U : Y.fields)
variable {M N ξ F G U} {p : X D.f × V → W.Ord} {x : ℕ → X D.f × T} {b : ℝ}
  {A : Split V T} {t : X D.f × T → ℝ} (s : M.Execution N ξ G U p (A.plan t ∘ x) b)
  {a : Exponent (D.n+1)} {u : E →L[ℝ] ℝ}
  (hx : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ A.plan t ∘ x)
  (hr : A.Regular x (W.row F u a ∘ W.trace p) t)
namespace Execution
variable {g : Y.box.Scalar} {c : ℝ} (hc : c ≤ b)
  (hj : ∀ k, Implicit.Jets atTop (clock N) c s.point s.Q.Z.box.atHit k (s.ideal F u a) (s.actual u g))
  (C : s.stage.Simple (s.actual u g)) (hg : K.Signed s.Q.Z.chart (s.actual u g))
  (ht : s.stage.RootGraph (s.actual u g) (ZeroGraph.central C))
  (hz : ∀ᶠ i in atTop, s.actual u g (s.Q.Z.box.atHit i) = 0)
include hx hr hc ht hz in
theorem compared : Implicit.Compared atTop (clock N) c (s.timeRef ∘ s.target)
    (ZeroGraph.central C ∘ s.stage.rest.atHit) := by
  have h := hx.mono fun _ hi => congrArg Prod.fst hi
  obtain ⟨v,hv⟩ := (s.regular hx hr).limit
  have hu := ht.limit.comp s.stage.rest.hits
  exact ⟨.bounded (time N) (hv.norm.eventually (eventually_le_nhds (lt_add_one _))),
    .bounded (time N) (hu.norm.eventually (eventually_le_nhds (lt_add_one _))),
    (s.Q.heights_close A x ξ t (time N) h s.near (ZeroGraph.central C) (ZeroGraph.anchor C hz)).weaken hc⟩
include hx hr hc hj hg ht hz in
theorem extend_pull {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f j : Y.points → H} {e : ℝ} {k : ℕ} (he : e ≤ c)
    (hh : Implicit.Jets atTop (clock N) e ξ Y.box.atHit k f j) :
    Implicit.Jets atTop (clock N) e s.target s.stage.rest.atHit k
      (f ∘ s.Q.ref p ∘ s.stage.plan s.timeRef) (j ∘ s.Q.forward ∘ ZeroGraph.embed C) := by
  have h := s.regular hx hr
  have h₁ : SolvesAt s.stage atTop s.target (s.ideal F u a) s.timeRef :=
    ⟨h.root,h.eqn,h.core.analytic,h.slope⟩
  have h₂ := solves_at ht hg.differentiated.analytic s.stage.rest.hits
  have hy : s.stage.plan (ZeroGraph.central C) ∘ s.stage.rest.atHit =ᶠ[atTop] s.Q.Z.box.atHit :=
    ZeroGraph.anchor C hz
  have hx' := s.aligned_stage hx
  exact solve_pull (time N) h₁ h₂ (s.compared hx hr (he.trans hc) C ht hz)
    (fun n => jets_points (jets_weaken (hj n) he) hx'.symm hy.symm)
    (jets_points (s.pull (he.trans hc) hh) hx'.symm hy.symm)
end Execution
end Workspace.Setup
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ExecutionPull
section -- module Hilbert16.Insertion.ExecutionStep
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E T : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
namespace Workspace.Setup
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  (M : W.Setup Y) (N : HitFloor) (ξ : ℕ → Y.points) (F : W.Inputs → E) (G : Y.points → E) (U : Y.fields)
variable {M N ξ F G U} {p : X D.f × V → W.Ord} {x : ℕ → X D.f × T} {b : ℝ}
  {A : Split V T} {t : X D.f × T → ℝ} (s : M.Execution N ξ G U p (A.plan t ∘ x) b)
  {a : Exponent (D.n+1)} {u : E →L[ℝ] ℝ}
  (hx : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ A.plan t ∘ x)
  (hr : A.Regular x (W.row F u a ∘ W.trace p) t)
namespace Execution
variable (w : K.WidthRules) (d : K.Differential) (m : K.Parameters)
  (h : M.Matches N ξ F G U b) (ha : 0 ≤ a) {q : ℕ}
  (hpow : IntervalPower N q (W.factor a ∘ M.project ∘ ξ)) (hq : (q:ℝ) < b)
include s hx hr w d m h ha hpow hq
theorem step : Nonempty (M.Execution N ξ G U (p ∘ A.plan t) x (b-q)) := by
  obtain ⟨g,hg,hD,hj⟩ := s.matched_row hx hr h ha hpow hq
  obtain ⟨C,H,hH,hS,he⟩ := s.find_root hx hr h hg hD w d m (sub_pos.mpr hq) hj
  let Q := s.Q.next A (ZeroGraph.central C) hH
  have hz := s.row_zero (u := u) (g := g) h
  have ht := ZeroGraph.anchor C hz
  have hc : b - q ≤ b := sub_le_self _ (Nat.cast_nonneg q)
  refine ⟨Q,?_,?_,?_,?_⟩
  · have hp := Program.root s.Q.Z N (pulled U s.Q.forward) (s.admissible h hg hD) hS.solves ht hH he hS.pull
    refine (Program.append strictMono_id s.path hp).restrict ?_
    rintro f ⟨y,hy,rfl⟩; exact ⟨y ∘ s.Q.forward,⟨y,hy,rfl⟩,rfl⟩
  · exact (s.Q.shadows_close A x ξ t (time N) (hx.mono fun _ hi => congrArg Prod.fst hi) s.near
       (ZeroGraph.central C) ht).weaken hc
  · have hi : Module.finrank ℝ (zeroRows (B := s.Q.Z.box) (G ∘ s.Q.forward)) <
        Module.finrank ℝ (zeroRows (B := Q.Z.box) (G ∘ Q.forward)) :=
      more_rows (G ∘ s.Q.forward) u (g := g ∘ s.Q.forward) hS.solves (s.path.reads.pull hD N.visible_r).nonzero
    have hj := A.e.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod,Module.finrank_self] at hj
    have hs := s.rows
    omega
  intro Z _ _ f j e k hk hu
  rw [s.Q.ref_next]
  exact s.extend_pull hx hr hc hj C (s.actual_signed h hg hD w d m) hS.solves hz hk hu
end Execution
end Workspace.Setup
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ExecutionStep
section -- module Hilbert16.Insertion.ReplayCost
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E T : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  {L : HitFloor} {F : W.Inputs → E} {p : X D.f × V → W.Ord} {x : ℕ → X D.f × V}
  {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
include hσ in
theorem Split.Regular.pull {A : Split V T} {f : X D.f × V → ℝ} {z : ℕ → X D.f × T}
    {t : X D.f × T → ℝ} (hr : A.Regular z f t) : A.Regular (z ∘ σ) f t := by
  obtain ⟨c,hc⟩ := hr.limit
  obtain ⟨r,hr',hd⟩ := hr.slope
  exact ⟨⟨c,hc.comp hσ⟩,hσ.eventually hr.root,hσ.eventually hr.eqn,
    hr.core.refine (tendsto_map.comp hσ),r,hr',hd.comp hσ⟩
namespace Workspace
theorem factor_cost {x : ℕ → W.Inputs} {c} (hx : Tendsto x atTop (W.ranges c))
    {a : Exponent (D.n+1)} (ha : 0 ≤ a) (hv : L.Visible (W.factor a ∘ x)) :
    ∃ q, IntervalPower L q (W.factor a ∘ x) := by
  apply interval_power hv
  rcases ha.eq_or_lt with rfl|ha
  · simp [factor]
  have ht : Tendsto (W.factor a ∘ x) atTop (𝓝 0) := (D.thickScales.small ha _).comp ((W.approach c).comp hx)
  exact (ht.eventually (eventually_le_nhds zero_lt_one)).mono fun i hi => ⟨D.W.pos a _,hi⟩
variable {Y : Vertex K} {M : W.Setup Y} {ξ : ℕ → Y.points} {G : Y.points → E} {U : Y.fields} {a b : ℝ}
theorem Setup.Matches.weaken (h : M.Matches L ξ F G U b) (hb : a ≤ b) :
    M.Matches L ξ F G U a := by
  refine ⟨h.fields,h.near.weaken hb,h.zero,h.row,fun u k => jets_weaken (h.num u k) hb,?_⟩
  intro r hr hv
  obtain ⟨h₁,g,h₂,h₃,h₄⟩ := h.weight r hr hv
  exact ⟨h₁,g,h₂,h₃,fun k => jets_weaken (h₄ k) hb⟩
public def Executable (W : Workspace B D) (F : W.Inputs → E) (L : HitFloor)
    (p : X D.f × V → W.Ord) (x : ℕ → X D.f × V) (a b : ℝ) : Prop :=
  ∀ {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {Y : Vertex K} {M : W.Setup Y}
    {ξ : ℕ → Y.points} {G : Y.points → E} {U : Y.fields},
      M.Matches (L.pull hσ) ξ F G U b → M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ x ∘ σ →
        Nonempty (M.Execution (L.pull hσ) ξ G U p (x ∘ σ) a)
end Workspace
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ReplayCost
section -- module Hilbert16.Insertion.StackRun
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
namespace Workspace
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  {L : HitFloor} {F : W.Inputs → E} {p : X D.f × V → W.Ord} {x : ℕ → X D.f × V}
variable (w : K.WidthRules) (d : K.Differential) (m : K.Parameters)
include w d m
theorem Stack.run (h : W.Stack F L p x) {c} (hx : Tendsto (W.trace p ∘ x) atTop (W.ranges c))
    {a : ℝ} (ha : 0 < a) : ∃ b, a ≤ b ∧ W.Executable F L p x a b := by
  induction h generalizing a with
  | start e x =>
    refine ⟨a,le_rfl,?_⟩
    intro σ hσ Y M ξ G U h he
    exact h.start e he
  | solve A t p x _ u q hq hv hr ih =>
    change Tendsto (W.trace p ∘ A.plan t ∘ x) _ _ at hx
    obtain ⟨r,hp⟩ := factor_cost hx hq hv
    have hg : a ≤ a + r := le_add_of_nonneg_right (Nat.cast_nonneg r)
    obtain ⟨b,hb,hj⟩ := ih hx (ha.trans_le hg)
    refine ⟨b,hg.trans hb,?_⟩
    intro σ hσ Y M ξ G U h he
    have h₁ : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ A.plan t ∘ (x ∘ σ) := he
    obtain ⟨s⟩ := hj hσ h h₁
    have h₂ : IntervalPower (L.pull hσ) r (W.factor q ∘ M.project ∘ ξ) := by
      filter_upwards [hσ.eventually hp,h₁] with i hi he
      change _ ≤ W.factor q ((M.project ∘ ξ) i) ∧ W.factor q ((M.project ∘ ξ) i) ≤ _
      rw [he]
      exact hi
    have h₃ := s.step (x := x ∘ σ) h₁ (hr.pull hσ) w d m (h.weaken hb) hq h₂ (lt_add_of_pos_left _ ha)
    rwa [add_sub_cancel_right] at h₃
  | @germ _ _ _ _ p q x y _ he hy ih =>
    have he' : W.trace p ∘ x =ᶠ[atTop] W.trace q ∘ y := by
      filter_upwards [he,hy] with i hi hu
      simp only [comp_apply,← hu]
      exact Prod.ext rfl hi.eq_of_nhds
    obtain ⟨b,hb,hj⟩ := ih (hx.congr' he'.symm) ha
    refine ⟨b,hb,?_⟩
    intro σ hσ Y M ξ G U h hv
    have ht : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ x ∘ σ := hv.trans (hσ.eventually he'.symm)
    obtain ⟨s⟩ := hj hσ h ht
    exact s.germ ht (hσ.eventually he) (hσ.eventually hy)
end Workspace
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.StackRun
section -- module Hilbert16.Insertion.Adjusted
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
open Reexpansion
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {Y : Vertex K} {M : W.Setup Y} {N : HitFloor}
    {y : Y.points → (C.upper W).Inputs} {z : ℕ → W.Inputs} {b : ℝ}
public structure Adjusted (h : Tendsto p atTop (W.ranges c)) (T : C.Raised h) (M : W.Setup Y)
    (N : HitFloor) (y : Y.points → (C.upper W).Inputs) (z : ℕ → W.Inputs) (b : ℝ) : Prop where
  onto : Surjective M.free
  split : ∀ v, ((C.raisedAxis h).unpack (y v)).1 = M.project v
  arrives : Tendsto y Y.box.ranges ((C.upper W).ranges c)
  presence : AffineCore Y.box.ranges y
  joint : ∀ a, JointFactor Y.chart ((C.upper W).factor a ∘ y)
  bounds : ∃ v, ∀ᶠ i in atTop, |pivot T (y (Y.box.atHit i))| ≤ v * N.r i
  rates : JetTest.Rates atTop (clock N) Y.box.atHit 1 (pivot T ∘ y)
  old : Tendsto z atTop (W.ranges c)
  fixed : ∀ᶠ i in atTop, W.project (z i).1 = W.project (M.project (Y.box.atHit i)).1
  shift : Implicit.Rate atTop (clock N) b (fun i => z i - M.project (Y.box.atHit i))
  small : ∃ v, ∀ᶠ i in atTop, ‖(C.upper W).physical (y (Y.box.atHit i)) - W.physical (z i)‖ ≤ v * N.r i
namespace Adjusted
variable {C} (j : C.Adjusted h T M N y z b)
include j
theorem at_ranges : Tendsto y Y.box.ranges (C.raisedBox h).ranges := by
  rw [C.raised_ranges]; exact j.arrives
theorem lower_goes : Tendsto M.project Y.box.ranges (W.ranges c) := by
  rw [← C.rest_ranges h]
  exact (tendsto_fst.comp ((C.raisedAxis h).unpack_limit.comp j.at_ranges)).congr' (.of_forall j.split)
theorem lift : ∃ ξ : ℕ → Y.points, M.project ∘ ξ = z ∧
    Implicit.Rate atTop (clock N) b (fun i => ξ i - Y.box.atHit i) := by
  have hf : Surjective M.project := by
    intro v
    obtain ⟨u,hf⟩ := j.onto v.1
    exact ⟨(u,M.ordinary.symm (v.2,0)),Prod.ext hf (congrArg Prod.fst (M.ordinary.apply_symm_apply _))⟩
  obtain ⟨e,he⟩ := M.project.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let J := e.toContinuousLinearMap
  have hJ (v) : M.project (J v) = v := DFunLike.congr_fun he v
  refine ⟨fun i => Y.box.atHit i + J (z i - M.project (Y.box.atHit i)),?_,?_⟩
  · funext i; simp only [comp_apply,map_add,hJ,add_sub_cancel]
  exact (j.shift.linear (time N) J).congr (.of_forall fun _ => (add_sub_cancel_left _ _).symm)
end Adjusted
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Adjusted
section -- module Hilbert16.Implicit.Seam
noncomputable section
open Filter Function Set Topology
open scoped NNReal
namespace Hilbert16.Implicit
variable {ι : Type}
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : Filter ι} {U : ι → ℝ} {a : ℝ} {x y : ι → P} {k : ℕ}
  {f g : P → E}
/-- A subexponential derivative bound on the segment. -/
public def StepBound (l : Filter ι) (U : ι → ℝ) (x y : ι → P) (g : P → E) :=
  ∀ d : ℝ, d < 0 → ∀ᶠ i in l, ∀ z ∈ segment ℝ (x i) (y i),
    DifferentiableAt ℝ g z ∧ ‖fderiv ℝ g z‖ ≤ Real.exp (-d*U i)
public def Steps (l : Filter ι) (U : ι → ℝ) (x y : ι → P) (n : ℕ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : P → Y) : Prop :=
  match n with
  | 0 => StepBound l U x y g
  | k+1 => StepBound l U x y g ∧ Steps l U x y k (fderiv ℝ g)
theorem StepBound.rate (h : StepBound l U x y g) (hxy : Rate l U a (fun i => x i - y i)) :
    Rate l U a (fun i => g (x i) - g (y i)) := by
  intro d hd
  obtain ⟨b,hb,hb'⟩ := exists_between hd
  filter_upwards [h (d-b) (sub_neg.mpr hb),hxy b hb'] with i hi hxy
  have he := (convex_segment (x i) (y i)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hi z hz).1) (fun z hz => (hi z hz).2)
    (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  refine (he.trans (mul_le_mul_of_nonneg_left hxy (by positivity))).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring
theorem Jets.move (hU : Tendsto U l atTop) (hxy : Rate l U a (fun i => x i - y i))
    (hh : Jets l U a x x k f g) (hg : Jets l U a y y k g g) (hd : Steps l U x y k g) :
    Jets l U a x y k f g := by
  have val {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : P → Y}
      (h : Compared l U a (f ∘ x) (g ∘ x)) (hg : Rate l U 0 (g ∘ y))
      (hd : StepBound l U x y g) : Compared l U a (f ∘ x) (g ∘ y) :=
    ⟨h.left,hg,(h.diff.add (hd.rate hxy) hU).congr
      (Eventually.of_forall fun _ => sub_add_sub_cancel _ _ _)⟩
  induction k generalizing E with
  | zero => exact val hh.value hg.value.right hd
  | succ k ih =>
    exact ⟨val hh.1 hg.1.right hd.1,hh.2.1,hg.2.2.1,ih hh.2.2.2 hg.2.2.2 hd.2⟩
variable {K L : P × E → E} {s t : P → E} {A : E →L[ℝ] E} {θ : ℝ≥0}
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem root_distance (hU : Tendsto U l atTop)
    (hb : ∀ᶠ i in l, ∃ T, Trial (fun v => L (x i,v)) A θ T ∧ s (x i) ∈ T ∧ t (x i) ∈ T)
    (hz : ∀ᶠ i in l, K (x i,s (x i)) = 0 ∧ L (x i,t (x i)) = 0)
    (hd : Rate l U a (fun i => K (x i,s (x i)) - L (x i,s (x i)))) :
    Rate l U a (fun i => s (x i) - t (x i)) := by
  have hc := Rate.const hU (‖A‖ / (1-(θ:ℝ)))
  rw [← zero_add a]
  refine hc.product hd ?_
  filter_upwards [hb,hz] with i hb hz
  obtain ⟨T,ht,hs,hu⟩ := hb
  have he := ht.distance hs hu
  have hnon : 0 ≤ ‖A‖ / (1-(θ:ℝ)) := div_nonneg (norm_nonneg _) ht.gap.le
  simpa only [hz.1,hz.2,dist_eq_norm,sub_zero,zero_sub,norm_neg,Real.norm_eq_abs,
    abs_of_nonneg hnon] using he
theorem seam_jets [CompleteSpace E] (hU : Tendsto U l atTop)
    (hb : ∀ᶠ i in l, ∃ T, Trial (fun v => L (x i,v)) A θ T ∧ s (x i) ∈ T ∧ t (x i) ∈ T)
    (hs : RegularAlong l U x K s) (ht : RegularAlong l U x L t)
    (h₀ : Rate l U 0 (s ∘ x)) (h₁ : Rate l U 0 (t ∘ x))
    (he : Jets l U a (graph s ∘ x) (graph s ∘ x) (k+1) K L)
    (hl : Jets l U a (graph t ∘ x) (graph t ∘ x) k (fderiv ℝ L) (fderiv ℝ L))
    (hd : Steps l U (graph s ∘ x) (graph t ∘ x) k (fderiv ℝ L)) :
    Jets l U a x x (k+1) s t := by
  have hz : ∀ᶠ i in l, K (x i,s (x i)) = 0 ∧ L (x i,t (x i)) = 0 := by
    filter_upwards [hs.regular,ht.regular] with i hi hj
    exact ⟨hi.self_of_nhds.eqn.self_of_nhds,hj.self_of_nhds.eqn.self_of_nhds⟩
  have h := root_distance hU hb hz he.1.diff
  have hxy : Rate l U a (fun i => (graph s ∘ x) i - (graph t ∘ x) i) :=
    h.of_le (Eventually.of_forall fun i => by simp [graph,Prod.norm_def])
  exact Jets.implicit hU hs ht ⟨h₀,h₁,h⟩ (Jets.move hU hxy he.2.2.2 hl hd)
end Hilbert16.Implicit
end
end -- module Hilbert16.Implicit.Seam
section -- module Hilbert16.Insertion.WorkspaceSegment
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
open Metric
namespace Workspace
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  {c : W.slots.V × W.P} {x y : ℕ → W.Inputs}
theorem along_segment (hx : Tendsto x atTop (W.ranges c))
    (he : ∀ᶠ i in atTop, W.project (x i).1 = W.project (y i).1)
    (hd : Tendsto (fun i => x i - y i) atTop (𝓝 0)) :
    Tendsto Prod.snd (overFilter atTop (fun i => segment ℝ (x i) (y i))) (W.ranges c) := by
  let s := fun i => segment ℝ (x i) (y i)
  let t := fun q : ℕ × W.Inputs => q.2 - x q.1
  have hb : ∀ᶠ q in overFilter atTop s, ‖t q‖ ≤ ‖x q.1 - y q.1‖ := by
    apply over_iff.mpr
    refine Eventually.of_forall fun i z hz => ?_
    have ht : z ∈ closedBall (x i) ‖x i - y i‖ :=
      (convex_closedBall _ _).segment_subset (mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm,norm_sub_rev]) hz
    exact (dist_eq_norm _ _).symm.le.trans ht
  have ht : Tendsto t (overFilter atTop s) (𝓝 0) := by
    apply squeeze_zero_norm' hb
    simpa only [norm_zero,comp_def] using hd.norm.comp (Reexpansion.base atTop s)
  have h := hx.comp (Reexpansion.base atTop s)
  have hf := D.box.drift_add.comp (((tendsto_fst.comp h).mono_right inf_le_left).prodMk ht.fst_nhds)
  have ho := (tendsto_snd.comp h).add ht.snd_nhds
  rw [Prod.snd_zero,add_zero] at ho
  have hp := tendsto_comap_iff.mp ((tendsto_fst.comp h).mono_right inf_le_right)
  have hu : Tendsto (fun q : ℕ × W.Inputs => q.2.1) (overFilter atTop s) (comap W.project B.box.free) := by
    apply tendsto_comap_iff.mpr
    refine hp.congr' (over_iff.mpr ?_)
    filter_upwards [he] with i hi
    rintro z ⟨a,b,_,_,hab,rfl⟩
    change W.project (x i).1 = W.project (a • (x i).1 + b • (y i).1)
    rw [map_add,map_smul,map_smul,← hi,← add_smul,hab,one_smul]
  exact (tendsto_inf.mpr ⟨hf.congr' (Eventually.of_forall fun (q : ℕ × W.Inputs) => add_sub_cancel (x q.1).1 q.2.1),hu⟩).prodMk
    (ho.congr' (Eventually.of_forall fun (q : ℕ × W.Inputs) => add_sub_cancel (x q.1).2 q.2.2))
end Workspace
variable {l : Filter V} {f : V → E} {x y : ℕ → V} {u : ℕ → ℝ}
    (hu : Tendsto u atTop atTop)
    (ht : Tendsto Prod.snd (overFilter atTop (fun i => segment ℝ (x i) (y i))) l)
include hu ht
theorem Core.step_bound (h : Core l f) : Implicit.StepBound atTop u x y f := by
  intro d hd
  let s := fun i => segment ℝ (x i) (y i)
  obtain ⟨M,hM⟩ := h.diff.value
  have hr := Implicit.Rate.bounded (hu.comp (Reexpansion.base atTop s)) (ht.eventually hM)
  exact over_iff.mp ((ht.eventually (h.analytic.mono fun _ hh => hh.differentiableAt)).and (hr d hd))
theorem Core.steps (h : Core l f) (k : ℕ) : Implicit.Steps atTop u x y k f := by
  induction k generalizing E with
  | zero => exact h.step_bound hu ht
  | succ k ih => exact ⟨h.step_bound hu ht,ih h.diff⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.WorkspaceSegment
section -- module Hilbert16.Insertion.AdjustedTerm
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
open Reexpansion
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {Y : Vertex K} {M : W.Setup Y} {N : HitFloor}
    {y : Y.points → (C.upper W).Inputs} {z : ℕ → W.Inputs} {b : ℝ}
namespace Adjusted
variable {C} (j : C.Adjusted h T M N y z b)
  (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
  {ξ : ℕ → Y.points} (hξ : M.project ∘ ξ = z) (hpos : 0 < b)
include j hξ hpos in
theorem move {f : W.Inputs → ℝ} (hf : Core (W.ranges c) f) (k : ℕ) :
    Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (f ∘ M.project) (f ∘ M.project) := by
  have hu := time N
  have ht := Workspace.along_segment j.old j.fixed (rate_zero j.shift hu hpos)
  refine jets_affine hu ?_ M.project (fun _ => M.project.hasFDerivAt)
  rw [hξ]
  exact Implicit.Jets.move hu j.shift (jets_same (hf.rate j.old hu))
    (jets_same (hf.rate (j.lower_goes.comp Y.box.hits) hu)) (hf.steps hu ht _)
include j d w hb in
theorem error {f : W.Inputs → ℝ} {g : (C.upper W).Inputs → ℝ}
    (hg : Core (C.raisedBox h).ranges g)
    (he : f =ᶠ[(C.raisedAxis h).rest.nearby] g ∘ StateGraph.embed T) (n : ℕ) :
    JetTest.Rates atTop (clock N) Y.box.atHit n ((f ∘ M.project) - rebuild T g n ∘ y) := by
  have hf := (C.pivot_term h T).core (C.inputs_core h d w hb)
  have hu := time N
  have hj := j.presence.motion Y.box.hits hu
  have ht := j.lower_goes.comp Y.box.hits
  rw [← C.rest_ranges h] at ht
  obtain ⟨v,hv⟩ := j.bounds
  intro k
  have h₁ := fixed_rate T hf hg N (j.at_ranges.comp Y.box.hits) hj.near (hj.speed k) (j.rates k) hv n
  refine h₁.congr ?_
  filter_upwards [ht.eventually (eventually_bind.mp he)] with i hi
  filter_upwards [(M.project.continuous.tendsto _).eventually hi] with z hz
  change g (StateGraph.embed T ((C.raisedAxis h).unpack (y z)).1) - _ = f (M.project z) - _
  rw [j.split,hz]
  rfl
include j d w hb hξ hpos in
theorem term {f : W.Inputs → ℝ} {g : (C.upper W).Inputs → ℝ}
    (hf : Core (W.ranges c) f) (hg : Core (C.raisedBox h).ranges g)
    (he : f =ᶠ[(C.raisedAxis h).rest.nearby] g ∘ StateGraph.embed T) {n : ℕ} (hn : b ≤ n) (k : ℕ) :
    Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (f ∘ M.project) (rebuild T g n ∘ y) := by
  have hu := time N
  have ht := (hf.pre M.project j.lower_goes).rate (k := k) Y.box.hits hu
  exact jets_trans (j.move hξ hpos hf k) (jets_of_error hu hpos.le ((j.error d w hb hg he n k).weaken hn) ht) hu
end Adjusted
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.AdjustedTerm
section -- module Hilbert16.Insertion.RelativeUnit
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : GraphRules} {Y : Vertex K} {N : HitFloor} {f g : Y.box.Scalar}
theorem chart_error (hf : K.Signed Y.chart f) (he : JetTest.Rates atTop (clock N) Y.box.atHit 1 f) :
    Tendsto f Y.box.ranges (𝓝 0) := by
  have h := jet_decay (time N) zero_lt_one he
  have hb : Y.box.JetBound f := fun k v => ⟨_,(h k v).norm.eventually (eventually_le_nhds (lt_add_one _))⟩
  exact hf.limit_of_jets hb (rate_zero (he 0) (time N) zero_lt_one)
theorem relative_divisor (d : K.Differential) (hf : f ∈ K.algebra Y.chart) (hg : g ∈ K.algebra Y.chart)
    (hd : Divisor Y.chart N f) (he : JetTest.Rates atTop (clock N) Y.box.atHit 1 (g/f - 1)) : Divisor Y.chart N g := by
  have hh := (d.inverse (.intro Y.graph Y.good hf) hd.monomial).mem
  have hk : g/f - 1 ∈ K.algebra Y.chart := by
    rw [div_eq_mul_inv]
    exact (K.algebra Y.chart).sub_mem ((K.algebra Y.chart).mul_mem hg hh) (K.algebra Y.chart).one_mem
  have h := (chart_error (.intro Y.graph Y.good hk) he).add_const 1
  have h' : Tendsto (g/f) Y.box.ranges (𝓝 1) := by
    simpa only [Pi.sub_apply,Pi.one_apply,sub_add_cancel,zero_add] using h
  have hu := ((JointFactor.of_limit (D := Y.chart) one_ne_zero h').mul hd.joint).congr
    ((hd.nonzero.filter_mono Y.box.ranges_le_nearby).mono fun z hz => div_mul_cancel₀ (g z) hz)
  exact Divisor.of_signed (.intro Y.graph Y.good hg) hu.monomial (hd.visible.of_ratio (h'.comp Y.box.hits) one_ne_zero)
theorem BoundedRoots.dampens {l : Filter V} {u : V → ℝ} (h : BoundedRoots l u)
    {x : ℕ → V} (hx : Tendsto x atTop l) (N : HitFloor) (k : ℕ) : Dampens atTop (clock N) x k u := by
  intro n hn
  obtain ⟨v,he,hv⟩ := h n hn
  exact ⟨v,he,hv.rate hx (time N)⟩
variable {α : Type} {D : System α} (W : Workspace Y D) (hb : Core Y.box.ranges Y.graph.state)
include hb in
theorem Workspace.factor_roots (c) {a : Exponent (D.n+1)} (ha : 0 ≤ a) : BoundedRoots (W.ranges c) (W.factor a) := by
  rcases ha.eq_or_lt with rfl|ha
  · intro k _; exact ⟨1,by ext; simp [Workspace.factor],Core.const 1⟩
  intro n hn
  obtain ⟨v,he,hv⟩ := (D.weight_roots ha).boundedRoots (W.base c) n hn
  exact ⟨_,congrArg (· ∘ W.physical) he,W.along hb c hv⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.RelativeUnit
section -- module Hilbert16.Insertion.AdjustedUnit
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
open Reexpansion
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {Y : Vertex K} {M : W.Setup Y} {N : HitFloor}
    {y : Y.points → (C.upper W).Inputs} {z : ℕ → W.Inputs} {b : ℝ}
namespace Adjusted
variable {C} (j : C.Adjusted h T M N y z b)
  (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
  {ξ : ℕ → Y.points} (hξ : M.project ∘ ξ = z) (hpos : 0 < b)
  {a : Exponent (D.n+1)} (ha : 0 ≤ a) (hv : N.Visible (W.factor a ∘ z))
public abbrev raw (_j : C.Adjusted h T M N y z b) (a : Exponent (D.n+1)) := (C.upper W).factor a ∘ y
public abbrev built (_j : C.Adjusted h T M N y z b) (a : Exponent (D.n+1)) (n : ℕ) := rebuild T ((C.upper W).factor a) n ∘ y
include j ha hv in
theorem visible_raw : N.Visible (Y.chart.values (j.raw a)) := by
  apply hv.of_ratio (c := 1) _ one_ne_zero
  rcases ha.eq_or_lt with rfl | ha
  · simp only [raw,Workspace.factor,Scales.one,comp_apply,Chart.values,Pi.one_apply,div_one]
    exact tendsto_const_nhds
  obtain ⟨g,hg⟩ := j.small
  exact (D.weight_roots ha).ratio ((W.approach _).comp j.old) hg hv
include j ha hv in
theorem divisor : Divisor Y.chart N (j.raw a) :=
  ⟨j.joint a,j.visible_raw ha hv,.of_forall fun _ => (D.W.pos _ _).ne'⟩
include j ha hv d w hb in
theorem relative {n : ℕ} (hn : 0 < n) :
    JetTest.Rates atTop (clock N) Y.box.atHit 1 (j.built a n / j.raw a - 1) := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    have ht := j.arrives.comp Y.box.hits
    obtain ⟨q,hq⟩ := Workspace.factor_cost ht ha (j.visible_raw ha hv)
    have h₁ := (C.pivot_term h T).core (C.inputs_core h d w hb)
    have hr := ((C.upper W).factor_roots hb c ha).dampens ht N
    have hm := j.presence.motion Y.box.hits (time N)
    exact fun k => rebuilt_unit T h₁ (j.at_ranges.comp Y.box.hits) N hr hm.near (hm.speed k)
      (j.rates k) hq (fun _ => (D.W.pos _ _).ne') n
end Adjusted
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.AdjustedUnit
section -- module Hilbert16.Insertion.AdjustedWeights
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
open Reexpansion
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {Y : Vertex K} {M : W.Setup Y} {N : HitFloor}
    {y : Y.points → (C.upper W).Inputs} {z : ℕ → W.Inputs} {b : ℝ}
namespace Adjusted
variable {C} (j : C.Adjusted h T M N y z b)
  (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
  {ξ : ℕ → Y.points} (hξ : M.project ∘ ξ = z) (hpos : 0 < b)
  {a : Exponent (D.n+1)} (ha : 0 ≤ a) (hv : N.Visible (W.factor a ∘ z))
  {n : ℕ} (hn : b ≤ n) {U : Y.fields} (hu : Y.available U)
  (hU : ∀ g, C.UpTerm h g → g ∘ y ∈ U)
include j d w hb hξ hpos ha hn in
theorem weight_jets :
    (∀ k, Dampens atTop (clock N) ξ k (W.factor a ∘ M.project)) ∧
    ∀ k, Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (W.factor a ∘ M.project) (j.built a n) := by
  have he : W.factor a =ᶠ[(C.raisedAxis h).rest.nearby] (C.upper W).factor a ∘ StateGraph.embed T :=
    (C.embed_physical h T).symm.fun_comp _
  have hl := W.factor_roots (C.graph_core d w hb) c ha
  have ht : Tendsto M.project (map ξ atTop) (W.ranges c) := by
    rw [tendsto_map'_iff,hξ]; exact j.old
  have hh : Core (C.raisedBox h).ranges ((C.upper W).factor a) := by
    rw [C.raised_ranges]; exact ((C.upper W).factor_roots hb c ha).core
  exact ⟨(hl.along (.linear M.project) ht).dampens tendsto_map N,
    fun k => j.term d w hb hξ hpos hl.core hh he hn k⟩
include j d w hb ha hv hpos hn hu hU in
theorem built_divisor : j.built a n ∈ U ∧ Divisor Y.chart N (j.built a n) := by
  have hf : C.UpTerm h ((C.upper W).factor a) := .input (.inr ⟨a,ha,rfl⟩)
  have hg := hU _ (Unscaled.computed T (C.pivot_term h T) (C.inputs_core h d w hb) hf n)
  have hh : 0 < n := Nat.cast_pos.mp (hpos.trans_le hn)
  exact ⟨hg,relative_divisor d (hu _ (hU _ hf)) (hu _ hg) (j.divisor ha hv) (j.relative d w hb ha hv hh)⟩
end Adjusted
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.AdjustedWeights
section -- module Hilbert16.Insertion.CompareUnit
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x y : ℕ → V} {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
  {a : ℝ} {f g u v : V → ℝ}
include hu in
theorem compare_unit (h : JetTest.Rates atTop U y 1 (v/u - 1)) (k : ℕ) :
    Implicit.Jets atTop U 1 x y k (fun _ => (1:ℝ)) (v/u) := by
  have h₁ := jets_symm ((h k).jets zero_le_one)
  have h₂ := h₁.add (Implicit.Jets.const hu (1:ℝ)) hu
  have h₃ : Implicit.Jets atTop U 1 y y k (fun _ => (1:ℝ)) (v/u) :=
    h₂.congr (.of_forall fun _ => .of_forall fun _ => zero_add _) (.of_forall fun _ => .of_forall fun _ => sub_add_cancel _ _)
  exact jets_trans (Implicit.Jets.const hu _) h₃ hu
include hu in
theorem switch_divisor (ha : 0 < a)
    (hr : ∀ k, Implicit.Jets atTop U a x y k (fun _ => (1:ℝ)) (v/u))
    {k : ℕ} (hj : Implicit.Jets atTop U a x y k f (g/v)) :
    Implicit.Jets atTop U a x y k f (g/u) := by
  have hh := rate_zero (jets_symm (hr 0)).value.diff hu ha
  have h : Tendsto ((v/u) ∘ y) atTop (𝓝 1) := by
    simpa only [comp_apply,sub_add_cancel,zero_add,comp_def] using hh.add_const 1
  refine (hj.bilin (hr k) hu (ContinuousLinearMap.mul ℝ ℝ)).congr
    (.of_forall fun _ => .of_forall fun _ => mul_one _) ?_
  filter_upwards [(hr 1).2.2.1,h.eventually_ne one_ne_zero] with i hd hi
  filter_upwards [hd.self_of_nhds.continuousAt.tendsto.eventually_ne hi] with z hz
  change g z / v z * (v z / u z) = g z / u z
  have hn := div_ne_zero_iff.mp hz
  field_simp [hn.1,hn.2]
theorem IntervalPower.visible {N : HitFloor} {r : ℕ} {v : ℕ → ℝ} (h : IntervalPower N r v) : N.Visible v :=
  ⟨r,1,one_pos,h.mono fun _ hi => (one_mul _).le.trans (hi.1.trans (le_abs_self _))⟩
theorem IntervalPower.pow {N : HitFloor} {r : ℕ} {v : ℕ → ℝ} (h : IntervalPower N r v) (n : ℕ) :
    IntervalPower N (r*n) (v^n) := by
  filter_upwards [h,N.pos] with i hi hs
  rw [pow_mul,Pi.pow_apply]
  have h₁ := pow_nonneg hs.le r
  exact ⟨pow_le_pow_left₀ h₁ hi.1 _,pow_le_one₀ (h₁.trans hi.1) hi.2⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.CompareUnit
section -- module Hilbert16.Insertion.AdjustedDivision
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
open Reexpansion
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {Y : Vertex K} {M : W.Setup Y} {N : HitFloor}
    {y : Y.points → (C.upper W).Inputs} {z : ℕ → W.Inputs} {b : ℝ}
namespace Adjusted
variable {C} (j : C.Adjusted h T M N y z b)
  (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
  {ξ : ℕ → Y.points} (hξ : M.project ∘ ξ = z)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Y.points → E} {U : Y.fields} {a : ℝ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {u : Insertion.X D.f × V → W.Ord} {x : ℕ → Insertion.X D.f × V}
  (R : M.Execution N ξ G U u x a)
  (hm : M.project ∘ ξ =ᶠ[atTop] W.trace u ∘ x)
  (hab : a ≤ b) {n : ℕ} (hn : b ≤ n) {e : Exponent (D.n+1)} (he : 0 ≤ e)
  {q : ℕ} (hp : IntervalPower N q (W.factor e ∘ z)) (hq : (q:ℝ) < a)
include j d w hb hξ hm hab hn he hp hq
theorem division {f : W.Inputs → ℝ} (hf : Core (W.ranges c) f) (k : ℕ)
    (hs : JetRate atTop (clock N) (R.Q.shadow x ξ) 0 k 0 ((f/W.factor e) ∘ M.project ∘ R.Q.ref u)) :
    ∃ r > 0, Implicit.Jets atTop (clock N) r (R.Q.shadow x ξ) R.Q.Z.box.atHit k
      ((f/W.factor e) ∘ M.project ∘ R.Q.ref u) ((f ∘ M.project ∘ R.Q.forward)/(j.raw e ∘ R.Q.forward)) := by
  have hpos := ((Nat.cast_nonneg q).trans_lt hq).trans_le hab
  have hn' : 0 < n := Nat.cast_pos.mp (hpos.trans_le hn)
  obtain ⟨hw,hv⟩ := j.weight_jets d w hb hξ hpos he hn
  have hh : IntervalPower N q ((W.factor e ∘ M.project ∘ R.Q.ref u) ∘ R.Q.shadow x ξ) := by
    filter_upwards [hp,R.Q.aligned u x ξ hm] with i hi ht
    have hg : M.project (R.Q.ref u (R.Q.shadow x ξ i)) = z i := (congrArg M.project ht).trans (congrFun hξ i)
    simpa only [comp_apply,hg] using hi
  have hd := R.pull le_rfl (jets_weaken (j.move hξ hpos hf k) hab)
  have ht := normalized_jets hq hh (R.dampens ((Nat.cast_nonneg _).trans hq.le) (hw k)) hs hd
    (R.pull le_rfl (jets_weaken (hv k) hab))
  let r := min 1 (a-q)
  have hr : 0 < r := lt_min zero_lt_one (sub_pos.mpr hq)
  have h₁ : r ≤ a := (min_le_right ..).trans (sub_le_self _ (Nat.cast_nonneg q))
  have hj := j.relative d w hb he hp.visible hn'
  have hu (k) : Implicit.Jets atTop (clock N) r (R.Q.shadow x ξ) R.Q.Z.box.atHit k
      (fun _ => (1:ℝ)) ((j.built e n ∘ R.Q.forward)/(j.raw e ∘ R.Q.forward)) :=
    R.pull h₁ (jets_weaken (compare_unit (time N) (x := ξ) hj k) (min_le_left ..))
  exact ⟨r,hr,switch_divisor (time N) hr hu (jets_weaken ht (min_le_right ..))⟩
end Adjusted
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.AdjustedDivision
section -- module Hilbert16.Insertion.AdjustedCoefficients
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
open Reexpansion
variable {B : Vertex K} {L : HitFloor} {S : B.fields} {v : View C.lower {C.C.H} B L S}
    {T : C.Raised (input_goes v)} {Y : Vertex K} {M : v.W.Setup Y} {N : HitFloor}
    {y : Y.points → (C.upper v.W).Inputs} {x : ℕ → B.points} {z : ℕ → v.W.Inputs} {b : ℝ}
theorem absolute_core (d : K.Differential) (w : K.WidthRules) (l : ℕ) (hl : l ≤ m) :
    Core A.rest.ranges (fun p => C.C.coeff p l) := by
  apply d.core w (C.signed_coeff l)
  rcases hl.eq_or_lt with rfl|hl
  · exact bounded_of_limit (C.C.top.comp (tendsto_id.prodMk C.C.base_limit))
  exact bounded_of_limit (C.C.coeff_limit hl)
namespace Adjusted
variable {C} (j : C.Adjusted (input_goes v) T M N y z b)
  (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
  {ξ : ℕ → Y.points} (hξ : M.project ∘ ξ = z)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Y.points → E} {U : Y.fields} {a : ℝ}
  (R : M.Execution N ξ G U v.states (B.native ∘ x) a)
  (hx : Tendsto x atTop B.box.ranges)
  (hm : M.project ∘ ξ =ᶠ[atTop] v.W.trace v.states ∘ B.native ∘ x)
  (hab : a ≤ b) {n : ℕ} (hn : b ≤ n) {e : Exponent (B.system.n+1)} (he : 0 ≤ e)
  {q : ℕ} (hp : IntervalPower N q (v.W.factor e ∘ z)) (hq : ((q*m:ℕ):ℝ) < a)
include j d w hb hξ hx hm hab hn he hp hq
theorem coefficients (l : ℕ) (hl : l ≤ m) (hs : Core B.box.ranges (C.oldCoefficient v.W e l ∘ v.p)) (k : ℕ) :
    ∃ r > 0, Implicit.Jets atTop (clock N) r (R.Q.shadow (B.native ∘ x) ξ) R.Q.Z.box.atHit k
      (C.oldCoefficient v.W e l ∘ M.project ∘ R.Q.ref v.states)
      (fun u => C.C.coeff (v.W.original (M.project (R.Q.forward u))) l /
        ((C.upper v.W).factor e ∘ y ∘ R.Q.forward) u ^ (m-l)) := by
  let t := m-l
  let f := (fun u => C.C.coeff u l) ∘ v.W.original
  have hf : Core (v.W.ranges v.c) f := (C.absolute_core d w l hl).pre v.W.original (v.W.goes _)
  have hu : v.W.factor (t • e) = v.W.factor e ^ t := by
    unfold Workspace.factor; rw [Scales.monomial_nat]; rfl
  have hv : j.raw (t • e) = j.raw e ^ t := by
    unfold raw Workspace.factor; rw [Scales.monomial_nat]; rfl
  have hl' : IntervalPower N (q*t) (v.W.factor (t • e) ∘ z) := by rw [hu]; exact hp.pow _
  have hq' : ((q*t:ℕ):ℝ) < a :=
    (Nat.cast_le.mpr (Nat.mul_le_mul_left q (Nat.sub_le m l))).trans_lt hq
  have ht := hx.congr' (R.Q.old_eq hm).symm
  have hu' := hs.pre R.Q.old (tendsto_map'_iff.mpr ht)
  have hc : JetRate atTop (clock N) (R.Q.shadow (B.native ∘ x) ξ) 0 k 0
      ((f / v.W.factor (t • e)) ∘ M.project ∘ R.Q.ref v.states) := by
    rw [hu]
    refine (hu'.rate tendsto_map (time N)).congr ?_
    exact (R.Q.old_near hm hx).mono fun _ hi => hi.symm.fun_comp (C.oldCoefficient v.W e l)
  have h := j.division d w hb hξ R hm hab hn (nsmul_nonneg he t) hl' hq' hf k hc
  rw [hu,hv] at h
  exact h
end Adjusted
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.AdjustedCoefficients
section -- module Hilbert16.Insertion.AdjustedRows
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
open Reexpansion
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {Y : Vertex K} {M : W.Setup Y} {N : HitFloor}
    {y : Y.points → (C.upper W).Inputs} {z : ℕ → W.Inputs} {b : ℝ}
namespace Adjusted
variable {C} (j : C.Adjusted h T M N y z b)
  (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
  {ξ : ℕ → Y.points} (hξ : M.project ∘ ξ = z) (hpos : 0 < b)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : W.Inputs → E} (hf : Core (W.ranges c) f)
    (r : C.Replica h T f) {n : ℕ} (hn : b ≤ n)
include j d w hb hξ hpos hf hn
theorem vector (k : ℕ) :
    Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (f ∘ M.project) (r.value n ∘ y) := by
  let v := Module.finBasis ℝ E
  let u := fun i q => v.coord i (f (M.project q)) • v i
  let g := fun i q => rebuild T (r.term i) n (y q) • v i
  have he (i) : Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (u i) (g i) :=
    (j.term d w hb hξ hpos (hf.map (v.coord i).toContinuousLinearMap) ((r.unit i).core (C.inputs_core h d w hb))
      (r.eq i) hn k).linear (time N) ((ContinuousLinearMap.id ℝ ℝ).smulRight (v i))
  have ht (s : Finset (Fin (Module.finrank ℝ E))) :
      Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (fun q => ∑ i ∈ s, u i q) (fun q => ∑ i ∈ s, g i q) := by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact Implicit.Jets.const (time N) _
    | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (he _).add ih (time N)
  exact (ht Finset.univ).congr (.of_forall fun _ => .of_forall fun _ => v.sum_repr _) (.of_forall fun _ => .rfl)
theorem row {G : Y.points → E} (u : E →L[ℝ] ℝ) (k : ℕ)
    (hs : JetRate atTop (clock N) Y.box.atHit 0 k b (u ∘ r.value n ∘ y - u ∘ G)) :
    Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (u ∘ f ∘ M.project) (u ∘ G) := by
  have he := (j.vector d w hb hξ hpos hf r hn k).linear (time N) u
  exact jets_trans he (jets_of_error (time N) hpos.le hs (JetRate.of_jets (jets_symm he))) (time N)
end Adjusted
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.AdjustedRows
section -- module Hilbert16.Insertion.AdjustedReplay
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
open Reexpansion
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {Y : Vertex K} {M : W.Setup Y} {N : HitFloor}
    {y : Y.points → (C.upper W).Inputs} {z : ℕ → W.Inputs} {b : ℝ}
namespace Adjusted
variable {C} (j : C.Adjusted h T M N y z b)
  (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
  {ξ : ℕ → Y.points} (hξ : M.project ∘ ξ = z) (hpos : 0 < b)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : W.Inputs → E} (hf : Core (W.ranges c) f) (r : C.Replica h T f)
    {n : ℕ} (hn : b ≤ n) {U : Y.fields} {G : Y.points → E}
    (hu : Y.available U) (hr : ∀ u : E →L[ℝ] ℝ, u ∘ G ∈ U)
    (ha : ∀ g, C.UpTerm h g → g ∘ y ∈ U)
    (he : ∀ (u : E →L[ℝ] ℝ) k, JetRate atTop (clock N) Y.box.atHit 0 k b (u ∘ r.value n ∘ y - u ∘ G))
    (hz : ∀ᶠ i in atTop, G (Y.box.atHit i) = 0)
    (hh : Implicit.Rate atTop (clock N) b (fun i => ξ i - Y.box.atHit i))
include j d w hb hξ hpos hf r hn hu hr ha he hz hh
theorem «matches» : M.Matches N ξ f G U b := by
  refine ⟨hu,hh,hz,hr,fun u k => j.row d w hb hξ hpos hf r hn u k (he u k),?_⟩
  intro a hp hv
  rw [hξ] at hv
  obtain ⟨v,hv'⟩ := j.built_divisor d w hb hpos hp hv hn hu ha
  obtain ⟨hs,ht⟩ := j.weight_jets d w hb hξ hpos hp hn
  exact ⟨hs,j.built a n,v,hv',ht⟩
end Adjusted
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.AdjustedReplay
section -- module Hilbert16.Insertion.First.Adjusted
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
theorem Sharp.relative {N : HitFloor} {u : ℕ → ℝ}
    (h : Tendsto (fun i => u i / N.r i) atTop (𝓝 1)) : Sharp atTop (clock N) 1 u := by
  have ht := time N
  have hv := Floor.sharp_clock N
  have he := h.eventually_ne one_ne_zero
  have hb := Implicit.Rate.bounded ht (h.norm.eventually_le_const (lt_add_one _))
  have hi := Implicit.Rate.bounded ht ((h.inv₀ one_ne_zero).norm.eventually_le_const (lt_add_one _))
  refine ⟨he.mono fun _ hi => (div_ne_zero_iff.mp hi).1,?_,?_⟩
  · have hg := hb.product hv.rate (v := u) (by
      filter_upwards [N.pos] with i hp
      rw [← norm_mul,div_mul_cancel₀ _ hp.ne'])
    simpa only [zero_add] using hg
  have hg := hi.product hv.inverse (v := u⁻¹) (by
    filter_upwards [N.pos] with i hp
    rw [Pi.inv_apply,Pi.inv_apply,← norm_mul,← mul_inv,div_mul_cancel₀ _ hp.ne'])
  simpa only [zero_add] using hg
end Hilbert16.Insertion
namespace Hilbert16.Insertion.Vertex.Centre.Placement
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ τ : ℕ → ℕ} {hσ : StrictMono σ} {N : HitFloor}
    {n k : ℕ} (P : Placement r hσ τ N n k)
variable (S : P.start.Return)
public abbrev refHits := B.box.atHit ∘ τ ∘ S.index
public abbrev locations := input v ∘ τ ∘ S.index
theorem rest_hit : S.setup.project ∘ S.Y.box.atHit =ᶠ[atTop] P.p ∘ S.index :=
  (P.outer_hit S).mono fun _ hi => congrArg Prod.fst hi
theorem shifted : Implicit.Rate atTop (clock (P.budget S)) k (fun i => P.locations S i - S.setup.project (S.Y.box.atHit i)) := by
  intro b hb
  filter_upwards [P.rest_hit S,S.index_inc.tendsto_atTop.eventually P.location,weight (P.budget S) k,
    (time (P.budget S)).eventually_ge_atTop 0] with i h₁ h₂ h₃ h₄
  change ‖input v (τ (S.index i)) - (S.setup.project ∘ S.Y.box.atHit) i‖ ≤ _
  rw [h₁,norm_sub_rev]
  exact h₂.trans (h₃.symm.le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb.le) h₄)))
theorem adjusted (hτ : Tendsto τ atTop atTop)
    (hi : ∀ᶠ i in atTop, v.address (B.box.atHit (τ i)) = A.rest.atHit (σ i))
    {M : ℝ} (hm : ∀ᶠ i in atTop, |C.site.w (σ i)| ≤ M * N.r i) (ha : P.Accurate S) :
    C.Adjusted (input_goes v) t S.setup (P.budget S) S.p (P.locations S) k := by
  have hs := S.index_inc.tendsto_atTop
  have he : pivot t ∘ S.p = S.height := by rw [C.raised_pivot]; rfl
  refine ⟨S.onto,S.split (input_goes v),S.arrives,S.presence,?_,?_,?_,(input_goes v).comp (hτ.comp hs),?_,P.shifted S,?_⟩
  · intro b
    obtain ⟨a,hb⟩ := S.factor_exact b
    exact (JointFactor.weight a).congr (hb.symm.filter_mono S.Y.box.ranges_le_nearby)
  · refine ⟨M,?_⟩
    filter_upwards [P.outer_hit S,hs.eventually hm] with i hj hm
    change |(pivot t ∘ S.p) _| ≤ _
    rw [he,show S.height _ = _ from congrArg Prod.snd hj]
    exact hm
  · rw [he]
    exact S.height_rates S.Y.box.hits (time _) (Sharp.relative ha)
  · filter_upwards [hs.eventually hi,hs.eventually P.original,P.rest_hit S] with i hi hj hh
    exact (congrArg Prod.fst (hi.trans hj.symm)).trans (congrArg (v.W.project ∘ Prod.fst) hh.symm)
  obtain ⟨b,hb⟩ := P.small
  refine ⟨b,?_⟩
  filter_upwards [S.anchor,hs.eventually hb] with i hi hb
  rw [hi]
  exact hb
end Hilbert16.Insertion.Vertex.Centre.Placement
end
end -- module Hilbert16.Insertion.First.Adjusted
section -- module Hilbert16.Insertion.First.Execution
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Placement
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ τ : ℕ → ℕ} {hσ : StrictMono σ} {N : HitFloor}
    {n k : ℕ} (P : Placement r hσ τ N n k)
variable (S : P.start.Return)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hτ : Tendsto τ atTop atTop)
    (hv : N.Visible (L.r ∘ τ)) (hu : v.Widths) (ha : P.Accurate S)
public abbrev equations := r.value n ∘ S.p
public abbrev Run (ξ : ℕ → S.Y.points) (b : ℝ) :=
  S.setup.Execution (P.budget S) ξ (P.equations S) (P.outer_fields S) v.states (P.shadowHits S) b
include hτ in
theorem places : v.W.trace v.states ∘ P.shadowHits S =ᶠ[atTop] P.locations S :=
  (v.states_eq.filter_mono B.box.ranges_le_nearby).comp_tendsto (B.box.hits.comp (hτ.comp S.index_inc.tendsto_atTop))
include d w a hb hτ hv hu ha in
theorem fields_available : S.Y.available (P.outer_fields S) := by
  have h := P.outer_program d w a hτ hv hu S hb P.source P.source_visible
    (ha.visible.transfer (P.source_visible.pull S.index_inc.tendsto_atTop))
  apply h.available d w a
  rintro _ rfl
  exact C.field
theorem outer_up {g} (hg : C.UpTerm (input_goes v) g) : g ∘ S.p ∈ P.outer_fields S :=
  .inr ⟨_,.inr ⟨_,hg,rfl⟩,rfl⟩
include d w a hb hτ hv hu ha in
theorem execute (h : C.Adjusted (input_goes v) t S.setup (P.budget S) S.p (P.locations S) k)
    {b c : ℝ} (hk : 0 < (k:ℝ)) (hc : c ≤ k) (hn : k ≤ n)
    (he : v.W.Executable s.F N v.states (B.native ∘ B.box.atHit ∘ τ) b c) :
    ∃ ξ, S.setup.project ∘ ξ = P.locations S ∧
      Implicit.Rate atTop (clock (P.budget S)) k (fun i => ξ i - S.Y.box.atHit i) ∧ Nonempty (P.Run S ξ b) := by
  obtain ⟨ξ,hξ,hh⟩ := h.lift
  have hf (u : s.E →L[ℝ] ℝ) (j) :
      JetRate atTop (clock (P.budget S)) S.Y.box.atHit 0 j k (u ∘ r.value n ∘ S.p - u ∘ P.equations S) := by
    rw [equations,sub_self]; exact JetRate.zero
  have hm := h.«matches» d w hb hξ hk s.core r (Nat.cast_le.mpr hn)
    (P.fields_available S d w a hb hτ hv hu ha) (P.outer_computed d w S hb) (fun _ => P.outer_up S) hf (P.outer_zero S) hh
  refine ⟨ξ,hξ,hh,he S.index_inc.tendsto_atTop (hm.weaken hc) ?_⟩
  rw [hξ]
  exact (P.places S hτ).symm
end Hilbert16.Insertion.Vertex.Centre.Placement
end
end -- module Hilbert16.Insertion.First.Execution
section -- module Hilbert16.Insertion.First.CostPlan
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Placement
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ τ : ℕ → ℕ} {hσ : StrictMono σ} {N : HitFloor}
    {n k : ℕ} (P : Placement r hσ τ N n k)
variable (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    {e : Exponent (B.system.n+1)}
    (hτ : Tendsto τ atTop atTop) (hv : N.Visible (L.r ∘ τ))
include hτ hv in
theorem arrives : v.Arrives N (B.box.atHit ∘ τ) :=
  ⟨B.box.hits.comp hτ,fun _ _ he => (he.visible.pull hτ).transfer hv⟩
include hτ in
theorem interval (hp : 0 ≤ e) (he : N.Visible (B.chart.values (B.chart.W.monomial e) ∘ τ)) :
    ∃ q, IntervalPower N q (v.W.factor e ∘ input v ∘ τ) := by
  have hh : v.W.factor e ∘ v.p =ᶠ[B.box.nearby] B.chart.W.monomial e := by
    rw [B.graph.mono]
    exact v.agree.fun_comp _
  exact Workspace.factor_cost ((input_goes v).comp hτ) hp
    (he.congr ((hh.symm.filter_mono B.box.ranges_le_nearby).comp_tendsto (B.box.hits.comp hτ)))
include d w a hτ hv in
theorem costs (hs : s.Ordered) (hp : 0 ≤ e) (he : N.Visible (B.chart.values (B.chart.W.monomial e) ∘ τ)) :
    ∃ (q : ℕ) (b c : ℝ), IntervalPower N q (v.W.factor e ∘ input v ∘ τ) ∧
      (↑(q*m) : ℝ) < b ∧ b ≤ c ∧ v.W.Executable s.F N v.states (B.native ∘ B.box.atHit ∘ τ) b c := by
  obtain ⟨q,hq⟩ := interval (v := v) hτ hp he
  let b := (↑(q*m) : ℝ)+1
  have hb : 0 < b := by unfold b; positivity
  have hx := arrives (v := v) hτ hv
  have ht := (v.states_eq.symm.filter_mono B.box.ranges_le_nearby).comp_tendsto hx.limit
  obtain ⟨c,hc,hg⟩ := (hs hx).run w d a ((v.goes.comp hx.limit).congr' ht) hb
  exact ⟨q,b,c,hq,lt_add_one _,hc,hg⟩
end Hilbert16.Insertion.Vertex.Centre.Placement
end
end -- module Hilbert16.Insertion.First.CostPlan
section -- module Hilbert16.Insertion.First.Replays
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
include d w a
set_option maxHeartbeats 900000 in
theorem replays : Replays K := by
  intro X F A m C B T L v s t r σ τ hσ N e M hb hτ he hf ord _ hW hv hμ hi hm
  have ht := hτ.tendsto_atTop
  obtain ⟨q,b,c,hq,hb',hc,hE⟩ := Placement.costs d w a ht hv ord he.le hμ
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt c
  filter_upwards [eventually_ge_atTop k₀] with k hk
  filter_upwards [eventually_ge_atTop k] with n hn
  intro P S ha
  have hj := P.adjusted S ht hi hm ha
  have hck : c ≤ (k:ℝ) := hk₀.le.trans (Nat.cast_le.mpr hk)
  have hbk := hc.trans hck
  have hpos := (Nat.cast_nonneg _).trans_lt hb'
  obtain ⟨ξ,hξ,_,⟨R⟩⟩ := P.execute S d w a hb ht hv hW ha hj (hpos.trans_le hbk) hck hn hE
  have hξ' : S.setup.project ∘ ξ =ᶠ[atTop] v.W.trace v.states ∘ P.shadowHits S := by
    rw [hξ]; exact (P.places S ht).symm
  refine ⟨R.Q,ξ,hξ',R.path,R.zero s.dim,?_⟩
  have hp : IntervalPower (P.budget S) q (v.W.factor e ∘ P.locations S) :=
    S.index_inc.tendsto_atTop.eventually hq
  have hx := B.box.hits.comp (ht.comp S.index_inc.tendsto_atTop)
  intro l hl i
  exact hj.coefficients d w hb hξ R hx hξ' hbk (Nat.cast_le.mpr hn) he.le hp hb' l hl (hf l hl) i
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.First.Replays
section -- module Hilbert16.Insertion.First.Rescale
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Image
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} (I : C.Image)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hr : Replays K)
include d w a hb hr
set_option maxHeartbeats 900000 in
theorem rescale (hu : ∃ L : HitFloor,L.Visible C.site.mass) (hl : Nonempty I.lift.BoundedLift) :
    Nonempty C.Scale := by
  obtain ⟨V⟩ := hl
  obtain ⟨e,he⟩ := I.width
  let N := I.tolerance V
  have hn : N.Visible (I.Y.chart.values (I.Y.chart.W.monomial e) ∘ V.φ) := by
    rw [← he]; exact N.visible_r
  have hh : ∀ᶠ i in atTop, |C.site.w (I.lift.σ (V.φ i))| ≤
      (|V.u|+1) * I.Y.chart.W.monomial e (I.Y.box.atHit (V.φ i)) := by
    rw [← he]; exact I.bounded_height V
  obtain ⟨p⟩ := I.choose d w a hb hr V.inc he (Lower.visible hu) (I.bounded_inherited V hu)
    N.visible_r (I.bounded_height V)
  have h := p.ready
  have hv := I.width_order he
  obtain ⟨S,hS⟩ := p.P.bounded d w a h.seq h.inherited h.widths hv hn hh
  have ha : p.P.Accurate S := by
    have ht := p.P.width_ratio h.seq S hv hS hn
    rw [← he] at ht
    exact ht
  obtain ⟨R⟩ := p.replay S ha
  let T := R.completion h d w a ha
  have hj (J : HitFloor) (hv : J.Visible C.site.mass ∨ J.Visible (X.chart.values F)) : T.Record J :=
    R.record h d w a ha (I.bounded_cost V hu hv)
  have ht : JetTest.Transverse (S.finalAxis hS R.Q) T.ratio := S.output_transverse hS R.Q R.path
  have hf : ∀ j ≤ m, JetTest.Fixed {S.finalAxis hS R.Q} (T.absCoeff j) :=
    I.replay_fixed d w a V.inc R h ha hu p.align he hS
  exact ⟨T.bounded d w a hj ht hf I.lift.positive (I.replay_mass d w a V.inc R h ha rfl)⟩
end Hilbert16.Insertion.Vertex.Centre.Image
end
end -- module Hilbert16.Insertion.First.Rescale
section -- module Hilbert16.Insertion.Plan.Horizontal
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {ι κ : Type} {l : Filter ι} {k : Filter κ} {L : Floor l}
  {V E V' E' : Type} [NormedAddCommGroup V] [NormedAddCommGroup E]
  [NormedAddCommGroup V'] [NormedAddCommGroup E']
  {x y z : ι → V × E} {r : Filter V} {a : E}
public structure Horizontal (L : Floor l) (x y : ι → V × E) : Prop where
  free : ∀ᶠ i in l, (x i).1 = (y i).1
  error : L.Negligible (fun i => x i - y i)
namespace Horizontal
theorem of_eq (he : x =ᶠ[l] y) : Horizontal L x y :=
  ⟨he.mono fun _ h => congrArg Prod.fst h,Floor.negligible_of_zero (he.mono fun _ h => sub_eq_zero.mpr h)⟩
theorem symm (h : Horizontal L x y) : Horizontal L y x :=
  ⟨h.free.mono fun _ e => e.symm,h.error.neg.congr (.of_forall fun _ => neg_sub ..)⟩
theorem trans (h : Horizontal L x y) (j : Horizontal L y z) : Horizontal L x z :=
  ⟨(h.free.and j.free).mono fun _ e => e.1.trans e.2,
    (h.error.add j.error).congr (.of_forall fun _ => sub_add_sub_cancel ..)⟩
theorem pull (h : Horizontal L x y) {τ : κ → ι} (ht : Tendsto τ k l) :
    Horizontal (L.pull ht) (x ∘ τ) (y ∘ τ) :=
  ⟨ht.eventually h.free,h.error.pull ht⟩
theorem goes (h : Horizontal L x y) (hy : Tendsto y l (r ×ˢ 𝓝 a)) :
    Tendsto x l (r ×ˢ 𝓝 a) := by
  have he : Tendsto (fun i => (x i).2 - (y i).2) l (𝓝 0) :=
    by
      have ht : Tendsto (fun i => x i - y i) l (𝓝 0) :=
        squeeze_zero_norm' ((h.error 1).mono fun _ e => e.trans_eq (pow_one _)) L.zero
      exact (continuous_snd.tendsto (0:V × E)).comp ht
  have hs : Tendsto (fun i => (x i).2) l (𝓝 a) := by
    simpa only [sub_add_cancel,zero_add] using he.add hy.snd
  exact (hy.fst.congr' h.symm.free).prodMk hs
variable [NormedSpace ℝ V] [NormedSpace ℝ E] [NormedSpace ℝ E']
theorem move (h : Horizontal L x y) (hy : Tendsto y l (r ×ˢ 𝓝 a))
    {f : V × E → E'} (hf : BoundedSlope (r ×ˢ 𝓝 a) f) :
    L.Negligible (fun i => f (x i) - f (y i)) := by
  obtain ⟨M,_,U,hU,hf⟩ := hf.horizontal
  apply h.error.of_bigO (Asymptotics.IsBigO.of_bound M ?_)
  filter_upwards [(h.goes hy).eventually hU,hy.eventually hU,h.free] with i hi hj he
  exact hf _ hi _ hj he
theorem map [NormedSpace ℝ V'] (h : Horizontal L x y)
    (A : V × E →L[ℝ] V' × E') (ha : ∀ u v, u.1 = v.1 → (A u).1 = (A v).1) :
    Horizontal L (A ∘ x) (A ∘ y) :=
  ⟨h.free.mono fun _ e => ha _ _ e,(h.error.linear A).congr (.of_forall fun _ => A.map_sub ..)⟩
end Horizontal
theorem visible_near {f g : ι → ℝ} (hf : L.Visible f)
    (h : L.Negligible (fun i => g i - f i)) : L.Visible g := by
  apply hf.of_ratio (c:=1) _ one_ne_zero
  have ht := (h.div hf).zero.add_const 1
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hf.nonzero] with i hi
  rw [sub_div,div_self hi,sub_add_cancel]
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Horizontal
section -- module Hilbert16.Insertion.ProgramPlan
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box
variable {K : GraphRules}
public inductive Plan (K : GraphRules) : (X : Vertex K) → X.box.Scalar → HitFloor → Prop
  | sub {X : Vertex K} {F : X.box.Scalar} {L : HitFloor} (σ : ℕ → ℕ) (hs : StrictMono σ)
      (tail : Plan K (X.sub σ hs) F (L.pull hs.tendsto_atTop)) : Plan K X F L
  | identity {X : Vertex K} {F : X.box.Scalar} {L : HitFloor}
      (hf : F ∈ K.algebra X.chart) (he : F =ᶠ[X.box.nearby] 0) : Plan K X F L
  | small {X : Vertex K} {F : X.box.Scalar} {L : HitFloor} (H : X.chart.W.First F)
      (hd : X.chart.W.normalize H.order F ∈ K.algebra X.chart)
      (hm : L.Negligible (X.chart.values (X.chart.W.monomial H.order))) : Plan K X F L
  | divide {X : Vertex K} {F : X.box.Scalar} {L : HitFloor} (H : X.chart.W.First F) (ho : 0 ≤ H.order)
      (hm : L.Visible (X.chart.values (X.chart.W.monomial H.order)))
      (tail : Plan K X (X.chart.W.normalize H.order F) L) : Plan K X F L
  | simple {X : Vertex K} {F : X.box.Scalar} {L : HitFloor} (hf : F ∈ K.algebra X.chart)
      (A : X.box.Axis) (C : A.Simple F) (hr : A.RootGraph F (ZeroGraph.central C))
      (hh : L.Negligible (X.chart.values F)) : Plan K X F L
  | coarse {X : Vertex K} {F : X.box.Scalar} {L : HitFloor} {A m} (S : X.Centre F A m)
      (hw : L.Negligible S.site.w) (hm : L.Negligible S.site.mass)
      (tail : Plan K S.lower S.C.H L) : Plan K X F L
  | rescale {X : Vertex K} {F : X.box.Scalar} {L : HitFloor} {A m} (S : X.Centre F A m)
      (T : S.Scale) (hm : L.Visible S.site.mass)
      (tail : Plan K T.Y T.R.field (T.data.next L)) : Plan K X F L
variable {X : Vertex K} {F : X.box.Scalar} {L : HitFloor}
theorem Plan.skeleton (h : Plan K X F L) : K.conditioned.Skeleton X.chart F L := by
  induction h with
  | sub σ hs _ ih => exact .sub σ hs ih
  | identity _ he => exact .identity (Box.identical_of_nearby he)
  | @small X F L H hd hm => exact .small H (.intro X.graph X.good hd) hm
  | divide H ho hm _ ih => exact .divide H ho hm ih
  | @simple X F L hf A C _ hh => exact .simple (.intro X.graph X.good hf) A C hh
  | coarse S hw hm _ ih => exact .coarse S.site S.placed hw hm ih
  | rescale S T hm _ ih => exact .rescale S.site S.placed T.data hm ih
public def Ends (X : Vertex K) (F : X.box.Scalar) (L : HitFloor) :=
  (L.Visible (X.chart.values F) → Nonempty (X.Result F)) ∧
    (L.Negligible (X.chart.values F) → Plan K X F L)
theorem Ends.of_sub {σ : ℕ → ℕ} {hs : StrictMono σ} (h : (X.sub σ hs).Ends F (L.pull hs.tendsto_atTop)) :
    X.Ends F L :=
  ⟨fun hv => ⟨(h.1 (hv.pull hs.tendsto_atTop)).some.of_sub⟩,
    fun hn => .sub σ hs (h.2 (hn.pull hs.tendsto_atTop))⟩
theorem ends_stable (h : X.box.Stable F) : X.Ends F L :=
  ⟨fun _ => ⟨Result.stable (Chart.monomial_of_stable h)⟩,fun hn => ((h.visible L).not_negligible hn).elim⟩
theorem ends_identical (hf : F ∈ K.algebra X.chart) (he : F =ᶠ[X.box.nearby] 0) : X.Ends F L := by
  refine ⟨fun hv => ?_,fun _ => .identity hf he⟩
  obtain ⟨_,hh,hn⟩ := ((X.box.hits.eventually (he.filter_mono X.box.ranges_le_nearby)).and hv.nonzero).exists
  exact (hn hh).elim
end Hilbert16.Insertion.Vertex
end
end -- module Hilbert16.Insertion.ProgramPlan
section -- module Hilbert16.Insertion.Plan.Axis
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {B : Box} {L : HitFloor} {A : B.Axis}
  {G : (B.X × A.E) × ℝ → ℝ}
theorem Horizontal.coordinate (C : Coordinate A.rest.ranges G A.t)
    (hh : L.Negligible (fun i => G (A.rest.atHit i,A.z i))) :
    Horizontal L (A.put ∘ C.centre ∘ A.rest.atHit) B.atHit := by
  let t i := C.box.root (A.rest.atHit i,0)
  have hu : ∀ᶠ i in atTop,(A.rest.atHit i,0) ∈ C.U :=
    (A.rest.hits.prodMk tendsto_const_nhds).eventually C.large
  have hy := A.z_limit.eventually (Metric.closedBall_mem_nhds _ C.pos)
  have hm : L.Negligible (fun i => t i - A.z i) := by
    apply hh.of_bigO (Asymptotics.IsBigO.of_bound (2*‖C.inverse‖) ?_)
    filter_upwards [hu,hy] with i hu hy
    have he := C.box.displacement hu hy
    rw [dist_comm,dist_eq_norm,target,sub_zero] at he
    rw [mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left (C.inverse.le_opNorm _) zero_le_two)
  refine ⟨.of_forall fun _ => rfl,?_⟩
  let P := A.turn.comp (ContinuousLinearMap.inr ℝ (B.X × A.E) ℝ)
  refine (hm.linear P).congr (.of_forall fun i => ?_)
  have he : A.put (A.rest.atHit i,A.z i) = B.atHit i := Prod.ext rfl (A.read_coords _)
  change _ = A.put (A.rest.atHit i,t i) - B.atHit i
  rw [← he]
  let q := A.rest.atHit i
  change (0,A.e (0,t i - A.z i)) = (q.1,A.origin + A.e (q.2,t i)) - (q.1,A.origin + A.e (q.2,A.z i))
  refine Prod.ext (sub_self _).symm ?_
  change _ = A.origin + A.e (q.2,t i) - (A.origin + A.e (q.2,A.z i))
  rw [add_sub_add_left_eq_sub,← map_sub]
  simp
variable {F : B.Scalar} {m : ℕ}
theorem Horizontal.centre (C : A.Contacts F m) (hh : L.Negligible (A.w F m)) :
    Horizontal L (StateGraph.embed C ∘ A.rest.atHit) B.atHit := coordinate C.chart hh
theorem Horizontal.simple (C : A.Simple F) (hh : L.Negligible (F ∘ B.atHit)) :
    Horizontal L (ZeroGraph.embed C ∘ A.rest.atHit) B.atHit := by
  apply coordinate C
  exact hh.congr (.of_forall fun _ => congrArg F (Prod.ext rfl (A.read_coords _).symm))
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Axis
section -- module Hilbert16.Insertion.Plan.Divisor
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
variable (w : K.WidthRules) {x : ℕ → X.points}
include w
theorem Horizontal.weight (he : Horizontal L x X.box.atHit) (a : Exponent X.chart.n)
    (hv : L.Visible (X.chart.values (X.chart.W.monomial a))) :
    L.Visible (X.chart.W.monomial a ∘ x) := by
  rcases lt_trichotomy a 0 with h|rfl|h
  · have ht := (X.chart.W.large h _).comp (he.goes X.box.hits)
    exact ⟨0,1,one_pos,(ht.eventually_ge_atTop 1).mono fun _ h => by
      rw [pow_zero,mul_one,Real.norm_eq_abs]; exact h.trans (le_abs_self _)⟩
  · rw [X.chart.W.one]
    exact Floor.visible_of_limit tendsto_const_nhds one_ne_zero
  have hb := w.slope (.intro X.graph X.good (K.weight X.good a)) (bounded_of_limit (X.chart.W.small h _))
  exact visible_near hv (he.move X.box.hits hb)
variable {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
    (ht : A.RootGraph F t) {H : StateGraph X.system A.rest}
    (he : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ A.plan t)
    (hm : Horizontal L (A.plan t ∘ A.rest.atHit) X.box.atHit)
include ht he hm
theorem Divisor.near {f : X.box.Scalar} (h : Divisor X.chart L f) :
    Divisor H.chart L (f ∘ A.plan t) := by
  obtain ⟨a,c,hc,hl,hv⟩ := h.represent
  have hh := hl.comp ht.plan_goes
  have hb := hm.weight w a hv
  refine ⟨⟨a,c,hc,?_⟩,?_,ht.nearby.eventually h.nonzero⟩
  · have hu : H.W.monomial a =ᶠ[A.rest.ranges] X.graph.W.monomial a ∘ A.plan t := by
      rw [H.mono,X.graph.mono]
      exact (he.filter_mono A.rest.ranges_le_nearby).fun_comp (X.system.W.monomial a)
    refine hh.congr' ?_
    exact hu.mono fun z hz => congrArg (f (A.plan t z) / ·) hz.symm
  exact ((Floor.visible_of_limit (hh.comp A.rest.hits) hc).mul hb).congr
    (.of_forall fun _ => div_mul_cancel₀ _ (X.chart.W.pos _ _).ne')
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Divisor
section -- module Hilbert16.Insertion.Plan.Moderate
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
variable (a : s.Inherits t g) (hb hs)
include hb hs
theorem upward_bound (hg : Tendsto g Y.box.ranges X.box.ranges)
    {j : ℕ → X.points →L[ℝ] Y.points} (hj : J.Moderate j) :
    J.Moderate (fun i => a.upward (Y.box.atHit i) (j i)) := by
  let p := Y.box.atHit
  have hsD := s.core.slope.moderate (L:=J) ((u.goes.comp hg).comp Y.box.hits)
  refine Floor.moderate_operator fun x => ?_
  let e i := a.rows.symm (fderiv ℝ s.F (u.p (g (p i))) x.1,x.2)
  let n i := t.normal (p i) (e i)
  have he : J.Moderate e := (Floor.moderate_const a.rows.symm.toContinuousLinearMap).apply
    ((hsD.apply (Floor.moderate_const x.1)).prodMk (Floor.moderate_const x.2))
  have hn : J.Moderate n :=
    (Floor.moderate_const (ContinuousLinearMap.inr ℝ (Insertion.X Y.system.f) v.W.Ord)).apply
      ((t.moderate hb hs).apply he)
  have hc := (Floor.moderate_const x.1).add ((Floor.moderate_const a.drop).apply hn).neg
  have ht := hj.apply ((Floor.moderate_const (recoverD u)).apply hc)
  refine (((v.moderateD hb hs).apply ht).add hn).congr (.of_forall fun i => ?_)
  change fderiv ℝ v.p _ (j i (recoverD u (x.1 + - a.drop (n i)))) + n i =
    fderiv ℝ v.p _ (j i (recoverD u (x.1 - a.drop (n i)))) + n i
  rw [sub_eq_add_neg]
end Inherits
end Surface
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Moderate
section -- module Hilbert16.Insertion.Plan.Rescale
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
variable {R : X.box.Change Y.box} (a : s.Inherits t R.map) (b : RowSplit s.E)
theorem regular (hb : Core B.box.ranges B.graph.state) (hs : ∀ f∈S,Core B.box.ranges f)
    (h : s.Regular b) (hr : Conditioned R L) (hj : J.Visible (L.r ∘ R.σ)) :
    t.Regular (b.extend a.rows) := by
  have h₁ := Regular.rank s b h
  have h₂ := a.rows.toLinearEquiv.finrank_eq
  have h₃ : Module.finrank ℝ Y.points = Module.finrank ℝ X.points := hr.rank_eq
  have hd : Module.finrank ℝ v.W.Inputs = Module.finrank ℝ (B.points × (b.Exact × a.More)) := by
    rw [t.rank,h₃,h₂,Module.finrank_prod (M:=s.E),← add_assoc,← s.rank,h₁]
    simp only [Module.finrank_prod,add_assoc]
  obtain ⟨k,hk,hk'⟩ := h
  obtain ⟨j,hu,hj'⟩ := hr.estimates
  let W := fun i => a.upward (Y.box.atHit i) (j i)
  let Q := (ContinuousLinearEquiv.prodAssoc ℝ B.points b.Exact a.More).symm
  let G := fun i => (W i).comp (((k (R.σ i)).prodMap (ContinuousLinearMap.id ℝ a.More)).comp Q.toContinuousLinearMap)
  have hv := a.upward_bound hb hs hr.goes (hu.transfer hj)
  have hm : J.Moderate G := Floor.moderate_operator (fun y => hv.apply
    ((((hk.pull R.inc.tendsto_atTop).transfer hj).apply (Floor.moderate_const (Q y).1)).prodMk (Floor.moderate_const (Q y).2)))
  refine ⟨G,hm,?_⟩
  filter_upwards [Y.box.hits.eventually (a.upward_spec hr.goes hr.forward.diff),R.hit,
    R.inc.tendsto_atTop.eventually hk',hj'] with i hi he hk hj
  let A := t.exactMatrix (b.extend a.rows) (v.p (Y.box.atHit i))
  have ht : RightInverse (G i) A := by
    rintro ⟨c,e,d⟩
    let z := k (R.σ i) (c,e)
    let x := W i (z,d)
    obtain ⟨hd,hw⟩ := hi _ hj.2 (z,d)
    change a.drop x = z at hd
    change a.rows (fderiv ℝ t.F (v.p _) x) = (fderiv ℝ s.F (u.p _) z,d) at hw
    rw [he] at hw
    have ha := hk.2 (c,e)
    change (u.W.original z,b.keep (fderiv ℝ s.F (u.p _) z)) = (c,e) at ha
    change (v.W.original x,b.keep (a.rows (fderiv ℝ t.F (v.p _) x)).1,(a.rows (fderiv ℝ t.F (v.p _) x)).2) = (c,e,d)
    rw [hw,← a.project.proj.original x,show a.project.proj.drop x=z from hd]
    exact congrArg (fun q : B.points × b.Exact => (q.1,q.2,d)) ha
  have hu := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f:=A.toLinearMap)).mpr ht.surjective
  exact ⟨fun x => hu (ht _),ht⟩
end Inherits
end Surface
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Rescale
section -- module Hilbert16.Insertion.Plan.Inverse
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {ι κ : Type} {l : Filter ι} {k : Filter κ} {L : Floor l}
  {V E V' E' : Type} [NormedAddCommGroup V] [NormedAddCommGroup E]
  [NormedAddCommGroup V'] [NormedAddCommGroup E']
  {x y z : ι → V × E} {r : Filter V} {a : E}
variable [NormedSpace ℝ V] [NormedSpace ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
  {A B : ι → V →L[ℝ] E}
theorem Controls.square (h : Controls L A (fun _ => ContinuousLinearMap.id ℝ V))
    (hr : Module.finrank ℝ V = Module.finrank ℝ E) :
    ∃ J : ι → E →L[ℝ] V,L.Moderate J ∧ ∀ᶠ i in l,LeftInverse (J i) (A i) ∧ RightInverse (J i) (A i) := by
  classical
  let J := fun i => if h : Bijective (A i) then
    (LinearEquiv.ofBijective (A i).toLinearMap h).symm.toContinuousLinearEquiv.toContinuousLinearMap else 0
  have he : ∀ᶠ i in l,LeftInverse (J i) (A i) ∧ RightInverse (J i) (A i) := by
    filter_upwards [h.injective] with i hi
    have hb : Bijective (A i) := ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
      (f:=(A i).toLinearMap)).mp hi⟩
    simp only [J,dif_pos hb]
    let e := LinearEquiv.ofBijective (A i).toLinearMap hb
    exact ⟨e.symm_apply_apply,e.apply_symm_apply⟩
  exact ⟨J,h.inverse (he.mono fun _ h => h.2),he⟩
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Controls.near (h : Controls L A (fun _ => ContinuousLinearMap.id ℝ V))
    (he : L.Negligible (fun i => B i - A i)) :
    Controls L B (fun _ => ContinuousLinearMap.id ℝ V) := by
  obtain ⟨n,_,hn⟩ := h.perturb
  apply hn B 1
  filter_upwards [he n] with i hi v
  rw [one_mul]
  have hv := ((B i - A i).le_opNorm v).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg v))
  change ‖B i v - A i v‖ ≤ _ at hv
  have hu := norm_sub_norm_le (A i v) (B i v)
  rw [norm_sub_rev] at hu
  linarith
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Inverse
section -- module Hilbert16.Insertion.Plan.MoveBound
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
variable {ι : Type} {l : Filter ι} {τ : ι → ℕ} {x : ι → X.points}
  (hb hs) (b : K.WidthRules) (ht : Tendsto τ l atTop)
  (he : Horizontal (L.pull ht) x (X.box.atHit ∘ τ))
include hb hs b he
theorem near_bound {f : X.box.Scalar} (h : Insertion.Certified (D:=X.chart) K (u.W.ring S) L u.p f) :
    (L.pull ht).Moderate (f ∘ x) := by
  obtain ⟨a,ha,c,hc,hd,hc',heq⟩ := h
  have hy := X.box.hits.comp ht
  have hx := he.goes hy
  obtain ⟨M,hM⟩ := (RawTerm.core ha (u.W.core hb hs u.c)).value
  have hu : (L.pull ht).Moderate (a ∘ u.p ∘ x) :=
    Floor.moderate_of_bounded ((u.goes.comp hx).eventually hM)
  obtain ⟨N,hN⟩ := (RawTerm.core hc (u.W.core hb hs u.c)).value
  have hh : X.box.BoundedValues (c ∘ u.p) :=
    bounded_slice (M:=N) ((u.goes.comp (X.box.slice_limit X.box.b)).eventually hN)
  have hdiff := b.slope (.intro X.graph X.good hc') hh
  have hv := visible_near (hd.visible.pull ht) (he.move hy hdiff)
  refine (hu.mul hv.inverse).congr ?_
  filter_upwards [hx.eventually (heq.filter_mono X.box.ranges_le_nearby)] with i hi
  exact (div_eq_mul_inv _ _).symm.trans hi.symm
theorem near_velocity (h : u.Certified) : (L.pull ht).Moderate (fderiv ℝ u.p ∘ x) :=
  Floor.moderate_operator (fun d =>
    Floor.moderate_coords (fun a => near_bound hb hs b ht he (h.trace.coordinates a d)))
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.MoveBound
section -- module Hilbert16.Insertion.Plan.Segment
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {ι κ : Type} {l : Filter ι} {k : Filter κ} {L : Floor l}
  {V E V' E' : Type} [NormedAddCommGroup V] [NormedAddCommGroup E]
  [NormedAddCommGroup V'] [NormedAddCommGroup E']
  {x y z : ι → V × E} {r : Filter V} {a : E}
namespace Horizontal
variable [NormedSpace ℝ V] [NormedSpace ℝ E] [NormedSpace ℝ E']
public abbrev span (x y : ι → V × E) (i : ι) := segment ℝ (x i) (y i)
theorem inside (h : Horizontal L x y) :
    Horizontal (overFloor L (span x y)) Prod.snd (y ∘ Prod.fst) := by
  constructor
  · apply over_iff.mpr
    filter_upwards [h.free] with i he z hz
    exact (((convex_singleton (y i).1).prod convex_univ).segment_subset
      ⟨he,mem_univ _⟩ ⟨rfl,mem_univ _⟩ hz).1
  · apply (h.error.pull (base l (span x y))).of_le
    apply over_iff.mpr
    refine .of_forall fun i z hz => ?_
    have hh := (convex_closedBall (y i) (dist (x i) (y i))).segment_subset
      (show x i ∈ Metric.closedBall (y i) _ from Metric.mem_closedBall.mpr le_rfl)
      (Metric.mem_closedBall_self dist_nonneg) hz
    simpa only [Metric.mem_closedBall,dist_eq_norm,Function.comp_apply] using hh
theorem along (h : Horizontal L x y) (hy : Tendsto y l (r ×ˢ 𝓝 a))
    {f : V × E → E'} (hf : ∀ᶠ z in r ×ˢ 𝓝 a, DifferentiableAt ℝ f z)
    (hm : (overFloor L (span x y)).Moderate (fderiv ℝ f ∘ Prod.snd)) :
    L.Negligible (fun i => f (x i) - f (y i)) := by
  have ht := h.inside.goes (hy.comp (base l (span x y)))
  apply Step.move (g:=fun _ => f) _ h.error
  obtain ⟨n,hn⟩ := hm.coeff_one
  refine ⟨_,(L.visible_r.pow n).inverse,?_⟩
  filter_upwards [over_iff.mp (ht.eventually hf),over_iff.mp hn,L.pos] with i hd hi hp z hz
  refine ⟨hd _ hz,?_⟩
  rw [← one_div,le_div_iff₀ (pow_pos hp n)]
  exact hi _ hz
end Horizontal
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Segment
section -- module Hilbert16.Insertion.Plan.Movement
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
variable {ι : Type} {l : Filter ι} {τ : ι → ℕ} {x : ι → X.points}
  (hb hs) (b : K.WidthRules) (ht : Tendsto τ l atTop)
  (he : Horizontal (L.pull ht) x (X.box.atHit ∘ τ))
include hb hs b he
theorem movement (h : u.Certified) :
    Horizontal (L.pull ht) (u.p ∘ x) (u.p ∘ X.box.atHit ∘ τ) := by
  have hy := X.box.hits.comp ht
  have hx := he.goes hy
  constructor
  · have ha := u.agree.filter_mono X.box.ranges_le_nearby
    filter_upwards [hx.eventually ha,hy.eventually ha,he.free] with i hi hj hf
    exact (congrArg Prod.fst hi).trans ((congrArg X.graph.free hf).trans (congrArg Prod.fst hj).symm)
  · refine he.along hy ((h.trace.analytic.filter_mono X.box.ranges_le_nearby).mono
      fun _ hi => hi.differentiableAt) ?_
    exact near_velocity hb hs b (ht.comp (Reexpansion.base l (Horizontal.span x (X.box.atHit ∘ τ)))) he.inside h
theorem address_movement (h : u.Certified) :
    Horizontal (L.pull ht) (u.address ∘ x) (u.address ∘ X.box.atHit ∘ τ) :=
  (movement hb hs b ht he h).map u.W.original (fun _ _ he => congrArg u.W.project he)
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Movement
section -- module Hilbert16.Insertion.Plan.Near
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
variable {a : RowSplit s.E} {x : ℕ → u.W.Inputs}
theorem Regular.near (h : s.Regular a) (he : Horizontal L x (u.p ∘ X.box.atHit)) :
    ∃ j : ℕ → (B.points × a.Exact) →L[ℝ] u.W.Inputs,
      L.Moderate j ∧ ∀ᶠ i in atTop,LeftInverse (j i) (s.exactMatrix a (x i)) ∧
        RightInverse (j i) (s.exactMatrix a (x i)) := by
  let A := (ContinuousLinearMap.inr ℝ B.points a.Exact).comp a.keep
  let J := ContinuousLinearMap.compL ℝ u.W.Inputs s.E (B.points × a.Exact) A
  have hm : L.Negligible (fun i => s.exactMatrix a (x i) - s.exactMatrix a (u.p (X.box.atHit i))) := by
    refine ((he.move (u.goes.comp X.box.hits) s.core.diff.slope).linear J).congr (.of_forall fun i => ?_)
    apply ContinuousLinearMap.ext
    intro z
    change (0,a.keep (fderiv ℝ s.F (x i) z - fderiv ℝ s.F (u.p (X.box.atHit i)) z)) =
      (u.W.original z,a.keep (fderiv ℝ s.F (x i) z)) - (u.W.original z,a.keep (fderiv ℝ s.F (u.p (X.box.atHit i)) z))
    exact Prod.ext (sub_self _).symm (map_sub _ _ _)
  exact ((h.control tendsto_id L.visible_r).near hm).square (h.rank s a)
end Surface
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Near
section -- module Hilbert16.Insertion.Plan.Restrict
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
variable (e : v.Equation F) (a : RowSplit s.E)
  (w : K.WidthRules) (hv : v.Certified)
  (hm : Horizontal L (A.plan t ∘ A.rest.atHit) X.box.atHit)
include w hv hm
set_option maxHeartbeats 800000 in
theorem Regular.solve (hr : s.Regular a) :
    (s.solve hb hs ht hh he hf hd hT e).Regular a.omitLast := by
  let x := v.p ∘ A.plan t ∘ A.rest.atHit
  have hx : Horizontal L x (v.p ∘ X.box.atHit) := movement hb hs w tendsto_id hm hv
  obtain ⟨j,hj,hi⟩ := hr.near hx
  have hl := hx.goes (v.goes.comp X.box.hits)
  have hn := (RawTerm.core e.nh (v.W.core hb hs v.c)).analytic
  refine ⟨j,hj,?_⟩
  filter_upwards [hi,hl.eventually s.core.analytic,hl.eventually hn] with i hi hu hv
  have heq : (s.solve hb hs ht hh he hf hd hT e).exactMatrix a.omitLast (x i) =
      s.exactMatrix a (x i) := by
    change v.W.original.prod (a.omitLast.keep.comp (fderiv ℝ (fun z => (s.F z,e.num z)) (x i))) = _
    rw [(hu.differentiableAt.hasFDerivAt.prodMk hv.differentiableAt.hasFDerivAt).fderiv]
    rfl
  rwa [← heq] at hi
end Surface
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Restrict
section -- module Hilbert16.Insertion.Plan.Squares
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {ι : Type} {l : Filter ι} {L : Floor l}
  {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ι → V} {k : ℕ}
theorem Core.self_jet [CompleteSpace E] {m : Filter V} {f : V → E} (h : Core m f)
    (ht : Tendsto p l m) (k : ℕ) : Paired L p p k f := by
  induction k generalizing E with
  | zero =>
    obtain ⟨_,hv⟩ := h.value
    exact ⟨Floor.moderate_of_bounded (ht.eventually hv),Floor.negligible_of_zero (.of_forall fun _ => sub_self _)⟩
  | succ k ih =>
    have ha := (ht.eventually h.analytic).mono fun _ hv => hv.eventually_analyticAt.mono fun _ hz => hz.differentiableAt
    exact ⟨(ih h).value,ha,ha,ih h.diff⟩
namespace Vanishes
variable {f g : V → ℝ} (h : Vanishes L p k f)
include h
theorem multiply (hv : Paired L p p k g) : Vanishes L p k (f*g) := by
  have hu := h.bilin hv (ContinuousLinearMap.mul ℝ ℝ)
  refine hu.congr (.of_forall fun _ => .rfl) (.of_forall fun _ => .of_forall fun _ => zero_mul _)
theorem square (hv : Paired L p p (k+1) f) : Vanishes L p (k+1) (f*f) := by
  have he := h.bilin hv.2.2.2 (ContinuousLinearMap.lsmul ℝ ℝ)
  refine Jets.construct (h.multiply hv.lower).value ?_ ?_ (he.add he)
  · exact hv.2.1.mono fun _ hi => hi.mono fun _ hz => hz.hasFDerivAt.mul hz.hasFDerivAt
  refine .of_forall fun _ => .of_forall fun z => ?_
  change HasFDerivAt (fun _ : V => (0:ℝ)) ((0:ℝ) • fderiv ℝ f z+(0:ℝ) • fderiv ℝ f z) z
  rw [zero_smul,add_zero]
  exact hasFDerivAt_const _ _
end Vanishes
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Squares
section -- module Hilbert16.Insertion.Plan.Suppressed
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {D : Chart} {L : HitFloor} {f g h : D.Scalar} {k : ℕ}
public def Suppressed (D : Chart) (L : HitFloor) (f : D.Scalar) :=
  f =ᶠ[D.box.nearby] 0 ∨ ∃ a : Exponent D.n, 0 < a ∧ L.Negligible (D.values (D.W.monomial a)) ∧
    ∃ M ≥ (0:ℝ),∀ᶠ z in D.box.ranges, |f z| ≤ M * D.W.monomial a z
namespace Suppressed
variable {a : Exponent D.n}
theorem negligible_fraction (hm : L.Negligible (D.values (D.W.monomial a))) (hk : 0 < k) :
    L.Negligible (D.values (D.W.monomial (Scales.fraction a k))) := by
  intro m
  filter_upwards [L.pos,hm (m*k)] with i hi he
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg hi.le m) hk.ne').mp
  rw [← pow_mul,← norm_pow,show D.values (D.W.monomial (Scales.fraction a k)) i^k = D.values (D.W.monomial a) i from fraction_power D.W a hk _]
  exact he
lemma positive (hm : L.Negligible (D.values (D.W.monomial a))) : 0 < a := by
  by_contra! hn
  have hu := hm.zero.eventually_lt_const one_pos
  have hl : ∀ᶠ i in atTop, 1 ≤ D.values (D.W.monomial a) i := by
    rcases (le_of_not_gt hn).eq_or_lt with he|he
    · rw [he,D.W.one]; exact .of_forall fun _ => le_rfl
    exact ((D.W.large he D.box.b).comp D.box.hits).eventually_ge_atTop _
  obtain ⟨_,h₁,h₂⟩ := (hu.and hl).exists
  exact h₁.not_ge h₂
theorem first (H : D.W.First f) (hm : L.Negligible (D.values (D.W.monomial H.order))) : Suppressed D L f := by
  let M := |H.coeff D.box.b|+1
  refine .inr ⟨_,positive hm,hm,M,by unfold M; positivity,?_⟩
  filter_upwards [H.limit.self_of_nhds.abs.eventually_le_const (lt_add_one _)] with z hz
  rw [Scales.normalize,Pi.div_apply,abs_div,abs_of_pos (D.W.pos _ _),div_le_iff₀ (D.W.pos _ _)] at hz
  exact hz
theorem congr (hf : Suppressed D L f) (he : f =ᶠ[D.box.nearby] g) : Suppressed D L g := by
  rcases hf with h|⟨a,ha,hm,M,hM,hu⟩
  · exact .inl (he.symm.trans h)
  exact .inr ⟨a,ha,hm,M,hM,((he.filter_mono D.box.ranges_le_nearby).and hu).mono fun _ h => h.1 ▸ h.2⟩
theorem factor (hg : Suppressed D L g) {M : ℝ} (hf : ∀ᶠ z in D.box.ranges,|f z| ≤ M) :
    Suppressed D L (f*g) := by
  rcases hg with h|⟨a,ha,hm,C,hc,hg⟩
  · exact .inl (h.mono fun _ h => by simp [h])
  refine .inr ⟨a,ha,hm,|M| * C,mul_nonneg (abs_nonneg _) hc,?_⟩
  filter_upwards [hf,hg] with z hu hv
  rw [Pi.mul_apply,abs_mul,mul_assoc]
  exact mul_le_mul (hu.trans (le_abs_self _)) hv (abs_nonneg _) (abs_nonneg _)
theorem root (hg : Suppressed D L g) (hk : 0 < k) (he : ∀ᶠ z in D.box.nearby, |f z|^k ≤ |g z|) :
    Suppressed D L f := by
  rcases hg with h|⟨a,ha,hm,M,hM,hu⟩
  · left
    filter_upwards [h,he] with z hz hu
    by_contra hn
    have ht := pow_pos (abs_pos.mpr (show f z ≠ 0 from hn)) k
    rw [hz,Pi.zero_apply,abs_zero] at hu; linarith
  let b := Scales.fraction a k
  refine .inr ⟨b,Scales.fraction_pos ha hk,negligible_fraction hm hk,M+1,by linarith,?_⟩
  filter_upwards [he.filter_mono D.box.ranges_le_nearby,hu] with z hz hu
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg (by linarith) (D.W.pos _ _).le) hk.ne').mp
  rw [mul_pow,show D.W.monomial b z ^ k = D.W.monomial a z from fraction_power D.W a hk z]
  exact (hz.trans hu).trans (mul_le_mul_of_nonneg_right
    ((lt_add_one M).le.trans (le_self_pow₀ (by linarith) hk.ne')) (D.W.pos _ _).le)
end Suppressed
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Suppressed
section -- module Hilbert16.Insertion.Plan.SuppressedJets
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {D : Chart} {L : HitFloor} {f g h : D.Scalar} {k : ℕ}
namespace Suppressed
variable {K : GraphRules} (d : K.Differential) (w : K.WidthRules) (hf : K.Signed D f)
include d w hf
theorem weight {a : Exponent D.n} (ha : 0 < a) (hm : L.Negligible (D.values (D.W.monomial a))) (k : ℕ) :
    Vanishes L D.box.atHit k (D.W.monomial a) := by
  induction k generalizing a with
  | zero => exact ⟨hm.moderate,hm.congr (.of_forall fun _ => (sub_zero _).symm)⟩
  | succ k ih =>
    let b := Scales.fraction a 2
    have hb : 0 < b := Scales.fraction_pos ha (by norm_num)
    have hu := ih hb (negligible_fraction hm (by norm_num : 0 < 2))
    have ht := (GraphRules.Leaf.weight hf hb.le).core d w
    have hv := hu.square (ht.self_jet D.box.hits (k+1))
    have he : D.W.monomial b * D.W.monomial b = D.W.monomial a :=
      funext fun z => (pow_two _).symm.trans (fraction_power D.W a (by norm_num : 0 < 2) z)
    rwa [he] at hv
theorem jets (h : Suppressed D L f) (k : ℕ) : Vanishes L D.box.atHit k f := by
  rcases h with h|⟨a,ha,hm,M,hM,hu⟩
  · refine (Jets.const (x:=D.box.atHit) (y:=D.box.atHit) (D:=L) (k:=k) (0:ℝ)).congr ?_ (.of_forall fun _ => .rfl)
    exact D.box.hits.eventually (eventually_bind.mp h.symm)
  have hb : D.box.BoundedValues (D.W.normalize a f) := by
    apply bounded_slice (M:=M)
    filter_upwards [(D.box.slice_limit D.box.b).eventually hu] with z hz
    rw [Scales.normalize,Pi.div_apply,abs_div,abs_of_pos (D.W.pos _ _),div_le_iff₀ (D.W.pos _ _)]
    exact hz
  have hv := d.core w (hf.normalize a) hb
  have he : D.W.monomial a * D.W.normalize a f = f :=
    funext fun z => mul_div_cancel₀ _ (D.W.pos _ _).ne'
  have ht := (weight d w hf ha hm k).multiply (hv.self_jet D.box.hits k)
  rwa [he] at ht
end Suppressed
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.SuppressedJets
section -- module Hilbert16.Insertion.Plan.Sliced
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {B D : Box}
public abbrev onSlices (B : Box) := map B.slice B.slices
theorem onSlices_le (B : Box) : onSlices B ≤ B.ranges := B.slice_limit B.b
theorem change_slices (R : B.Change D) : Tendsto R.map (onSlices D) (onSlices B) := by
  apply tendsto_map'_iff.mpr
  exact (tendsto_map.comp R.approach).congr' R.onSlice.symm
theorem root_slices {A : B.Axis} {F : B.Scalar} {t : A.rest.Scalar} (ht : A.RootGraph F t) :
    Tendsto (A.plan t) (onSlices A.rest) (onSlices B) := by
  apply tendsto_map'_iff.mpr
  have hm := (ht.plan_goes.comp (A.rest.slice_limit _)).snd
  exact (tendsto_map (f:=B.slice)).comp (tendsto_fst.prodMk hm)
variable {K : GraphRules} {X : Vertex K} {L : HitFloor} {f g : X.box.Scalar}
theorem signed_slice_zero (hf : f ∈ K.algebra X.chart) (he : f =ᶠ[onSlices X.box] 0) :
    f =ᶠ[X.box.nearby] 0 := by
  rcases K.order X.graph X.good hf with h|⟨⟨H⟩⟩
  · exact h
  exfalso
  apply H.nonzero
  obtain ⟨U,hU,V,hV,hh⟩ := mem_prod_iff.mp (show ∀ᶠ z in X.box.slices, f (X.box.slice z) = 0 from he)
  filter_upwards [hV,H.limit.targets] with y hy ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [hU] with i hi
  have h0 : f (X.box.x i,y) = 0 := hh (a:=(i,y)) ⟨hi,hy⟩
  simp only [Scales.normalize,Pi.div_apply,h0,zero_div,Pi.zero_apply]
theorem Suppressed.dominate (hg : Suppressed X.chart L g) (hf : f ∈ K.algebra X.chart) {M : ℝ}
    (hu : ∀ᶠ z in onSlices X.box, |f z| ≤ M * |g z|) : Suppressed X.chart L f := by
  rcases hg with h|⟨a,ha,hm,C,hc,h⟩
  · left
    apply signed_slice_zero hf
    filter_upwards [hu,h.filter_mono ((onSlices_le _).trans X.box.ranges_le_nearby)] with z hz he
    rw [he,Pi.zero_apply,abs_zero,mul_zero] at hz
    exact abs_nonpos_iff.mp hz
  have hv : X.box.BoundedValues (X.chart.W.normalize a f) := by
    apply bounded_slice (M:=|M| * C)
    change ∀ᶠ z in onSlices X.box, |X.chart.W.normalize a f z| ≤ |M| * C
    filter_upwards [hu,h.filter_mono (onSlices_le _)] with z hu hh
    rw [Scales.normalize,Pi.div_apply,abs_div,abs_of_pos (X.chart.W.pos _ _),div_le_iff₀ (X.chart.W.pos _ _),mul_assoc]
    exact hu.trans (mul_le_mul (le_abs_self _) hh (abs_nonneg _) (abs_nonneg _))
  obtain ⟨k,_,hk⟩ := ((GraphRules.Signed.intro X.graph X.good hf).normalize a).differentiated.bounded hv
  refine .inr ⟨a,ha,hm,|k X.box.b|+1,by positivity,?_⟩
  filter_upwards [hk.values.abs.eventually_le_const (lt_add_one _)] with z hz
  rwa [Scales.normalize,Pi.div_apply,abs_div,abs_of_pos (X.chart.W.pos _ _),div_le_iff₀ (X.chart.W.pos _ _)] at hz
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Sliced
section -- module Hilbert16.Insertion.Plan.Finish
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
variable {F : X.box.Scalar} {H : Y.box.Scalar} {s : u.Surface} {b : RowSplit s.E}
public structure Finish (u : View B S X L U) (F : X.box.Scalar) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  Y : Vertex K
  terms : Y.fields
  v : View B S Y (L.pull inc.tendsto_atTop) terms
  s : v.Surface
  b : RowSplit s.E
  cert : v.Certified
  order : s.Ordered
  regular : s.Regular b
  g : Y.points → X.points
  goes : Tendsto g Y.box.ranges X.box.ranges
  sliced : Tendsto g (onSlices Y.box) (onSlices X.box)
  nearby : Tendsto g Y.box.nearby X.box.nearby
  agrees : v.address =ᶠ[Y.box.nearby] u.address ∘ g
  pull : ∀ f ∈ K.algebra X.chart,f ∘ g ∈ K.algebra Y.chart
  shift : Horizontal (L.pull inc.tendsto_atTop) (v.address ∘ Y.box.atHit) (u.address ∘ X.box.atHit ∘ σ)
  stop : Suppressed Y.chart (L.pull inc.tendsto_atTop) (F ∘ g)
  vWidths : u.Widths → v.Widths
namespace Finish
public def done (h : u.Certified) (ho : s.Ordered) (hr : s.Regular b) (he : Suppressed X.chart L F) :
    u.Finish F :=
  ⟨id,strictMono_id,X,U,u,s,b,h,ho,hr,id,tendsto_id,tendsto_id,tendsto_id,.rfl,fun _ h => h,.of_eq .rfl,he,id⟩
variable {hi : StrictMono σ} {e : View B S Y (L.pull hi.tendsto_atTop) T}
public def prepend (p : e.Finish H)
    (hg : Tendsto g Y.box.ranges X.box.ranges)
    (ht : Tendsto g (onSlices Y.box) (onSlices X.box))
    (hn : Tendsto g Y.box.nearby X.box.nearby)
    (ha : e.address =ᶠ[Y.box.nearby] u.address ∘ g)
    (hp : ∀ f ∈ K.algebra X.chart,f ∘ g ∈ K.algebra Y.chart)
    (hm : Horizontal (L.pull hi.tendsto_atTop) (e.address ∘ Y.box.atHit) (u.address ∘ X.box.atHit ∘ σ))
    (hw : u.Widths → e.Widths)
    (he : Suppressed p.Y.chart (L.pull (hi.comp p.inc).tendsto_atTop) (F ∘ g ∘ p.g)) :
    u.Finish F :=
  ⟨σ ∘ p.σ,hi.comp p.inc,p.Y,p.terms,p.v,p.s,p.b,p.cert,p.order,p.regular,
    g ∘ p.g,hg.comp p.goes,ht.comp p.sliced,hn.comp p.nearby,
    p.agrees.trans (p.nearby.eventually ha),fun _ h => p.pull _ (hp _ h),
    p.shift.trans (hm.pull p.inc.tendsto_atTop),he,fun h => p.vWidths (hw h)⟩
end Finish
public def Finishes (B : Vertex K) (S : B.fields) (X : Vertex K) (F : X.box.Scalar) (L : HitFloor) :=
  ∀ (u : View B S X L {F}) (s : u.Surface) (b : RowSplit s.E),
    u.Certified → s.Ordered → s.Regular b → Nonempty (u.Finish F)
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Finish
section -- module Hilbert16.Insertion.Plan.Graph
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
variable {F : X.box.Scalar} {H : Y.box.Scalar} {s : u.Surface} {b : RowSplit s.E}
namespace Finishes
variable (hb hs) (d : K.Differential) (r : K.WidthRules)
include hb hs d r
variable {G : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
    (ht : A.RootGraph G t) {H : StateGraph X.system A.rest} (hh : K.good H)
    (he : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ A.plan t)
    (hp : ∀ f ∈ K.algebra X.chart, f ∘ A.plan t ∈ K.algebra H.chart)
    (hm : Horizontal L (A.plan t ∘ A.rest.atHit) X.box.atHit)
include ht he hp hm
set_option maxHeartbeats 800000 in
theorem graph (hu : u.Certified) (ho : s.Ordered) (hr : s.Regular b)
    (hc : Insertion.Certified (D:=X.chart) K (u.W.ring S) L u.p G)
    (hf : G ∈ K.algebra X.chart) {P : A.rest.Scalar} (hP : P ∈ K.algebra H.chart)
    (hc' : Insertion.Certified (D:=H.chart) K (u.W.ring S) L (u.p ∘ A.plan t) P)
    {k : ℕ} (hk : 0 < k) (hed : ∀ᶠ z in A.rest.nearby, |F (A.plan t z)|^k ≤ |P z|)
    (hi : Finishes B S (Vertex.of hh) P L) : Nonempty (u.Finish F) := by
  obtain ⟨e,hden⟩ := u.certified_equation hc
  have hd : Cleared.Preserves (u.W.ring S) X.chart H.chart L L u.p (A.plan t) :=
    fun _ _ h => h.near r ht he hm
  have hj : ∀ f ∈ ({P} : (Vertex.of hh).fields), Insertion.Certified (D:=H.chart) K (u.W.ring S) L (u.p ∘ A.plan t) f := by
    rintro _ rfl; exact hc'
  have hT := fun f h => (hj f h).cleared
  let v := u.restrict hb hs ht hh he hc.cleared hd hT
  let T := s.solve hb hs ht hh he hc.cleared hd hT e
  have hv : v.Certified := hu.restrict hb hs d r ht hh he hc hf hd hp (by rintro _ rfl; exact hP) hj
  have hOrder : T.Ordered := ho.solve hb hs d r e hf hden hh he ht hc.cleared hd hT
  have hReg : T.Regular b.omitLast :=
    Surface.Regular.solve hb hs s ht hh he hc.cleared hd hT e b r hu hm hr
  obtain ⟨q⟩ := hi v T _ hv hOrder hReg
  have hx := address_movement hb hs r tendsto_id hm hu
  have hw : Walk B S hb hs u v id (A.plan t) := .solve u ht hh he hc.cleared hd hT
  refine ⟨q.prepend (hi:=strictMono_id) ht.plan_goes (root_slices ht) ht.nearby .rfl hp hx (hw.widths r) ?_⟩
  exact q.stop.root hk (q.nearby.eventually hed)
end Finishes
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Graph
section -- module Hilbert16.Insertion.Plan.Centre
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
variable {F : X.box.Scalar} {H : Y.box.Scalar} {s : u.Surface} {b : RowSplit s.E}
namespace Finishes
variable (hb hs) (d : K.Differential) (r : K.WidthRules)
include hb hs d r
variable {A : X.box.Axis} {m : ℕ}
theorem coarse (C : X.Centre F A m) (hw : L.Negligible C.site.w)
    (hi : Finishes B S C.lower C.C.H L) : Finishes B S X F L := by
  intro u s b hu ho hr
  have ht := A.root_contact C.C
  have he := Horizontal.centre C.C hw
  have hd : Cleared.Preserves (u.W.ring S) X.chart C.H.chart L L u.p (StateGraph.embed C.C) :=
    fun _ _ h => h.near r ht C.agree he
  have hc := u.certified_model hb hs hu
  have hf := hu.terms F rfl
  have hk : K.Signed X.chart F := .intro X.graph X.good C.field
  have hp : Insertion.Certified (D:=C.H.chart) K (u.W.ring S) L (u.p ∘ StateGraph.embed C.C) C.C.H := by
    rw [← GraphRules.preMass_eq (B:=X.chart) C.C]
    exact (hc.mass hf C.C).pull ht.nearby hd C.pull
  have hm := C.C.order
  refine graph hb hs d r ht C.good C.agree C.pull he hu ho hr (hc.jet hf (m-1) A.dir)
    (GraphRules.Signed.pivot C.C hk).mem C.mass hp (k:=power m 0) (power_pos (by omega)) ?_ hi
  refine .of_forall fun z => ?_
  have heq : C.C.coeff z 0 = F (A.plan C.C.base z) := by rw [Contact.coeff,vertical_zero]; rfl
  rw [← heq]
  exact (member_le_mass (m:=m) (c:=C.C.coeff z) (by omega)).trans (le_abs_self _)
theorem simple (hf : F ∈ K.algebra X.chart) (C : A.Simple F)
    (ht : A.RootGraph F (ZeroGraph.central C)) (hh : L.Negligible (X.chart.values F)) :
    Finishes B S X F L := by
  intro u s b hu ho hr
  obtain ⟨c,hc,hd⟩ := ht.simple
  have hder : Tendsto (vertical (A.field F) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c) := by
    rw [← A.jets]; exact hd.comp A.put_limit
  obtain ⟨H,hg,_,_,he,hp⟩ := r.simple_graph X.good hf C ht.base hc hder
  have hm := Horizontal.simple C hh
  have hz : Insertion.Certified (D:=H.chart) K (u.W.ring S) L (u.p ∘ ZeroGraph.embed C) 0 :=
    (Insertion.Certified.ring K (u.W.ring S) L _).zero_mem
  refine graph hb hs d r ht hg he hp hm hu ho hr (hu.terms F rfl) hf
    (K.algebra H.chart).zero_mem hz (k:=1) one_pos ?_ ?_
  · filter_upwards [ht.zero] with z hz
    rw [pow_one,show F _ = 0 from hz,Pi.zero_apply]
  exact fun _ _ _ h h₁ h₂ => ⟨Finish.done h h₁ h₂ (.inl .rfl)⟩
end Finishes
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Centre
section -- module Hilbert16.Insertion.Plan.Change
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
variable {F : X.box.Scalar} {H : Y.box.Scalar} {s : u.Surface} {b : RowSplit s.E}
namespace Finishes
variable (hb hs) (d : K.Differential) (r : K.WidthRules) (a : K.Parameters)
include hb hs d r a
theorem change (R : X.box.Change Y.box) (hc : Conditioned R L)
    (p : Program K X L {F} Y {H} R.σ R.map)
    (he : ∀ᶠ z in onSlices Y.box,|F (R.map z)| ≤ |H z|)
    (ht : Finishes B S Y H (L.pull R.inc.tendsto_atTop)) : Finishes B S X F L := by
  intro u s b hu ho hr
  obtain ⟨v,t,hw,hv,ho',⟨i⟩⟩ := p.ordered hb hs d r a hu ho
  have hreg := i.regular b hb hs hr hc (L.pull R.inc.tendsto_atTop).visible_r
  obtain ⟨q⟩ := ht v t _ hv ho' hreg
  obtain ⟨hnear,haddr⟩ := hw.projects
  have hm : v.address ∘ Y.box.atHit =ᶠ[atTop] u.address ∘ X.box.atHit ∘ R.σ := by
    filter_upwards [Y.box.hits.eventually (haddr.filter_mono Y.box.ranges_le_nearby),R.hit] with j h₁ h₂
    exact h₁.trans (congrArg u.address h₂)
  refine ⟨q.prepend (hi:=R.inc) hc.goes (change_slices R) hnear haddr (p.pull r a) (.of_eq hm) (hw.widths r) ?_⟩
  apply q.stop.dominate (M:=1) (q.pull _ (p.pull r a _ (hu.available F rfl)))
  exact (q.sliced.eventually he).mono fun _ h => h.trans_eq (one_mul _).symm
theorem sub (σ : ℕ → ℕ) (hi : StrictMono σ)
    (ht : Finishes B S (X.sub σ hi) F (L.pull hi.tendsto_atTop)) : Finishes B S X F L :=
  change (X:=X) (Y:=X.sub σ hi) (F:=F) (H:=F) hb hs d r a (Change.subseq X.box σ hi) (.subseq X.box σ hi L)
    (.sub X L {F} σ hi) (.of_forall fun _ => le_rfl) ht
theorem divide (H : X.chart.W.First F) (ho : 0 ≤ H.order)
    (hm : L.Visible (X.chart.values (X.chart.W.monomial H.order)))
    (ht : Finishes B S X (X.chart.W.normalize H.order F) L) : Finishes B S X F L := by
  have hf : Calculated X.chart L {F} F := .input rfl
  have hp : Program K X L {F} X {X.chart.W.normalize H.order F} id id :=
    .evaluate _ _ _ _ (by rintro _ rfl; exact hf.normalize ho hm)
  refine change (X:=X) (Y:=X) hb hs d r a (Change.same X.box) (.subseq X.box id strictMono_id L) hp ?_ ht
  have hz : ∀ᶠ z in X.box.ranges,X.chart.W.monomial H.order z ≤ 1 := by
    rcases ho.eq_or_lt with he|he
    · rw [← he,X.chart.W.one]
      exact .of_forall fun _ => le_rfl
    exact (X.chart.W.small he _).eventually_le_const one_pos
  filter_upwards [hz.filter_mono (onSlices_le _)] with z hz
  change |F z| ≤ |F z / X.chart.W.monomial H.order z|
  rw [abs_div,abs_of_pos (X.chart.W.pos _ _),le_div_iff₀ (X.chart.W.pos _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) hz
theorem rescale {A : X.box.Axis} {m : ℕ} (C : X.Centre F A m) (T : C.Scale) (hm : L.Visible C.site.mass)
    (ht : Finishes B S T.Y T.R.field (T.data.next L)) : Finishes B S X F L := by
  obtain ⟨hc,hp⟩ := T.record L (.inl hm)
  refine change (X:=X) (Y:=T.Y) (L:=L) hb hs d r a T.range.change hc.1 hp ?_ ht
  change ∀ᶠ z in T.Y.box.slices,|F (T.R.project (T.Y.box.slice z))| ≤ |T.R.field (T.Y.box.slice z)|
  have hz := (External.slice_small T.mono T.small).abs
  rw [abs_zero] at hz
  filter_upwards [Axis.Calibrated.factor T.mono,hz.eventually_le_const one_pos] with z he hu
  change T.R.width _ ^ m * T.R.field _ = F (T.R.project _) at he
  rw [← he,abs_mul,abs_pow]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu)
end Finishes
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Change
section -- module Hilbert16.Insertion.Plan.Terminal
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
variable {F : X.box.Scalar}
namespace Vertex.Plan
variable (P : Plan K X F L) (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
include P d w a
theorem finishes (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S,Core B.box.ranges f) :
    View.Finishes B S X F L := by
  induction P with
  | sub σ hi _ ih => exact View.Finishes.sub hb hs d w a σ hi ih
  | identity _ he => exact fun _ _ _ h ho hr => ⟨.done h ho hr (.inl he)⟩
  | small H _ hm => exact fun _ _ _ h ho hr => ⟨.done h ho hr (.first H hm)⟩
  | divide H ho hm _ ih => exact View.Finishes.divide hb hs d w a H ho hm ih
  | simple hf A C ht hh => exact View.Finishes.simple hb hs d w hf C ht hh
  | coarse T hw _ _ ih => exact View.Finishes.coarse hb hs d w T hw ih
  | rescale C T hm _ ih => exact View.Finishes.rescale hb hs d w a C T hm ih
theorem terminal (hb : Core X.box.ranges X.graph.state) (hs : Core X.box.ranges F)
    (hf : F ∈ K.algebra X.chart) : Nonempty ((View.start X {F} L).Finish F) := by
  have ht : ∀ f ∈ ({F} : X.fields),Core X.box.ranges f := by rintro _ rfl; exact hs
  let v := View.start X {F} L
  let s := View.Surface.start X {F} L
  have h : v.Certified := .start (by rintro _ rfl; exact hf)
  have ho : s.Ordered := View.Surface.ordered_start X {F} L
  have hr : s.Square (D:=X.box) v.W.original := by
    apply s.square hb ht _ (Conditioned.subseq X.box id strictMono_id L) L.visible_r 0
    exact .of_forall fun z => (add_zero _).trans (View.include_project X z)
  exact P.finishes d w a hb ht v s (.all s.E) h ho (View.Surface.Regular.all s hr)
end Vertex.Plan
namespace View.Finish
variable (p : (View.start X {F} L).Finish F)
theorem widths : p.v.Widths := p.vWidths (fun _ h => h.elim)
theorem aligned : p.v.address =ᶠ[p.Y.box.nearby] p.g := by
  have h := p.agrees
  rwa [View.start_address,id_comp] at h
theorem signed (w : K.WidthRules) {f : X.box.Scalar} (hf : f ∈ K.algebra X.chart) :
    f ∘ p.v.address ∈ K.algebra p.Y.chart :=
  w.germ (p.pull _ hf) (p.aligned.symm.fun_comp f)
theorem motion : Horizontal (L.pull p.inc.tendsto_atTop) (p.v.address ∘ p.Y.box.atHit) (X.box.atHit ∘ p.σ) := by
  have h := p.shift
  rwa [View.start_address,id_comp] at h
theorem suppressed : Suppressed p.Y.chart (L.pull p.inc.tendsto_atTop) (F ∘ p.v.address) :=
  p.stop.congr (p.aligned.symm.fun_comp F)
theorem jets (d : K.Differential) (w : K.WidthRules) (hf : F ∈ K.algebra X.chart) (k : ℕ) :
    Vanishes (L.pull p.inc.tendsto_atTop) p.Y.box.atHit k (F ∘ p.v.address) :=
  p.suppressed.jets d w (.intro p.Y.graph p.Y.good (p.signed w hf)) k
end View.Finish
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Terminal
section -- module Hilbert16.Insertion.Plan.Coefficient
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T}
variable (C) (d : K.Differential) (w : K.WidthRules)
public abbrev valueCoeff (j : ℕ) : C.lower.box.Scalar := fun z => C.C.coeff z j
theorem coeff_bounded {j : ℕ} (hj : j ≤ m) : C.lower.box.BoundedValues (C.valueCoeff j) := by
  rcases hj.eq_or_lt with rfl|hj
  · exact bounded_of_limit (C.C.top.comp (tendsto_id.prodMk C.C.base_limit))
  exact bounded_of_limit ((C.C.low j hj).comp (tendsto_id.prodMk C.C.base_limit))
include d w in
theorem coeff_core {j : ℕ} (hj : j ≤ m) : Core C.lower.box.ranges (C.valueCoeff j) :=
  d.core w (C.signed_coeff j) (C.coeff_bounded hj)
variable {C} (hv : ∀ f ∈ K.algebra C.lower.chart,f ∘ v.address ∈ K.algebra B.chart)
  (hm : Suppressed B.chart L (C.C.H ∘ v.address)) {j : ℕ}
include hv hm
theorem coeff_suppressed (hj : j < m) : Suppressed B.chart L (C.valueCoeff j ∘ v.address) := by
  rcases lt_or_eq_of_le (show j ≤ m-1 by omega) with h|rfl
  · exact hm.root (power_pos hj) (.of_forall fun _ =>
      (member_le_mass (c:=C.C.coeff _) h).trans (le_abs_self _))
  left
  apply signed_slice_zero (hv _ (C.signed_coeff _).mem)
  have ht := ((v.W.goes v.c).comp v.goes).mono_left (onSlices_le _)
  filter_upwards [(ht.prodMk tendsto_const_nhds).eventually C.C.chart.large] with z hz
  exact C.C.chart.apply_restore hz
include d w in
theorem coeff_jets (hj : j < m) (l : ℕ) :
    Vanishes L B.box.atHit l (C.valueCoeff j ∘ v.address) :=
  (coeff_suppressed hv hm hj).jets d w (.intro B.graph B.good (hv _ (C.signed_coeff _).mem)) l
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Coefficient
section -- module Hilbert16.Insertion.Plan.Align
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
variable (v σ)
public def corrected (i : ℕ) : v.W.Inputs := ((input v i).1,A.rest.y (σ i),(input v i).2.2)
variable {v σ}
    (h : Horizontal L (v.address ∘ B.box.atHit) (A.rest.atHit ∘ σ))
include h
theorem original_corrected : ∀ᶠ i in atTop,v.W.original (corrected v σ i) = A.rest.atHit (σ i) :=
  h.free.mono fun _ hi => Prod.ext hi rfl
theorem motion_corrected : Horizontal L (corrected v σ) (input v) := by
  refine ⟨.of_forall fun _ => rfl,h.symm.error.of_le (.of_forall fun i => ?_)⟩
  let x := input v i
  change ‖(x.1,A.rest.y (σ i),x.2.2) - (x.1,x.2.1,x.2.2)‖ ≤ ‖A.rest.atHit (σ i) - v.W.original x‖
  simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),max_eq_right (norm_nonneg _)]
  exact le_max_right _ _
theorem physical_corrected (w : K.WidthRules) :
    L.Negligible (fun i => v.W.physical (corrected v σ i) - v.W.physical (input v i)) := by
  have hy := (v.W.goes v.c).comp (input_goes v)
  have hm := h.symm.move hy (w.tame C.H C.good)
  let j := (ContinuousLinearMap.inr ℝ (Insertion.X B.system.f) _).comp
    (v.W.slots.split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ v.W.slots.V))
  refine (hm.linear j).congr ?_
  filter_upwards [original_corrected h] with i hi
  let x := input v i
  change (0,v.W.slots.split.symm (C.H.state (A.rest.atHit (σ i)) - C.H.state (v.W.original x),0)) =
    (x.1,v.W.slots.split.symm (C.H.state (v.W.original (corrected v σ i)),x.2.2.1)) -
    (x.1,v.W.slots.split.symm (C.H.state (v.W.original x),x.2.2.1))
  rw [hi,Prod.mk_sub_mk,sub_self,← map_sub,Prod.mk_sub_mk,sub_self]
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Align
section -- module Hilbert16.Insertion.Plan.Approach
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
include d w hb hx ht hm
theorem approaches_small (hz : L.Negligible (f ∘ x)) :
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
  exact (hr.add (hz.pull (anchors l))).congr (.of_forall fun _ => sub_add_cancel ..)
end Replica
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Approach
section -- module Hilbert16.Insertion.Plan.Project
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Workspace
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {c : W.slots.V × W.P} {ι : Type} {l : Filter ι} {f : W.Inputs → E} {L : Floor l}
  {x y : ι → W.Inputs} {g : ι → W.Inputs → E}
namespace Approaches
variable (h : W.Approaches L x f g) (hx : Tendsto x l (W.ranges c)) (hf : Core (W.ranges c) f)
include h hx hf
theorem project (p : E →L[ℝ] F) : W.Approaches L x (p ∘ f) (fun i => p ∘ g i) := by
  have hd := (W.reaches hx L.zero).eventually hf.analytic
  refine ⟨h.diff.mono fun _ e => p.differentiableAt.comp _ e,?_,h.residual.linear p⟩
  refine (h.slope.linear (ContinuousLinearMap.compL ℝ _ _ _ p)).congr ?_
  filter_upwards [h.diff,hd] with z hu hv
  rw [fderiv_comp _ p.differentiableAt hu,fderiv_comp _ p.differentiableAt hv.differentiableAt,p.fderiv,p.fderiv]
  exact map_sub (ContinuousLinearMap.compL ℝ _ _ _ p) _ _
theorem remain (hy : L.Negligible (fun i => y i - x i))
    (ho : ∀ᶠ i in l,W.original (y i) = W.original (x i)) : L.Negligible (fun i => g i (y i)) := by
  obtain ⟨M,_,hM⟩ := hf.slope.bound
  have hu := over_iff.mp (h.diff.and (((W.reaches hx L.zero).eventually hM).and (h.slope 0)))
  have he : L.Negligible (fun i => g i (y i) - g i (x i)) := by
    apply hy.of_bigO (Asymptotics.IsBigO.of_bound (M+1) ?_)
    filter_upwards [hu,ho,hy 1,L.pos] with i hi ho hy hp
    have hx' : x i ∈ W.tube L x i := ⟨Metric.mem_closedBall_self hp.le,rfl⟩
    have hy' : y i ∈ W.tube L x i := ⟨by rw [Metric.mem_closedBall,dist_eq_norm]; exact hy.trans_eq (pow_one _),ho⟩
    refine (W.convex _ _).norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hi z hz).1) ?_ hx' hy'
    intro z hz
    obtain ⟨_,hs,hn⟩ := hi z hz
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hs (hn.trans_eq (pow_zero _)))
  exact (he.add h.residual).congr (.of_forall fun _ => sub_add_cancel ..)
end Approaches
end Hilbert16.Insertion.Workspace
end
end -- module Hilbert16.Insertion.Plan.Project
section -- module Hilbert16.Insertion.Plan.Correct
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
variable {a : RowSplit s.E} {x : ℕ → u.W.Inputs}
    (h : s.Regular a) (he : Horizontal L x (u.p ∘ X.box.atHit))
include h he
theorem Regular.directions :
    ∃ j : ℕ → a.Exact →L[ℝ] u.W.Inputs,L.Moderate j ∧ ∀ᶠ i in atTop,
      (∀ z,u.W.original (j i z) = 0) ∧
        (fderiv ℝ (a.keep ∘ s.F) (x i)).comp (j i) = ContinuousLinearMap.id ℝ a.Exact := by
  obtain ⟨J,hJ,h⟩ := h.near he
  let j := fun i => (J i).comp (ContinuousLinearMap.inr ℝ B.points a.Exact)
  have hx := he.goes (u.goes.comp X.box.hits)
  refine ⟨j,Floor.moderate_operator (fun z => hJ.apply (Floor.moderate_const (0,z))),?_⟩
  filter_upwards [h,hx.eventually s.core.analytic] with i hi ht
  rw [fderiv_comp _ a.keep.differentiableAt ht.differentiableAt,a.keep.fderiv]
  have hz (z : a.Exact) := hi.2 (0,z)
  exact ⟨fun z => congrArg Prod.fst (hz z),ContinuousLinearMap.ext (fun z => congrArg Prod.snd (hz z))⟩
theorem Regular.correct {ι : Type} {l : Filter ι} {σ : ι → ℕ} (hi : Tendsto σ l atTop)
    {g : ι → u.W.Inputs → s.E} (hg : u.W.Approaches (L.pull hi) (x ∘ σ) s.F g) :
    ∃ p : ι → u.W.Inputs,(L.pull hi).Negligible (fun i => p i - u.p (X.box.atHit (σ i))) ∧
      (L.pull hi).Negligible (fun i => g i (p i)) ∧ ∀ᶠ i in l,
        u.W.original (p i) = u.W.original (x (σ i)) ∧ a.keep (g i (p i)) = 0 := by
  obtain ⟨j,hj,hj'⟩ := h.directions he
  have hx := (he.goes (u.goes.comp X.box.hits)).comp hi
  obtain ⟨p,hp,hz⟩ := u.W.correct (s.core.map a.keep) hx (hj.pull hi) (hi.eventually hj')
    (hg.project hx s.core a.keep)
  refine ⟨p,?_,hg.remain hx s.core hp (hz.mono fun _ h => h.1),hz⟩
  exact (hp.add (he.error.pull hi)).congr (.of_forall fun _ => sub_add_sub_cancel ..)
end Surface
end View
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.Correct
section -- module Hilbert16.Insertion.Plan.Trials
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ}
    {b : RowSplit s.E} {n k : ℕ}
variable (r) (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
    (hr : s.Regular b) (hσ : StrictMono σ)
    (hm : Horizontal L (v.address ∘ B.box.atHit) (A.rest.atHit ∘ σ))
    (hw : ∀ᶠ i in atTop,|C.site.w (σ i)| = L.r i)
include d w hb hr hσ hm hw
theorem Trials.partial_active :
    ∃ y : ℕ × ℕ → v.W.Inputs,(lifts L).Negligible (fun i => y i - input v i.2) ∧
      (lifts L).Negligible (fun i => b.omitRow (r.value i.1 (C.raise v.W (y i,A.z (σ i.2))))) ∧
      ∀ᶠ i in depths (atTop : Filter ℕ),
        v.W.original (y i) = A.rest.atHit (σ i.2) ∧
        (C.upper v.W).original (C.raise v.W (y i,A.z (σ i.2))) = X.box.atHit (σ i.2) ∧
        b.keep (r.value i.1 (C.raise v.W (y i,A.z (σ i.2)))) = 0 := by
  have he (i) : A.put (A.rest.atHit i,A.z i) = X.box.atHit i := Prod.ext rfl (A.read_coords _)
  have ho := original_corrected hm
  have ht := A.z_limit.comp hσ.tendsto_atTop
  have hd := motion_corrected hm
  have hx := hd.goes (input_goes v)
  have hh : ∀ᶠ i in atTop, |pivot C.C (A.put (v.W.original (corrected v σ i),A.z (σ i)))| ≤ 1 * L.r i := by
    filter_upwards [ho,hw] with i ho hw
    rw [ho,he,read_pivot,one_mul]
    exact hw.le
  have hz : L.Negligible (s.F ∘ corrected v σ) := by
    refine (hd.move (input_goes v) s.core.slope).congr ?_
    filter_upwards [B.box.hits.eventually (s.zero.filter_mono B.box.ranges_le_nearby)] with i hi
    exact sub_eq_self.mpr hi
  have ha := r.approaches_small d w hb L hx ht hh hz
  obtain ⟨y,hy,hz,hj⟩ := hr.correct hd (anchors atTop) ha
  refine ⟨y,hy,(hz.linear b.omitRow).congr (.of_forall fun i => ?_),?_⟩
  · change _ = b.omitRow (r.value i.1 (C.raise v.W (y i,A.z (σ i.2))))
    rw [← C.raised_put (input_goes v)]; rfl
  filter_upwards [hj,(anchors atTop).eventually ho] with i hi ho
  have hu : v.W.original (y i) = A.rest.atHit (σ i.2) := hi.1.trans ho
  refine ⟨hu,?_,?_⟩
  · rw [C.raise_original,hu,he]
  rw [← C.raised_put (input_goes v)]
  exact hi.2
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Trials
section -- module Hilbert16.Insertion.Plan.Partial
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ}
    {b : RowSplit s.E} {n k : ℕ}
public structure Partial (r : Trials v s t) (b : RowSplit s.E) (hσ : StrictMono σ) (n k : ℕ) where
  p : ℕ → v.W.Inputs
  active : (C.upper v.W).Active v.c σ hσ (fun i => C.raise v.W (p i,A.z (σ i)))
  original : ∀ᶠ i in atTop,v.W.original (p i) = A.rest.atHit (σ i)
  location : ∀ᶠ i in atTop,‖p i - input v i‖ ≤ L.r i^k
  zero : ∀ᶠ i in atTop,b.keep (r.value n (C.raise v.W (p i,A.z (σ i)))) = 0
  residual : ∀ᶠ i in atTop,‖b.omitRow (r.value n (C.raise v.W (p i,A.z (σ i))))‖ ≤ L.r i^(k+1)
  small : ∃ e : ℝ, ∀ᶠ i in atTop,
    ‖(C.upper v.W).physical (C.raise v.W (p i,A.z (σ i))) - v.W.physical (input v i)‖ ≤ e * L.r i
  free : ∀ᶠ i in atTop,v.W.project (p i).1 = v.W.project (input v i).1
  width : ∀ᶠ i in atTop,|C.site.w (σ i)| = L.r i
  control : Controls L (fun i => r.jacobian b.keep n (C.raise v.W (p i,A.z (σ i))))
    (fun _ => ContinuousLinearMap.id ℝ _)
variable (r) (d : K.Differential) (w : K.WidthRules) (a : K.Parameters) (hb : Core X.box.ranges X.graph.state)
    (hr : s.Regular b) (hσ : StrictMono σ)
    (hm : Horizontal L (v.address ∘ B.box.atHit) (A.rest.atHit ∘ σ))
    (hw : ∀ᶠ i in atTop,|C.site.w (σ i)| = L.r i)
include d w a hb hr hσ hm hw
set_option maxHeartbeats 800000 in
theorem Trials.partial_place (k : ℕ) : ∀ᶠ n in atTop,Nonempty (Partial r b hσ n k) := by
  have hw' : ∀ᶠ i in atTop,|C.site.w (σ i)| ≤ 1 * L.r i := hw.mono fun _ h => h.le.trans_eq (one_mul _).symm
  obtain ⟨e,_,hc⟩ := r.control b d w tendsto_id L.visible_r hb hr hσ.tendsto_atTop hm.free hw'
  obtain ⟨y,hy,hz,hj⟩ := r.partial_active d w hb hr hσ hm hw
  have hx := (motion_corrected hm).symm.error
  have hd : (lifts L).Negligible (fun i => y i - corrected v σ i.2) :=
    (hy.add (hx.pull (anchors atTop))).congr (.of_forall fun _ => sub_add_sub_cancel ..)
  filter_upwards [hc,(at_depth atTop).mp hj,(at_depth atTop).mp (hy k),(at_depth atTop).mp (hz (k+1)),
    (at_depth atTop).mp (hd 1),(at_depth atTop).mp (hy e)] with n hc hj hk hz hd hy
  let p := fun i => y (n,i)
  have hd' : ∀ᶠ i in atTop, ‖p i - corrected v σ i‖ ≤ L.r i := hd.mono fun _ h => h.trans_eq (pow_one _)
  have he := hj.mono fun _ h => h.1
  have ht := hj.mono fun _ h => h.2.1
  have hgo := C.raise_to v.W hσ.tendsto_atTop ((motion_corrected hm).goes (input_goes v))
      he (squeeze_zero_norm' hd' L.zero) ht
  obtain ⟨V⟩ := (C.upper v.W).activate hσ w a hgo ht
  refine ⟨p,V,he,hk,hj.mono fun _ h => h.2.2,hz,?_,?_,hw,hc p hy he⟩
  · obtain ⟨b,hb⟩ := C.physical_move v.W hσ.tendsto_atTop d w hw' (original_corrected hm) ht hd'
    refine ⟨b+1,?_⟩
    filter_upwards [hb,physical_corrected hm w 1] with i hi hh
    rw [add_mul,one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hi (hh.trans_eq (pow_one _)))
  exact (he.and hm.free).mono fun _ h => (congrArg Prod.fst h.1).trans h.2.symm
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Partial
section -- module Hilbert16.Insertion.Plan.Pick
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial
variable (P : Partial r b hσ n k)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)
public def position := fun i => C.raise v.W (P.p i,A.z (σ i))
public abbrev start : C.Start v.W v.c σ hσ P.position := P.active
public abbrev top := P.start.top
public abbrev read := P.start.read
public abbrev index := σ ∘ P.active.τ
public abbrev map : P.top.points →L[ℝ] X.points := (C.upper v.W).original.comp P.read.toContinuousLinearMap
theorem inc : StrictMono P.index := hσ.comp P.active.inc
theorem projects : ∀ᶠ i in atTop, (C.upper v.W).original (P.position i) = X.box.atHit (σ i) := by
  filter_upwards [P.original] with i hi
  rw [position,C.raise_original,hi]
  exact Prod.ext rfl (A.read_coords _)
theorem pivot_eq : pivot C.C ∘ (C.upper v.W).original ∘ P.position =ᶠ[atTop] C.site.w ∘ σ :=
  P.projects.mono fun _ hi => (congrArg _ hi).trans (read_pivot C.C _)
include hu in
theorem widths (f) (hf : f ∈ v.W.widths) : L.Visible (f ∘ (C.upper v.W).physical ∘ P.position) := by
  obtain ⟨e,he⟩ := P.small
  have ha := B.box.hits.eventually (v.agree.filter_mono B.box.ranges_le_nearby)
  have h : L.Visible (f ∘ v.W.physical ∘ input v) :=
    (hu f hf).visible.congr (ha.mono fun _ h => congrArg f h.symm)
  have ht := (v.W.approach v.c).comp (input_goes v)
  exact h.of_ratio ((v.W.tower.roots f hf).ratio ht he h) one_ne_zero
include w a hu in
theorem signed : P.start.field ∈ K.algebra P.top.chart :=
  P.start.signed_of_widths w a L (P.widths hu)
include d w a hb hu in
theorem escape : ∃ S : P.start.Return,S.Escape := by
  apply P.start.escape d w (P.signed w a hu) hb
  filter_upwards [P.pivot_eq,P.width,L.pos] with i hi he hp
  exact fun h => (abs_pos.mp (he.symm ▸ hp)) (hi.symm.trans h)
variable (S : P.start.Return)
theorem anchor : ∀ᶠ i in atTop, S.input (S.Y.box.atHit i) =
    (P.p (S.index i),C.site.w (σ (S.index i))) := by
  filter_upwards [S.anchor,S.index_inc.tendsto_atTop.eventually P.pivot_eq] with i hi hh
  have he := S.split (input_goes v) (S.Y.box.atHit i)
  rw [hi,position,← C.raised_put (input_goes v)] at he
  rw [(C.raisedAxis (input_goes v)).injective ((C.raisedAxis (input_goes v)).put_unpack
    ((C.raisedAxis (input_goes v)).put _))] at he
  exact Prod.ext he.symm ((congrArg (pivot C.C ∘ (C.upper v.W).original) hi).trans hh)
theorem escape_width (h : S.Escape) : S.width ∘ S.Y.box.atHit =ᶠ[atTop] L.r ∘ S.index :=
  (S.escape_width h).trans (S.index_inc.tendsto_atTop.eventually
    (((P.pivot_eq.fun_comp abs).trans P.width)))
end Partial
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Pick
section -- module Hilbert16.Insertion.Plan.Compute
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial
variable (P : Partial r b hσ n k)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)
public def fields : P.top.fields :=
  insert (F ∘ P.map) (pulled {f | C.UpTerm (input_goes v) f} P.read)
include d w hb in
theorem computed (u : s.E →L[ℝ] ℝ) : (u ∘ r.value n) ∘ P.read ∈ P.fields :=
  .inr ⟨_,r.computed d w hb n u,rfl⟩
include d w hb hu in
theorem program (J : HitFloor) (hj : (J.pull hσ.tendsto_atTop).Visible L.r) :
    Program K X J {F} P.top P.fields P.index P.map := by
  let U := insert F C.seeds
  have h : Program K X J U P.top (pulled ((C.upper v.W).inputs U) P.read) P.index P.map :=
    P.active.program J U (fun f hf => (P.widths hu f hf).transfer hj)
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
variable (S : P.start.Return)
public abbrev outer_fields := insert S.width (pulled P.fields S.project)
theorem outer_field : F ∘ (C.upper v.W).original ∘ S.p ∈ P.outer_fields S :=
  .inr ⟨_,.inl rfl,rfl⟩
include d w in
theorem outer_computed (hb : Core X.box.ranges X.graph.state) (q : s.E →L[ℝ] ℝ) :
    q ∘ r.value n ∘ S.p ∈ P.outer_fields S := .inr ⟨_,P.computed d w hb q,rfl⟩
include d w a hb hu in
theorem outer_program (J : HitFloor)
    (hj : (J.pull hσ.tendsto_atTop).Visible L.r)
    (he : (J.pull (hσ.comp (S.index_inc)).tendsto_atTop).Visible (S.width ∘ S.Y.box.atHit)) :
    Program K X J {F} S.Y (P.outer_fields S) (σ ∘ S.index) ((C.upper v.W).original ∘ S.p) := by
  have ht := P.program d w hb hu J hj
  have hs : Calculated P.top.chart (J.pull P.inc.tendsto_atTop) P.fields P.start.field := .input (.inl rfl)
  have hc := P.start.calculated (P.signed w a hu) hs
  exact ht.append P.inc (S.program hc he)
end Partial
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Compute
section -- module Hilbert16.Insertion.Plan.Parameter
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial
variable (P : Partial r b hσ n k)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)
variable (S : P.start.Return)
public def label (i : ℕ) := (S.width (S.Y.box.atHit i)^k)⁻¹ • b.omitRow (r.value n (S.p (S.Y.box.atHit i)))
theorem label_zero (he : S.Escape) : Tendsto (P.label S) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (S.small.comp S.Y.box.hits)
  filter_upwards [P.escape_width S he,S.anchor,S.index_inc.tendsto_atTop.eventually P.residual] with i hi hj hh
  have hp := pow_pos (S.pos (S.Y.box.atHit i)) k
  rw [label,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,hj]
  change _ ≤ S.width (S.Y.box.atHit i)^k * S.width (S.Y.box.atHit i)
  rw [← pow_succ,show S.width (S.Y.box.atHit i) = L.r (S.index i) from hi]
  exact hh
public structure Augment where
  S : P.start.Return
  escape : S.Escape
  param : AddParams S.Y.graph S.Y.good (P.label S)
include d w a hb hu in
theorem augment : Nonempty P.Augment := by
  obtain ⟨S,he⟩ := P.escape d w a hb hu
  obtain ⟨T⟩ := AddParams.build a S.Y.good (P.label_zero S he)
  exact ⟨S,he,T⟩
namespace Augment
variable {P} (E : P.Augment)
public abbrev Y := Vertex.of E.param.good
public abbrev M := E.S.added E.param
public abbrev y := E.S.p ∘ E.param.old
public abbrev z := input v ∘ E.S.index
public abbrev N := L.pull E.S.index_inc.tendsto_atTop
public abbrev index := σ ∘ E.S.index
public abbrev inc : StrictMono E.index := hσ.comp E.S.index_inc
public abbrev back := E.S.original ∘ E.param.old
public abbrev size := E.S.width ∘ E.param.old
public def lift (b : RowSplit s.E) : b.Extra →L[ℝ] s.E :=
  b.eqv.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ b.Exact b.Extra)
public def loss (x : E.Y.points) := E.size x ^ k • lift b (E.param.control x)
public def G := r.value n ∘ E.y - E.loss
theorem width : E.size ∘ E.Y.box.atHit =ᶠ[atTop] E.N.r :=
  EventuallyEq.trans (.of_forall fun i => congrArg E.S.width (E.param.hit i)) (P.escape_width _ E.escape)
theorem position : E.y ∘ E.Y.box.atHit =ᶠ[atTop] P.position ∘ E.S.index :=
  EventuallyEq.trans (.of_forall fun i => congrArg E.S.p (E.param.hit i)) E.S.anchor
theorem hit : E.back ∘ E.Y.box.atHit =ᶠ[atTop] X.box.atHit ∘ E.index :=
  (E.position.fun_comp (C.upper v.W).original).trans (E.S.index_inc.tendsto_atTop.eventually P.projects)
end Augment
end Partial
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Parameter
section -- module Hilbert16.Insertion.Plan.Extra
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial.Augment
variable {P : Partial r b hσ n k} (E : P.Augment)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
  (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)
theorem loss_eq (x : E.Y.points) : b.eqv (E.loss x) = (0,E.size x^k • E.param.control x) := by
  rw [loss,map_smul,show b.eqv (lift b _) = (0,_) from b.eqv.apply_symm_apply _]
  exact Prod.ext (smul_zero _) rfl
theorem zero : E.G ∘ E.Y.box.atHit =ᶠ[atTop] 0 := by
  filter_upwards [E.S.index_inc.tendsto_atTop.eventually P.zero,E.S.anchor] with i hi hj
  let x := E.Y.box.atHit i
  change r.value n (E.y x) - E.loss x = 0
  apply sub_eq_zero.mpr
  apply b.eqv.injective
  rw [E.loss_eq]
  have ho : E.param.old x = E.S.Y.box.atHit i := E.param.hit i
  have he : E.param.control x = P.label E.S i := E.param.extra i
  change b.eqv (r.value n (E.S.p (E.param.old x))) = (0,E.S.width (E.param.old x)^k • E.param.control x)
  rw [ho,he,label,smul_inv_smul₀ (pow_ne_zero _ (E.S.pos _).ne'),hj]
  exact Prod.ext hi rfl
theorem exact_row {x : E.Y.points} (hx : E.G x = 0) : b.keep (r.value n (E.y x)) = 0 := by
  have he := congrArg b.eqv (sub_eq_zero.mp hx)
  rw [E.loss_eq] at he
  exact congrArg Prod.fst he
theorem extra_row {x : E.Y.points} (hx : E.G x = 0) :
    b.omitRow (r.value n (E.y x)) = E.size x^k • E.param.control x := by
  have he := congrArg b.eqv (sub_eq_zero.mp hx)
  rw [E.loss_eq] at he
  exact congrArg Prod.snd he
theorem rest_hit : E.M.project ∘ E.Y.box.atHit =ᶠ[atTop] P.p ∘ E.S.index := by
  filter_upwards [P.anchor E.S] with i hi
  change (E.S.added E.param).project (E.param.box.atHit i) = _
  rw [E.S.added_project E.param,ContinuousLinearMap.comp_apply,E.param.hit]
  exact congrArg Prod.fst hi
theorem height : E.S.height ∘ E.param.old ∘ E.Y.box.atHit =ᶠ[atTop] C.site.w ∘ E.index := by
  filter_upwards [P.anchor E.S] with i hi
  change E.S.height (E.param.old (E.param.box.atHit i)) = _
  rw [E.param.hit]
  exact congrArg Prod.snd hi
end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Extra
section -- module Hilbert16.Insertion.Plan.Program
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial.Augment
variable {P : Partial r b hσ n k} (E : P.Augment)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
  (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)
public abbrev old_fields := pulled (P.outer_fields E.S) E.param.old
public def fields : E.Y.fields := E.old_fields ∪ {f | ∃ u : s.E →L[ℝ] ℝ,u ∘ E.G = f}
theorem field : F ∘ E.back ∈ E.fields := .inl ⟨_,P.outer_field E.S,rfl⟩
theorem width_mem : E.size ∈ E.fields := .inl ⟨_,.inl rfl,rfl⟩
theorem term {f} (hf : C.UpTerm (input_goes v) f) : f ∘ E.y ∈ E.fields :=
  .inl ⟨_,.inr ⟨_,.inr ⟨_,hf,rfl⟩,rfl⟩,rfl⟩
theorem row (u : s.E →L[ℝ] ℝ) : u ∘ E.G ∈ E.fields := .inr ⟨u,rfl⟩
public def coeff (u : s.E →L[ℝ] ℝ) : E.Y.box.Y →L[ℝ] ℝ :=
  (u.comp (lift b)).comp ((ContinuousLinearMap.snd ℝ E.S.Y.box.Y b.Extra).comp E.param.split.toContinuousLinearMap)
theorem loss_formula (u : s.E →L[ℝ] ℝ) :
    u ∘ E.loss = E.size^k * (E.coeff u ∘ Prod.snd) := by
  funext x
  exact map_smul u _ _
theorem identity (u : s.E →L[ℝ] ℝ) : u ∘ E.G = u ∘ r.value n ∘ E.y - u ∘ E.loss :=
  funext fun _ => u.map_sub _ _
theorem visible (J : HitFloor) (hj : (J.pull hσ.tendsto_atTop).Visible L.r) :
    (J.pull E.inc.tendsto_atTop).Visible (E.size ∘ E.Y.box.atHit) :=
  (hj.pull E.S.index_inc.tendsto_atTop).congr E.width.symm
include d w a hb hu in
theorem program (J : HitFloor) (hj : (J.pull hσ.tendsto_atTop).Visible L.r) :
    Program K X J {F} E.Y E.fields E.index E.back := by
  have he := (hj.pull E.S.index_inc.tendsto_atTop).congr (P.escape_width E.S E.escape).symm
  have h := P.outer_program d w a hb hu E.S J hj he
  have hp := h.append E.inc (E.param.program _ (P.outer_fields E.S))
  apply hp.after E.inc
  rintro f (hf|⟨u,rfl⟩)
  · exact .input hf
  let M := J.pull E.inc.tendsto_atTop
  have hs : Calculated E.Y.chart M E.old_fields E.size := .input ⟨_,.inl rfl,rfl⟩
  have hk : Calculated E.Y.chart M E.old_fields (E.size^k) := (Calculated.ring _ _ _).ring.pow_mem hs k
  have hh : Calculated E.Y.chart M E.old_fields (u ∘ r.value n ∘ E.y) :=
    .input ⟨_,P.outer_computed d w E.S hb u,rfl⟩
  rw [E.identity,E.loss_formula,sub_eq_add_neg]
  exact hh.add (hk.mul (.ordinary (E.coeff u))).neg
end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Program
section -- module Hilbert16.Insertion.Plan.Rates
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial.Augment
variable {P : Partial r b hσ n k} (E : P.Augment)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
  (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)
theorem roots : BoundedRoots E.Y.box.ranges E.size :=
  E.S.roots.along (.linear E.param.old) E.param.goes
theorem sharp : Sharp atTop (clock E.N) 1 (E.size ∘ E.Y.box.atHit) := by
  have h := Floor.sharp_clock E.N
  refine ⟨.of_forall fun _ => (E.S.pos _).ne',h.rate.congr E.width.symm,h.inverse.congr ?_⟩
  exact E.width.symm.fun_comp Inv.inv
theorem width_rates : JetTest.Rates atTop (clock E.N) E.Y.box.atHit 1 E.size :=
  (E.roots.rates E.Y.box.hits (time E.N) E.sharp).1
theorem pivot_eq : pivot t ∘ E.y = E.S.height ∘ E.param.old := by
  rw [C.raised_pivot (input_goes v) t]
  rfl
theorem pivot_rates : JetTest.Rates atTop (clock E.N) E.Y.box.atHit 1 (pivot t ∘ E.y) := by
  rw [E.pivot_eq]
  intro j
  have ht := (E.width_rates j).bilin ((E.S.ratio_core.pre E.param.old E.param.goes).rate E.Y.box.hits (time E.N))
    (time E.N) (ContinuousLinearMap.mul ℝ ℝ)
  rw [add_zero] at ht
  apply ht.congr
  filter_upwards [(E.param.goes.comp E.Y.box.hits).eventually (eventually_bind.mp E.S.equation.symm)] with i hi
  exact E.param.old.continuous.continuousAt.eventually hi
theorem power_rates (j : ℕ) : JetRate atTop (clock E.N) E.Y.box.atHit 0 j (k:ℝ) (E.size^k) := by
  simpa only [mul_one] using Reexpansion.power (time E.N) (E.width_rates j) k
theorem error (u : s.E →L[ℝ] ℝ) (j : ℕ) :
    JetRate atTop (clock E.N) E.Y.box.atHit 0 j (k:ℝ) ((u ∘ r.value n ∘ E.y) - u ∘ E.G) := by
  rw [E.identity,sub_sub_cancel,E.loss_formula]
  let c := (E.coeff u).comp (ContinuousLinearMap.snd ℝ E.Y.box.X E.Y.box.Y)
  have hc : Core E.Y.box.ranges c := Core.clm c (((E.coeff u).continuous.tendsto E.Y.box.b).comp tendsto_snd)
  have ht := (E.power_rates j).bilin (hc.rate E.Y.box.hits (time E.N)) (time E.N) (ContinuousLinearMap.mul ℝ ℝ)
  rw [add_zero] at ht
  exact ht
theorem shift : Implicit.Rate atTop (clock E.N) k (fun i => E.z i - E.M.project (E.Y.box.atHit i)) := by
  apply (E.power_rates 0).value.of_le
  filter_upwards [E.rest_hit,E.width,E.S.index_inc.tendsto_atTop.eventually P.location] with i h₁ h₂ h₃
  change ‖input v (E.S.index i) - (E.M.project ∘ E.Y.box.atHit) i‖ ≤ ‖(E.size ∘ E.Y.box.atHit) i ^ k‖
  rw [h₁,h₂,norm_sub_rev,Real.norm_eq_abs]
  exact h₃.trans (le_abs_self _)
end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Rates
section -- module Hilbert16.Insertion.Plan.Adjusted
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial.Augment
variable {P : Partial r b hσ n k} (E : P.Augment)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
  (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)
theorem adjusted : C.Adjusted (input_goes v) t E.M E.N E.y E.z (k:ℝ) := by
  have ht := E.S.index_inc.tendsto_atTop
  refine ⟨E.S.onto.comp E.param.free.surjective,?_,E.S.arrives.comp E.param.goes,
    E.S.presence.comp (.linear E.param.old) E.param.goes,?_,?_,E.pivot_rates,(input_goes v).comp ht,?_,E.shift,?_⟩
  · intro z
    change _ = (E.S.added E.param).project z
    rw [E.S.added_project]
    exact E.S.split (input_goes v) _
  · exact fun a => E.S.mu_joint a (E.param.program E.N ∅)
  · refine ⟨1,?_⟩
    filter_upwards [E.height,ht.eventually P.width] with i hi hw
    change |(pivot t ∘ E.y) (E.Y.box.atHit i)| ≤ 1 * L.r (E.S.index i)
    rw [E.pivot_eq,one_mul]
    exact ((congrArg abs hi).trans hw).le
  · filter_upwards [ht.eventually P.free,E.rest_hit] with i hi hj
    exact hi.symm.trans (congrArg (v.W.project ∘ Prod.fst) hj.symm)
  obtain ⟨x,hx⟩ := P.small
  refine ⟨x,?_⟩
  filter_upwards [ht.eventually hx,E.position] with i hi he
  change ‖(C.upper v.W).physical ((E.y ∘ E.Y.box.atHit) i) - _‖ ≤ _
  rw [he]
  exact hi
end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Adjusted
section -- module Hilbert16.Insertion.Plan.Controls
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial.Augment
variable {P : Partial r b hσ n k} (E : P.Augment)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
  (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)
variable (Q : E.M.Cursor B.box.Y)
  (hq : Program K E.Y E.N E.fields Q.Z (pulled E.fields Q.forward) id Q.forward)
  (hz : E.G ∘ Q.forward =ᶠ[Q.Z.box.nearby] 0)
public abbrev projection := E.back ∘ Q.forward
public abbrev finalSize := E.size ∘ Q.forward
include hq in
theorem finalWidth : E.finalSize Q ∘ Q.Z.box.atHit =ᶠ[atTop] E.N.r :=
  EventuallyEq.trans (hq.reads.hits.mono fun _ h => congrArg E.size h) E.width
include d w hb hq hz in
theorem controls : Controls E.N (fderiv ℝ (E.projection Q) ∘ Q.Z.box.atHit)
    (fun _ => ContinuousLinearMap.id ℝ Q.Z.points) := by
  apply Q.inverse hq
  have hi := (Q.Z.box.hits.eventually hq.path.choose.smooth).mono fun _ h => h.differentiableAt
  have hv := E.N.visible_r.congr (E.finalWidth Q hq).symm
  have hh := Q.Z.box.hits.eventually (eventually_bind.mp hz)
  refine E.S.narrow_control tendsto_id b E.param hq.reads.hits hi hv E.N.visible_r
    (r.core d w hb n) P.control ?_ k ?_
  · exact hh.mono fun _ h => h.mono fun _ h => E.exact_row h
  exact hh.mono fun _ h => h.mono fun _ h => E.extra_row h
theorem rank_eq (hr : s.Regular b) : rank Q.Z.box = rank X.box :=
  E.S.final_added_rank b E.param Q (hr.rank s b) s.dim
public def first := (v.W.project.comp E.M.free).comp Q.first.toContinuousLinearMap
theorem fixed (z : Q.Z.points) : (E.projection Q z).1 = E.first Q z.1 := by
  change (E.S.original (E.param.old (Q.forward z))).1 = _
  rw [E.S.original_free,E.param.exact_old,Q.linear]
  rfl
end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Controls
section -- module Hilbert16.Insertion.Plan.Output
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial.Augment
variable {P : Partial r b hσ n k} (E : P.Augment)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
  (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)
variable (Q : E.M.Cursor B.box.Y)
  (hq : Program K E.Y E.N E.fields Q.Z (pulled E.fields Q.forward) id Q.forward)
  (hz : E.G ∘ Q.forward =ᶠ[Q.Z.box.nearby] 0)
variable {J : HitFloor} (hj : (J.pull hσ.tendsto_atTop).Visible L.r)
include d w a hb hu hq hj in
theorem finalProgram :
    Program K X J {F} Q.Z {F ∘ E.projection Q,E.finalSize Q} E.index (E.projection Q) := by
  have hv : (J.pull E.inc.tendsto_atTop).Visible E.N.r := hj.pull E.S.index_inc.tendsto_atTop
  refine ((E.program d w a hb hu J hj).append E.inc (hq.transfer hv)).restrict ?_
  rintro _ (rfl|rfl)
  · exact ⟨_,E.field,rfl⟩
  exact ⟨_,E.width_mem,rfl⟩
include d w a hb hu hq hz hj in
public def finish (hr : s.Regular b) : C.Finish Q.Z where
  σ := E.index
  inc := E.inc
  map := E.projection Q
  first := E.first Q
  free := E.fixed Q
  rank_eq := E.rank_eq Q hr
  width := E.finalSize Q
  pos _ := E.S.pos _
  small := (E.S.small.comp E.param.goes).comp hq.reads.goes
  joint := (E.S.joint.pull E.param.goes (E.param.program E.N ∅).reads.joint).pull hq.reads.goes hq.reads.joint
  roots := E.roots.along (.projection d w (hq.pull w a) hq.reads.goes Q.first.toContinuousLinearMap Q.linear) hq.reads.goes
  floor := J
  program := E.finalProgram d w a hb hu Q hq hj
  visible := (hj.pull E.S.index_inc.tendsto_atTop).congr (E.finalWidth Q hq).symm
  controls := (E.controls d w hb Q hq hz).transfer (hj.pull E.S.index_inc.tendsto_atTop)
include hq in
theorem finalRatio :
    JetTest.Germ Q.Z.box ((pivot C.C ∘ E.projection Q) / E.finalSize Q) (fun _ => E.S.shift) := by
  have he := E.S.ratio_eq
  rw [E.S.const_ratio E.escape] at he
  exact Q.Z.box.hits.eventually (eventually_bind.mp
    ((E.param.program E.N ∅).reads.nearby.comp hq.reads.nearby |>.eventually he))
theorem background (x : Q.Z.points) :
    (A.unpack (E.projection Q x)).1 = v.W.original (E.M.project (Q.forward x)) := by
  change (A.unpack (E.S.original (E.param.old (Q.forward x)))).1 = _
  rw [E.S.original_rest,show E.M.project = _ from E.S.added_project E.param]; rfl
end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Output
section -- module Hilbert16.Insertion.Plan.Execute
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
theorem Partial.floor {J : HitFloor} (P : Partial r b hσ n k) (hw : J.Visible C.site.w) :
    ((C.site.floor hw).pull hσ.tendsto_atTop).Visible L.r :=
  ((C.site.floor hw).pull hσ.tendsto_atTop).visible_r.congr P.width
namespace Partial.Augment
variable {P : Partial r b hσ n k} (E : P.Augment)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
  (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)
public abbrev x := B.box.atHit ∘ E.S.index
public structure Replay (accuracy : ℝ) where
  ξ : ℕ → E.Y.points
  project : E.M.project ∘ ξ = E.z
  matched : E.M.project ∘ ξ =ᶠ[atTop] v.W.trace v.states ∘ B.native ∘ E.x
  run : E.M.Execution E.N ξ E.G E.fields v.states (B.native ∘ E.x) accuracy
  bound : accuracy ≤ k
include d w a hb hu in
theorem execute {J : HitFloor} (hj : (J.pull hσ.tendsto_atTop).Visible L.r)
    {g h : ℝ} (hg : 0 < g) (hgh : g ≤ h) (hle : h ≤ k) (hn : k ≤ n)
    (hr : v.W.Executable s.F L v.states (B.native ∘ B.box.atHit) g h) : Nonempty (E.Replay g) := by
  obtain ⟨ξ,hξ,hh⟩ := E.adjusted.lift
  have ht := E.S.index_inc.tendsto_atTop
  have hm : E.M.project ∘ ξ =ᶠ[atTop] v.W.trace v.states ∘ B.native ∘ E.x := by
    rw [hξ]
    exact (B.box.hits.comp ht).eventually (v.states_eq.symm.filter_mono B.box.ranges_le_nearby)
  have hs : X.available {F} := by rintro _ rfl; exact C.field
  have ha := (E.program d w a hb hu J hj).available d w a hs
  have hp := hg.trans_le (hgh.trans hle)
  have he := E.adjusted.«matches» d w hb hξ hp s.core r (Nat.cast_le.mpr hn) ha E.row
    (fun _ h => E.term h) E.error E.zero hh
  obtain ⟨R⟩ := hr ht (he.weaken hle) hm
  exact ⟨ξ,hξ,hm,R,hgh.trans hle⟩
end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Execute
section -- module Hilbert16.Insertion.Plan.LiftRate
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {ι κ : Type} {l : Filter ι} {k : Filter κ} {L : Floor l}
  {V E V' E' : Type} [NormedAddCommGroup V] [NormedAddCommGroup E]
  [NormedAddCommGroup V'] [NormedAddCommGroup E']
  {x y z : ι → V × E} {r : Filter V} {a : E}
variable [NormedSpace ℝ V] [NormedSpace ℝ E] [NormedSpace ℝ V']
    {p : ι → V} {q : κ → V} {τ : κ → ι} {f : V → E} {j : ℕ}
omit [NormedSpace ℝ E] in
theorem vanishing_rate {g : ι → E} (h : L.Negligible g) (e : ℝ) : Implicit.Rate l (clock L) e g := by
  intro a ha
  obtain ⟨n,hn⟩ := exists_nat_gt a
  filter_upwards [h n,Reexpansion.weight L n,(time L).eventually_ge_atTop 0] with i hi hw hv
  rw [← hw] at hi
  exact hi.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hn.le) hv))
theorem Vanishes.rate (h : Vanishes L p j f) (ht : Tendsto τ k l) (he : q =ᶠ[k] p ∘ τ) (e : ℝ) :
    JetRate k (clock (L.pull ht)) q 0 j e f := by
  have hh : Implicit.Rate k (clock (L.pull ht)) e (f ∘ q) :=
    vanishing_rate ((h.small.pull ht).congr (he.symm.fun_comp f)) e
  induction j generalizing E with
  | zero => exact hh
  | succ j ih =>
    refine ⟨hh,?_,?_⟩
    · filter_upwards [ht.eventually h.2.1,he] with i hi he
      rw [he]; exact hi
    rw [sub_zero]
    exact ih h.derivative (vanishing_rate ((h.derivative.small.pull ht).congr (he.symm.fun_comp (fderiv ℝ f))) e)
theorem rate_pre {U : ι → ℝ} (hu : Tendsto U l atTop) {z : ι → V'} (T : V' →L[ℝ] V) {e : ℝ}
    (he : 0 ≤ e) (h : JetRate l U (T ∘ z) 0 j e f) : JetRate l U z 0 j e (f ∘ T) := by
  have ha : Implicit.Jets l U e z z j (f ∘ T) (fun _ => 0) :=
    jets_affine hu (h.jets he) T (fun _ => T.hasFDerivAt)
  exact (JetGap.compared ha).symm.transfer hu le_rfl JetRate.zero (JetRate.of_jets ha)
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.LiftRate
section -- module Hilbert16.Insertion.Plan.Gap
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial.Augment
variable {P : Partial r b hσ n k} (E : P.Augment)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
  (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)
namespace Replay
variable {E} {c : ℝ} (R : E.Replay c) (hc : 0 < c)
  (hv : ∀ f ∈ K.algebra C.lower.chart,f ∘ v.address ∈ K.algebra B.chart)
  (hm : Suppressed B.chart L (C.C.H ∘ v.address)) {j : ℕ}
public abbrev Q := R.run.Q
public abbrev Z := R.Q.Z
public abbrev mark := R.Q.shadow (B.native ∘ E.x) R.ξ
public abbrev pre (j : ℕ) := C.valueCoeff j ∘ v.W.original ∘ E.M.project ∘ R.Q.ref v.states
public abbrev post (j : ℕ) := C.valueCoeff j ∘ v.W.original ∘ E.M.project ∘ R.Q.forward
include d w hc in
theorem gap (hj : j ≤ m) (l : ℕ) :
    Implicit.Jets atTop (clock E.N) c R.mark R.Z.box.atHit l (R.pre j) (R.post j) := by
  have hf := (C.coeff_core d w hj).pre v.W.original (v.W.goes v.c)
  have he := E.adjusted.move R.project (hc.trans_le R.bound) hf l
  exact R.run.pull le_rfl (jets_weaken he R.bound)
include d w hc hv hm in
theorem low_rate (hj : j < m) (l : ℕ) : JetRate atTop (clock E.N) R.Z.box.atHit 0 l c (R.post j) := by
  have ht := E.S.index_inc.tendsto_atTop
  have ha := (coeff_jets d w hv hm hj l).rate ht (R.Q.old_eq R.matched) c
  have hu := time E.N
  have he := R.Q.old_near R.matched (B.box.hits.comp ht)
  have hp : JetRate atTop (clock E.N) R.mark 0 l c (R.pre j) :=
    (rate_pre hu R.Q.old hc.le ha).congr (he.mono fun _ h => h.symm.fun_comp (C.valueCoeff j ∘ v.W.original))
  have hg := R.gap d w hc hj.le l
  exact (JetGap.compared hg).transfer hu le_rfl hp (JetRate.of_jets (jets_symm hg))
include d w hc hv in
theorem top_controlled (hs : JetTest.Smooth R.Z.box (R.post m)) : JetTest.Controlled R.Z.box (R.post m) := by
  have h : K.Signed B.chart (C.valueCoeff m ∘ v.address) :=
    .intro B.graph B.good (hv _ (C.signed_coeff m).mem)
  have ht := (v.W.goes v.c).comp v.goes
  have htop := C.C.top.comp (ht.prodMk (C.C.base_limit.comp ht))
  obtain ⟨g,_,hg⟩ := h.differentiated.bounded (bounded_of_limit htop)
  have he : (C.valueCoeff m ∘ v.W.original) ∘ v.p =ᶠ[B.box.nearby] C.valueCoeff m ∘ v.address := .rfl
  exact (R.Q.transfer (N:=E.N) R.matched (B.box.hits.comp E.S.index_inc.tendsto_atTop) he hg hs
    (fun l => ⟨c,hc,jets_symm (R.gap d w hc le_rfl l)⟩)).controlled
end Replay
end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Gap
section -- module Hilbert16.Insertion.Plan.Normalize
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial.Augment
variable {P : Partial r b hσ n k} (E : P.Augment)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
  (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)
namespace Replay
variable {E} {c : ℝ} (R : E.Replay c) (hc : 0 < c)
  (hv : ∀ f ∈ K.algebra C.lower.chart,f ∘ v.address ∈ K.algebra B.chart)
  (hm : Suppressed B.chart L (C.C.H ∘ v.address)) {j : ℕ}
variable (D : C.Finish R.Z) (hD : D.map = E.projection R.Q)
    (hS : D.width = E.finalSize R.Q)
include hD in
theorem coefficient (j : ℕ) : D.absCoeff j = R.post j * D.width⁻¹^(m-j) := by
  funext x
  change C.C.coeff (A.unpack (D.map x)).1 j / D.width x^(m-j) = _ * (D.width x)⁻¹^(m-j)
  rw [hD,E.background,div_eq_mul_inv,inv_pow]; rfl
include hS in
theorem sharp_size : Sharp atTop (clock E.N) 1 (D.width ∘ R.Z.box.atHit) := by
  have he : D.width ∘ R.Z.box.atHit =ᶠ[atTop] E.N.r := by
    rw [hS]; exact E.finalWidth R.Q R.run.path
  have h := Floor.sharp_clock E.N
  exact ⟨.of_forall fun _ => (D.pos _).ne',h.rate.congr he.symm,h.inverse.congr (he.symm.fun_comp Inv.inv)⟩
include hD hS d w hc hv hm in
theorem normalized (hj : j < m) (l : ℕ) :
    JetRate atTop (clock E.N) R.Z.box.atHit 0 l (c - m) (D.absCoeff j) := by
  rw [R.coefficient D hD]
  have ht := time E.N
  have hw := (D.roots.rates R.Z.box.hits ht (R.sharp_size D hS)).2 l
  have hp := R.low_rate d w hc hv hm hj l
  have he := hp.bilin (Reexpansion.power ht hw (m-j)) ht (ContinuousLinearMap.mul ℝ ℝ)
  refine he.weaken ?_
  have hh : ((m-j:ℕ):ℝ) ≤ m := Nat.cast_le.mpr (Nat.sub_le m j)
  linarith
include hD hS d w hv hm in
theorem controlled (hq : (m:ℝ) < c) (j : ℕ) (hj : j ≤ m) :
    JetTest.Controlled R.Z.box (D.absCoeff j) := by
  have hc := (Nat.cast_nonneg (α:=ℝ) m).trans_lt hq
  have hs := D.smooth_absolute j
  rcases hj.eq_or_lt with rfl|hj
  · rw [R.coefficient D hD,tsub_self,pow_zero,mul_one] at hs ⊢
    exact R.top_controlled d w hc hv hs
  exact JetTest.Controlled.null hs (jet_decay (time E.N) (sub_pos.mpr hq) (R.normalized d w hc hv hm D hD hS hj))
include hD hS d w hv hm in
theorem mass_zero (hq : (m:ℝ) < c) : Tendsto D.mass atTop (𝓝 0) := by
  refine D.zero_mass fun j hj => ?_
  have hc := (Nat.cast_nonneg (α:=ℝ) m).trans_lt hq
  exact rate_zero (R.normalized d w hc hv hm D hD hS (j:=j) (by omega) 0).value (time E.N) (sub_pos.mpr hq)
end Replay
end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Normalize
section -- module Hilbert16.Insertion.Plan.Close
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
variable (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state)
include d w a hb
set_option maxHeartbeats 1800000 in
theorem close_plan (hw : L.Visible C.site.w) (hm : (C.site.floor hw).Negligible C.site.mass)
    (hplan : Plan K C.lower C.C.H (C.site.floor hw)) : Nonempty (X.Result F) := by
  obtain ⟨p⟩ := hplan.terminal d w a (C.graph_core d w hb) (C.mass_core d w) C.mass
  let v := p.v
  have hx := (input_goes v).congr'
    ((v.states_eq.symm.filter_mono p.Y.box.ranges_le_nearby).comp_tendsto p.Y.box.hits)
  have hos := p.order (View.Arrives.hits v)
  let c := (m:ℝ)+1
  have hc : (m:ℝ) < c := lt_add_one _
  have hpos : 0 < c := (Nat.cast_nonneg m).trans_lt hc
  obtain ⟨q,hq,hQ⟩ := hos.run w d a hx hpos
  obtain ⟨k,hk⟩ := exists_nat_gt q
  obtain ⟨t⟩ := C.raised_contact (input_goes v)
  obtain ⟨r⟩ := exists_trials v p.s d w hb t
  have he := r.partial_place d w a hb p.regular p.inc p.motion (.of_forall fun _ => rfl) k
  obtain ⟨n,⟨P⟩,hn⟩ := (he.and (eventually_ge_atTop k)).exists
  obtain ⟨E⟩ := P.augment d w a hb p.widths
  obtain ⟨R⟩ := E.execute d w a hb p.widths (P.floor hw) hpos hq hk.le hn hQ
  let D := E.finish d w a hb p.widths R.Q R.run.path (R.run.zero p.s.dim) (P.floor hw) p.regular
  have hv : ∀ f ∈ K.algebra C.lower.chart,f ∘ v.address ∈ K.algebra p.Y.chart := fun _ h => p.signed w h
  have hrec : ∀ J : HitFloor,J.Visible (X.chart.values F) → D.Record J :=
    fun _ h => D.record (C.narrow_cost hw hm h)
  exact ⟨D.dominant d w a hrec (E.finalRatio R.Q R.run.path) E.escape.1
    (R.controlled d w hv p.suppressed D rfl rfl hc)
    (R.mass_zero d w hv p.suppressed D rfl rfl hc)⟩
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.Plan.Close
section -- module Hilbert16.Insertion.LinearBounded
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Flags
variable {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
open scoped Classical
theorem coord_form (i : Fin n) : (fun w => C.back w i) ∈ C.weights.forms := by
  have h : (fun x => x i) ∈ Submodule.span ℝ (↑C.first.nodes : Set ((Fin n → ℝ) → ℝ)) := by
    rw [C.initial.span]
    exact Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine C.node_form (f := fun x => x i) (Submodule.span_mono ?_ h)
  intro u hu
  refine mem_insert_of_mem 1 ?_
  rcases Finset.mem_union.mp hu with h|h
  · exact Finset.mem_union_left _ (C.reached.scales h)
  exact Finset.mem_union_right _ (C.reached.ordinary h)
theorem linear_form (L : (Fin n → ℝ) →L[ℝ] ℝ) : L ∘ C.back ∈ C.weights.forms := by
  have he : L ∘ C.back = ∑ i, L (Pi.single i 1) • (fun w => C.back w i) := by
    funext w
    simp only [comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have hs : C.back w = ∑ i, C.back w i • Pi.single i 1 := by
      funext j
      simp [Pi.single_apply,mul_ite]
    nth_rw 1 [hs]
    simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  rw [he]
  exact C.weights.forms.sum_mem fun i _ => C.weights.forms.smul_mem _ (coord_form C i)
theorem scalar_bounded (L : (Fin n → ℝ) →L[ℝ] ℝ) {M : ℝ} (h : ∀ᶠ i in atTop, ‖L (z (C.σ i))‖ ≤ M) :
    ∃ (A : C.box.Y →L[ℝ] ℝ) (c : ℝ), ∀ w, L (C.back w) = A w.2 + c := by
  obtain ⟨a,A,c,he⟩ := linear_form C L
  have hb : ∀ᶠ i in atTop, L (C.back (C.box.atHit i)) ∈ Icc (-M) M := by
    filter_upwards [h,C.domain] with i hi hh
    rw [C.hit,C.back_coords hh]
    exact abs_le.mp hi
  obtain ⟨y,_,σ,hs,hv⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  have ht : Tendsto (C.weights.charge a ∘ C.box.atHit ∘ σ) atTop (𝓝 (A C.box.b + c - y)) := by
    have hi := ((((A.continuous.tendsto _).comp C.box.hy).add_const c).comp hs.tendsto_atTop).sub hv
    refine hi.congr' (Eventually.of_forall fun i => ?_)
    have hh := he (C.box.atHit (σ i))
    change A _ + c - (L ∘ C.back) (C.box.atHit (σ i)) = _
    rw [hh]
    change A _ + c - (-_ + (A (C.box.y (σ i)) + c)) = C.weights.charge a (C.box.atHit (σ i))
    ring
  have hp := C.box.hits.comp hs.tendsto_atTop
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · have hh := (C.weights.charge_grows (neg_pos.mpr ha) _).comp hp
    rw [C.weights.charge_neg] at hh
    exact (not_tendsto_nhds_of_tendsto_atTop hh _ ht.neg).elim
  · exact ⟨A,c,fun w => by simpa only [comp_apply,Scales.charge_zero,Pi.zero_apply,neg_zero,zero_add] using he w⟩
  exact (not_tendsto_nhds_of_tendsto_atTop ((C.weights.charge_grows ha _).comp hp) _ ht).elim
theorem linear_bounded (L : (Fin n → ℝ) →L[ℝ] X) {M : ℝ} (h : ∀ᶠ i in atTop, ‖L (z (C.σ i))‖ ≤ M) :
    ∃ (A : C.box.Y →L[ℝ] X) (c : X), ∀ w, L (C.back w) = A w.2 + c := by
  let e : X ≃L[ℝ] (Fin (Module.finrank ℝ X) → ℝ) := (LinearEquiv.ofFinrankEq X (Fin (Module.finrank ℝ X) → ℝ) (by simp)).toContinuousLinearEquiv
  let p := fun j => (ContinuousLinearMap.proj j).comp e.toContinuousLinearMap
  have hh (j) : ∀ᶠ i in atTop, ‖((p j).comp L) (z (C.σ i))‖ ≤ ‖p j‖ * M :=
    h.mono fun i hi => ((p j).le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  choose A c ha using fun j => scalar_bounded C ((p j).comp L) (hh j)
  refine ⟨e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi A),e.symm c,fun w => ?_⟩
  apply e.injective
  rw [map_add,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,e.apply_symm_apply,e.apply_symm_apply]
  exact funext fun j => ha j w
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Insertion.LinearBounded
section -- module Hilbert16.Insertion.ReadOps
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {R : Rings}
namespace reads
variable {f g : C.box.Scalar}
theorem of_mem (h : f ∈ initialRing C) : reads C f := ⟨_,h,.rfl⟩
theorem regular (h : C.weights.Regular f) : reads C f := of_mem (regular_ring C h)
theorem member (h : f ∈ R.ring C) : reads C f R := ⟨_,h,.rfl⟩
theorem of_regular (h : C.weights.Regular f) : reads C f R := member (R.regular C h)
theorem congr (h : reads C f R) (he : f =ᶠ[atHits C] g) : reads C g R := by
  obtain ⟨u,hu,he'⟩ := h
  exact ⟨u,hu,he'.trans he⟩
theorem add (h : reads C f R) (k : reads C g R) : reads C (f+g) R := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hf⟩ := k
  exact ⟨_,(R.ring C).add_mem hu hv,he.add hf⟩
theorem mul (h : reads C f R) (k : reads C g R) : reads C (f*g) R := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hf⟩ := k
  exact ⟨_,(R.ring C).mul_mem hu hv,he.mul hf⟩
theorem sum {ι : Type} (s : Finset ι) {u : ι → C.box.Scalar} (h : ∀ i, reads C (u i) R) :
    reads C (∑ i ∈ s, u i) R := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using member (R.ring C).zero_mem
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih
end reads
namespace Reads
variable {f g : C.box.X × C.box.Y → X} {u : C.box.X × C.box.Y → Y}
omit [FiniteDimensional ℝ X] in
theorem const (c : X) : Reads C (fun _ => c) R := fun p => reads.of_regular (R := R) (C.weights.regular_const (p c))
omit [FiniteDimensional ℝ X] in
theorem congr (h : Reads C f R) (he : f =ᶠ[atHits C] g) : Reads C g R :=
  fun p => (h p).congr (he.fun_comp p)
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem linear (h : Reads C f R) (L : X →L[ℝ] Y) : Reads C (L ∘ f) R :=
  fun p => h (p.comp L)
omit [FiniteDimensional ℝ X] in
theorem add (h : Reads C f R) (k : Reads C g R) : Reads C (f+g) R :=
  fun p => ((h p).add (k p)).congr (Eventually.of_forall fun _ => (map_add p _ _).symm)
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem prod (h : Reads C f R) (k : Reads C u R) : Reads C (fun x => (f x,u x)) R := by
  refine ((h.linear (ContinuousLinearMap.inl ℝ X Y)).add (k.linear (ContinuousLinearMap.inr ℝ X Y))).congr ?_
  exact Eventually.of_forall fun _ => Prod.ext (add_zero _) (zero_add _)
omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
theorem bilin (h : Reads C f R) (k : Reads C u R) (L : X →L[ℝ] Y →L[ℝ] Z) :
    Reads C (fun x => L (f x) (u x)) R := by
  intro p
  let b := Module.finBasis ℝ X
  have he := reads.sum Finset.univ fun i => (h (b.coord i).toContinuousLinearMap).mul (k (p.comp (L (b i))))
  refine he.congr (Eventually.of_forall fun w => ?_)
  let M := p.comp ((ContinuousLinearMap.apply ℝ Z (u w)).comp L)
  simp only [Finset.sum_apply]
  change (∑ i, b.repr (f w) i • M (b i)) = M (f w)
  simp only [← map_smul,← map_sum,b.sum_repr]
omit [FiniteDimensional ℝ Y] in
theorem clm {F : C.box.X × C.box.Y → X →L[ℝ] Y} (h : ∀ v, Reads C (fun w => F w v) R) : Reads C F R := by
  intro p
  let b := Module.finBasis ℝ X
  let R := fun i => ContinuousLinearMap.smulRightL ℝ X Y (b.coord i).toContinuousLinearMap
  refine (reads.sum Finset.univ fun i => h (b i) (p.comp (R i))).congr (Eventually.of_forall fun w => ?_)
  have he : (∑ i, R i (F w (b i))) = F w := by
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    change (∑ i, b.repr v i • F w (b i)) = F w v
    simp only [← map_smul,← map_sum,b.sum_repr]
  simp only [Finset.sum_apply,comp_apply,ContinuousLinearMap.comp_apply,← map_sum,he]
end Reads
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Insertion.ReadOps
section -- module Hilbert16.Insertion.Words
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
variable {f : X → Y} {x : X}
omit [FiniteDimensional ℝ X] in
theorem analytic_directions (hf : AnalyticAt ℝ f x) (l : List X) : AnalyticAt ℝ (directions f l) x := by
  induction l with
  | nil => exact hf
  | cons v l h => exact ((ContinuousLinearMap.apply ℝ Y v).analyticAt _).comp h.fderiv
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem directions_append (f : X → Y) (l m : List X) :
    directions (directions f m) l = directions f (l ++ m) := by
  induction l with
  | nil => rfl
  | cons v l h => simp only [List.cons_append,directions,h]
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
theorem directions_linear (p : Y →L[ℝ] Z) (l : List X) (hf : AnalyticAt ℝ f x) :
    directions (p ∘ f) l x = p (directions f l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    have he : directions (p ∘ f) l =ᶠ[𝓝 x] p ∘ directions f l := hf.eventually_analyticAt.mono fun _ h => ih h
    have hd := (p.hasFDerivAt.comp x (analytic_directions hf l).differentiableAt.hasFDerivAt).fderiv
    simp only [directions,he.fderiv_eq,hd,ContinuousLinearMap.comp_apply]
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
theorem directions_pull (p : Z →L[ℝ] X) (l : List Z) {x : Z} (hf : AnalyticAt ℝ f (p x)) :
    directions (f ∘ p) l x = directions f (l.map p) (p x) := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    have he : directions (f ∘ p) l =ᶠ[𝓝 x] directions f (l.map p) ∘ p :=
      (p.continuous.continuousAt.eventually hf.eventually_analyticAt).mono fun _ h => ih h
    have hd := ((analytic_directions hf (l.map p)).differentiableAt.hasFDerivAt.comp x p.hasFDerivAt).fderiv
    simp only [directions,he.fderiv_eq,hd,ContinuousLinearMap.comp_apply,List.map_cons]
theorem directions_next (l : List X) (v : X) (hf : AnalyticAt ℝ f x) :
    directions (fderiv ℝ f) l x v = directions f (l ++ [v]) x := by
  rw [← directions_append]
  exact (directions_linear (ContinuousLinearMap.apply ℝ Y v) l hf.fderiv).symm
theorem directions_exp (l : List ℝ) (x : ℝ) : directions Real.exp l x = l.prod * Real.exp x := by
  induction l generalizing x with
  | nil => simp [directions]
  | cons v l ih =>
    have he : directions Real.exp l = fun u => l.prod * Real.exp u := funext ih
    simp only [directions,he,((Real.hasDerivAt_exp x).const_mul l.prod).hasFDerivAt.fderiv,List.prod_cons]
    change v * (l.prod * Real.exp x) = _
    ring
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Insertion.Words
section -- module Hilbert16.Insertion.ReadElementary
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {R : Rings}
variable {a : Atom}
theorem Atom.bounded_channels (q : (Fin n → ℝ) →L[ℝ] a.A.X)
    (h : ∀ᶠ i in atTop, q (z (C.σ i)) ∈ a.box) {M : ℝ} (hb : ∀ᶠ i in atTop, ‖q (z (C.σ i))‖ ≤ M)
    (l : List a.A.X) : Reads C (directions a.f l ∘ q ∘ C.back) R := by
  obtain ⟨A,c,hA⟩ := linear_bounded C q hb
  have ht : Tendsto (fun i => q (z (C.σ i))) atTop (𝓝 (A C.box.b + c)) := by
    refine (((A.continuous.tendsto _).comp C.box.hy).add_const c).congr' ?_
    filter_upwards [C.domain] with i hi
    exact (hA (C.box.atHit i)).symm.trans (congrArg q (C.back_coords hi))
  have ha := a.extension _ (isClosed_closure.mem_of_tendsto ht (h.mono fun _ hi => subset_closure hi))
  intro p
  have hv : AnalyticAt ℝ (fun y => p (directions a.f l (A y + c))) C.box.b :=
    (p.analyticAt _).comp ((analytic_directions ha l).comp (f := fun y => A y + c) ((A.analyticAt _).add analyticAt_const))
  refine (reads.of_regular (R := R) (C.weights.regular_ordinary hv)).congr (Eventually.of_forall fun x => ?_)
  exact congrArg (p ∘ directions a.f l) (hA x).symm
theorem Atom.compact_channels (h : IsCompact (closure a.box)) : a.Channels R := by
  intro n z C q hi l
  obtain ⟨M,hM⟩ := h.exists_bound_of_continuousOn (continuous_id.continuousOn)
  exact a.bounded_channels q hi (hi.mono fun _ hx => hM _ (subset_closure hx)) l
theorem Atom.exponential_channels : Atom.exponential.Channels R := by
  intro n z C q _ l p
  have he := C.weights.regular_exp (linear_form C q)
  refine (reads.of_regular (R := R) (he.smul (p l.prod))).congr (Eventually.of_forall fun x => ?_)
  change p l.prod * Real.exp (q (C.back x)) = p (directions Real.exp l (q (C.back x)))
  rw [directions_exp,mul_comm l.prod,← smul_eq_mul (Real.exp _),map_smul,smul_eq_mul,mul_comm]
theorem back_reads (C : Flagged z) : Reads C C.back R := by
  intro p
  have h (i : Fin n) := reads.of_regular (R := R) ((C.regular_coord i).smul (p (Pi.single i 1)))
  refine (reads.sum Finset.univ h).congr (Eventually.of_forall fun x => ?_)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,comp_apply]
  nth_rw 2 [← Complexify.sum_basis (C.back x)]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  congr!
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Insertion.ReadElementary
section -- module Hilbert16.Insertion.ReadJets
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {R : Rings}
variable {a b : Atom}
theorem Atom.Channels.prod (ha : a.Channels R) (hb : b.Channels R) : (a.prod b).Channels R := by
  intro n z C q hi l
  let A := ContinuousLinearMap.fst ℝ a.A.X b.A.X
  let B := ContinuousLinearMap.snd ℝ a.A.X b.A.X
  let P := ContinuousLinearMap.fst ℝ a.B.X b.B.X
  let Q := ContinuousLinearMap.snd ℝ a.B.X b.B.X
  have h₁ := ha C (A.comp q) (hi.mono fun _ h => h.1) (l.map A)
  have h₂ := hb C (B.comp q) (hi.mono fun _ h => h.2) (l.map B)
  refine (h₁.prod h₂).congr ?_
  filter_upwards [inside C q hi] with w hw
  let x := q (C.back w)
  have hx := (a.prod b).analytic x hw
  apply Prod.ext
  · exact (directions_pull A l (x := x) (a.analytic _ hw.1)).symm.trans (directions_linear P l hx)
  exact (directions_pull B l (x := x) (b.analytic _ hw.2)).symm.trans (directions_linear Q l hx)
theorem Allowed.channels {T : Set Atom} (h : Allowed T a) (ht : ∀ b ∈ T, b.Channels R) : a.Channels R := by
  induction h with
  | compact h => exact Atom.compact_channels h
  | exp => exact Atom.exponential_channels
  | transfer h => exact ht _ h
  | prod _ _ h k => exact h.prod k
variable {q : (Fin n → ℝ) →L[ℝ] a.A.X} (h : a.Channels R) (hi : ∀ᶠ i in atTop, q (z (C.σ i)) ∈ a.box)
include h hi
theorem Atom.Channels.jet {f : a.A.X → X} (hf : Jet a.f f) (l : List a.A.X) :
    Reads C (directions f l ∘ q ∘ C.back) R := by
  induction hf generalizing l with
  | base => exact h C q hi l
  | next hf ih =>
    refine Reads.clm fun v => (ih (l ++ [v])).congr ?_
    exact (inside C q hi).mono fun w hw => (directions_next l v (hf.analytic a.analytic _ hw)).symm
theorem Atom.Channels.poly {f : (Fin n → ℝ) → X} (hf : JetPoly a.f q f) : Reads C (f ∘ C.back) R := by
  induction hf with
  | leaf hj => exact h.jet hi hj []
  | const c => exact Reads.const c
  | var => exact back_reads C
  | add _ _ ha hb => exact ha.add hb
  | linear u _ ha => exact ha.linear u
  | bilin u _ _ ha hb => exact ha.bilin hb u
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Insertion.ReadJets
section -- module Hilbert16.Interior.BridgePoly
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
variable {X Y Z V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
public def Poly (a : Atom) (q : X →L[ℝ] a.A.X) (f : X → Y) : Prop :=
  ∃ F, JetPoly a.f q F ∧ EqOn F f (q ⁻¹' a.box)
namespace Poly
variable {a b : Atom} {q : X →L[ℝ] a.A.X} {f : X → Y} {g : X → Z}
theorem of_jet (h : JetPoly a.f q f) : Poly a q f := ⟨f,h,fun _ _ => rfl⟩
theorem const (c : Y) : Poly a q (fun _ => c) := of_jet (.const c)
theorem var : Poly a q id := of_jet .var
theorem leaf : Poly a q (fun x => a.f (q x)) := of_jet (.leaf .base)
theorem derivative (hf : Poly a q f) :
    ∃ d : X → X →L[ℝ] Y, Poly a q d ∧ ∀ x, q x ∈ a.box → HasFDerivAt f (d x) x := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨d,hd,hv⟩ := hF.derivative a.analytic
  refine ⟨d,of_jet hd,fun x hx => (hv _ hx).congr_of_eventuallyEq ?_⟩
  exact ((a.openBox.preimage q.continuous).eventually_mem hx).mono fun _ h' => (h h').symm
theorem pull (hf : Poly a q f) (p : V →L[ℝ] X) : Poly a (q.comp p) (fun x => f (p x)) := by
  obtain ⟨F,hF,h⟩ := hf
  exact ⟨_,hF.pull p,fun _ hx => h hx⟩
theorem linear (u : Y →L[ℝ] V) (hf : Poly a q f) : Poly a q (fun x => u (f x)) := by
  obtain ⟨F,hF,h⟩ := hf
  exact ⟨_,hF.linear u,fun _ hx => congrArg u (h hx)⟩
theorem pair (hf : Poly a q f) (hg : Poly a q g) : Poly a q (fun x => (f x,g x)) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  exact ⟨_,hF.pair hG,fun _ hx => Prod.ext (h hx) (k hx)⟩
theorem add {g : X → Y} (hf : Poly a q f) (hg : Poly a q g) : Poly a q (fun x => f x+g x) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  exact ⟨_,hF.add hG,fun _ hx => congrArg₂ (·+·) (h hx) (k hx)⟩
theorem sub {g : X → Y} (hf : Poly a q f) (hg : Poly a q g) : Poly a q (fun x => f x-g x) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  exact ⟨_,hF.sub hG,fun _ hx => congrArg₂ (·-·) (h hx) (k hx)⟩
theorem bilin (u : Y →L[ℝ] Z →L[ℝ] V) (hf : Poly a q f) (hg : Poly a q g) :
    Poly a q (fun x => u (f x) (g x)) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  exact ⟨_,hF.bilin u hG,fun _ hx => congrArg₂ (fun x y => u x y) (h hx) (k hx)⟩
theorem clmComp {f : X → Y →L[ℝ] Z} {g : X → V →L[ℝ] Y} (hf : Poly a q f) (hg : Poly a q g) :
    Poly a q (fun x => (f x).comp (g x)) := hf.bilin (ContinuousLinearMap.compL ℝ V Y Z) hg
theorem clmProd {f : X → V →L[ℝ] Y} {g : X → V →L[ℝ] Z} (hf : Poly a q f) (hg : Poly a q g) :
    Poly a q (fun x => (f x).prod (g x)) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  exact ⟨_,hF.clmProd hG,fun _ hx => congrArg₂ (fun u v => u.prod v) (h hx) (k hx)⟩
theorem left (hf : Poly a q f) (r : X →L[ℝ] b.A.X) : Poly (a.prod b) (q.prod r) f := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := project_poly (a := a) (b := a.prod b) (ContinuousLinearMap.fst ℝ _ _)
    (ContinuousLinearMap.inl ℝ _ _) (ContinuousLinearMap.fst ℝ _ _) (fun _ => rfl)
    (fun _ hx => hx.1) (fun _ _ => rfl) (q := q.prod r) hF
  exact ⟨G,hG,fun _ hx => (k hx).trans (h hx.1)⟩
theorem right (hf : Poly a q f) (r : X →L[ℝ] b.A.X) : Poly (b.prod a) (r.prod q) f := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := project_poly (a := a) (b := b.prod a) (ContinuousLinearMap.snd ℝ _ _)
    (ContinuousLinearMap.inr ℝ _ _) (ContinuousLinearMap.snd ℝ _ _) (fun _ => rfl)
    (fun _ hx => hx.2) (fun _ _ => rfl) (q := r.prod q) hF
  exact ⟨G,hG,fun _ hx => (k hx).trans (h hx.2)⟩
end Poly
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgePoly
section -- module Hilbert16.Interior.BridgeCode
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
public structure Lift (T : Set Atom) (U : Set X) (f : X → Y) where
  a : Atom
  permit : Allowed T a
  V : FiniteSpace
  R : FiniteSpace
  q : V.X →L[ℝ] a.A.X
  back : V.X →L[ℝ] X
  up : X → V.X
  inside : MapsTo (q ∘ up) U a.box
  section' : ∀ x ∈ U, back (up x) = x
  d : V.X → X →L[ℝ] V.X
  poly_d : Poly a q d
  deriv : ∀ x ∈ U, HasFDerivAt up (d (up x)) x
  r : V.X → R.X
  poly_r : Poly a q r
  zero : ∀ x ∈ U, r (up x) = 0
  unique : ∀ x ∈ U, ∀ᶠ v in 𝓝 (up x), r v = 0 → v = up (back v)
  F : V.X → Y
  poly_F : Poly a q F
  output : ∀ x ∈ U, F (up x) = f x
public def Code (T : Set Atom) (U : Set X) (f : X → Y) : Prop :=
  ∃ W : Set X, IsOpen W ∧ U ⊆ W ∧ Nonempty (Lift T W f)
variable {T S : Set Atom} {U W : Set X} {f : X → Y}
namespace Lift
variable (L : Lift T U f)
theorem differential (ho : IsOpen U) : DifferentialLift U L.up L.q L.a.f L.a.box := by
  obtain ⟨d,hd,he⟩ := L.poly_d
  exact ⟨ho,fun _ hx => L.inside hx,L.a.analytic,d,hd,fun x hx => (he (L.inside hx)).symm ▸ L.deriv _ hx⟩
theorem derivative (ho : IsOpen U) :
    ∃ g : L.V.X → X →L[ℝ] Y, Poly L.a L.q g ∧ ∀ x ∈ U, HasFDerivAt f (g (L.up x)) x := by
  obtain ⟨d,hd,he⟩ := L.poly_F.derivative
  refine ⟨_,hd.clmComp L.poly_d,fun x hx => ((he _ (L.inside hx)).comp _ (L.deriv x hx)).congr_of_eventuallyEq ?_⟩
  exact (ho.eventually_mem hx).mono fun _ hy => (L.output _ hy).symm
public def restrict (h : W ⊆ U) : Lift T W f :=
  {L with
    inside := fun _ hx => L.inside (h hx)
    section' := fun _ hx => L.section' _ (h hx)
    deriv := fun _ hx => L.deriv _ (h hx)
    zero := fun _ hx => L.zero _ (h hx)
    unique := fun _ hx => L.unique _ (h hx)
    output := fun _ hx => L.output _ (h hx) }
end Lift
namespace Code
theorem mono (h : Code T U f) (k : W ⊆ U) : Code T W f := by
  obtain ⟨V,hV,he,L⟩ := h
  exact ⟨V,hV,k.trans he,L⟩
theorem widen (h : Code T U f) (k : T ⊆ S) : Code S U f := by
  obtain ⟨V,hV,he,⟨L⟩⟩ := h
  exact ⟨V,hV,he,⟨{L with permit := L.permit.mono k}⟩⟩
theorem lift (h : Code T U f) : Nonempty (Lift T U f) := by
  obtain ⟨_,_,he,⟨L⟩⟩ := h
  exact ⟨L.restrict he⟩
theorem congr (h : Code T U f) (ho : IsOpen U) {g : X → Y} (he : EqOn f g U) : Code T U g := by
  obtain ⟨L⟩ := h.lift
  exact ⟨U,ho,Subset.rfl,⟨{L with output := fun _ hx => (L.output _ hx).trans (he hx)}⟩⟩
theorem diff (h : Code T U f) : Code T U (fderiv ℝ f) := by
  obtain ⟨V,hV,he,⟨L⟩⟩ := h
  obtain ⟨F,hF,hd⟩ := L.derivative hV
  exact ⟨V,hV,he,⟨{L with F := F,poly_F := hF,output := fun _ hx => (hd _ hx).fderiv.symm}⟩⟩
theorem plain {a : Atom} (ha : Allowed T a) {q : X →L[ℝ] a.A.X}
    (hf : Poly a q f) (hU : MapsTo q U a.box) : Code T U f := by
  refine ⟨_,a.openBox.preimage q.continuous,hU,⟨⟨a,ha,space X,space ℝ,q,ContinuousLinearMap.id ℝ X,id,
    fun _ h => h,fun _ _ => rfl,fun _ => ContinuousLinearMap.id ℝ X,.const _,fun x _ => hasFDerivAt_id x,
    fun _ => 0,.const _,fun _ _ => rfl,fun _ _ => .of_forall fun _ _ => rfl,f,hf,fun _ _ => rfl⟩⟩⟩
theorem atom {a : Atom} (ha : Allowed T a) : Code T a.box a.f :=
  plain ha (q := ContinuousLinearMap.id ℝ a.A.X) .leaf fun _ h => h
theorem polynomial (h : Poly Atom.exponential (0 : X →L[ℝ] ℝ) f) : Code T U f :=
  plain .exp h (fun _ _ => mem_univ _)
theorem var : Code T U id := polynomial .var
theorem const (c : Y) : Code T U (fun _ => c) := polynomial (.const c)
theorem linear (u : X →L[ℝ] Y) : Code T U u := polynomial (.linear u .var)
theorem compact (ho : IsOpen U) (hk : IsCompact (closure U)) (ha : AnalyticOnNhd ℝ f (closure U)) :
    Code T U f := atom (a := ⟨space X,space Y,U,ho,f,ha⟩) (.compact hk)
end Code
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeCode
section -- module Hilbert16.Interior.BridgeRelease
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
variable {X Y Z Ω : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  {T : Set Atom} {U : Set X} {f : X → Y} {g : Ω → Z}
  (L : Lift T U f) {p : Ω →L[ℝ] X}
namespace Lift
public abbrev E (Ω : Type) := Ω × L.V.X
public abbrev N (Z : Type) := Z × L.R.X × X
public def args : L.E Ω →L[ℝ] L.a.A.X := L.q.comp (ContinuousLinearMap.snd ℝ _ _)
public def graph (p : Ω →L[ℝ] X) (z : Ω) : L.E Ω := (z,L.up (p z))
theorem release (ho : IsOpen U) (hg : JetPoly f p g) :
    ∃ H : L.E Ω → L.N Z, JetPoly L.a.f L.args H ∧
      (∀ z, p z ∈ U → H (L.graph p z) = (g z,0,0)) ∧
      ∀ z, p z ∈ U → ∀ᶠ w in 𝓝 (L.graph p z), H w = 0 → g w.1 = 0 ∧ w = L.graph p w.1 := by
  obtain ⟨F,hF,hf⟩ := L.poly_F
  obtain ⟨K,hK,hk⟩ := (L.differential ho).release hF (fun _ hx => (hf (L.inside hx)).trans (L.output _ hx)) hg
  let i := ContinuousLinearMap.fst ℝ Ω L.V.X
  let j := ContinuousLinearMap.snd ℝ Ω L.V.X
  obtain ⟨R,hR,hr⟩ := L.poly_r.pull j
  have ha : JetPoly L.a.f L.args (fun w => L.back (j w)-p (i w)) :=
    (JetPoly.linear (L.back.comp j) .var).sub (JetPoly.linear (p.comp i) .var)
  let H : L.E Ω → L.N Z := fun w => (K w,R w,L.back (j w)-p (i w))
  have he (z : Ω) (hz : p z ∈ U) : H (L.graph p z) = (g z,0,0) :=
    Prod.ext (hk _ hz) (Prod.ext ((hr (L.inside hz)).trans (L.zero _ hz)) (sub_eq_zero.mpr (L.section' _ hz)))
  refine ⟨H,hK.pair (hR.pair ha),he,fun z hz => ?_⟩
  have ht : ∀ᶠ w in 𝓝 (L.graph p z), L.args w ∈ L.a.box :=
    L.args.continuous.continuousAt.eventually (L.a.openBox.mem_nhds (L.inside hz))
  have hu : ∀ᶠ w in 𝓝 (L.graph p z), p w.1 ∈ U := (p.comp i).continuous.continuousAt.eventually (ho.mem_nhds hz)
  filter_upwards [ht,hu,j.continuous.continuousAt.eventually (L.unique _ hz)] with w ht hu hM h
  have h₁ : R w = 0 := congrArg (fun x => x.2.1) h
  have h₂ : L.back (j w) = p w.1 := sub_eq_zero.mp (congrArg (fun x => x.2.2) h)
  have hw : w = L.graph p w.1 := Prod.ext rfl ((hM ((hr ht).symm.trans h₁)).trans (congrArg L.up h₂))
  rw [hw,he _ hu] at h
  exact ⟨congrArg Prod.fst h,hw⟩
end Lift
theorem Atom.extends_sequence (a : Atom) {s : ℕ → a.A.X} {v : a.A.X} (h : ∀ i, s i ∈ a.box)
    (hv : Tendsto s atTop (𝓝 v)) : ExtendsAt a.f a.box v :=
  ⟨a.f,a.extension _ (mem_closure_of_tendsto hv (.of_forall h)),.of_forall fun _ _ => rfl⟩
/-- Every independent argument belongs to the given atomic list.
The equations themselves are polynomials in jets. -/
public structure Tested (T : Set Atom) (g : Ω → Z) (z : ℕ → Ω) where
  a : Atom
  permit : Allowed T a
  V : FiniteSpace
  W : FiniteSpace
  test : Continuation.Enlargement g z V.X W.X a.A.X a.B.X W.X
  inside : ∀ i, test.args (test.points i) ∈ a.box
  equations : JetPoly a.f test.args test.eqn
include L in
theorem Lift.tested (ho : IsOpen U) {W : Set Ω} (hw : IsOpen W)
    (hm : MapsTo p W U) (hg : RationalJet f p W g) (z : ℕ → Ω) (hz : ∀ i, z i ∈ W ∧ g (z i) = 0) :
    Nonempty (Tested T g z) := by
  obtain ⟨F,hF,he⟩ := hg.clear
  obtain ⟨H,hH,hK,hL⟩ := L.release ho hF
  let x := L.graph p ∘ z
  have hi (i) : L.args (x i) ∈ L.a.box := L.inside (hm (hz i).1)
  let D : Continuation.Enlargement g z (L.E Ω) (L.N Z) L.a.A.X L.a.B.X (L.N Z) := {
    subseq := id
    increasing := strictMono_id
    points := x
    proj := Prod.fst
    continuous _ := continuousAt_fst
    projects _ := rfl
    domain := L.args ⁻¹' L.a.box
    isOpen := L.a.openBox.preimage L.args.continuous
    eqn := H
    member := hi
    solves := fun i => by
      change H (L.graph p (z i)) = 0
      rw [hK _ (hm (hz i).1),(he _ (hz i).1).mp (hz i).2]
      rfl
    germ := fun i => by
      have hv : ∀ᶠ w in 𝓝 (x i), w.1 ∈ W := continuousAt_fst.eventually (hw.mem_nhds (hz i).1)
      filter_upwards [hL _ (hm (hz i).1),hv] with w h hv he'
      obtain ⟨h₁,h₂⟩ := h he'
      exact ⟨(he _ hv).mpr h₁,fun h => h₂.trans (congrArg (L.graph p) h)⟩
    args := L.args
    box := L.a.box
    openBox := L.a.openBox
    inBox := fun _ h => h
    leaves := L.a.f
    initial := H
    jets := hH.rational
    formula := .stop (JetPoly.leaf .base).rational
    extensions := fun φ _ _ h => L.a.extends_sequence (fun i => hi (φ i)) h }
  exact ⟨⟨L.a,L.permit,space (L.E Ω),space (L.N Z),D,hi,hH⟩⟩
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeRelease
section -- module Hilbert16.Interior.BridgeElimination
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination
variable {P X Y V W Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {T : Set Atom} {D : Datum P X Y} {G : Datum V W Z}
theorem Code.tested (h : Code T D.dom.U D.basic) (hd : D.Derived G) (z : ℕ → V × W)
    (hz : ∀ i, z i ∈ G.dom.U ∧ G.f (z i) = 0) : Nonempty (Tested T G.f z) := by
  obtain ⟨L⟩ := h.lift
  obtain ⟨q,_,_,hG⟩ := D.presentation_basic.derived hd
  exact L.tested D.dom.isOpen G.dom.isOpen hG.maps hG.eqn z hz
public def Atom.Ready (a : Atom) : Prop :=
  ∀ (n : ℕ) (q : (Fin n → ℝ) →L[ℝ] a.A.X) (f : (Fin n → ℝ) → ℝ), JetPoly a.f q f →
    ∀ z : ℕ → Fin n → ℝ, (∀ i, q (z i) ∈ a.box ∧ f (z i) = 0) →
      Tendsto (fun i => ‖q (z i)‖) atTop atTop →
      ∀ H : Flagged z, ∃ (σ : ℕ → ℕ) (hs : StrictMono σ) (g : H.box.Scalar),
        Treatable (H.box.sub σ hs) g ∧ (H.box.sub σ hs).SameZeros (f ∘ H.back) g
public def Tests (T : Set Atom) := ∀ a, Allowed T a → a.Ready
omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
theorem Tested.eliminate {f : X → Y} {z : ℕ → X} (A : Tested T f z) (h : Tests T) :
    A.test.AdmitsElimination := by
  intro ht
  let L := A.test
  let n := Module.finrank ℝ A.V.X
  let e : (Fin n → ℝ) ≃L[ℝ] A.V.X := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let q := L.args.comp e.toContinuousLinearMap
  let g := Domain.quad ∘ L.eqn ∘ e
  let x := e.symm ∘ L.points
  have hf : JetPoly A.a.f q g := A.equations.quad.pull e.toContinuousLinearMap
  have hx (i) : q (x i) ∈ A.a.box ∧ g (x i) = 0 := by
    change L.args (e (e.symm _)) ∈ _ ∧ Domain.quad (L.eqn (e (e.symm _))) = 0
    rw [e.apply_symm_apply,L.solves]
    exact ⟨A.inside i,by simp [Domain.quad]⟩
  have he : Tendsto (fun i => ‖q (x i)‖) atTop atTop := by
    change Tendsto (fun i => ‖L.args (e (e.symm (L.points i)))‖) atTop atTop
    simpa using ht
  exact ⟨n,e,h _ A.permit n q g hf x hx he⟩
theorem Code.eliminable (h : Code T D.dom.U D.basic) (ht : Tests T) : Continuation.Eliminable D := by
  intro P Q R _ _ _ _ _ _ _ _ _ G hd z _ hz
  obtain ⟨A⟩ := h.tested hd z hz
  exact ⟨A.V.X,A.W.X,A.a.A.X,A.a.B.X,A.W.X,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,A.test,A.eliminate ht⟩
theorem Code.hereditary (h : Code T D.dom.U D.basic) (ht : Tests T) : D.HF :=
  Continuation.Eliminable.hereditary (h.eliminable ht)
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeElimination
section -- module Hilbert16.Insertion.ApplyChannels
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination
variable {K : GraphRules} {B : Chart} {F : B.Scalar}
theorem Signed.treatable (h : K.Signed B F) (W : K.WidthRules) (U : K.Parameters) (V : K.Recursive) :
    ∃ g : B.Scalar, Treatable B.box g ∧ B.box.SameZeros F g := by
  have hc := constructions W U V
  rcases h.order with he|⟨⟨T⟩⟩
  · have ht : Tendsto F B.box.ranges (𝓝 0) :=
      tendsto_const_nhds.congr' (he.symm.filter_mono B.box.ranges_le_nearby)
    exact ⟨F,hc.treatable (B := B) ⟨h,Box.bounded_of_limit ht⟩,
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => Iff.rfl⟩
  exact ⟨_,hc.treatable (B := B) ⟨h.normalize T.order,Box.bounded_of_limit T.limit.self_of_nhds⟩,B.W.same _ _⟩
end Hilbert16.Insertion.GraphRules
namespace Hilbert16.Interior.Bridge
open Elimination Insertion
public def InitialElimination (R : Rings := physicalRings) : Prop := ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z) (g : C.box.Scalar), g ∈ R.ring C →
  ∃ (σ : ℕ → ℕ) (hs : StrictMono σ) (f : C.box.Scalar), Treatable (C.box.sub σ hs) f ∧ (C.box.sub σ hs).SameZeros g f
variable {R : Rings}
theorem initial_of_rules (K : GraphRules) (W : K.WidthRules) (U : K.Parameters) (V : K.Recursive)
    (h : ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z), K.good (baseGraph C) ∧
      R.ring C ≤ K.algebra (baseGraph C).chart) : InitialElimination R := by
  intro n z C g hg
  obtain ⟨ha,hb⟩ := h C
  obtain ⟨f,hf,he⟩ := (GraphRules.Signed.intro (baseGraph C) ha (hb hg)).treatable W U V
  exact ⟨id,strictMono_id,f,hf,he⟩
theorem Atom.Channels.ready {a : Atom} (h : a.Channels R) (hu : InitialElimination R) : a.Ready := by
  intro n q f hf z hi _ C
  have ht := h.poly (C := C) (Eventually.of_forall fun i => (hi (C.σ i)).1) hf
  obtain ⟨g,hg,he⟩ := ht (ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨σ,hs,k,hk,he'⟩ := hu C g hg
  refine ⟨σ,hs,k,hk,?_⟩
  filter_upwards [hs.tendsto_atTop.eventually (eventually_bind.mp he),he'] with i hi hi'
  filter_upwards [hi,hi'] with w hw hw'
  change g w = f (C.back w) at hw
  change f (C.back w) = 0 ↔ k w = 0
  rwa [← hw]
theorem tests_of_channels {T : Set Atom} (h : ∀ a ∈ T, a.Channels R) (hu : InitialElimination R) : Tests T :=
  fun _ ha => Atom.Channels.ready (ha.channels h) hu
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Insertion.ApplyChannels
section -- module Hilbert16.Insertion.ProgramSteps
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box
variable (K : GraphRules)
public structure Feedback : Prop where
  bounded : ∀ {X : Vertex K} {F A m} (S : X.Centre F A m) (I : S.Image),
    (∃ L : HitFloor, L.Visible S.site.mass) → Nonempty I.lift.BoundedLift → Nonempty S.Scale
  escape : ∀ {X : Vertex K} {F A m} (S : X.Centre F A m) (I : S.Image) (L : HitFloor) (hw : L.Visible S.site.w),
    (S.site.floor hw).Visible S.site.mass → I.lift.Escapes → Nonempty (X.Result F)
  realize : ∀ {X : Vertex K} {F A m} (S : X.Centre F A m) (L : HitFloor) (hw : L.Visible S.site.w),
    (S.site.floor hw).Negligible S.site.mass → Plan K S.lower S.C.H (S.site.floor hw) → Nonempty (X.Result F)
variable {K} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
  {S : X.Centre F A m} {L : HitFloor}
theorem Centre.Scale.ends (T : S.Scale) (hm : L.Visible S.site.mass)
    (ht : T.Y.Ends T.R.field (T.data.next L)) : X.Ends F L :=
  ⟨fun hv => ⟨T.extend (ht.1 (T.data.visible hv)).some⟩,
    fun hn => .rescale S T hm (ht.2 (T.data.negligible hn hm))⟩
theorem Feedback.positioned (H : Feedback K) (hp : S.site.Position L)
    (lower : ∀ δ, S.lower.Ends S.C.H δ)
    (smaller : ∀ T : S.Scale, T.Y.Ends T.R.field (T.data.next L)) : X.Ends F L := by
  cases hp with
  | coarse hw hm =>
    exact ⟨fun hv => (hv.not_negligible (S.site.coarse_negligible hw hm)).elim,
      fun _ => .coarse S hw hm ((lower L).2 hm)⟩
  | narrow hw hm =>
    exact ⟨fun _ => H.realize S L hw hm ((lower (S.site.floor hw)).2 hm),
      fun hn => ((S.site.narrow_visible hw hm).not_negligible hn).elim⟩
  | wide hm control =>
    obtain ⟨I⟩ := S.image ⟨L,hm⟩ ((lower L).1 hm).some
    rcases I.lift.alternatives with hb | ht
    · obtain ⟨T⟩ := H.bounded S I ⟨L,hm⟩ hb
      exact T.ends hm (smaller T)
    rcases control with hw | ⟨hw,hh⟩
    · exact ((ht.height_visible hm).not_negligible (hw.pull I.lift.inc.tendsto_atTop)).elim
    exact ⟨fun _ => H.escape S I L hw hh ht,fun hn =>
      ((ht.field_visible hm).not_negligible (hn.pull I.lift.inc.tendsto_atTop)).elim⟩
theorem regular (W : K.WidthRules) (hf : F ∈ K.algebra X.chart) {g : X.box.Y → ℝ}
    (hl : X.box.Limits F g) (ho : A.Order g 1) (hz : g X.box.b = 0) : X.Ends F L := by
  have ht : Tendsto F X.box.ranges (𝓝 0) := hz ▸ hl.values
  refine ⟨fun hv => simple W hf hl ho hv.nonzero ht,fun hh => ?_⟩
  obtain ⟨C⟩ := ho.simple hl
  exact .simple hf A C (ZeroGraph.root C ht (ho.data hl).1 (A.vertical_limit hl 1)) hh
theorem ends_first (H : X.chart.W.First F) (ha : 0 ≤ H.order)
    (hn : X.chart.W.normalize H.order F ∈ K.algebra X.chart)
    (he : L.Visible (X.chart.values (X.chart.W.monomial H.order)) ∨
      L.Negligible (X.chart.values (X.chart.W.monomial H.order)))
    (h : X.Ends (X.chart.W.normalize H.order F) L) : X.Ends F L := by
  let a := X.chart.W.monomial H.order
  let G := X.chart.W.normalize H.order F
  have heq : ∀ᶠ i in atTop, X.chart.values F i = X.chart.values a i * X.chart.values G i :=
    Eventually.of_forall fun _ => (mul_div_cancel₀ _ (X.chart.W.pos _ _).ne').symm
  refine ⟨fun hv => ?_,fun hh => ?_⟩
  · exact ⟨Result.normalize H ha (h.1 (hv.factor (Records.monomial_moderate ha L) heq)).some⟩
  rcases he with he | he
  · exact .divide H ha he (h.2 (hh.factor he heq))
  exact .small H hn he
end Hilbert16.Insertion.Vertex
end
end -- module Hilbert16.Insertion.ProgramSteps
section -- module Hilbert16.Insertion.ProgramModes
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box
variable {K : GraphRules} (W : K.WidthRules) (V : Feedback K)
  {X : Vertex K} {F : X.box.Scalar} {L : HitFloor}
include W V
theorem modes (hf : F ∈ K.algebra X.chart) (hb : X.box.BoundedValues F) : X.Ends F L := by
  suffices H : ∀ (n : ℕ) (D : Vertex K), D.box.dim ≤ n → ∀ G, G ∈ K.algebra D.chart →
      D.box.BoundedValues G → ∀ δ, D.Ends G δ from H X.box.dim X le_rfl F hf hb L
  intro n
  induction n using Nat.strong_induction_on with
  | h n lower =>
    have H : ∀ (m : ℕ) (D : Vertex K), D.box.dim ≤ n → ∀ (G : D.box.Scalar) (g : D.box.Y → ℝ)
        (A : D.box.Axis), G ∈ K.algebra D.chart → D.box.Limits G g → A.Order g m → ∀ δ, D.Ends G δ := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m smaller =>
        intro D hD G g A hn hl ho δ
        by_cases hz : g D.box.b = 0
        swap
        · exact ends_stable (stable_of_limit hl.values hz)
        have hpos := ho.positive hl hz
        by_cases hu : m = 1
        · subst m
          exact regular W hn hl ho hz
        obtain ⟨S⟩ := D.has_centre G A m hn (ho.contacts hl (by omega))
        obtain ⟨σ,hs,hp⟩ := S.site.position δ
        let T := S.sub σ hs
        apply Ends.of_sub (σ := σ) (hs := hs)
        refine V.positioned (S := T) hp ?_ ?_
        · have ht : T.lower.box.dim < n := by
            change A.rest.dim < n
            have := A.dim
            omega
          exact lower _ ht T.lower le_rfl _ T.mass (bounded_of_limit T.C.mass_limit)
        intro R
        obtain ⟨u,k,hk,he,hk'⟩ := R.data.smaller
        exact smaller k hk R.Y (R.range.dim.trans hD) _ u R.E R.normal he hk' _
    intro D hD G he hb δ
    rcases K.order D.graph D.good he with hi | ⟨⟨U⟩⟩
    · exact ends_identical he hi
    obtain ⟨σ,hs,hq⟩ := δ.classify (D.chart.values (D.chart.W.monomial U.order))
    let E := D.sub σ hs
    let R : E.chart.W.First G := Language.reindex (B := D.chart) U σ hs
    let J := E.chart.W.normalize R.order G
    have hn : J ∈ K.algebra E.chart :=
      (((GraphRules.Signed.intro D.graph D.good he).normalize U.order).sub σ hs).mem
    have ht : E.box.Limits J R.coeff :=
      (GraphRules.Signed.intro E.graph E.good hn).differentiated.limits R.analytic R.limit
    apply Ends.of_sub (σ := σ) (hs := hs)
    refine ends_first (X := E) R (U.nonneg hb) hn hq ?_
    by_cases hz : R.coeff E.box.b = 0
    · obtain ⟨A,m,ho⟩ := ht.direction_of_zero R.nonzero hz
      exact H m E hD J _ _ hn ht ho _
    exact ends_stable (stable_of_limit ht.values hz)
theorem transverse {A : X.box.Axis} {m : ℕ} (S : X.Centre F A m)
    (ht : Axis.Transverse S.C) : Nonempty S.Scale := by
  obtain ⟨T⟩ := (modes W V (X := S.lower) S.mass (bounded_of_limit S.C.mass_limit)).1 ht.visible
  obtain ⟨I⟩ := S.image ⟨_,ht.visible⟩ T
  exact V.bounded S I ⟨_,ht.visible⟩ (I.lift.boundedLift ht)
end Hilbert16.Insertion.Vertex
end
end -- module Hilbert16.Insertion.ProgramModes
section -- module Hilbert16.Insertion.ProgramExact
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box
variable (K : GraphRules)
public def based (B : Box) (F : B.Scalar) :=
  ∃ (α : Type) (D : System α) (G : StateGraph D B), K.good G ∧ F ∈ K.algebra G.chart
variable {K} (W : K.WidthRules) (V : Feedback K)
public def calculus : Calculus where
  eligible := based K
  normalized := based K
  first := by
    rintro B F ⟨α,D,G,hg,hf⟩
    rcases K.order G hg hf with hi|⟨⟨T⟩⟩
    · exact ⟨id,strictMono_id,Or.inl (identical_of_nearby hi)⟩
    have hn := (GraphRules.Signed.intro G hg hf).normalize T.order
    exact ⟨id,strictMono_id,Or.inr ⟨_,_,⟨α,D,G,hg,hn.mem⟩,G.W.same _ _,
      hn.differentiated.limits T.analytic T.limit,T.nonzero⟩⟩
  operations := by
    rintro B F ⟨α,D,G,hg,hf⟩ g A m _ _ _ he
    obtain ⟨S⟩ := (of hg).has_centre F A m hf he
    refine ⟨S.C,?_,?_⟩
    · intro σ hs _
      let J := S.sub σ hs
      exact ⟨α,D,J.H,J.good,(K.restrict Conditioned.records _ J.placed).1.mem⟩
    intro ht
    obtain ⟨T⟩ := transverse W V S ht
    obtain ⟨u,hu,hl⟩ := T.data.expanded.bounded T.bounded
    exact ⟨T.Y.box,T.E,T.R.field,u,T.range.dim,⟨_,_,T.Y.graph,T.Y.good,T.normal⟩,
      ⟨T.R.lift⟩,hl,⟨T.reference.comparison hu⟩⟩
include W V in
theorem exact (X : Vertex K) {F : X.box.Scalar} (hf : F ∈ K.algebra X.chart) : ¬ X.box.Isolated F :=
  (calculus W V).exact X.box F ⟨_,_,X.graph,X.good,hf⟩
end Hilbert16.Insertion.Vertex
namespace Hilbert16.Interior.Bridge
open Elimination Insertion
theorem initial_of_programs {R : Rings} (K : GraphRules) (W : K.WidthRules) (V : Vertex.Feedback K)
    (h : ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z), K.good (baseGraph C) ∧
      R.ring C ≤ K.algebra (baseGraph C).chart) : InitialElimination R := by
  intro n z C g hg
  obtain ⟨ha,hb⟩ := h C
  exact ⟨id,strictMono_id,g,Or.inr ⟨Vertex.calculus W V,_,_,baseGraph C,ha,hb hg⟩,
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Iff.rfl⟩
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Insertion.ProgramExact
section -- module Hilbert16.Insertion.Nonunit
noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Elimination.Site
open Box Flags
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)
public def size (a : Exponent S.n) := S.W.monomial (Scales.fraction a (2*m.factorial)) ∘ A.rest.atHit
public def slow (a : Exponent S.n) := Tendsto (fun i => |S.size a i / S.w i|) atTop atTop
end Hilbert16.Elimination.Site
namespace Hilbert16.Insertion.GraphRules.WidthRules
open Elimination Box Flags
variable {K : GraphRules} (W : K.WidthRules)
  {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)
include W
set_option maxHeartbeats 800000 in
theorem nonunit_limit (hs : K.Placed S) {L : HitFloor} (hw : L.Visible S.w)
    (T : S.W.First S.C.H) (hz : T.coeff A.rest.b = 0) {u : ℝ}
    (ht : Tendsto (fun i => S.size T.order i / S.w i) atTop (𝓝 u)) :
    Nonempty (K.conditioned.Promotion S) := by
  have hr : Tendsto (S.size T.order) atTop (𝓝 0) := by
    have he := ht.mul (Axis.w_limit S.C)
    rw [mul_zero] at he
    exact he.congr' (hw.nonzero.mono fun _ hi => div_mul_cancel₀ _ hi)
  have hp : 0 < Scales.fraction T.order (2*m.factorial) := by
    rcases lt_trichotomy (Scales.fraction T.order (2*m.factorial)) 0 with h|h|h
    · exact (not_tendsto_nhds_of_tendsto_atTop ((S.W.large h _).comp A.rest.hits) _ hr).elim
    · rw [Site.size,h,S.W.one] at hr
      exact (one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℝ))) hr)).elim
    exact h
  cases hs with
  | @intro α D B G hg F hf A m C H hh hc he hT =>
    let S : Site G.chart F A m := ⟨C,_,H.W⟩
    obtain ⟨P,V,_,hV⟩ := promote C W hg hf (L := S.floor hw) .rfl
    have hv : L.Visible (G.chart.values (pivot C)) :=
      hw.congr (Eventually.of_forall fun i => (read_pivot C i).symm)
    refine GraphSolution.promotion (S := S) V W hg hf ?_ (hV.2 L hv).2
    let J := (P.axis A).rest
    let a := Scales.fraction T.order (2*m.factorial)
    have h₁ : Tendsto (fun i => G.W.monomial a (StateGraph.embed C (A.rest.atHit (P.σ i))) /
        A.w F m (P.σ i)) atTop (𝓝 u) := by
      refine (ht.comp P.inc.tendsto_atTop).congr' ?_
      filter_upwards [(A.rest.hits.comp P.inc.tendsto_atTop).eventually (StateGraph.aligned C he a)] with i hi
      exact congrArg (· / A.w F m (P.σ i)) hi
    have hb := W.slope (Signed.intro G hg (K.jet G hg hf (m-1) A.dir))
      (Box.bounded_of_limit (A.root_contact C).base)
    have hu := GraphSolution.finite_ratio C V (W.tame G hg) hb hp h₁
    have h₂ : Tendsto (fun z => C.H z / G.W.monomial T.order (StateGraph.embed C z)) A.rest.ranges (𝓝 0) := by
      rw [← hz]
      refine T.limit.self_of_nhds.congr' ?_
      filter_upwards [StateGraph.aligned C he T.order] with z hh
      exact congrArg (C.H z / ·) hh
    have hx := (h₂.comp ((P.lower_goes A).comp (J.slice_limit J.b))).mul (hu.pow (2*m.factorial))
    rw [zero_mul] at hx
    refine hx.congr' (Eventually.of_forall fun t => ?_)
    dsimp only [comp_apply]
    rw [div_pow,fraction_power _ _ (by positivity : 0 < 2*m.factorial),
      ← mul_div_assoc,div_mul_cancel₀ _ (G.W.pos _ _).ne']
theorem nonunit (hs : K.Placed S) {L : HitFloor} (hw : L.Visible S.w)
    (T : S.W.First S.C.H) (hz : T.coeff A.rest.b = 0) (ht : ¬ S.slow T.order) :
    Nonempty (K.conditioned.Promotion S) := by
  rw [Site.slow,tendsto_atTop] at ht
  obtain ⟨M,hm⟩ := not_forall.mp ht
  have he : ∃ᶠ i in atTop, S.size T.order i / S.w i ∈ Icc (-M) M :=
    (not_eventually.mp hm).mono fun _ hi => abs_le.mp (lt_of_not_ge hi).le
  obtain ⟨u,_,σ,hσ,hu⟩ := isCompact_Icc.tendsto_subseq' he
  let U := S.sub σ hσ
  let R : U.W.First U.C.H := ⟨T.order,T.coeff,T.analytic,T.nonzero,T.limit⟩
  obtain ⟨V⟩ := W.nonunit_limit U (hs.sub _ _) (hw.pull hσ.tendsto_atTop) R hz hu
  exact V.of_sub
end Hilbert16.Insertion.GraphRules.WidthRules
end
end -- module Hilbert16.Insertion.Nonunit
section -- module Hilbert16.Insertion.ProgramPromote
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
  (S : X.Centre F A m) (W : K.WidthRules) {L : HitFloor}
theorem pivot_slope (W : K.WidthRules) : BoundedSlope X.box.ranges (pivot S.C) :=
  W.slope (.intro X.graph X.good (K.jet X.graph X.good S.field (m-1) A.dir)) (bounded_of_limit (A.root_contact S.C).base)
include W
theorem insert_height (hw : L.Visible S.site.w) :
    ∃ (P : GraphLift X.graph (clock (S.site.floor hw))) (V : GraphSolution P A (pivot S.C)),
      K.good V.H ∧ K.Section P.graph V.H V.C ∧ K.Pull X.chart V.H.chart V.change := by
  have ht := A.root_contact S.C
  obtain ⟨c,hc,hd⟩ := ht.simple
  have hd' := hd.comp A.put_limit
  rw [A.jets] at hd'
  have hp := K.jet X.graph X.good S.field (m-1) A.dir
  have hl : (S.site.floor hw).r =ᶠ[atTop] fun i => |pivot S.C (X.box.atHit i)| :=
    Eventually.of_forall fun i => congrArg abs (read_pivot S.C i).symm
  obtain ⟨P,ε,hε,hs⟩ := X.graph.select (pivot S.C ∘ X.box.atHit) _ hl
  obtain ⟨V,hg,hk,hp⟩ := W.solution_full X.good hp P ht.base hc hd' hε hs
  exact ⟨P,V,hg,hk,hp⟩
set_option maxHeartbeats 700000 in
theorem dominant {P : GraphLift X.graph (clock L)} (V : GraphSolution P A (pivot S.C))
    (hg : K.good V.H) (ht : K.Section P.graph V.H V.C) (hp : K.Pull X.chart V.H.chart V.change)
    (hm : GraphSolution.Dominates (S := S.site) V) : Nonempty (X.Result F) := by
  have ha := W.tame X.graph X.good
  have hb := S.pivot_slope W
  have he := GraphSolution.same_change S.C V
  have hr := GraphSolution.range S.C V
  have hu : V.H.chart.Monomial (F ∘ (GraphSolution.calibrated S.C V).project) :=
    Axis.Calibrated.promoted (S := V.H.chart) (R' := GraphSolution.calibrated S.C V) hr V.monomial one_ne_zero (GraphSolution.transverse S.C V) hm
  have hv {U : HitFloor} (hw : U.Visible (X.chart.values F)) :=
    GraphSolution.height_cost (S := S.site) V hm hw
  refine ⟨of hg,V.change,⟨V.compatible,fun U hw => ⟨?_,hp⟩⟩,?_,?_⟩
  · exact ⟨P.solved_rank A,V.goes,⟨P.fst,fun _ => rfl⟩,V.analytic,V.forward ha hb,
      V.controls ha hb (P.axis A).rest.hits (hv hw)⟩
  · exact hu.congr ((((P.axis A).rest.slice_limit _).eventually
      (he.filter_mono (P.axis A).rest.ranges_le_nearby)).mono fun _ h => congrArg F h)
  intro U hw
  have hf : Calculated X.chart U {F} F := .input rfl
  have h := V.program W X.good hg ht {F} (hf.pivot S.C (K.analytic _ X.good S.field))
    (V.width_visible (X := X) (hv hw))
  exact h.restrict (empty_subset _)
theorem direct (hw : L.Visible S.site.w) (ht : S.site.Direct) : Nonempty (X.Result F) := by
  obtain ⟨P,V,hg,hs,hp⟩ := S.insert_height W hw
  refine S.dominant W V hg hs hp ?_
  rcases ht with hi | ⟨a,c,ha,hr,hh⟩
  · exact GraphSolution.identical V hi
  refine GraphSolution.principal (S := S.site) V (W.tame X.graph X.good) (S.pivot_slope W) ha (c := c) ?_ ?_
  · refine hr.congr' ?_
    filter_upwards [StateGraph.aligned S.C S.agree a] with z hz
    exact congrArg (S.C.H z / ·) hz
  refine hh.congr' ?_
  filter_upwards [A.rest.hits.eventually (StateGraph.aligned S.C S.agree a)] with i hi
  exact congrArg (· / A.w F m i ^ (2*m.factorial)) hi
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.ProgramPromote
section -- module Hilbert16.Insertion.ProgramNonunit
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
  (S : X.Centre F A m) (W : K.WidthRules) {L : HitFloor}
include W
set_option maxHeartbeats 700000 in
theorem finite_ratio (hw : L.Visible S.site.w) (T : S.H.W.First S.C.H) (hz : T.coeff A.rest.b = 0)
    {u : ℝ} (ht : Tendsto (fun i => S.site.size T.order i / S.site.w i) atTop (𝓝 u)) :
    Nonempty (X.Result F) := by
  let a := Scales.fraction T.order (2*m.factorial)
  have hr : Tendsto (S.H.W.monomial a ∘ A.rest.atHit) atTop (𝓝 0) := by
    have he := ht.mul (Axis.w_limit S.C)
    rw [mul_zero] at he
    exact he.congr' (hw.nonzero.mono fun _ hi => div_mul_cancel₀ _ hi)
  have hp : 0 < a := by
    rcases lt_trichotomy a 0 with h|h|h
    · exact (not_tendsto_nhds_of_tendsto_atTop ((S.H.W.large h _).comp A.rest.hits) _ hr).elim
    · rw [h,S.H.W.one] at hr
      exact (one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℝ))) hr)).elim
    exact h
  obtain ⟨P,V,hg,hs,hV⟩ := S.insert_height W hw
  refine S.dominant W V hg hs hV ?_
  let J := (P.axis A).rest
  have h₁ : Tendsto (fun i => X.graph.W.monomial a (StateGraph.embed S.C (A.rest.atHit (P.σ i))) /
      A.w F m (P.σ i)) atTop (𝓝 u) := by
    refine (ht.comp P.inc.tendsto_atTop).congr' ?_
    filter_upwards [(A.rest.hits.comp P.inc.tendsto_atTop).eventually (StateGraph.aligned S.C S.agree a)] with i hi
    exact congrArg (· / A.w F m (P.σ i)) hi
  have hu := GraphSolution.finite_ratio S.C V (W.tame X.graph X.good) (S.pivot_slope W) hp h₁
  have h₂ : Tendsto (fun z => S.C.H z / X.graph.W.monomial T.order (StateGraph.embed S.C z)) A.rest.ranges (𝓝 0) := by
    rw [← hz]
    refine T.limit.self_of_nhds.congr' ?_
    filter_upwards [StateGraph.aligned S.C S.agree T.order] with z hh
    exact congrArg (S.C.H z / ·) hh
  have hx := (h₂.comp ((P.lower_goes A).comp (J.slice_limit J.b))).mul (hu.pow (2*m.factorial))
  rw [zero_mul] at hx
  refine hx.congr' (Eventually.of_forall fun t => ?_)
  dsimp only [comp_apply]
  rw [div_pow,fraction_power _ _ (by positivity : 0 < 2*m.factorial),
    ← mul_div_assoc,div_mul_cancel₀ _ (X.graph.W.pos _ _).ne']
theorem nonunit (hw : L.Visible S.site.w) (T : S.H.W.First S.C.H) (hz : T.coeff A.rest.b = 0)
    (ht : ¬ S.site.slow T.order) : Nonempty (X.Result F) := by
  rw [Site.slow,tendsto_atTop] at ht
  obtain ⟨M,hm⟩ := not_forall.mp ht
  have he : ∃ᶠ i in atTop, S.site.size T.order i / S.site.w i ∈ Icc (-M) M :=
    (not_eventually.mp hm).mono fun _ hi => abs_le.mp (lt_of_not_ge hi).le
  obtain ⟨u,_,σ,hσ,hu⟩ := isCompact_Icc.tendsto_subseq' he
  let U := S.sub σ hσ
  let R : U.H.W.First U.C.H := ⟨T.order,T.coeff,T.analytic,T.nonzero,T.limit⟩
  obtain ⟨V⟩ := U.finite_ratio W (hw.pull hσ.tendsto_atTop) R hz hu
  exact ⟨V.of_sub⟩
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.ProgramNonunit
section -- module Hilbert16.Insertion.ProgramUnit
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
  (S : X.Centre F A m) (W : K.WidthRules) (U : K.Parameters)
include W U
set_option maxHeartbeats 850000 in
theorem active_scale {P : Parameter} {a : Exponent X.chart.n} (V : P.Solution X.graph a S.C)
    (hJ : K.good V.H) (hS : K.Section (P.graph X.graph) V.H V.Z)
    (hp : ∀ f ∈ K.algebra X.chart, f ∘ V.project ∈ K.algebra V.H.chart)
    {c : ℝ} (hc : 0 < c)
    (he : Tendsto (fun p => S.C.H p / baseWidth S.C X.graph a p ^ (2*m.factorial)) A.rest.ranges (𝓝 c)) :
    Nonempty S.Scale := by
  let J := (P.axis A).rest
  have ha := W.tame X.graph X.good
  have hb := S.pivot_slope W
  have ht := V.bounded ha hb he
  have hh := V.hit_mass ha hb he
  have hu := V.small.comp J.hits
  have hn := V.normal W hJ hp S.field
  refine ⟨of hJ,V.calibrated,V.range,P.trial A,V.reference ha hb he hc,ht,hn.mem,V.compatible,?_,
    V.monomial,hu,⟨c,hc,hh⟩⟩
  intro L hL
  have hv : (L.pull P.inc.tendsto_atTop).Visible (V.H.chart.values V.width) := by
    rcases hL with hL|hL
    · have hk : (L.pull P.inc.tendsto_atTop).Visible (fun i => V.width (J.atHit i)^(2*m.factorial)) := by
        refine (hL.pull P.inc.tendsto_atTop).factor (Floor.moderate_of_limit hh) ?_
        exact Eventually.of_forall fun i => (div_mul_cancel₀ _ (pow_ne_zero _ (V.positive _).ne')).symm
      exact hk.of_pow (by positivity) hu
    obtain ⟨g,_,hl⟩ := hn.differentiated.bounded ht
    have hk : (L.pull P.inc.tendsto_atTop).Visible (fun i => V.width (J.atHit i)^m) := by
      refine (hL.pull P.inc.tendsto_atTop).factor (Floor.moderate_of_limit (hl.values.comp J.hits)) ?_
      exact V.calibrated.atHits.mono fun _ h => h.trans (mul_comm _ _)
    exact hk.of_pow (by have := S.C.order; omega) hu
  exact ⟨⟨V.conditioned ha hb hv,V.pull W hJ hp⟩,V.program_rescale U X.good hJ hS S.field hv⟩
theorem unit (T : S.H.W.First S.C.H) (hc : T.coeff A.rest.b ≠ 0)
    (h : Nonempty (Axis.immediate T hc).BoundedLift) : Nonempty S.Scale := by
  let I := Axis.immediate T hc
  let a := Scales.fraction T.order (2*m.factorial)
  have ha : 0 < a := Scales.fraction_pos I.strict (by positivity)
  have hw : I.width =ᶠ[A.rest.ranges] baseWidth S.C X.graph a := StateGraph.aligned S.C S.agree a
  have ht : Tendsto (fun p => S.C.H p / baseWidth S.C X.graph a p ^ (2*m.factorial))
      A.rest.ranges (𝓝 I.limit) := by
    refine I.converges.congr' ?_
    filter_upwards [hw] with z hz
    exact (I.identity z).symm.trans (congrArg (fun r => S.C.H z / r ^ (2*m.factorial)) hz)
  obtain ⟨V⟩ := h
  have hl : Tendsto (fun i => A.w F m (V.φ i) / baseWidth S.C X.graph a (A.rest.atHit (V.φ i))) atTop (𝓝 V.u) := by
    refine V.lim.congr' ?_
    filter_upwards [(A.rest.hits.comp V.inc.tendsto_atTop).eventually hw] with i hi
    exact congrArg (A.w F m (V.φ i) / ·) hi
  obtain ⟨P,hP⟩ := selectParameter S.C (W.tame X.graph X.good) (S.pivot_slope W) ha V.inc hl
  obtain ⟨J,hJ,hS,hp⟩ := P.solve_full X.graph a S.C W U X.good S.field ha hP
  exact S.active_scale W U J hJ hS hp I.positive ht
end Hilbert16.Insertion.Vertex.Centre
end
end -- module Hilbert16.Insertion.ProgramUnit
section -- module Hilbert16.Insertion.ProgramRecursive
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box
variable (K : GraphRules)
public structure Reopening : Prop where
  bounded : ∀ {X : Vertex K} {F A m} (S : X.Centre F A m) (I : S.Image),
    (∃ L : HitFloor, L.Visible S.site.mass) → ∀ T : S.H.W.First S.C.H, T.coeff A.rest.b = 0 →
    Nonempty I.lift.BoundedLift → Nonempty S.Scale
  escape : ∀ {X : Vertex K} {F A m} (S : X.Centre F A m) (I : S.Image) (L : HitFloor) (hw : L.Visible S.site.w),
    (S.site.floor hw).Visible S.site.mass → ∀ T : S.H.W.First S.C.H, T.coeff A.rest.b = 0 →
    S.site.slow T.order → I.lift.Escapes → Nonempty (X.Result F)
  narrow : ∀ {X : Vertex K} {F A m} (S : X.Centre F A m) (L : HitFloor) (hw : L.Visible S.site.w),
    (S.site.floor hw).Negligible S.site.mass → ∀ T : S.H.W.First S.C.H, T.coeff A.rest.b = 0 →
    S.site.slow T.order → Plan K S.lower S.C.H (S.site.floor hw) → Nonempty (X.Result F)
variable {K} (W : K.WidthRules) (U : K.Parameters) (H : Reopening K)
include W U H
theorem feedback : Feedback K where
  bounded S I hv h := by
    obtain ⟨T⟩ := GraphRules.mass_first S.site S.placed hv
    by_cases hc : T.coeff S.lower.box.b = 0
    · exact H.bounded S I hv T hc h
    obtain ⟨V⟩ := h
    exact S.unit W U T hc (I.lift.immediate_lift V T hc)
  escape S I L hw hv he := by
    obtain ⟨T⟩ := GraphRules.mass_first S.site S.placed ⟨_,hv⟩
    by_cases hc : T.coeff S.lower.box.b = 0
    · by_cases hs : S.site.slow T.order
      · exact H.escape S I L hw hv T hc hs he
      exact S.nonunit W hw T hc hs
    let J := S.sub I.lift.σ I.lift.inc
    let R : J.H.W.First J.C.H := ⟨T.order,T.coeff,T.analytic,T.nonzero,T.limit⟩
    have hd := J.site.direct_of_unit R hc (I.lift.escapes_mass he)
    obtain ⟨V⟩ := J.direct W (hw.pull I.lift.inc.tendsto_atTop) hd
    exact ⟨V.of_sub⟩
  realize S L hw hm P := by
    rcases K.order S.H S.good S.mass with hz|⟨⟨T⟩⟩
    · exact S.direct W hw (Or.inl (identical_of_nearby hz))
    by_cases hc : T.coeff S.lower.box.b = 0
    swap
    · exact S.direct W hw (S.site.direct_of_unit T hc (hm.div ((S.site.floor_w hw).pow _)).zero)
    by_cases hs : S.site.slow T.order
    · exact H.narrow S L hw hm T hc hs P
    exact S.nonunit W hw T hc hs
end Hilbert16.Insertion.Vertex
end
end -- module Hilbert16.Insertion.ProgramRecursive
section -- module Hilbert16.Insertion.First.Reopening
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box Flags
variable {K : GraphRules} (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (h : ∀ X : Vertex K, Core X.box.ranges X.graph.state)
include d w a h
theorem reopening : Reopening K where
  bounded _ I hf _ _ ht := I.rescale d w a (h _) (Centre.replays d w a) hf ht
  escape _ I _ hw hm _ _ _ he := I.promote d w a (h _) (Centre.replays d w a) hw hm he
  narrow C _ hw hm _ _ _ P := Centre.close_plan (C := C) d w a (h _) hw hm P
theorem elimination (X : Vertex K) {F : X.box.Scalar} (hf : F ∈ K.algebra X.chart) : ¬ X.box.Isolated F :=
  Vertex.exact w (feedback w a (reopening d w a h)) X hf
end Hilbert16.Insertion.Vertex
end
end -- module Hilbert16.Insertion.First.Reopening
section -- module Hilbert16.Insertion.Plan.GraphRules
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules}
namespace GraphRules
variable (d : K.Differential) (w : K.WidthRules)
public def withCore : GraphRules where
  algebra := K.algebra
  good := fun {_ _ B} G => K.good G ∧ Core B.ranges G.state
  subseq G h σ hs := ⟨⟨(K.subseq G h.1 σ hs).1,h.2⟩,(K.subseq G h.1 σ hs).2⟩
  ordinary G h _ hg := K.ordinary G h.1 hg
  analytic G h _ hf := K.analytic G h.1 hf
  jet G h _ hf := K.jet G h.1 hf
  normalize G h _ hf := K.normalize G h.1 hf
  order G h _ hf := K.order G h.1 hf
  lower G h F hf A m C := by
    obtain ⟨H,hh,hc,he,hp⟩ := K.lower G h.1 hf C
    let S : (Vertex.of h.1).Centre F A m := ⟨hf,C,H,hh,hc,he,hp⟩
    exact ⟨H,⟨hh,S.graph_core d w h.2⟩,hc,he,hp⟩
theorem withCore_differential : (withCore d w).Differential where
  partials := by
    intro B f h v
    cases h with
    | intro G hg hf => exact .intro G hg (d.partials (.intro G hg.1 hf) v).mem
  inv := by
    intro B f h hs
    cases h with
    | intro G hg hf => exact .intro G hg (d.inv (.intro G hg.1 hf) hs).mem
theorem withCore_width : (withCore d w).WidthRules where
  tame G hg := w.tame G hg.1
  slope := by
    intro B f h hs
    cases h with
    | intro G hg hf => exact w.slope (.intro G hg.1 hf) hs
  germ := w.germ
  insert G hg L P := by
    obtain ⟨hh,hv,hp⟩ := w.insert G hg.1 L P
    refine ⟨⟨hh,?_⟩,hv,hp⟩
    let T := ContinuousLinearMap.snd ℝ (Insertion.X P.E.f) (Insertion.Y P.E.f)
    exact (P.push_core hg.2).along P.graph.goes (Core.clm T tendsto_snd)
theorem withCore_parameters (a : K.Parameters) : (withCore d w).Parameters := by
  intro α D B G hg P
  obtain ⟨hh,hp⟩ := a G hg.1 P
  exact ⟨⟨hh,hg.2.pre (P.old B) (P.goes B)⟩,hp⟩
end GraphRules
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Plan.GraphRules
section -- module Hilbert16.Insertion.Plan.Initial
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Interior.Bridge
open Elimination Box Insertion
theorem initial_of_graph_rules {R : Rings} (K : GraphRules) (d : K.Differential)
    (w : K.WidthRules) (a : K.Parameters)
    (h : ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z), K.good (baseGraph C) ∧
      R.ring C ≤ K.algebra (baseGraph C).chart) : InitialElimination R := by
  let J := GraphRules.withCore d w
  have D : J.Differential := GraphRules.withCore_differential d w
  have W : J.WidthRules := GraphRules.withCore_width d w
  have P : J.Parameters := GraphRules.withCore_parameters d w a
  have H := Vertex.reopening D W P (fun X => X.good.2)
  apply initial_of_programs J W (Vertex.feedback W P H)
  intro n z C
  obtain ⟨hg,hr⟩ := h C
  refine ⟨⟨hg,?_⟩,hr⟩
  exact Core.clm (ContinuousLinearMap.snd ℝ C.box.X C.box.Y) tendsto_snd
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Insertion.Plan.Initial
section -- module Hilbert16.Flags.Intrinsic.Initial
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Interior.Bridge
open Elimination Box Insertion
theorem initial_of_protocol (F : StateGraph.Protocol) : InitialElimination sourceRings := by
  let d := F.differential
  let w := F.widthRules
  let J := GraphRules.withCore d w
  have D : J.Differential := GraphRules.withCore_differential d w
  have W : J.WidthRules := GraphRules.withCore_width d w
  have P : J.Parameters := GraphRules.withCore_parameters d w F.parameters
  have H := Vertex.feedback W P (Vertex.reopening D W P (fun X => X.good.2))
  intro n z C g hg
  let G := (baseGraph C).supplied
  have ha : J.good G := ⟨F.good_initial (System.total_start C),
    Core.clm (ContinuousLinearMap.snd ℝ C.box.X C.box.Y) tendsto_snd⟩
  have hb : g ∈ J.algebra G.chart := (StateGraph.linked_initial (System.total_start C)).source_supplied hg
  exact ⟨id,strictMono_id,g,Or.inr ⟨Vertex.calculus W H,_,_,G,ha,hb⟩,
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Iff.rfl⟩
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Flags.Intrinsic.Initial
section -- module Hilbert16.Interior.BridgeComp
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {T : Set Atom} {U : Set X} {W : Set Y} {f : X → Y} {g : Y → Z}
namespace Lift
variable (L : Lift T U f) (M : Lift T W g)
include L M in
theorem compose (ho : IsOpen U) (hw : IsOpen W) : Code T (U ∩ f ⁻¹' W) (g ∘ f) := by
  obtain ⟨d,hd,hder⟩ := L.derivative ho
  have hv : IsOpen (U ∩ f ⁻¹' W) := isOpen_iff_mem_nhds.mpr fun x hx =>
    inter_mem (ho.mem_nhds hx.1) ((hder x hx.1).continuousAt.preimage_mem_nhds (hw.mem_nhds hx.2))
  let i := ContinuousLinearMap.fst ℝ L.V.X M.V.X
  let j := ContinuousLinearMap.snd ℝ L.V.X M.V.X
  let q := L.q.comp i
  let r := M.q.comp j
  let a := L.a.prod M.a
  let k := q.prod r
  have h₁ : Poly a k (fun x => L.r (i x)) := (L.poly_r.pull i).left r
  have h₂ : Poly a k (fun x => M.r (j x)) := (M.poly_r.pull j).right q
  have h₃ : Poly a k (fun x => M.back (j x)-L.F (i x)) :=
    (Poly.linear (M.back.comp j) .var).sub ((L.poly_F.pull i).left r)
  have ha : Poly a k (fun x => L.d (i x)) := (L.poly_d.pull i).left r
  have hb : Poly a k (fun x => M.d (j x)) := (M.poly_d.pull j).right q
  have hc : Poly a k (fun x => d (i x)) := (hd.pull i).left r
  let up := fun x => (L.up x,M.up (f x))
  refine ⟨_,hv,Subset.rfl,⟨⟨a,L.permit.prod M.permit,space (L.V.X × M.V.X),space (L.R.X × M.R.X × Y),
    k,L.back.comp i,up,fun _ hx => ⟨L.inside hx.1,M.inside hx.2⟩,fun _ hx => L.section' _ hx.1,
    _,ha.clmProd (hb.clmComp hc),fun x hx => (L.deriv _ hx.1).prodMk ((M.deriv _ hx.2).comp _ (hder _ hx.1)),
    _,h₁.pair (h₂.pair h₃),?_,?_,_,(M.poly_F.pull j).right q,fun _ hx => M.output _ hx.2⟩⟩⟩
  · intro x hx
    exact Prod.ext (L.zero _ hx.1) (Prod.ext (M.zero _ hx.2)
      (sub_eq_zero.mpr ((M.section' _ hx.2).trans (L.output _ hx.1).symm)))
  intro x hx
  have hu : ∀ᶠ w in 𝓝 (up x), L.back (i w) ∈ U := ((L.back.comp i).continuous.continuousAt.eventually
    (ho.mem_nhds (show L.back (L.up x) ∈ U by rw [L.section' _ hx.1]; exact hx.1)))
  filter_upwards [i.continuous.continuousAt.eventually (L.unique x hx.1),j.continuous.continuousAt.eventually (M.unique _ hx.2),hu]
    with w hL hM hu he
  have h₁ := hL (congrArg Prod.fst he)
  have h₂ := hM (congrArg (fun x => x.2.1) he)
  have h₃ : M.back (j w) = L.F (i w) := sub_eq_zero.mp (congrArg (fun x => x.2.2) he)
  rw [h₁,L.output _ hu] at h₃
  exact Prod.ext h₁ (h₂.trans (congrArg M.up h₃))
include L in
theorem parallel {g : X → Z} (M : Lift T U g) (ho : IsOpen U) : Code T U (fun x => (f x,g x)) := by
  let i := ContinuousLinearMap.fst ℝ L.V.X M.V.X
  let j := ContinuousLinearMap.snd ℝ L.V.X M.V.X
  let q := L.q.comp i
  let r := M.q.comp j
  let a := L.a.prod M.a
  let k := q.prod r
  have h₁ : Poly a k (fun x => L.r (i x)) := (L.poly_r.pull i).left r
  have h₂ : Poly a k (fun x => M.r (j x)) := (M.poly_r.pull j).right q
  have h₃ : Poly a k (fun x => M.back (j x)-L.back (i x)) :=
    (Poly.linear (M.back.comp j) .var).sub (Poly.linear (L.back.comp i) .var)
  have ha : Poly a k (fun x => L.d (i x)) := (L.poly_d.pull i).left r
  have hb : Poly a k (fun x => M.d (j x)) := (M.poly_d.pull j).right q
  have hf : Poly a k (fun x => L.F (i x)) := (L.poly_F.pull i).left r
  have hg : Poly a k (fun x => M.F (j x)) := (M.poly_F.pull j).right q
  let up := fun x => (L.up x,M.up x)
  refine ⟨_,ho,Subset.rfl,⟨⟨a,L.permit.prod M.permit,space (L.V.X × M.V.X),space (L.R.X × M.R.X × X),
    k,L.back.comp i,up,fun _ hx => ⟨L.inside hx,M.inside hx⟩,fun _ hx => L.section' _ hx,
    _,ha.clmProd hb,fun x hx => (L.deriv x hx).prodMk (M.deriv x hx),
    _,h₁.pair (h₂.pair h₃),?_,?_,_,hf.pair hg,fun _ hx => Prod.ext (L.output _ hx) (M.output _ hx)⟩⟩⟩
  · intro x hx
    exact Prod.ext (L.zero _ hx) (Prod.ext (M.zero _ hx) (sub_eq_zero.mpr ((M.section' _ hx).trans (L.section' _ hx).symm)))
  intro x hx
  filter_upwards [i.continuous.continuousAt.eventually (L.unique x hx),j.continuous.continuousAt.eventually (M.unique x hx)] with w hL hM he
  have h₁ := hL (congrArg Prod.fst he)
  have h₂ := hM (congrArg (fun x => x.2.1) he)
  have h₃ : M.back (j w) = L.back (i w) := sub_eq_zero.mp (congrArg (fun x => x.2.2) he)
  exact Prod.ext h₁ (h₂.trans (congrArg M.up h₃))
end Lift
namespace Code
theorem comp (hg : Code T W g) (hf : Code T U f) (hm : MapsTo f U W) : Code T U (fun x => g (f x)) := by
  obtain ⟨V,ho,hv,⟨L⟩⟩ := hf
  obtain ⟨D,hw,hd,⟨M⟩⟩ := hg
  exact (L.compose M ho hw).mono fun _ hx => ⟨hv hx,hd (hm hx)⟩
theorem map (hf : Code T U f) (hg : Code T univ g) : Code T U (fun x => g (f x)) :=
  hg.comp hf (fun _ _ => mem_univ _)
theorem pair {g : X → Z} (hf : Code T U f) (hg : Code T U g) : Code T U (fun x => (f x,g x)) := by
  obtain ⟨V,ho,hv,⟨L⟩⟩ := hf
  obtain ⟨D,hw,hd,⟨M⟩⟩ := hg
  exact ((L.restrict inter_subset_left).parallel (M.restrict inter_subset_right) (ho.inter hw)).mono
    (fun _ hx => ⟨hv hx,hd hx⟩)
end Code
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeComp
section -- module Hilbert16.Interior.BridgeArithmetic
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge.Code
variable {X Y Z V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {T : Set Atom} {U : Set X} {f : X → Y} {g : X → Z}
theorem apply (u : Y →L[ℝ] V) (h : Code T U f) : Code T U (fun x => u (f x)) :=
  h.map (linear u)
theorem fst {f : X → Y × Z} (h : Code T U f) : Code T U (fun x => (f x).1) :=
  h.apply (ContinuousLinearMap.fst ℝ _ _)
theorem snd {f : X → Y × Z} (h : Code T U f) : Code T U (fun x => (f x).2) :=
  h.apply (ContinuousLinearMap.snd ℝ _ _)
theorem first {U : Set (X × Y)} : Code T U Prod.fst := var.fst
theorem second {U : Set (X × Y)} : Code T U Prod.snd := var.snd
theorem add {g : X → Y} (hf : Code T U f) (hg : Code T U g) : Code T U (fun x => f x+g x) :=
  (hf.pair hg).apply (ContinuousLinearMap.fst ℝ Y Y + ContinuousLinearMap.snd ℝ Y Y)
theorem sub {g : X → Y} (hf : Code T U f) (hg : Code T U g) : Code T U (fun x => f x-g x) :=
  (hf.pair hg).apply (ContinuousLinearMap.fst ℝ Y Y - ContinuousLinearMap.snd ℝ Y Y)
theorem neg (hf : Code T U f) : Code T U (fun x => -f x) := hf.apply (-ContinuousLinearMap.id ℝ Y)
theorem bilin (u : Y →L[ℝ] Z →L[ℝ] V) (hf : Code T U f) (hg : Code T U g) :
    Code T U (fun x => u (f x) (g x)) :=
  (hf.pair hg).map (g := fun y : Y × Z => u y.1 y.2)
    (polynomial (Poly.bilin u (.linear (ContinuousLinearMap.fst ℝ Y Z) .var)
      (.linear (ContinuousLinearMap.snd ℝ Y Z) .var)))
theorem smul {g : X → ℝ} (hg : Code T U g) (hf : Code T U f) : Code T U (fun x => g x • f x) :=
  hg.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf
theorem mul {f g : X → ℝ} (hf : Code T U f) (hg : Code T U g) : Code T U (fun x => f x*g x) := hf.smul hg
theorem sq {f : X → ℝ} (hf : Code T U f) : Code T U (fun x => f x^2) := by
  simpa only [pow_two] using hf.mul hf
theorem quad (hf : Code T U f) : Code T U (fun x => Domain.quad (f x)) :=
  hf.map (polynomial (Poly.of_jet JetPoly.var.quad))
theorem exp {f : X → ℝ} (hf : Code T U f) : Code T U (fun x => Real.exp (f x)) :=
  hf.map (atom Allowed.exp)
theorem cmul {f g : X → ℂ} (hf : Code T U f) (hg : Code T U g) : Code T U (fun x => f x*g x) :=
  hf.bilin (ContinuousLinearMap.mul ℝ ℂ) hg
variable {ι : Type} {F : ι → X → Y}
theorem sum (s : Finset ι) (hf : ∀ i ∈ s, Code T U (F i)) : Code T U (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (T := T) (U := U) (0:Y))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self ..)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
variable [Fintype ι] {v : X → ι → Y}
theorem proj (hf : Code T U v) (i : ι) : Code T U (fun x => v x i) := hf.apply (ContinuousLinearMap.proj i)
theorem pi (hf : ∀ i, Code T U (fun x => v x i)) : Code T U v := by
  classical
  let L := fun i => ContinuousLinearMap.single ℝ (fun _ : ι => Y) i
  have h := sum Finset.univ (fun i _ => (hf i).apply (L i))
  have he : (fun x => ∑ i, L i (v x i)) = v := by
    ext x i
    simp [L,Finset.sum_apply,Pi.single_apply]
  rw [he] at h
  exact h
end Hilbert16.Interior.Bridge.Code
end
end -- module Hilbert16.Interior.BridgeArithmetic
section -- module Hilbert16.Interior.BridgeDomain
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
public abbrev Formula (U : Set X) (f : X → Y) := Code ∅ U f
public def Margins (D : Domain X) := ∀ i, Formula D.U (D.g i)
namespace Margins
variable {D : Domain X} {E : Domain Y}
theorem whole : Margins (Domain.whole : Domain X) := fun i => Fin.elim0 i
theorem pull (h : Margins E) {v : X → Y} (hf : Formula univ v) {ha : ∀ x, AnalyticAt ℝ v x} :
    Margins (E.pull v ha) := fun i => (h i).comp (hf.mono (subset_univ _)) (fun _ hx => hx)
theorem restrict (h : Margins D) {v : X → ℝ} (hf : Formula D.U v) {ha : AnalyticOnNhd ℝ v D.U} :
    Margins (D.restrict v ha) :=
  Fin.cases (hf.mono inter_subset_left) (fun i => (h i).mono inter_subset_left)
theorem all {ι : Type} [Fintype ι] {D : ι → Domain X} (h : ∀ i, Margins (D i)) :
    Margins (Domain.all D) := by
  classical
  intro i
  let j := (Fintype.equivFin (Σ i, Fin (D i).size)).symm i
  exact (h j.1 j.2).mono (iInter_subset _ _)
theorem both {F : Domain X} (hD : Margins D) (hF : Margins F) : Margins (Interior.both D F) :=
  all (fun b => by cases b; exact hF; exact hD)
theorem window {v : X → ℝ} {ha : ∀ x, AnalyticAt ℝ v x} {r : ℝ}
    (h : Margins D) (hv : Formula D.U v) : Margins (Interior.window D v ha r) :=
  h.restrict ((Code.const _).sub hv.sq)
theorem amplitudes {n : ℕ} (δ : ℝ) : Margins (ampBox (n := n) δ) :=
  all fun i => whole.window (Code.var.proj i)
theorem model {n : ℕ} (h : Margins D) (δ : ℝ) : Margins (Model.domain (n := n) D δ) := by
  have hv (i : Fin 5) (U : Set (Model.Point X n)) : Formula U (Model.slots i) :=
    Code.first.snd.snd.proj i
  unfold Model.domain
  apply Margins.window _ Code.second
  apply Margins.window _ (hv 2 _)
  apply Margins.window _ (hv 1 _)
  apply Margins.window _ (hv 3 _)
  apply Margins.restrict _ (hv 4 _)
  apply Margins.restrict _ (hv 0 _)
  exact (h.pull Code.first.fst).both ((amplitudes _).pull Code.first.snd.fst)
end Margins
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
public structure Written (T : Set Atom) (D : Datum P X Y) : Prop where
  equations : Code T D.dom.U D.f
  margins : Margins D.dom
theorem Written.basic {T : Set Atom} {D : Datum P X Y} (h : Written T D) : Code T D.dom.U D.basic :=
  h.equations.pair (Code.pi fun i => (h.margins i).widen (empty_subset _))
theorem Written.system {k : ℕ} {T : Set Atom} {L : Assembly.I k → Assembly.Rule P X}
    (h : ∀ i, Written T (L i)) : Written T (Assembly.system L) := by
  have hi (i) : Code T (Assembly.system L).dom.U (fun w => (L i).f (Assembly.input i w)) :=
    (h i).equations.comp (.linear _) (fun _ hu => (Domain.mem_all _ _).mp hu i)
  exact ⟨(Code.pi fun i => (hi i).fst).pair (Code.pi fun i => (hi i).snd),
    Margins.all fun i => (h i).margins.pull (.linear _)⟩
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeDomain
section -- module Hilbert16.Interior.BridgeGraph
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac Assembly
variable {P Q Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {T : Set Atom}
theorem Written.flip {R : Rule P Z} (h : Written T R) : Written T (flipRule R) :=
  ⟨h.equations.comp (.linear (flipAll (P := P) (Z := Z))) (fun _ hx => hx),h.margins.pull (ha := (flipAll (P := P) (Z := Z)).analyticAt) (.linear (flipAll (P := P) (Z := Z)))⟩
public structure Listed (T : Set Atom) (G : Graph P Z Q) : Prop where
  base : Margins G.base
  dom : Margins G.dom
  out : Formula G.base.U G.out
  value : Formula G.base.U G.value
  endpoint : Code T G.dom.U (Interior.endpoint G.field)
theorem Listed.anchored {G : Graph (P × Plane) Z Q} (h : Listed T G) : Listed T G.anchored := by
  have k (U : Set (P × Ends)) : Formula U anchor := (Code.first.pair Code.second.fst).pair Code.second
  exact ⟨h.base.pull (ha := analytic_anchor) (k _),h.dom,h.out.comp (k _) (fun _ hx => hx),
    h.value.comp (k _) (fun _ hx => hx),h.endpoint⟩
theorem Listed.written {G : Graph P Z Q} (h : Listed T G) : Written T G.rule := by
  have k (U : Set (P × Ends × Z)) : Formula U Graph.known := Code.first.pair Code.second.fst
  have r (U : Set (P × Ends × Z)) : Formula U (fun x => G.read x.2.2) := Code.second.snd.apply G.read
  have hx (u) (hu : u ∈ G.domain.U) := (mem_both _ _ _).mp hu
  have e := (h.value.comp (k G.domain.U) (fun u hu => (hx u hu).1)).widen (empty_subset T)
  have o := (h.out.comp (k G.domain.U) (fun u hu => (hx u hu).1)).widen (empty_subset T)
  have f := h.endpoint.comp ((r G.domain.U).widen (empty_subset T)) (fun u hu => (hx u hu).2)
  exact ⟨(Code.second.snd.sub e).pair (f.sub o),(h.base.pull (k _)).both (h.dom.pull (r _))⟩
public structure Framed (D : Frame P) : Prop where
  region : Margins D.region
  t : Formula D.region.U D.t
  z : Formula D.region.U D.z
namespace Framed
variable {D : Frame P} (h : Framed D)
theorem start (U : Set (P × Ends)) : Formula U Frame.start := Code.first.pair Code.second.fst
theorem finish (U : Set (P × Ends)) : Formula U Frame.finish := Code.first.pair Code.second.snd
include h in
theorem times : Formula D.pair.U D.times :=
  Code.first.pair ((h.t.comp (start _) (fun _ hu => ((D.mem_pair _).mp hu).1)).pair
    (h.t.comp (finish _) (fun _ hu => ((D.mem_pair _).mp hu).2)))
include h in
theorem base : Margins D.base :=
  ((h.region.pull (start _)).both (h.region.pull (finish _))).restrict (h.times.snd.snd.sub h.times.snd.fst)
include h in
theorem graph (R : D.Transfer Q) (S : Slots Q Z) (hd : Margins R.dom)
    (hg : Formula (D.times '' D.base.U) R.coeff) (hf : Code T R.dom.U (Interior.endpoint R.F)) :
    Listed T (R.graph S) := by
  have ht := hg.comp (h.times.mono (show D.base.U ⊆ D.pair.U from inter_subset_left)) (mapsTo_image _ _)
  have hz := h.z.comp (start D.base.U) (fun _ hu => ((D.mem_pair _).mp hu.1).1)
  have hu := h.z.comp (finish D.base.U) (fun _ hu => ((D.mem_pair _).mp hu.1).2)
  exact ⟨h.base,hd,hu,(ht.pair hz).apply S.put,hf⟩
end Framed
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeGraph
section -- module Hilbert16.Interior.BridgeLog
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge.Code
open Dulac
variable {T : Set Atom} {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
theorem scalar {U : Set ℝ} {f : ℝ → ℝ} (ho : IsOpen U) {d r : Plane → ℝ} {q : Plane →L[ℝ] ℝ}
    (hd : Poly Atom.exponential q d) (hr : Poly Atom.exponential q r)
    (ha : ∀ x ∈ U, HasDerivAt f (d (x,f x)) x)
    (he : ∀ x ∈ U, ∀ y, r (x,y) = 0 ↔ y = f x) : Code T U f := by
  let i := ContinuousLinearMap.id ℝ ℝ
  let c := fun x => d x • i
  have hc : Poly Atom.exponential q c := hd.bilin (ContinuousLinearMap.lsmul ℝ ℝ) (.const i)
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  refine ⟨U,ho,Subset.rfl,⟨⟨Atom.exponential,.exp,space Plane,space ℝ,q,L,fun x => (x,f x),
    fun _ _ => mem_univ _,fun _ _ => rfl,_,(Poly.const i).clmProd hc,?_,r,hr,
    fun x hx => (he _ hx _).mpr rfl,?_,Prod.snd,.linear (ContinuousLinearMap.snd ℝ ℝ ℝ) .var,fun _ _ => rfl⟩⟩⟩
  · intro x hx
    refine (hasFDerivAt_id x).prodMk ((ha x hx).hasFDerivAt.congr_fderiv ?_)
    ext
    simp [c,i,mul_comm]
  intro x hx
  filter_upwards [L.continuous.continuousAt.eventually (ho.mem_nhds hx)] with w hw hs
  exact Prod.ext rfl ((he _ hw _).mp hs)
theorem invert : Code T {x : ℝ | x ≠ 0} (fun x => x⁻¹) := by
  let q : Plane →L[ℝ] ℝ := 0
  let m : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have h₁ : Poly Atom.exponential q Prod.fst := .linear (ContinuousLinearMap.fst ℝ ℝ ℝ) .var
  have h₂ : Poly Atom.exponential q Prod.snd := .linear (ContinuousLinearMap.snd ℝ ℝ ℝ) .var
  refine scalar (isOpen_ne_fun continuous_id continuous_const)
    ((Poly.const 0).sub (h₂.bilin m h₂)) ((h₁.bilin m h₂).sub (.const 1)) ?_ ?_
  · intro x hx
    exact ((hasDerivAt_id' x).inv hx).congr_deriv (by change -1/x^2 = 0-x⁻¹*x⁻¹; ring)
  intro x hx y
  change x ≠ 0 at hx
  change x*y-1 = 0 ↔ y = x⁻¹
  rw [sub_eq_zero,← one_div,eq_div_iff hx,mul_comm]
theorem logarithm : Code T (Ioi 0) Real.log := by
  let q := -ContinuousLinearMap.snd ℝ ℝ ℝ
  have h₁ : Poly Atom.exponential q Prod.fst := .linear (ContinuousLinearMap.fst ℝ ℝ ℝ) .var
  have h₂ : Poly Atom.exponential q (fun w => Real.exp (-w.2)) := .leaf
  refine scalar isOpen_Ioi h₂ ((h₁.bilin (ContinuousLinearMap.lsmul ℝ ℝ) h₂).sub (.const 1)) ?_ ?_
  · intro x hx
    exact (Real.hasDerivAt_log hx.ne').congr_deriv (by simp [Real.exp_neg,Real.exp_log hx])
  intro x hx y
  change x*Real.exp (-y)-1 = 0 ↔ y = Real.log x
  rw [sub_eq_zero,Real.exp_neg,← div_eq_mul_inv,div_eq_one_iff_eq (Real.exp_ne_zero _)]
  exact ⟨fun h => by rw [h,Real.log_exp],fun h => by rw [h,Real.exp_log hx]⟩
variable {U : Set X} {f g : X → ℝ}
theorem inv (hf : Code T U f) (hn : ∀ x ∈ U, f x ≠ 0) : Code T U (fun x => (f x)⁻¹) :=
  invert.comp hf hn
theorem div (hf : Code T U f) (hg : Code T U g) (hn : ∀ x ∈ U, g x ≠ 0) :
    Code T U (fun x => f x/g x) := by simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)
theorem log (hf : Code T U f) (hp : ∀ x ∈ U, 0 < f x) : Code T U (fun x => Real.log (f x)) :=
  logarithm.comp hf hp
theorem power (r : ℝ) : Code T (Ioi 0) (fun x : ℝ => x^r) :=
  (logarithm.mul (const r)).exp.congr isOpen_Ioi fun _ hx => (Real.rpow_def_of_pos hx r).symm
end Hilbert16.Interior.Bridge.Code
end
end -- module Hilbert16.Interior.BridgeLog
section -- module Hilbert16.Interior.BridgeConnector
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac Connector
variable {P X Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {T : Set Atom} {d : ℕ} {U : Set X} {p : X → Coeff d} {q : X → Plane} {r : X → ℝ}
theorem Code.pow (h : Code T U r) (k : ℕ) : Code T U (fun x => r x ^ k) := by
  induction k with
  | zero => simpa using (Code.const (T := T) (U := U) (1:ℝ))
  | succ k hk => simpa only [pow_succ] using hk.mul h
theorem Code.sqrt (h : Code T U r) (hp : ∀ x ∈ U, 0 < r x) : Code T U (fun x => Real.sqrt (r x)) := by
  simp_rw [Real.sqrt_eq_rpow]
  exact (Code.power _).comp h hp
theorem Code.val (h : Code T U p) (hq : Code T U q) : Code T U (fun x => Connector.val (p x) (q x)) :=
  Code.sum _ fun i _ => ((h.proj i).mul (hq.fst.pow _)).mul (hq.snd.pow _)
theorem Code.expand (h : Code T U p) (hq : Code T U q) (hr : Code T U r) :
    Code T U (fun x => Connector.expand (p x) (q x) (r x)) := by
  apply Code.pi
  intro j
  apply Code.sum
  intro i _
  exact ((h.proj i).mul (((Code.const _).mul (hq.fst.pow _)).mul (hr.sq.pow _))).mul
    (((Code.const _).mul (hq.snd.pow _)).mul (hr.pow _))
theorem Code.normalize {p : X → Data d} (h : Code T U p) (hq : Code T U q) (hr : Code T U r)
    (hn : ∀ x ∈ U, Connector.val (p x).1 (q x) ≠ 0) :
    Code T U (fun x => Connector.normalize (p x) (q x) (r x)) :=
  ((((h.fst.val hq).inv hn).smul (h.fst.expand hq hr)).sub (.const _)).pair
    ((hr.div (h.fst.val hq) hn).smul (h.snd.expand hq hr))
variable (A : Connector.Transfer d) (pr : P →L[ℝ] Data d) (l : Label)
open Assembly
theorem connector_endpoint : Formula (Metric.ball 0 (A.radius/2)) (fun w : Data d => A.z ((w,0),1)) := by
  apply Code.compact Metric.isOpen_ball
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall)
  intro w hw
  have he : ‖w‖ ≤ A.radius/2 := by simpa using Metric.closure_ball_subset_closedBall hw
  have hp : ‖(w,(0:ℝ))‖ < A.radius := by
    rw [Prod.norm_def, norm_zero]
    exact max_lt (he.trans_lt (half_lt_self A.pos)) A.pos
  exact (A.analytic _ hp 1 (right_mem_Icc.mpr zero_le_one)).comp_of_eq
    ((analyticAt_id.prod analyticAt_const).prod analyticAt_const) rfl
theorem connector_margins : Margins (connectorDom (Z := Z) A pr l) := by
  have hc : Margins (coeffBox A) := Margins.all fun i =>
    Margins.whole.restrict ((Code.const _).sub (Code.linear (proj i)).sq)
  have hk (U : Set (CArgs P Z d)) : Formula U (params pr l) := .linear _
  dsimp only [connectorDom]
  apply Margins.restrict _ ((hk _).snd.snd.fst.sub (hk _).snd.fst.fst)
  apply Margins.restrict _ ((hk _).fst.fst.val (hk _).snd.fst)
  exact hc.pull Code.second.snd.fst
theorem written_connector : Written T (connector (Z := Z) A pr l) := by
  let U := (connectorDom (Z := Z) A pr l).U
  have h (w) (hw : w ∈ U) := (mem_connectorDom A pr l w).mp hw
  have k : Formula U (params pr l) := .linear _
  have hr := (k.snd.snd.fst.sub k.snd.fst.fst).sqrt (fun w hw => sub_pos.mpr (h w hw).2.2)
  have hv := k.fst.normalize k.snd.fst hr (fun w hw => (h w hw).2.1.ne')
  have hz : Formula U (fun w => w.2.2) := Code.second.snd
  have he := (connector_endpoint A).comp hz.fst (fun w hw => by simpa using (h w hw).1)
  have hc := (hz.sub (hv.pair (hr.pair (.const (0:Z))))).pair
    ((k.snd.fst.snd.add (hz.snd.fst.mul he)).sub k.snd.snd.snd)
  exact ⟨hc.widen (empty_subset T),connector_margins A pr l⟩
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeConnector
section -- module Hilbert16.Interior.BridgeCoefficients
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac
variable {Q X Y : Type}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {U : Set X} {T : Set Atom} {m n : ℕ}
theorem Code.ite (p : Prop) [Decidable p] {f g : X → Y} (hf : Code T U f) (hg : Code T U g) :
    Code T U (fun x => if p then f x else g x) := by
  split <;> assumption
theorem Code.peak {t : X → Plane} (ht : Code T U t) (e : Bool) : Code T U (fun x => Interior.peak e (t x)) :=
  ht.fst.ite _ ht.snd
theorem Code.wave {r t : X → ℝ} (e : Bool) (hr : Code T U r) (ht : Code T U t) :
    Code T U (fun x => Interior.wave e (r x) (t x)) :=
  ((hr.neg.ite _ hr).mul ht).exp
variable (B : Box Q n)
theorem amplitudes : Formula univ (fun w : Box.Params Q n × Plane => B.amplitudes w.1 w.2) :=
  Code.pi fun i => (Code.first.snd.fst.proj i).mul (Code.wave _ (.const _) (Code.second.peak _))
theorem amount : Formula univ (fun w : Box.Params Q n × Plane => B.amount w.1 w.2) :=
  Code.first.snd.snd.mul (Code.wave _ (.const _) (Code.second.peak _))
theorem box_coeff (long : Bool) : Formula univ (B.coeff long) := by
  have hL : Formula univ (fun w : Box.Params Q n × Plane => w.2.2-w.2.1) := Code.second.snd.sub Code.second.fst
  have hb := amount B
  refine Code.first.fst.pair ((amplitudes B).pair (Code.pi fun i => ?_))
  fin_cases i
  · exact hL
  · exact (Code.const 0).ite _ (hL.mul hb)
  · exact hb.ite _ (.const 0)
  · exact hb.ite _ (.const 0)
  exact .const 1
theorem root_coeff (D : Damped Q n) : Formula univ D.coeff := by
  have hL : Formula univ (fun w : Box.Params Q n × Plane => w.2.2-w.2.1) := Code.second.snd.sub Code.second.fst
  have hb := amount D.toBox
  exact Code.first.fst.pair ((amplitudes D.toBox).pair (hL.pair (hb.ite _ (hL.mul hb))))
theorem root_encode (D : Damped Q n) : Formula univ D.encode := by
  have hL : Formula univ (fun w : Damped.Independent Q n => w.2.2.1) := Code.second.snd.fst
  have hb : Formula univ (fun w : Damped.Independent Q n => w.2.2.2) := Code.second.snd.snd
  refine Code.first.pair (Code.second.fst.pair (Code.pi fun i => ?_))
  fin_cases i
  · exact hL
  · exact .const 0
  · exact .const 0
  · exact .const 1
  exact (hL.mul hb).ite _ hb
variable {B} {D : Damped Q n} {O : Domain Q} {K : Set Q} {ρ R : ℝ} {J : Domain Plane}
theorem Margins.box (h : Margins O) (A : B.Kit O K ρ R) (long : Bool) : Margins (A.domain long) := by
  unfold Box.Kit.domain
  have ht (i) (U : Set (Model.Point Q n)) : Formula U (Model.slots i) := Code.first.snd.snd.proj i
  apply ((h.model _).window (ht 3 _)).restrict
  exact ((ht 0 _).sub (.const _)).ite _ ((Code.const _).sub (ht 0 _))
theorem Margins.root (h : Margins O) (A : D.Kit O K ρ R) (hJ : Margins J) : Margins (A.domain J) := by
  unfold Damped.Kit.domain
  exact ((h.model _).pull ((Code.first.map (root_encode D)).pair Code.second)).both (hJ.pull Code.first.snd.snd)
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeCoefficients
section -- module Hilbert16.Interior.BridgeAdditive
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac Hilbert16.Interior.Additive
variable {P Q X : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {U : Set X} {m n : ℕ}
theorem Margins.additive (q d : ℝ) : Margins (Additive.domain q d) := by
  unfold Additive.domain
  exact ((whole.restrict (Code.first.sub (.const q))).restrict (Code.second.fst.sub Code.first)).window Code.second.snd
theorem Margins.inputBox {O : Domain Q} (h : Margins O) (a b q d : ℝ) : Margins (Additive.inputBox (n := n) O a b q d) := by
  unfold Additive.inputBox
  exact ((h.pull Code.first.fst).both (((amplitudes a).pull Code.first.snd.fst).both
    ((additive q d).pull Code.first.snd.snd))).window Code.second
theorem Code.action {t : X → ℝ} (h : Formula U t) (e : Bool) : Formula U (fun x => Additive.action e (t x)) := by
  cases e
  · exact h.neg.exp
  exact h.exp
theorem Framed.secure {D : Frame P} (h : Framed D) (e : Bool) (g : P →L[ℝ] Box.Params Q n) :
    Framed (Additive.secure D e g) := by
  have hd : Formula D.region.U (detuning D e g) :=
    (Code.first.apply g).snd.snd.div (h.t.action e) (fun _ _ => (Real.exp_pos _).ne')
  unfold Additive.secure
  refine ⟨?_,h.t.mono inter_subset_left,h.z.mono inter_subset_left⟩
  dsimp only
  exact h.region.restrict ((Code.const _).sub hd.sq)
variable (e : Bool)
theorem additive_data : Formula univ (Additive.data e) := by
  have hq : Formula univ (fun x : ℝ × Plane => q e x.2) := (Code.second.peak e).action e
  have hL : Formula univ (fun x : ℝ × Plane => length x.2) := Code.second.snd.sub Code.second.fst
  exact hq.pair (((hq.mul hL.exp).add (Code.first.mul hL)).pair (Code.first.div hq fun _ _ => (q_pos _ _).ne'))
theorem openValid : IsOpen {w | Valid e w} := by
  have h : Continuous (fun w : ℝ × Plane => length w.2) := by unfold length; fun_prop
  have hd : Continuous (fun w : ℝ × Plane => |w.1/q e w.2|) := by
    have hv : Continuous (Additive.data e) := continuous_iff_continuousAt.mpr fun _ => (analytic_data e _).continuousAt
    exact hv.snd.snd.abs
  exact (isOpen_lt continuous_const h).inter (isOpen_lt hd continuous_const)
theorem upper_data : Formula {w | Valid e w} (fun w => upper (Additive.data e w)) := by
  have hq := (additive_data e).fst
  have hL : Formula univ (fun x : ℝ × Plane => length x.2) := Code.second.snd.sub Code.second.fst
  refine ((hq.mul hL.exp).mono (subset_univ _)).congr (openValid e) ?_
  intro x hx
  dsimp only
  rw [Additive.upper,(show Valid e x from hx).span_eq]
  rfl
theorem endUnit_data (r : ℝ) : Formula {w | Valid e w} (fun w => endUnit r (Additive.data e w)) := by
  have hm {w} (h : Valid e w) : 0 < corrected (Additive.data e w) := h.corner.pos.trans_le h.corner.order
  have hv := (upper_data e).div ((additive_data e).snd.fst.mono (subset_univ _)) (fun _ h => (hm h).ne')
  exact ((Code.const r).mul (hv.log (fun _ h => div_pos (mul_pos (q_pos _ _) (Real.exp_pos _)) (hm h)))).exp
theorem additive_coeff (B : Box Q n) :
    Formula {w | Valid e (w.1.2.2,w.2)} (Additive.coeff e B) := by
  let V := {w : Box.Params Q n × Plane | Valid e (w.1.2.2,w.2)}
  have hk : Formula V (fun w => (w.1.2.2,w.2)) := Code.first.snd.snd.pair Code.second
  have ha := (amplitudes B).mono (subset_univ V)
  have hu (r) := (endUnit_data e r).comp hk (fun _ hx => hx)
  refine Code.first.fst.pair ((Code.pi fun i => ?_).pair (hk.map (additive_data e)))
  exact (ha.proj i).ite _ ((ha.proj i).mul (hu _))
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeAdditive
section -- module Hilbert16.Interior.BridgeAnnulus
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac Hilbert16.Interior.Additive
variable {Q X : Type}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {U : Set X} {m n : ℕ}
theorem affine_data : Formula {w | Positive w} Additive.affine := by
  let V := {w | Positive w}
  have ha : Formula V (fun w => w.2.1) := Code.second.fst
  have hb : Formula V (fun w => w.2.2) := Code.second.snd
  have hp (w) (h : w ∈ V) : 0 < w.2.1 := h.pos
  have ht := (hb.div ha fun w h => (hp w h).ne').log fun w h => div_pos ((hp w h).trans h.up) (hp w h)
  exact ha.pair ((hb.add (Code.first.mul ht)).pair (Code.first.div ha fun w h => (hp w h).ne'))
theorem normalize_data (e : Bool) (r β : ℝ) : Formula {w | Corner w} (normalize e r β) := by
  let V := {w | Corner w}
  have ha : Formula V (Additive.anchor e) := by cases e; exact Code.second.fst; exact Code.first
  have hb : Formula V lower := Code.first
  have hd : Formula V delta := Code.second.snd
  have hx := ha.log fun _ h => (show Corner _ from h).anchor_pos e
  have hy := hb.log fun _ h => (show Corner _ from h).pos
  exact (((Code.const β).mul hx).add ((Code.const _).mul (ha.add ((hd.mul hb).mul hy)))).exp
theorem list_data (D : ListData n) {a : X → Amplitudes n} {v : X → Params}
    (ha : Formula U a) (hv : Formula U v) (hc : ∀ x ∈ U, Corner (v x)) :
    Formula U (fun x => D.coeff (a x) (v x)) :=
  Code.pi fun i => (ha.proj i).mul ((normalize_data _ _ _).comp hv hc)
theorem annulus_coeff (S : Profile m) (E : Profile n) (β : Amplitudes n) :
    Formula {w | Positive (w.1.2.2,w.2)} (Annulus.coeff (Q := Q) S E β) := by
  let V := {w : Annulus.Info Q m n × Plane | Positive (w.1.2.2,w.2)}
  have hk : Formula V (fun w => (w.1.2.2,w.2)) := Code.first.snd.snd.pair Code.second
  have hv := affine_data.comp hk (fun _ h => h)
  have hc (w) (h : w ∈ V) := (show Positive (w.1.2.2,w.2) from h).corner
  exact (Code.first.fst.fst.pair (list_data _ Code.first.fst.snd hv hc)).pair
    ((list_data _ Code.first.snd.fst hv hc).pair hv)
theorem Margins.annulus {O : Domain Q} {S : Profile m} {E : Profile n} {β : Amplitudes n} {K : Set Q}
    {d ρ R δ : ℝ} {f : KernelArg (Annulus.Ordinary Q m) n → ℝ} (h : Margins O)
    (A : Annulus.Kit f K d ρ R S E β) : Margins (A.dom O δ) :=
  ((h.pull Code.first).both ((amplitudes _).pull Code.second)).inputBox _ _ _ _
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeAnnulus
section -- module Hilbert16.Interior.BridgeCone
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac TwoClock
variable {Q X Y : Type}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {U : Set X} {m n : ℕ}
theorem Code.rates (R : Rates n) {p : X → Plane} {a : X → Amplitudes n} {k : X → ℝ}
    (ha : Formula U a) (hk : Formula U k) (hp : Formula U p) :
    Formula U (fun x => R.coeff (a x) (k x) (p x)) :=
  Code.pi fun i => (ha.proj i).mul (Code.wave _ ((Code.const _).add ((Code.const _).mul hk)) (hp.peak _))
theorem Margins.product {A : Domain X} {B : Domain Y} (hA : Margins A) (hB : Margins B) :
    Margins (TwoClock.product A B) := (hA.pull Code.first).both (hB.pull Code.second)
variable (C : Cone m n)
theorem cone_coeff : Formula univ (C.coeff (Q := Q)) := by
  let V := Info Q m n × Plane
  have hk : Formula univ (fun x : V => x.1.2.2) := Code.first.snd.snd
  have hL : Formula univ (fun x : V => x.2.2-x.2.1) := Code.second.snd.sub Code.second.fst
  exact (Code.first.fst.fst.pair (Code.rates C.slow Code.first.fst.snd hk Code.second)).pair
    ((Code.rates C.fast Code.first.snd.fst hk Code.second).pair (hL.pair (hk.mul hL)))
theorem rate_speed (R : Rates n) (i : Fin n) (U : Set Plane) : Formula U (fun p => R.speed p i) :=
  ((Code.const _).mul Code.first).add ((Code.const _).mul Code.second)
theorem Margins.region : Margins C.region := by
  unfold Cone.region
  apply Margins.both
  · exact ((whole.restrict Code.first).restrict (Code.second.sub ((Code.const _).mul Code.first))).restrict
      (((Code.const _).mul Code.first).sub Code.second)
  exact (all (fun i => whole.restrict (rate_speed C.slow i _))).both
    (all fun i => whole.restrict ((rate_speed C.fast i _).sub ((Code.const _).mul Code.first)))
theorem Margins.cone {O : Domain Q} (h : Margins O) (d δ : ℝ) : Margins (C.domain O d δ) :=
  ((h.product (amplitudes d)).product ((amplitudes δ).product (region C))).product (whole.window Code.var)
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeCone
section -- module Hilbert16.Interior.BridgeRules
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac
variable {P Q X Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {T : Set Atom} {m n : ℕ}
public def WrittenEntry (T : Set Atom) (L : Entry P) :=
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (S : Slots L.input.X Z) (b : Bool), Written T (L.rule Z S b)
theorem coeff_frame {D : Frame P} {g : P → X} {U : Set (X × Plane)} {f : X × Plane → Q}
    (hg : Formula (Prod.fst '' D.region.U) g) (hf : Formula U f)
    (hv : ∀ w ∈ D.base.U, (g w.1,(D.times w).2) ∈ U) :
    Formula (D.times '' D.base.U) (fun w => f (g w.1,w.2)) := by
  have hi : MapsTo Prod.fst (D.times '' D.base.U) (Prod.fst '' D.region.U) := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨_,((D.mem_pair _).mp hw.1).1,rfl⟩
  refine hf.comp ((hg.comp Code.first hi).pair Code.second) ?_
  rintro _ ⟨w,hw,rfl⟩
  exact hv _ hw
variable {B : Box Q n} {O : Domain Q} {K : Set Q} {ρ R : ℝ}
public def boxAtoms (T : Set Atom) (A : B.Kit O K ρ R) :=
  ∀ b, Code T (A.domain b).U (endpoint (B.model b).field)
theorem small (L : Box.Label P Q n) (hd : Framed L.D) (hg : Formula (Prod.fst '' L.D.region.U) L.g)
    (ho : Margins L.O) (hf : boxAtoms T L.A) : WrittenEntry T (.small L) := by
  intro Z _ _ _ S b
  exact (hd.graph (L.rule b) S (ho.box _ _) (coeff_frame hg (box_coeff _ _) (fun _ _ => mem_univ _))
    (hf b)).anchored.written
variable {D : Frame P} (g : P →L[ℝ] Box.Params Q n)
theorem box (A : B.Kit O K ρ R) (hd : Framed D) (ho : Margins O) (hf : boxAtoms T A) :
    WrittenEntry T (.box A D g) := by
  intro Z _ _ _ S b
  exact (hd.graph (A.rule D g b) S (ho.box _ _)
    (coeff_frame (.linear g) (box_coeff _ _) (fun _ _ => mem_univ _)) (hf b)).written
theorem root {B : Damped Q n} (A : B.Kit O K ρ R) {J : Domain Plane}
    (hd : Framed D) (ho : Margins O) (hj : Margins J) (hf : Code T (A.domain J).U (endpoint B.F)) :
    WrittenEntry T (.root A J D g) := by
  intro Z _ _ _ S b
  exact (hd.graph (A.rule J D g) S (ho.root _ hj)
    (coeff_frame (.linear g) (root_coeff _) (fun _ _ => mem_univ _)) hf).written
theorem large (A : Additive.Kit B O K ρ R) (up : Bool) (hd : Framed D) (ho : Margins O)
    (hf : Code T A.domain.U (endpoint ((Additive.kernel B.layers up).field B.f))) :
    WrittenEntry T (.large A D up g) := by
  intro Z _ _ _ S b
  exact ((hd.secure up g).graph (A.rule D up g) S (ho.inputBox _ _ _ _)
    (coeff_frame (.linear g) (additive_coeff _ _) (fun _ hw => Additive.valid_ends D up g hw)) hf).written
theorem two (L : TwoClock.Label P Q m n) (hd : Framed L.D) (hg : Formula (Prod.fst '' L.D.region.U) L.g)
    (ho : Margins L.O) (hf : Code T L.rule.dom.U (endpoint L.rule.F)) : WrittenEntry T (.two L) := by
  intro Z _ _ _ S b
  exact (hd.graph L.rule S (ho.cone _ _ _) (coeff_frame hg (cone_coeff _) (fun _ _ => mem_univ _)) hf).anchored.written
theorem annulus (L : Additive.Annulus.Label P Q m n) (hd : Framed L.D) (hg : Formula (Prod.fst '' L.D.region.U) L.g)
    (ho : Margins L.O) (hf : Code T L.rule.dom.U (endpoint L.rule.F)) : WrittenEntry T (.annulus L) := by
  intro Z _ _ _ S b
  exact (hd.graph L.rule S (ho.annulus _) (coeff_frame hg (annulus_coeff _ _ _) (fun _ hw => L.ready hw)) hf).anchored.written
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeRules
section -- module Hilbert16.Interior.BridgeAtlas
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
variable {P α : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {T : Set Atom} {d k : ℕ}
theorem written_rules {D : Fin k → Terminal P} (h : ∀ i, WrittenEntry T (D i).entry) (a : Choice k) :
    Written T (rules D d a) := by
  have hi := h a.1 _ (slots D d a.1) a.2.1
  dsimp only [rules]
  split
  · exact hi
  exact hi.flip
variable (A : Atlas d P α)
theorem written_system (h : ∀ i, WrittenEntry T (A.chart i).entry)
    (B : Connector.Transfer d) (w : A.prepared.Words) :
    Written T (Assembly.system (A.prepared.rules B w)) := by
  apply Written.system
  intro i
  unfold Assembly.Prepared.rules Assembly.zip
  split
  · exact written_connector _ _ _
  exact written_rules h _
theorem atlas_elimination (h : ∀ i, WrittenEntry T (A.chart i).entry) (ht : Tests T) :
    AtlasElimination d := by
  obtain ⟨B⟩ := Connector.transfer d
  exact ⟨P,α,inferInstance,inferInstance,inferInstance,A,B,
    fun w => (written_system A h B w).basic.eliminable ht⟩
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeAtlas
section -- module Hilbert16.Interior.Primitive
namespace Hilbert16.Interior.Root
open Dulac Set Filter Function
open scoped Topology
noncomputable section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {f : P × ℝ → ℝ}
theorem divide (hf : AnalyticAt ℝ f (p,0)) :
    ∃ A : P × ℝ → ℝ, AnalyticAt ℝ A (p,0) ∧
      (∀ᶠ w in 𝓝 (p,(0:ℝ)), f w = f (w.1,0) + w.2*A w) ∧
      (∀ᶠ a in 𝓝 p, HasDerivAt (fun t => f (a,t)) (A (a,0)) 0) := by
  obtain ⟨B,hB,_,h⟩ := Holonomy.difference (0,1) hf
  let k := fun w : P × ℝ => ((w.1,(0:ℝ)),w.2)
  have hk : AnalyticAt ℝ k (p,0) := (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  let A := B ∘ k
  have ha : AnalyticAt ℝ A (p,0) := hB.comp_of_eq hk rfl
  have he : ∀ᶠ w in 𝓝 (p,(0:ℝ)), f w = f (w.1,0) + w.2*A w := by
    filter_upwards [hk.continuousAt.tendsto.eventually h] with w hw
    have hv : ((w.1,(0:ℝ))+w.2 • ((0,1):P × ℝ)) = w := by ext <;> simp
    change f _ - _ = w.2*A w at hw
    dsimp only [k] at hw
    rw [hv] at hw
    linarith
  refine ⟨A,ha,he,?_⟩
  have hs : Tendsto (fun a => (a,(0:ℝ))) (𝓝 p) (𝓝 (p,0)) := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hs.eventually ha.eventually_analyticAt,hs.eventually he.eventually_nhds] with a hA he'
  have hh : HasDerivAt (fun t => f (a,0)+t*A (a,t)) (A (a,0)) 0 := by
    have ht := hA.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0:ℝ) a).prodMk (hasDerivAt_id' _))
    exact ((((hasDerivAt_id' _).mul ht).const_add _).congr_deriv (by simp))
  exact hh.congr_of_eventuallyEq ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually he')
theorem integrate [CompleteSpace P] (hf : AnalyticAt ℝ f (p,0)) :
    ∃ A : P × ℝ → ℝ, AnalyticAt ℝ A (p,0) ∧ (∀ᶠ a in 𝓝 p, A (a,0) = 0) ∧
      ∀ᶠ w in 𝓝 (p,(0:ℝ)), HasDerivAt (fun t => A (w.1,t)) (f w) w.2 := by
  let V := fun v : P × Plane => ((1:ℝ),f (v.1,v.2.1))
  have hv : AnalyticAt ℝ V (p,0,0) :=
    analyticAt_const.prod (hf.comp_of_eq (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)) rfl)
  obtain ⟨F,U,hU,d,hd,hF⟩ := GermFlow.analytic_local hv
  let k := fun a : P => (a,((0:ℝ),(0:ℝ)))
  have hk : AnalyticAt ℝ k p := analyticAt_id.prod analyticAt_const
  have hu : ∀ᶠ a in 𝓝 p, k a ∈ U := hk.continuousAt hU
  let A := fun w : P × ℝ => (F (k w.1,w.2)).2
  have hz : (0:ℝ) ∈ Ioo (-d) d := ⟨neg_neg_of_pos hd,hd⟩
  have h₀ := ((hF _ hu.self_of_nhds).2 0 hz).1
  refine ⟨A,analyticAt_snd.comp (h₀.comp_of_eq ((hk.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl),
    hu.mono (fun a ha => congrArg Prod.snd (hF _ ha).1),?_⟩
  filter_upwards [continuousAt_fst.tendsto.eventually hu,continuousAt_snd (isOpen_Ioo.mem_nhds hz)] with w hw ht
  obtain ⟨hi,hr⟩ := hF _ hw
  let g := fun t => (F (k w.1,t)).1 - t
  have hg (t) (ht : t ∈ Ioo (-d) d) : HasDerivAt g 0 t := by
    refine (((hr t ht).2.hasFDerivAt.fst.hasDerivAt).sub (hasDerivAt_id' t)).congr_deriv ?_
    simp [V]
  have he : g w.2 = g 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t hh => (hg t hh).differentiableAt.differentiableWithinAt) (fun t hh => (hg t hh).deriv) ht hz
  have he' : (F (k w.1,w.2)).1 = w.2 := by
    have h' : g 0 = 0 := by unfold g; rw [hi]; simp [k]
    exact sub_eq_zero.mp (he.trans h')
  refine (hr _ ht).2.hasFDerivAt.snd.hasDerivAt.congr_deriv ?_
  simp [V,he']
  rfl
end
end Hilbert16.Interior.Root
end -- module Hilbert16.Interior.Primitive
section -- module Hilbert16.Interior.Linearizer
namespace Hilbert16.Interior.Root
open Dulac Set Filter Function
open scoped Topology
noncomputable section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {p : P} {f : P × ℝ → ℝ} {x : ℝ}
public def slope (f : P × ℝ → ℝ) (w : P × ℝ) := deriv (fun t => f (w.1,t)) w.2
theorem centered (hf : AnalyticAt ℝ f (p,0)) (hz : ∀ᶠ a in 𝓝 p, f (a,0) = 0)
    (hn : slope f (p,0) ≠ 0) : ∃ b : P → ℝ, ∃ ψ : P × ℝ → ℝ,
    AnalyticAt ℝ b p ∧ AnalyticAt ℝ ψ (p,0) ∧
    (∀ᶠ a in 𝓝 p, HasDerivAt (fun t => f (a,t)) (b a) 0 ∧ ψ (a,0) = 0 ∧
      HasDerivAt (fun t => ψ (a,t)) 1 0) ∧
    ∀ᶠ w in 𝓝 (p,(0:ℝ)), f w * slope ψ w = b w.1 * ψ w := by
  obtain ⟨A,hA,h₁,hd⟩ := divide hf
  obtain ⟨K,hK,h₂,_⟩ := divide hA
  have he : A (p,0) ≠ 0 := hd.self_of_nhds.deriv ▸ hn
  let b := fun a => A (a,0)
  let g := fun w => -K w / A w
  have hg : AnalyticAt ℝ g (p,0) := hK.neg.div hA he
  obtain ⟨H,hH,hz',hD⟩ := integrate hg
  let ψ := fun w : P × ℝ => w.2 * Real.exp (H w)
  have hψ : AnalyticAt ℝ ψ (p,0) := analyticAt_snd.mul hH.rexp'
  have ht : ∀ᶠ w in 𝓝 (p,(0:ℝ)), HasDerivAt (fun t => ψ (w.1,t))
      (Real.exp (H w) * (1+w.2*g w)) w.2 := by
    filter_upwards [hD] with w hw
    exact ((hasDerivAt_id' w.2).mul hw.exp).congr_deriv (by ring)
  have hk : AnalyticAt ℝ (fun a => (a,(0:ℝ))) p := analyticAt_id.prod analyticAt_const
  refine ⟨b,ψ,hA.comp_of_eq hk rfl,hψ,?_,?_⟩
  · filter_upwards [hd,hz',hk.continuousAt.eventually ht] with a ha hz'' hh
    exact ⟨ha,by simp [ψ],by simpa [hz''] using hh⟩
  filter_upwards [h₁,h₂,continuousAt_fst.tendsto.eventually hz,hA.continuousAt.eventually_ne he,ht]
    with w hw₁ hw₂ hw₀ hw hψ'
  rw [hw₁,hw₀,zero_add,slope,hψ'.deriv]
  unfold ψ g b
  field_simp
  linear_combination w.2 * hw₂
theorem inverse (hf : AnalyticAt ℝ f (p,x)) (hz : f (p,x) = 0) (hn : slope f (p,x) ≠ 0) :
    ∃ g : P × ℝ → ℝ, AnalyticAt ℝ g (p,0) ∧ g (p,0) = x ∧
      (∀ᶠ w in 𝓝 (p,(0:ℝ)), f (w.1,g w) = w.2) ∧
      (∀ᶠ w in 𝓝 (p,x), g (w.1,f w) = w.2) := by
  let G := fun u : (P × ℝ) × ℝ => f (u.1.1,u.2)-u.1.2
  have ha : AnalyticAt ℝ G ((p,0),x) :=
    (hf.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl).sub
      (analyticAt_snd.comp analyticAt_fst)
  have hd : deriv (fun t => G ((p,0),t)) x ≠ 0 := by simpa [G,slope] using hn
  obtain ⟨g,h₀,hg,h₁,h₂⟩ := analytic_event ha hd
  refine ⟨g,hg,h₀,?_,?_⟩
  · filter_upwards [h₁] with u hu
    simpa [G,hz,sub_eq_zero] using hu
  let k := fun w : P × ℝ => ((w.1,f w),w.2)
  have hk : ContinuousAt k (p,x) := (continuousAt_fst.prodMk hf.continuousAt).prodMk continuousAt_snd
  have hk₀ : k (p,x) = ((p,0),x) := by simp [k,hz]
  filter_upwards [hk.eventually (hk₀.symm ▸ h₂)] with w hw
  exact hw.mp (by simp [G,k,hz])
end
end Hilbert16.Interior.Root
end -- module Hilbert16.Interior.Linearizer
section -- module Hilbert16.Interior.MovingRoot
namespace Hilbert16.Interior.Root
open Dulac Set Filter Function
open scoped Topology
noncomputable section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : P} {f : P × ℝ → ℝ} {x : ℝ}
public structure Change (f : P × ℝ → ℝ) (p : P) (x : ℝ) where
  c : P → ℝ
  b : P → ℝ
  ψ : P × ℝ → ℝ
  inv : P × ℝ → ℝ
  hc : AnalyticAt ℝ c p
  hb : AnalyticAt ℝ b p
  hψ : AnalyticAt ℝ ψ (p,x)
  hinv : AnalyticAt ℝ inv (p,0)
  initial : c p = x
  anchor : inv (p,0) = x
  simple : b p ≠ 0
  root : ∀ᶠ a in 𝓝 p,
    f (a,c a) = 0 ∧ b a = slope f (a,c a) ∧ ψ (a,c a) = 0 ∧ slope ψ (a,c a) = 1
  conjugacy : ∀ᶠ w in 𝓝 (p,x), f w * slope ψ w = b w.1 * ψ w
  left : ∀ᶠ w in 𝓝 (p,x), inv (w.1,ψ w) = w.2
  right : ∀ᶠ w in 𝓝 (p,(0:ℝ)), ψ (w.1,inv w) = w.2
theorem linearize [CompleteSpace P] (hf : AnalyticAt ℝ f (p,x))
    (hf₀ : f (p,x) = 0) (hn : slope f (p,x) ≠ 0) : Nonempty (Change f p x) := by
  obtain ⟨c,h₀,hc,hf',_⟩ := analytic_event hf hn
  let k := fun w : P × ℝ => (w.1,w.2 + c w.1)
  let j := fun w : P × ℝ => (w.1,w.2 - c w.1)
  have hk : AnalyticAt ℝ k (p,0) :=
    analyticAt_fst.prod (analyticAt_snd.add (hc.comp_of_eq analyticAt_fst rfl))
  have hj : AnalyticAt ℝ j (p,x) :=
    analyticAt_fst.prod (analyticAt_snd.sub (hc.comp_of_eq analyticAt_fst rfl))
  have hk₀ : k (p,0) = (p,x) := by simp [k,h₀]
  have hj₀ : j (p,x) = (p,0) := by simp [j,h₀]
  let F := f ∘ k
  have hz : ∀ᶠ a in 𝓝 p, F (a,0) = 0 := by simpa [F,k,hf₀] using hf'
  have hd (a) : slope F (a,0) = slope f (a,c a) := by
    simpa [slope,F,k] using deriv_comp_add_const (fun t => f (a,t)) (c a) 0
  have hn' : slope F (p,0) ≠ 0 := by rwa [hd,h₀]
  obtain ⟨b,φ,hb,hφ,hr,he⟩ := centered (hf.comp_of_eq hk hk₀) hz hn'
  let ψ := φ ∘ j
  have hψ : AnalyticAt ℝ ψ (p,x) := hφ.comp_of_eq hj hj₀
  have hv (w) : slope ψ w = slope φ (j w) :=
    deriv_comp_sub_const (fun t => φ (w.1,t)) (c w.1) w.2
  have hr' : ∀ᶠ a in 𝓝 p, f (a,c a) = 0 ∧ b a = slope f (a,c a) ∧
      ψ (a,c a) = 0 ∧ slope ψ (a,c a) = 1 := by
    filter_upwards [hf',hr] with a ha h
    have hi : j (a,c a) = (a,0) := by simp [j]
    exact ⟨ha.trans hf₀,h.1.deriv.symm.trans (hd a),by simpa [ψ,hi] using h.2.1,
      by rw [hv,hi]; exact h.2.2.deriv⟩
  have hi := hr'.self_of_nhds
  rw [h₀] at hi
  obtain ⟨v,ha,hv₀,hv₁,hv₂⟩ := inverse hψ hi.2.2.1 (by rw [hi.2.2.2]; exact one_ne_zero)
  refine ⟨⟨c,b,ψ,v,hc,hb,hψ,ha,h₀,hv₀,hi.2.1.symm ▸ hn,hr',?_,hv₂,hv₁⟩⟩
  filter_upwards [hj.continuousAt.eventually (hj₀.symm ▸ he)] with w hw
  rw [hv]
  simpa [ψ,k,j] using hw
variable (D : Change f p x) (X : P → P)
/-- Profile contribution in the new coordinate. -/
public def Change.force (w : P × ℝ) :=
  fderiv ℝ D.ψ (w.1,D.inv w) (X w.1,0)
theorem Change.analytic_force (hX : AnalyticAt ℝ X p) :
    AnalyticAt ℝ (D.force X) (p,0) := by
  have ha : AnalyticAt ℝ (fun w : P × ℝ => (X w.1,(0:ℝ))) (p,0) :=
    (hX.comp_of_eq analyticAt_fst rfl).prod analyticAt_const
  have hg : AnalyticAt ℝ (fun w : P × ℝ => (w.1,D.inv w)) (p,0) := analyticAt_fst.prod D.hinv
  exact analytic_bilin (ContinuousLinearMap.apply ℝ ℝ) ha
    (D.hψ.fderiv.comp_of_eq hg (Prod.ext rfl D.anchor))
theorem Change.force_zero {a : P} (h : X a = 0) (z : ℝ) : D.force X (a,z) = 0 := by
  simp [force,h,Prod.mk_zero_zero]
theorem Change.transport : ∀ᶠ w in 𝓝 (p,x), ∀ A : ℝ,
    fderiv ℝ D.ψ w (X w.1,A*f w) = A*D.b w.1*D.ψ w + D.force X (w.1,D.ψ w) := by
  filter_upwards [D.hψ.eventually_analyticAt,D.left,D.conjugacy] with w hw hi he A
  have hd : slope D.ψ w = fderiv ℝ D.ψ w (0,1) :=
    (hw.differentiableAt.hasFDerivAt.comp_hasDerivAt w.2
      ((hasDerivAt_const _ w.1).prodMk (hasDerivAt_id' _))).deriv
  have hs : (X w.1,A*f w) = (A*f w) • ((0,1) : P × ℝ) + (X w.1,0) := by ext <;> simp
  unfold force
  rw [hi,hs,map_add,map_smul,smul_eq_mul,← hd,mul_assoc,he,mul_assoc]
end
end Hilbert16.Interior.Root
end -- module Hilbert16.Interior.MovingRoot
section -- module Hilbert16.Interior.Diagonal
namespace Hilbert16.Interior
open Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
variable (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
public structure Diagonal (n : ℕ) where
  proj : Fin (n+1) → X →L[ℝ] X
  rate : Fin (n+1) → ℤ
  decomp : ∀ x, ∑ i, proj i x = x
  orth : ∀ i j x, proj i (proj j x) = if i=j then proj j x else 0
  bound : ∀ i, ‖proj i‖ ≤ 1
namespace Diagonal
public abbrev FPS := FormalMultilinearSeries ℝ X ℝ
variable {X} {n : ℕ} (D : Diagonal X n)
public def orbit (x : X) (t : ℝ) := ∑ i, Real.exp ((D.rate i:ℝ)*t) • D.proj i x
public def velocity (x : X) := ∑ i, (D.rate i:ℝ) • D.proj i x
theorem orbit_zero (x : X) : D.orbit x 0 = x := by simp [orbit,D.decomp]
theorem orbit_deriv (x : X) : HasDerivAt (D.orbit x) (D.velocity x) 0 := by
  unfold orbit velocity
  apply HasDerivAt.fun_sum
  intro i _
  simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (D.rate i:ℝ)).exp.smul_const (D.proj i x))
theorem proj_orbit (x : X) (t : ℝ) (i : Fin (n+1)) :
    D.proj i (D.orbit x t) = Real.exp ((D.rate i:ℝ)*t) • D.proj i x := by
  simp [orbit,map_sum,D.orth,smul_ite]
public def weight {k : ℕ} (v : Fin k → Fin (n+1)) := ∑ i, D.rate (v i)
public def component (p : FPS X) {k : ℕ} (v : Fin k → Fin (n+1)) :=
  (p k).compContinuousLinearMap (fun i => D.proj (v i))
public def series (p : FPS X) (g : ℤ → ℝ) : FPS X := fun k =>
  ∑ v : Fin k → Fin (n+1), g (D.weight v) • D.component p v
theorem split (p : FPS X) (k : ℕ) (x : X) :
    p k (fun _ => x) = ∑ v : Fin k → Fin (n+1), D.component p v (fun _ => x) := by
  have h := (p k).map_sum (fun (_ : Fin k) i => D.proj i x)
  simp only [D.decomp] at h
  exact h
theorem component_orbit (p : FPS X) {k : ℕ} (v : Fin k → Fin (n+1)) (x : X) (t : ℝ) :
    D.component p v (fun _ => D.orbit x t) =
      Real.exp ((D.weight v:ℝ)*t)*D.component p v (fun _ => x) := by
  change p k (fun i => D.proj (v i) (D.orbit x t)) = _
  simp_rw [D.proj_orbit]
  rw [(p k).map_smul_univ,smul_eq_mul,← Real.exp_sum]
  congr 2
  simp [weight,Finset.sum_mul]
public def tangent (g : ℤ → ℝ) (a : ℤ) := (a:ℝ)*g a
theorem piece_deriv (p : FPS X) (g : ℤ → ℝ) (k : ℕ) (x : X) (t : ℝ) :
    HasDerivAt (fun s => D.series p g k (fun _ => D.orbit x s))
      (D.series p (tangent g) k (fun _ => D.orbit x t)) t := by
  simp only [series,sum_apply,smul_apply,smul_eq_mul,component_orbit,tangent]
  apply HasDerivAt.fun_sum
  intro v _
  refine (((((hasDerivAt_id' t).const_mul (D.weight v:ℝ)).exp.mul_const _).const_mul _).congr_deriv ?_)
  ring
theorem component_norm (p : FPS X) {k : ℕ} (v : Fin k → Fin (n+1)) :
    ‖D.component p v‖ ≤ ‖p k‖ := by
  have h := (p k).norm_compContinuousLinearMap_le (fun i => D.proj (v i))
  refine h.trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => D.bound _)
theorem series_norm (p : FPS X) {g : ℤ → ℝ} {C : ℝ} (h : ∀ a, |g a| ≤ C) (k : ℕ) :
    ‖D.series p g k‖ ≤ (n+1:ℝ)^k * (C*‖p k‖) := by
  have hC := (abs_nonneg _).trans (h 0)
  calc
    _ ≤ ∑ v : Fin k → Fin (n+1), ‖g (D.weight v) • D.component p v‖ := norm_sum_le _ _
    _ ≤ ∑ _v : Fin k → Fin (n+1), C*‖p k‖ := by
      apply Finset.sum_le_sum
      intro v _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (h _) (D.component_norm p v) (norm_nonneg _) hC
    _ = _ := by simp [nsmul_eq_mul]
end Diagonal
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.Diagonal
section -- module Hilbert16.Interior.Resummation
namespace Hilbert16.Interior.Diagonal
open Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {n : ℕ} (D : Diagonal X n) {p q : FPS X}
theorem radius_pos (hp : 0 < p.radius) {g : ℤ → ℝ} {C : ℝ} (h : ∀ i, |g i| ≤ C) :
    0 < (D.series p g).radius := by
  obtain ⟨r,h₀,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have h₁ : 0 < r := by exact_mod_cast h₀
  let s : ℝ≥0 := r/(n+1)
  have hs : 0 < s := div_pos h₁ (by positivity)
  have he : (n+1:ℝ)*(s:ℝ) = r := by
    simp only [s,NNReal.coe_div,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
    exact mul_div_cancel₀ _ (by positivity)
  refine lt_of_lt_of_le (show (0:ℝ≥0∞) < s by exact_mod_cast hs)
    ((D.series p g).le_radius_of_summable_norm ?_)
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg s.coe_nonneg _)) _
    ((p.summable_norm_mul_pow hr).mul_left C)
  intro k
  calc
    _ ≤ (n+1:ℝ)^k * (C*‖p k‖)*(s:ℝ)^k :=
      mul_le_mul_of_nonneg_right (D.series_norm p h k) (pow_nonneg s.coe_nonneg _)
    _ = C*(‖p k‖*(r:ℝ)^k) := by rw [← he,mul_pow]; ring
theorem norm_piece (p : FPS X) (k : ℕ) (x : X) {r : ℝ} (h : ‖x‖ ≤ r) :
    ‖p k (fun _ => x)‖ ≤ ‖p k‖ * r^k := by
  have he : ‖p k (fun _ => x)‖ ≤ ‖p k‖ * ‖x‖^k := by simpa using (p k).le_opNorm (fun _ => x)
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h k) (norm_nonneg _))
theorem sum_analytic (hp : 0 < p.radius) : AnalyticAt ℝ p.sum 0 :=
  ⟨p,p.radius,p.hasFPowerSeriesOnBall hp⟩
/-- A second convergent power series majorizes the derivatives
on a short physical orbit through any sufficiently small x. -/
theorem derivative_of_pieces (hp : 0 < p.radius) (hq : 0 < q.radius)
    (dh : ∀ k x t, HasDerivAt (fun s => p k (fun _ => D.orbit x s))
      (q k (fun _ => D.orbit x t)) t) :
    ∀ᶠ x in 𝓝 (0:X), fderiv ℝ p.sum x (D.velocity x) = q.sum x := by
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast hr
  have ha := sum_analytic hp
  filter_upwards [Metric.ball_mem_nhds (0:X) hr₀,ha.eventually_analyticAt,
    (p.hasFPowerSeriesOnBall hp).eventually_hasSum] with x hx hax hs
  have hd := D.orbit_deriv x
  have he : D.orbit x 0 ∈ Metric.ball 0 r := by rwa [D.orbit_zero]
  obtain ⟨d,h₀,hb⟩ := Metric.eventually_nhds_iff.mp (hd.continuousAt (Metric.isOpen_ball.mem_nhds he))
  have ht : (0:ℝ) ∈ Ioo (-d) d := ⟨neg_neg_of_pos h₀,h₀⟩
  have hbd (k) (y) (hy : y ∈ Ioo (-d) d) : ‖q k (fun _ => D.orbit x y)‖ ≤ ‖q k‖ * (r:ℝ)^k := by
    apply norm_piece
    have hh := hb (y := y) (by simpa using abs_lt.mpr hy)
    exact (mem_ball_zero_iff.mp hh).le
  have hinit : Summable (fun k => p k (fun _ => D.orbit x 0)) := by
    rw [D.orbit_zero]
    exact hs.summable
  have hsum := hasDerivAt_tsum_of_isPreconnected (q.summable_norm_mul_pow hr')
    isOpen_Ioo isPreconnected_Ioo (fun k y _ => dh k x y) hbd ht hinit ht
  rw [D.orbit_zero] at hsum
  exact (hax.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (D.orbit_zero x).symm).unique hsum
theorem derivative (hp : 0 < p.radius) {g : ℤ → ℝ} {A B : ℝ}
    (h : ∀ i, |g i| ≤ A) (ht : ∀ i, |tangent g i| ≤ B) :
    ∀ᶠ x in 𝓝 (0:X), fderiv ℝ (D.series p g).sum x (D.velocity x) = (D.series p (tangent g)).sum x :=
  D.derivative_of_pieces (D.radius_pos hp h) (D.radius_pos hp ht) (D.piece_deriv p g)
end
end Hilbert16.Interior.Diagonal
end -- module Hilbert16.Interior.Resummation
section -- module Hilbert16.Interior.Homological
namespace Hilbert16.Interior.Diagonal
open Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
public def res (m i : ℤ) : ℝ := if m+i = 0 then 1 else 0
public def divide (m i : ℤ) : ℝ := ((m+i:ℤ):ℝ)⁻¹
theorem res_bound (m i : ℤ) : |res m i| ≤ 1 := by unfold res; split <;> norm_num
theorem divide_bound (m i : ℤ) : |divide m i| ≤ 1 := by
  unfold divide
  by_cases h : m+i = 0
  · simp [h]
  have h₁ : 1 ≤ |((m+i:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs h
  rw [abs_inv]
  exact inv_le_one_of_one_le₀ h₁
theorem res_tangent (m i : ℤ) : tangent (res m) i = -(m:ℝ)*res m i := by
  unfold tangent res
  split
  · rename_i h
    have he : (m:ℝ)+i = 0 := by exact_mod_cast h
    linarith
  simp
theorem divide_tangent (m i : ℤ) : tangent (divide m) i = 1-(m:ℝ)*divide m i-res m i := by
  by_cases h : m+i = 0
  · simp [tangent,divide,res,h]
  have he : (m:ℝ)+i ≠ 0 := by exact_mod_cast h
  simp only [tangent,divide,res,h,↓reduceIte,Int.cast_add,sub_zero]
  field_simp
  ring
theorem res_tangent_bound (m i : ℤ) : |tangent (res m) i| ≤ |(m:ℝ)| := by
  rw [res_tangent,abs_mul,abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) (res_bound _ _)
theorem divide_tangent_bound (m i : ℤ) : |tangent (divide m) i| ≤ 1+|(m:ℝ)| + 1 := by
  rw [divide_tangent]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) (res_bound _ _))
  rw [abs_one,abs_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (divide_bound _ _))
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {n : ℕ} (D : Diagonal X n) (p : FPS X) (m : ℤ)
theorem res_piece (x : X) (k : ℕ) :
    D.series p (tangent (res m)) k (fun _ => x) =
      -(m:ℝ)*D.series p (res m) k (fun _ => x) := by
  simp only [series,sum_apply,smul_apply,smul_eq_mul,res_tangent,Finset.mul_sum,mul_assoc]
theorem divide_piece (x : X) (k : ℕ) :
    D.series p (tangent (divide m)) k (fun _ => x) =
      p k (fun _ => x) - (m:ℝ)*D.series p (divide m) k (fun _ => x) -
        D.series p (res m) k (fun _ => x) := by
  rw [D.split p k x]
  simp only [series,sum_apply,smul_apply,smul_eq_mul,divide_tangent,sub_mul,one_mul,
    Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
theorem divide_origin : (D.series p (divide 0)).sum 0 = 0 := by
  have h (k) : D.series p (divide 0) k (fun _ => 0) = 0 := by
    cases k
    · simp [series,divide,weight]
    exact (D.series p (divide 0) _).map_coord_zero 0 rfl
  simp [FormalMultilinearSeries.sum,h]
theorem decompose {f : X → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ H R : X → ℝ, AnalyticAt ℝ H 0 ∧ AnalyticAt ℝ R 0 ∧ (m = 0 → H 0 = 0) ∧
      ∀ᶠ x in 𝓝 0, f x = (m:ℝ)*H x + fderiv ℝ H x (D.velocity x) + R x ∧
        (m:ℝ)*R x + fderiv ℝ R x (D.velocity x) = 0 := by
  obtain ⟨p,hp⟩ := hf
  let u := D.series p (divide m)
  let v := D.series p (res m)
  have hu : 0 < u.radius := D.radius_pos hp.radius_pos (divide_bound m)
  have hv : 0 < v.radius := D.radius_pos hp.radius_pos (res_bound m)
  refine ⟨u.sum,v.sum,sum_analytic hu,sum_analytic hv,?_,?_⟩
  · rintro rfl
    exact D.divide_origin p
  filter_upwards [hp.eventually_hasSum,(u.hasFPowerSeriesOnBall hu).eventually_hasSum,
    (v.hasFPowerSeriesOnBall hv).eventually_hasSum,D.derivative hp.radius_pos (divide_bound m)
    (divide_tangent_bound m),D.derivative hp.radius_pos (res_bound m) (res_tangent_bound m)]
    with x h₁ h₂ h₃ h₄ h₅
  simp only [zero_add] at h₁ h₂ h₃
  have hs := ((h₁.sub (h₂.mul_left (m:ℝ))).sub h₃).tsum_eq
  have hr := (h₃.mul_left (-(m:ℝ))).tsum_eq
  change fderiv ℝ u.sum x (D.velocity x) = ∑' k, D.series p (tangent (divide m)) k (fun _ => x) at h₄
  change fderiv ℝ v.sum x (D.velocity x) = ∑' k, D.series p (tangent (res m)) k (fun _ => x) at h₅
  simp_rw [D.divide_piece] at h₄
  simp_rw [D.res_piece] at h₅
  exact ⟨by linarith [h₄.trans hs],by linarith [h₅.trans hr]⟩
end
end Hilbert16.Interior.Diagonal
end -- module Hilbert16.Interior.Homological
section -- module Hilbert16.Interior.Weights
namespace Hilbert16.Interior.Diagonal
open Set Filter Function
open scoped Topology
noncomputable section
public abbrev Space (P : Type) (n : ℕ) := P × (Fin n → ℝ)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
public def blocks : Fin (n+1) → Space P n →L[ℝ] Space P n :=
  Fin.cases ((ContinuousLinearMap.fst ℝ _ _).prod 0)
    (fun i => (0 : Space P n →L[ℝ] P).prod
      (((ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) i).comp (ContinuousLinearMap.proj i)).comp
        (ContinuousLinearMap.snd ℝ _ _)))
@[simp] theorem blocks_zero (x : Space P n) : blocks 0 x = (x.1,0) := rfl
@[simp] theorem blocks_succ (i : Fin n) (x : Space P n) :
    blocks i.succ x = (0,Pi.single i (x.2 i)) := rfl
theorem weighted_sum (r : Fin (n+1) → ℝ) (x : Space P n) :
    ∑ i, r i • blocks i x = (r 0 • x.1,fun j => r j.succ * x.2 j) := by
  rw [Fin.sum_univ_succ]
  ext j
  · simp [Prod.fst_sum]
  simp [Prod.snd_sum,Finset.sum_apply,Pi.single_apply,mul_ite]
public def profile (r : Fin n → ℤ) : Diagonal (Space P n) n where
  rate := Fin.cases 0 r
  proj := blocks
  decomp x := by simpa using weighted_sum (fun _ => 1) x
  orth i j x := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp
      | succ j => simp [Ne.symm (Fin.succ_ne_zero j)]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp
      | succ j =>
        by_cases h : i = j
        · subst j; simp
        simp [h]
  bound i := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    induction i using Fin.cases with
    | zero => simp [Prod.norm_def]
    | succ i =>
      rw [blocks_succ,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro j
      by_cases he : j = i
      · subst j
        simpa using (norm_le_pi_norm x.2 i).trans (norm_snd_le x)
      simp [he]
theorem profile_velocity (r : Fin n → ℤ) (x : Space P n) :
    (profile r).velocity x = (0,fun i => (r i:ℝ)*x.2 i) := by
  unfold velocity
  change ∑ i, ((Fin.cases (motive := fun _ => ℤ) 0 r i:ℤ):ℝ) • blocks i x = _
  simp [weighted_sum]
theorem denominator (s : Finset ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ r ∈ s, ∃ m : ℤ, (d:ℝ)*(r:ℝ) = m := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert r s _ ih =>
    obtain ⟨d,hd,hr⟩ := ih
    refine ⟨d*r.den,mul_pos hd r.den_pos,fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with hq | hq
    · subst q
      refine ⟨(d:ℤ)*r.num,?_⟩
      have he : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
      rw [Rat.cast_def,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_assoc,mul_div_cancel₀ _ he]
    obtain ⟨m,hm⟩ := hr q hq
    refine ⟨(r.den:ℤ)*m,?_⟩
    rw [Nat.cast_mul,Int.cast_mul,Int.cast_natCast,← hm]
    ring
end
end Hilbert16.Interior.Diagonal
end -- module Hilbert16.Interior.Weights
section -- module Hilbert16.Interior.Rational
namespace Hilbert16.Interior.Diagonal
open Set Filter Function
open scoped Topology
noncomputable section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
public def vector (r : Fin n → ℚ) (x : Space P n) : Space P n := (0,fun i => (r i:ℝ)*x.2 i)
omit [NormedSpace ℝ P] in
@[simp] theorem vector_zero (r : Fin n → ℚ) (p : P) : vector r (p,0) = 0 := by ext <;> simp [vector]
theorem analytic_vector (r : Fin n → ℚ) (w : Space P n) : AnalyticAt ℝ (vector r) w :=
  analyticAt_const.prod (analyticAt_pi_iff.mpr fun i =>
    analyticAt_const.mul (analyticAt_pi_iff.mp analyticAt_snd i))
public def lie (r : Fin n → ℚ) (f : Space P n → ℝ) (x : Space P n) := fderiv ℝ f x (vector r x)
theorem rational (r : Fin n → ℚ) (l : ℚ) {f : Space P n → ℝ} {p : P} (hf : AnalyticAt ℝ f (p,0)) :
    ∃ H R : Space P n → ℝ, AnalyticAt ℝ H (p,0) ∧ AnalyticAt ℝ R (p,0) ∧
      (l = 0 → H (p,0) = 0) ∧ ∀ᶠ x in 𝓝 (p,0), f x = (l:ℝ)*H x + lie r H x + R x ∧
        (l:ℝ)*R x + lie r R x = 0 := by
  obtain ⟨d,hd,hg⟩ := denominator (insert l (Finset.univ.image r))
  obtain ⟨m,hm⟩ := hg l (Finset.mem_insert_self ..)
  have hr (i) : ∃ k : ℤ, (d:ℝ)*(r i:ℝ) = k := hg _ (by simp)
  choose u hu using hr
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let D := profile (P := P) u
  let w : Space P n := (p,0)
  let k := fun x : Space P n => x+w
  let j := fun x : Space P n => x-w
  have hk : AnalyticAt ℝ k 0 := analyticAt_id.add analyticAt_const
  have hj : AnalyticAt ℝ j w := analyticAt_id.sub analyticAt_const
  have hj₀ : j w = 0 := sub_self _
  have hvel (x) : D.velocity (j x) = (d:ℝ) • vector r x := by
    rw [profile_velocity]
    ext i
    · simp [vector]
    simp [j,w,vector,← hu,mul_assoc]
  obtain ⟨H,R,hH,hR,h₀,he⟩ := D.decompose m (hf.comp_of_eq hk (zero_add w))
  let H' := fun x => (d:ℝ)*H (j x)
  let R' := R ∘ j
  refine ⟨H',R',analyticAt_const.mul (hH.comp_of_eq hj hj₀),hR.comp_of_eq hj hj₀,?_,?_⟩
  · intro hl
    have hz : m = 0 := by simpa [hl] using hm.symm
    change (d:ℝ)*H (j w) = 0
    rw [hj₀,h₀ hz,mul_zero]
  have hT : Tendsto j (𝓝 w) (𝓝 0) := hj₀ ▸ hj.continuousAt.tendsto
  filter_upwards [hT.eventually he,hT.eventually hH.eventually_analyticAt,hT.eventually hR.eventually_analyticAt]
    with x hx hy hz
  have hJ : HasFDerivAt j (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const w
  have hdH : lie r H' x = (d:ℝ)*fderiv ℝ H (j x) (vector r x) := by
    have h := ((hy.differentiableAt.hasFDerivAt.comp x hJ).const_mul (d:ℝ)).fderiv
    change fderiv ℝ H' x = _ at h
    rw [lie,h]
    rfl
  have hdR : lie r R' x = fderiv ℝ R (j x) (vector r x) := by
    rw [lie,show fderiv ℝ R' x = _ from (hz.differentiableAt.hasFDerivAt.comp x hJ).fderiv]
    rfl
  rw [hvel,← hm,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hx
  have hi : (f ∘ k) (j x) = f x := by simp [k,j]
  rw [hi] at hx
  rw [hdH,hdR]
  change f x = (l:ℝ)*((d:ℝ)*H (j x)) + _ + R (j x) ∧ (l:ℝ)*R (j x) + _ = 0
  refine ⟨by linarith [hx.1],?_⟩
  apply (mul_eq_zero.mp ?_).resolve_left hd'
  linarith [hx.2]
end
end Hilbert16.Interior.Diagonal
end -- module Hilbert16.Interior.Rational
section -- module Hilbert16.Interior.Reclock
namespace Hilbert16.Interior.Diagonal
open Filter Set Function
open scoped Topology ContDiff
noncomputable section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
  (r : Fin n → ℚ)
public def warp (g : Space P n → ℝ) (w : Space P n) : Space P n :=
  (w.1,fun i => w.2 i * Real.exp ((r i:ℝ)*g w))
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
@[simp] theorem warp_zero (g : Space P n → ℝ) (p : P) : warp r g (p,0) = (p,0) := by
  ext <;> simp [warp]
variable {g : Space P n → ℝ} {w : Space P n} {p : P}
theorem analytic_warp (h : AnalyticAt ℝ g w) : AnalyticAt ℝ (warp r g) w :=
  analyticAt_fst.prod (analyticAt_pi_iff.mpr fun i =>
    (analyticAt_pi_iff.mp analyticAt_snd i).mul (analyticAt_const.mul h).rexp')
theorem derivative_warp (h : AnalyticAt ℝ g w) (v : Space P n) :
    fderiv ℝ (warp r g) w v = (v.1,fun i =>
      Real.exp ((r i:ℝ)*g w)*(v.2 i+w.2 i*(r i:ℝ)*fderiv ℝ g w v)) := by
  have ha := (analytic_warp r h).differentiableAt.hasFDerivAt
  refine Prod.ext ?_ (funext fun i => ?_)
  · have hf := ha.fst.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := w))
    exact DFunLike.congr_fun hf v
  let L := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ P (Fin n → ℝ))
  have hf := L.hasFDerivAt.comp w ha
  have he := (h.differentiableAt.hasFDerivAt.const_mul (r i:ℝ)).exp
  have hd := (L.hasFDerivAt (x := w)).mul he
  have hh := DFunLike.congr_fun (hf.unique hd) v
  simp [L] at hh
  linarith
theorem warped_vector (h : AnalyticAt ℝ g w) :
    fderiv ℝ (warp r g) w (vector r w) = (1+lie r g w) • vector r (warp r g w) := by
  rw [derivative_warp _ h]
  ext i
  · simp [vector]
  simp [vector,warp,lie]
  ring
theorem warp_id (h : AnalyticAt ℝ g (p,0)) (hg : g (p,0) = 0) :
    HasFDerivAt (warp r g) (ContinuousLinearEquiv.refl ℝ (Space P n) : Space P n →L[ℝ] Space P n)
      (p,0) := by
  refine (analytic_warp r h).differentiableAt.hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  rw [derivative_warp _ h]
  simp [hg]
theorem inverse_warp [CompleteSpace P] (h : AnalyticAt ℝ g (p,0)) (hg : g (p,0) = 0) :
    ∃ inv : Space P n → Space P n, AnalyticAt ℝ inv (p,0) ∧ inv (p,0) = (p,0) ∧
      (∀ᶠ x in 𝓝 (p,0), inv (warp r g x) = x) ∧ (∀ᶠ y in 𝓝 (p,0), warp r g (inv y) = y) := by
  have hd := warp_id r h hg
  have hc := (analytic_warp r h).contDiffAt (n := ω)
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hc.hasStrictFDerivAt' hd hω
  let c := hc.localInverse hd hω
  have hl : ∀ᶠ x in 𝓝 (p,0), c (warp r g x) = x := hs.eventually_left_inverse
  have hr : ∀ᶠ y in 𝓝 (warp r g (p,0)), warp r g (c y) = y := hs.eventually_right_inverse
  have hb : AnalyticAt ℝ c (warp r g (p,0)) := (hc.to_localInverse hd hω).analyticAt
  have he := hl.self_of_nhds
  rw [warp_zero] at hr hb he
  exact ⟨c,hb,he,hl,hr⟩
end
end Hilbert16.Interior.Diagonal
end -- module Hilbert16.Interior.Reclock
section -- module Hilbert16.Interior.Correction
namespace Hilbert16.Interior.Diagonal
open Set Filter Function
open scoped Topology
noncomputable section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
  (r : Fin n → ℚ) (l : ℚ) {b : Space P n → ℝ} {p : P}
public def zeroProfiles (x : Space P n) : Space P n := (x.1,0)
public def divisor (H R g : Space P n → ℝ) (w : Space P n) :=
  (l:ℝ)*H (zeroProfiles w)*Real.exp ((l:ℝ)*g w)+R w
public structure Correction (b : Space P n → ℝ) (p : P) where
  H : Space P n → ℝ
  R : Space P n → ℝ
  g : Space P n → ℝ
  inv : Space P n → Space P n
  analytic_H : AnalyticAt ℝ H (p,0)
  analytic_R : AnalyticAt ℝ R (p,0)
  analytic_g : AnalyticAt ℝ g (p,0)
  analytic_inv : AnalyticAt ℝ inv (p,0)
  normalized : ∀ᶠ a in 𝓝 p, g (a,0) = 0
  anchor : inv (p,0) = (p,0)
  left : ∀ᶠ w in 𝓝 (p,0), inv (warp r g w) = w
  right : ∀ᶠ w in 𝓝 (p,0), warp r g (inv w) = w
  split : ∀ᶠ w in 𝓝 (p,0), b w = (l:ℝ)*H w + lie r H w + R w ∧
    (l:ℝ)*R w + lie r R w = 0
  solve : ∀ᶠ w in 𝓝 (p,0), H w = H (zeroProfiles w)*Real.exp ((l:ℝ)*g w) + R w*g w
  units : ∀ᶠ w in 𝓝 (p,0), divisor l H R g w ≠ 0 ∧
    1 + lie r g w = b w / divisor l H R g w ∧ 0 < 1 + lie r g w
theorem differentiate {H R g : Space P n → ℝ} {w : Space P n}
    (hH : AnalyticAt ℝ H (zeroProfiles w)) (hR : AnalyticAt ℝ R w) (hg : AnalyticAt ℝ g w)
    (he : ∀ᶠ v in 𝓝 w, H v = H (zeroProfiles v)*Real.exp ((l:ℝ)*g v) + R v*g v) :
    lie r H w = divisor l H R g w * lie r g w + lie r R w * g w := by
  let L : Space P n →L[ℝ] Space P n := (ContinuousLinearMap.fst ℝ _ _).prod 0
  have h₀ := hH.differentiableAt.hasFDerivAt.comp w L.hasFDerivAt
  have h₁ := hR.differentiableAt.hasFDerivAt
  have h₂ := hg.differentiableAt.hasFDerivAt
  have h₃ := (h₀.mul (h₂.const_mul (l:ℝ)).exp).add (h₁.mul h₂)
  have h₄ := (h₃.congr_of_eventuallyEq he).fderiv
  have hzero : L (vector r w) = 0 := rfl
  unfold lie
  rw [h₄]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,hzero,map_zero,smul_eq_mul,comp_apply]
  unfold divisor
  ring
theorem correction [CompleteSpace P] (hb : AnalyticAt ℝ b (p,0)) (hne : b (p,0) ≠ 0) :
    Nonempty (Correction r l b p) := by
  obtain ⟨H,R,hH,hR,_,he⟩ := rational r l hb
  let w : Space P n := (p,0)
  have hw : b w = (l:ℝ)*H w + R w := by simpa [lie] using he.self_of_nhds.1
  have hm : (l:ℝ)*H w + R w ≠ 0 := hw ▸ hne
  let F := fun y : Space P n × ℝ =>
    H (zeroProfiles y.1)*Real.exp ((l:ℝ)*y.2) + R y.1*y.2 - H y.1
  have hZ : AnalyticAt ℝ zeroProfiles w := analyticAt_fst.prod analyticAt_const
  have h₀ := hH.comp_of_eq hZ rfl
  have ha : AnalyticAt ℝ F (w,0) :=
    (((h₀.comp_of_eq analyticAt_fst rfl).mul (analyticAt_const.mul analyticAt_snd).rexp').add
      ((hR.comp_of_eq analyticAt_fst rfl).mul analyticAt_snd)).sub (hH.comp_of_eq analyticAt_fst rfl)
  have hz (a : P) : F ((a,0),0) = 0 := by simp [F,zeroProfiles]
  have hd : HasDerivAt (fun s => F (w,s)) ((l:ℝ)*H w + R w) 0 := by
    have h := hasDerivAt_id' (0:ℝ)
    refine (((((h.const_mul (l:ℝ)).exp.const_mul (H w)).add (h.const_mul (R w))).sub_const (H w)).congr_deriv ?_)
    simp [mul_comm]
  obtain ⟨g,hg₀,hg,hsol,hi⟩ := Dulac.analytic_event ha (hd.deriv.symm ▸ hm)
  have hsolve : ∀ᶠ x in 𝓝 w, H x = H (zeroProfiles x)*Real.exp ((l:ℝ)*g x) + R x*g x := by
    filter_upwards [hsol] with x hx
    exact (sub_eq_zero.mp (hx.trans (hz p))).symm
  have hnorm : ∀ᶠ a in 𝓝 p, g (a,0) = 0 := by
    have ht : Tendsto (fun a => ((a,0),0)) (𝓝 p) (𝓝 (w,(0:ℝ))) :=
      (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const
    exact (ht.eventually hi).mono fun a h => h.mp ((hz a).trans (hz p).symm)
  obtain ⟨v,hv,hv₀,hv₁,hv₂⟩ := inverse_warp r hg hg₀
  refine ⟨⟨H,R,g,v,hH,hR,hg,hv,hnorm,hv₀,hv₁,hv₂,he,hsolve,?_⟩⟩
  let A := divisor l H R g
  have hA : AnalyticAt ℝ A w := ((analyticAt_const.mul h₀).mul (analyticAt_const.mul hg).rexp').add hR
  have hA₀ : A w = b w := by simp [A,divisor,zeroProfiles,hg₀,hw,w]
  have hn : A w ≠ 0 := hA₀.symm ▸ hne
  have hp : 0 < b w/A w := by rw [hA₀,div_self hne]; exact zero_lt_one
  have hpos : ∀ᶠ x in 𝓝 w, 0 < b x / A x := (hb.div hA hn).continuousAt (Ioi_mem_nhds hp)
  filter_upwards [he,hsolve.eventually_nhds,hA.continuousAt.eventually_ne hn,hpos,
    hZ.continuousAt.eventually hH.eventually_analyticAt,hR.eventually_analyticAt,hg.eventually_analyticAt]
    with x hx hs hn' hp' hh hr ht
  have hk := differentiate r l hh hr ht hs
  have hu : 1 + lie r g x = b x / A x := by
    rw [eq_div_iff hn',hx.1,hk,hs.self_of_nhds]
    unfold A divisor
    linear_combination -g x * hx.2
  exact ⟨hn',hu,hu.symm ▸ hp'⟩
end
end Hilbert16.Interior.Diagonal
end -- module Hilbert16.Interior.Correction
section -- module Hilbert16.Interior.Resonance
namespace Hilbert16.Interior.Diagonal
open Set Filter Function
open scoped Topology
noncomputable section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
  {r : Fin n → ℚ} {l : ℚ} {b : Space P n → ℝ} {p : P}
public def monomials (r : Fin n → ℚ) (x : Space P n) (t : ℝ) : Space P n :=
  (x.1,fun i => x.2 i * Real.exp ((r i:ℝ)*t))
theorem monomial_deriv (r : Fin n → ℚ) (x : Space P n) (t : ℝ) :
    HasDerivAt (monomials r x) (vector r (monomials r x t)) t := by
  refine (hasDerivAt_const _ x.1).prodMk (hasDerivAt_pi.mpr fun i => ?_)
  exact ((((hasDerivAt_id' t).const_mul (r i:ℝ)).exp.const_mul (x.2 i)).congr_deriv (by
    dsimp [monomials]; ring))
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem warp_monomials (r : Fin n → ℚ) (g : Space P n → ℝ) (x : Space P n) (t : ℝ) :
    warp r g (monomials r x t) = monomials r x (t + g (monomials r x t)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp [monomials,warp,mul_add,Real.exp_add,mul_assoc]
namespace Correction
variable (C : Correction r l b p)
public def unit (w : Space P n) := divisor l C.H C.R C.g w
public def rate (w : Space P n) := 1 + lie r C.g w
public structure At (w : Space P n) : Prop where
  analytic_R : AnalyticAt ℝ C.R w
  analytic_g : AnalyticAt ℝ C.g w
  left : C.inv (warp r C.g w) = w
  invariant : (l:ℝ)*C.R w + lie r C.R w = 0
  nonzero : C.unit w ≠ 0
  factor : b w = C.unit w * C.rate w
  positive : 0 < C.rate w
theorem near : ∀ᶠ w in 𝓝 (p,0), C.At w := by
  filter_upwards [C.analytic_R.eventually_analyticAt,C.analytic_g.eventually_analyticAt,C.left,C.split,C.units]
    with w ha hg hi hs hu
  have he := (eq_div_iff hu.1).mp hu.2.1
  exact ⟨ha,hg,hi,hs.2,hu.1,he.symm.trans (mul_comm ..),hu.2.2⟩
theorem origin : ∀ᶠ a in 𝓝 p, b (a,0) = (l:ℝ)*C.H (a,0) + C.R (a,0) ∧
    (l:ℝ)*C.R (a,0) = 0 := by
  have ht : Tendsto (fun a : P => (a,0)) (𝓝 p) (𝓝 ((p,0):Space P n)) :=
    continuousAt_id.prodMk continuousAt_const
  simpa [lie] using ht.eventually C.split
theorem shifted (h : l ≠ 0) : ∀ᶠ a in 𝓝 p, C.H (a,0) = b (a,0)/(l:ℝ) ∧ C.R (a,0) = 0 := by
  have hl : (l:ℝ) ≠ 0 := by exact_mod_cast h
  filter_upwards [C.origin] with a ha
  have hi := (mul_eq_zero.mp ha.2).resolve_left hl
  exact ⟨(eq_div_iff hl).mpr (by linarith [ha.1]),hi⟩
theorem analytic_unit : AnalyticAt ℝ C.unit (p,0) :=
  ((analyticAt_const.mul (C.analytic_H.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl)).mul
    (analyticAt_const.mul C.analytic_g).rexp').add C.analytic_R
public def time (x : Space P n) (t : ℝ) := t+C.g (monomials r x t)
public def invariant (B : ℝ) (x : Space P n) (t : ℝ) := B*Real.exp ((l:ℝ)*t)*C.R (monomials r x t)
variable {x : Space P n} {t : ℝ}
theorem time_deriv (h : C.At (monomials r x t)) :
    HasDerivAt (C.time x) (C.rate (monomials r x t)) t :=
  (hasDerivAt_id' t).add
    (h.analytic_g.differentiableAt.hasFDerivAt.comp_hasDerivAt t (monomial_deriv r x t))
theorem invariant_deriv (h : C.At (monomials r x t)) (B : ℝ) : HasDerivAt (C.invariant B x) 0 t := by
  have ha := (((hasDerivAt_id' t).const_mul (l:ℝ)).exp).const_mul B
  have hr := h.analytic_R.differentiableAt.hasFDerivAt.comp_hasDerivAt t (monomial_deriv r x t)
  refine (ha.mul hr).congr_deriv ?_
  have hi := h.invariant
  unfold lie at hi
  simp only [mul_one,comp_apply]
  linear_combination B*Real.exp ((l:ℝ)*t) * hi
theorem constant {s t : ℝ} (hst : s < t) (h : ∀ u ∈ Icc s t, C.At (monomials r x u)) (B : ℝ) :
    ∀ u ∈ Icc s t, C.invariant B x u = C.invariant B x s :=
  constant_of_derivWithin_zero
    (fun u hu => (C.invariant_deriv (h u hu) B).differentiableAt.differentiableWithinAt)
    (fun u hu => (C.invariant_deriv (h _ (Ico_subset_Icc_self hu)) B).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hst u (Ico_subset_Icc_self hu)))
end Correction
end
end Hilbert16.Interior.Diagonal
end -- module Hilbert16.Interior.Resonance
end
namespace H16_SM
open scoped Classical Topology
public def m19 : Prop := type_of% @Hilbert16.Interior.Diagonal.Correction.constant
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m19
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → H16_SM.m8 → H16_SM.m9 → H16_SM.m10 → H16_SM.m11 → H16_SM.m12 → H16_SM.m13 → H16_SM.m14 → H16_SM.m15 → H16_SM.m16 → H16_SM.m17 → H16_SM.m18 → H16_SM.m19 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
