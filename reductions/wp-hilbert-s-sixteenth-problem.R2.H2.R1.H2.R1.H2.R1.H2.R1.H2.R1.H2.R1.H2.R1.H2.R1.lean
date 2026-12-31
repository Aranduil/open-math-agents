import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[9] wrapped on R_A. -/
section
variable [_ca : H16CutA]
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Defects
private theorem poly_exp : ∀ (C : Real) (N : Nat) {a : Real},LT.lt (0 : Real) a → Filter.Eventually (fun (x : Real) => LE.le (HMul.hMul C (HPow.hPow x N)) (Real.exp (HMul.hMul a x))) Filter.atTop := @H16CutA.t17 _ca
end Hilbert16.Defects
namespace Hilbert16.Defects.Rate
private theorem mono : ∀ {S : Set Real} (g : Defects.Rate S),Convex Real S → MonotoneOn (val g) S := @H16CutA.t11 _ca
end Hilbert16.Defects.Rate
namespace Hilbert16.Elimination
private theorem analytic_vertical : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {f : Prod P Real → Real} {q : Prod P Real},AnalyticAt Real f q → ∀ (k : Nat),AnalyticAt Real (vertical f k) q := @H16CutA.t138 _ca
private theorem bounded_coeff : ∀ {m j : Nat} {c : Nat → Real} {B : Real},LT.lt j (HSub.hSub m (1 : Nat)) → LE.le (mass m c) B → LE.le (abs (c j)) (Max.max (1 : Real) B) := @H16CutA.t142 _ca
private theorem contact : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {l : Filter P} {f : Prod P Real → Real} {t : Real} {m : Nat},LT.lt (0 : Nat) m → ∀ {c : Real},Ne c (0 : Real) → Filter.Eventually (fun (q : Prod P Real) => AnalyticAt Real f q) (SProd.sprod l (nhds t)) → Filter.Tendsto (vertical f m) (SProd.sprod l (nhds t)) (nhds c) → Filter.Tendsto (vertical f (HSub.hSub m (1 : Nat))) (SProd.sprod l (nhds t)) (nhds (0 : Real)) → Nonempty (Coordinate l (vertical f (HSub.hSub m (1 : Nat))) t) := @H16CutA.t143 _ca
private theorem exists_contact : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {l : Filter P} {f : Prod P Real → Real} {t : Real} {m : Nat},LE.le (2 : Nat) m → ∀ {g : Real},Ne g (0 : Real) → Filter.Eventually (fun (q : Prod P Real) => AnalyticAt Real f q) (SProd.sprod l (nhds t)) → Filter.Tendsto (vertical f m) (SProd.sprod l (nhds t)) (nhds g) → (∀ (j : Nat),LT.lt j m → Filter.Tendsto (vertical f j) (SProd.sprod l (nhds t)) (nhds (0 : Real))) → Nonempty (Contact l f t m) := @H16CutA.t144 _ca
private theorem mass_rescale : ∀ (m : Nat) (c : Nat → Real) (s : Real),Eq (mass m (quotients m c s)) (HDiv.hDiv (mass m c) (HPow.hPow s (HMul.hMul (2 : Nat) (Nat.factorial m)))) := @H16CutA.t146 _ca
private theorem vertical_succ : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {f : Prod P Real → Real} {m : Nat} {q : Prod P Real},DifferentiableAt Real (vertical f m) q → Eq (vertical f (HAdd.hAdd m (1 : Nat)) q) (DFunLike.coe (fderiv Real (vertical f m) q) (Prod.mk ((0 : P)) ((1 : Real)))) := @H16CutA.t149 _ca
@[simp] private theorem vertical_zero : ∀ {P : Type} (f : Prod P Real → Real),Eq (vertical f (0 : Nat)) f := @H16CutA.t150 _ca
end Hilbert16.Elimination
namespace Hilbert16.Elimination.Box
private theorem ordinary_near : ∀ {B : Elimination.Box} {p : Prod (X B) (Y B) → Prop},Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (ranges B) → Filter.Eventually (fun (y : Y B) => Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (SProd.sprod (free B) (nhds y))) (nhds (b B)) := @H16CutA.t49 _ca
private theorem ranges_le_nearby : ∀ (B : Elimination.Box),LE.le (ranges B) (nearby B) := @H16CutA.t50 _ca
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
namespace Hilbert16.Elimination.Box.Axis.CentreImage.BoundedLift
private theorem dim : ∀ {B D : Elimination.Box} {F : Elimination.Box.Scalar B} {A : Elimination.Box.Axis B} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} {R : Elimination.Box.Axis.CentreImage C D} (V : Elimination.Box.Axis.CentreImage.BoundedLift R),LE.le (Elimination.Box.dim D) (Elimination.Box.dim (Elimination.Box.Axis.rest A)) → LE.le (Elimination.Box.dim (box V)) (Elimination.Box.dim B) := @H16CutA.t20 _ca
end Hilbert16.Elimination.Box.Axis.CentreImage.BoundedLift
namespace Hilbert16.Elimination.Box.Axis.Order
private theorem data : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real} {A : Elimination.Box.Axis B} {m : Nat},Elimination.Box.Axis.Order A g m → Elimination.Box.Limits B F g → And (Ne (Elimination.jet (Elimination.Box.Axis.profile A g) (Elimination.Box.Axis.t A) m) (0 : Real)) (∀ (k : Nat),LT.lt k m → Filter.Tendsto (Elimination.vertical (Elimination.Box.Axis.field A F) k) (SProd.sprod (Elimination.Box.ranges (Elimination.Box.Axis.rest A)) (nhds (Elimination.Box.Axis.t A))) (nhds (0 : Real))) := @H16CutA.t25 _ca
end Hilbert16.Elimination.Box.Axis.Order
namespace Hilbert16.Elimination.Box.Axis.SectionWidth
private theorem bounded : ∀ {D B : Elimination.Box} {F : Elimination.Box.Scalar B} {A : Elimination.Box.Axis B} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} {E : Elimination.Box.Axis D} (T : Elimination.Box.Axis.SectionWidth C E),Exists fun (M : Real) => Filter.Eventually (fun (q : Prod Nat (Elimination.Box.Y D)) => LE.le (abs (HDiv.hDiv (numerator T q) (HPow.hPow (size T q) m))) M) (SProd.sprod Filter.atTop (nhds (Elimination.Box.b D))) := @H16CutA.t27 _ca
end Hilbert16.Elimination.Box.Axis.SectionWidth
namespace Hilbert16.Elimination.Box.Axis.Transverse
private theorem visible : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {A : Elimination.Box.Axis B} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} (h : Elimination.Box.Axis.Transverse C),Elimination.Floor.Visible (floor h) (comp (Elimination.Contact.H C) (Elimination.Box.atHit (Elimination.Box.Axis.rest A))) := @H16CutA.t28 _ca
end Hilbert16.Elimination.Box.Axis.Transverse
namespace Hilbert16.Elimination.Box.Identical
private theorem not_isolated : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B},Elimination.Box.Identical B F → Not (Elimination.Box.Isolated B F) := @H16CutA.t36 _ca
end Hilbert16.Elimination.Box.Identical
namespace Hilbert16.Elimination.Box.Isolated
private theorem transfer : ∀ {B : Elimination.Box} {F G : Elimination.Box.Scalar B},Elimination.Box.Isolated B F → Elimination.Box.SameZeros B F G → Elimination.Box.Isolated B G := @H16CutA.t38 _ca
end Hilbert16.Elimination.Box.Isolated
namespace Hilbert16.Elimination.Box.Limits
private theorem values : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real},Elimination.Box.Limits B F g → Filter.Tendsto F (Elimination.Box.ranges B) (nhds (g (Elimination.Box.b B))) := @H16CutA.t47 _ca
end Hilbert16.Elimination.Box.Limits
namespace Hilbert16.Elimination.Calculus
private theorem exact : ∀ (K : Elimination.Calculus) (B : Elimination.Box) (F : Elimination.Box.Scalar B),eligible K B F → Not (Elimination.Box.Isolated B F) := @H16CutA.t54 _ca
end Hilbert16.Elimination.Calculus
namespace Hilbert16.Elimination.Chart
private theorem basic : ∀ (B : Elimination.Chart) (a : Flags.Exponent (n B)),Unit B (Elimination.Scales.monomial (W B) a) a := @H16CutA.t67 _ca
private theorem compatible_sub : ∀ (B : Elimination.Chart) (σ : Nat → Nat) (hs : StrictMono σ),Compatible B (sub B σ hs) (Elimination.Box.Change.subseq (box B) σ hs) := @H16CutA.t68 _ca
private theorem monomial_of_stable : ∀ {B : Elimination.Chart} {F : Scalar B},Elimination.Box.Stable (box B) F → Monomial B F := @H16CutA.t70 _ca
end Hilbert16.Elimination.Chart
namespace Hilbert16.Elimination.Chart.Compatible
private theorem compose : ∀ {B D E : Elimination.Chart} {R : Elimination.Box.Change (Elimination.Chart.box B) (Elimination.Chart.box D)} {S : Elimination.Box.Change (Elimination.Chart.box D) (Elimination.Chart.box E)},Elimination.Chart.Compatible B D R → Elimination.Chart.Compatible D E S → Elimination.Chart.Compatible B E (Elimination.Box.Change.compose R S) := @H16CutA.t61 _ca
private theorem pull : ∀ {B D : Elimination.Chart} {F : Elimination.Chart.Scalar B} {R : Elimination.Box.Change (Elimination.Chart.box B) (Elimination.Chart.box D)},Elimination.Chart.Compatible B D R → Elimination.Chart.Monomial B F → Elimination.Chart.Monomial D (comp F (Elimination.Box.Change.map R)) := @H16CutA.t62 _ca
end Hilbert16.Elimination.Chart.Compatible
namespace Hilbert16.Elimination.Chart.Monomial
private theorem congr : ∀ {B : Elimination.Chart} {F G : Elimination.Chart.Scalar B},Elimination.Chart.Monomial B F → Filter.EventuallyEq (Elimination.Box.slices (Elimination.Chart.box B)) (comp F (Elimination.Box.slice (Elimination.Chart.box B))) (comp G (Elimination.Box.slice (Elimination.Chart.box B))) → Elimination.Chart.Monomial B G := @H16CutA.t63 _ca
private theorem mul : ∀ {B : Elimination.Chart} {F G : Elimination.Chart.Scalar B},Elimination.Chart.Monomial B F → Elimination.Chart.Monomial B G → Elimination.Chart.Monomial B (HMul.hMul F G) := @H16CutA.t64 _ca
end Hilbert16.Elimination.Chart.Monomial
namespace Hilbert16.Elimination.Contact
private theorem divided_bound : ∀ {ι : Type} {s : Filter ι} {m : Nat} {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {l : Filter P} {f : Prod P Real → Real} {t : Real} (C : Elimination.Contact l f t m) {p : ι → P} {r u : ι → Real} {v M : Real},Filter.Tendsto p s l → Filter.Tendsto r s (nhds (0 : Real)) → Filter.Eventually (fun (i : ι) => Ne (r i) (0 : Real)) s → Filter.Tendsto u s (nhds v) → Filter.Eventually (fun (i : ι) => LE.le (HDiv.hDiv (H C (p i)) (HPow.hPow (r i) (HMul.hMul (2 : Nat) (Nat.factorial m)))) M) s → Exists fun (B : Real) => Filter.Eventually (fun (i : ι) => LE.le (abs (divided C (p i) (r i) (u i))) B) s := @H16CutA.t71 _ca
private theorem divided_limit : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {ι : Type} {l : Filter P} {s : Filter ι} {f : Prod P Real → Real} {t : Real} {m : Nat} (C : Elimination.Contact l f t m) {p : ι → P} {r u : ι → Real} {v : Real} {c : Nat → Real},Filter.Tendsto p s l → Filter.Tendsto r s (nhds (0 : Real)) → Filter.Eventually (fun (i : ι) => Ne (r i) (0 : Real)) s → Filter.Tendsto u s (nhds v) → (∀ (j : Nat),LT.lt j (HSub.hSub m (1 : Nat)) → Filter.Tendsto (fun (i : ι) => Elimination.quotients m (coeff C (p i)) (r i) j) s (nhds (c j))) → Filter.Tendsto (fun (i : ι) => divided C (p i) (r i) (u i)) s (nhds (Polynomial.eval v (Elimination.leading m (g C) c))) := @H16CutA.t72 _ca
end Hilbert16.Elimination.Contact
namespace Hilbert16.Elimination.Floor
private theorem moderate_const : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] (c : E),Moderate D fun (x : ι) => c := @H16CutA.t103 _ca
private theorem moderate_of_bounded : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {B : Real},Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (f i)) B) l → Moderate D f := @H16CutA.t104 _ca
private theorem moderate_of_limit : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {v : E},Filter.Tendsto f l (nhds v) → Moderate D f := @H16CutA.t105 _ca
end Hilbert16.Elimination.Floor
namespace Hilbert16.Elimination.Floor.Moderate
private theorem add : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D g → Elimination.Floor.Moderate D fun (i : ι) => HAdd.hAdd (f i) (g i) := @H16CutA.t76 _ca
private theorem congr : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Moderate D f → Filter.EventuallyEq l f g → Elimination.Floor.Moderate D g := @H16CutA.t78 _ca
private theorem norm : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E},Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D fun (i : ι) => Norm.norm (f i) := @H16CutA.t79 _ca
private theorem of_le : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {g : ι → F},Elimination.Floor.Moderate D f → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (g i)) (Norm.norm (f i))) l → Elimination.Floor.Moderate D g := @H16CutA.t80 _ca
private theorem prodMk : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {g : ι → F},Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D g → Elimination.Floor.Moderate D fun (i : ι) => (Prod.mk (f i) (g i)) := @H16CutA.t81 _ca
private theorem product : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {H : Type} [inst_2 : NormedAddCommGroup H] {g : ι → F} {z : ι → H},Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D g → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (z i)) (HMul.hMul (Norm.norm (f i)) (Norm.norm (g i)))) l → Elimination.Floor.Moderate D z := @H16CutA.t82 _ca
end Hilbert16.Elimination.Floor.Moderate
namespace Hilbert16.Elimination.Floor.Negligible
private theorem div : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f g : ι → Real},Elimination.Floor.Negligible D f → Elimination.Floor.Visible D g → Elimination.Floor.Negligible D fun (i : ι) => HDiv.hDiv (f i) (g i) := @H16CutA.t85 _ca
private theorem zero : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Negligible D f → Filter.Tendsto f l (nhds (0 : Real)) := @H16CutA.t90 _ca
end Hilbert16.Elimination.Floor.Negligible
namespace Hilbert16.Elimination.Floor.Visible
private theorem congr : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Visible D f → Filter.EventuallyEq l f g → Elimination.Floor.Visible D g := @H16CutA.t91 _ca
private theorem factor : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v w : ι → Real},Elimination.Floor.Visible D u → Elimination.Floor.Moderate D v → Filter.Eventually (fun (i : ι) => Eq (u i) (HMul.hMul (v i) (w i))) l → Elimination.Floor.Visible D w := @H16CutA.t92 _ca
private theorem inverse : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Visible D f → Elimination.Floor.Moderate D fun (i : ι) => Inv.inv (f i) := @H16CutA.t93 _ca
private theorem nonzero : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E},Elimination.Floor.Visible D f → Filter.Eventually (fun (i : ι) => Ne (f i) (0 : E)) l := @H16CutA.t95 _ca
private theorem of_pow : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u : ι → Real} {n : Nat},(Elimination.Floor.Visible D fun (i : ι) => HPow.hPow (u i) n) → LT.lt (0 : Nat) n → Filter.Tendsto u l (nhds (0 : Real)) → Elimination.Floor.Visible D u := @H16CutA.t98 _ca
private theorem pow : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Visible D f → ∀ (k : Nat),Elimination.Floor.Visible D fun (i : ι) => HPow.hPow (f i) k := @H16CutA.t100 _ca
private theorem pull : ∀ {ι : Type} {κ : Type} {l : Filter ι} {k : Filter κ} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {s : κ → ι},Elimination.Floor.Visible D f → ∀ (hs : Filter.Tendsto s k l),Elimination.Floor.Visible (Elimination.Floor.pull D hs) (comp f s) := @H16CutA.t101 _ca
end Hilbert16.Elimination.Floor.Visible
namespace Hilbert16.Elimination.Scales
private theorem regular_monomial : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) (d : Flags.Exponent n),Regular D (monomial D d) := @H16CutA.t134 _ca
private theorem regular_ordinary : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) {f : Elimination.Box.Y B → Real},AnalyticAt Real f (Elimination.Box.b B) → Regular D fun (q : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => f (Prod.snd q) := @H16CutA.t135 _ca
private theorem same : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) (a : Flags.Exponent n) (F : Elimination.Box.Scalar B),Elimination.Box.SameZeros B F (normalize D a F) := @H16CutA.t136 _ca
end Hilbert16.Elimination.Scales
namespace Hilbert16.Elimination.Scales.Differentiated
private theorem bounded : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B},Elimination.Scales.Differentiated W F → Elimination.Box.BoundedValues B F → Exists fun (g : Elimination.Box.Y B → Real) => And (Elimination.Box.Converges B F g) (Elimination.Box.Limits B F g) := @H16CutA.t115 _ca
private theorem limits : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B},Elimination.Scales.Differentiated W F → ∀ {g : Elimination.Box.Y B → Real},AnalyticAt Real g (Elimination.Box.b B) → Elimination.Box.Converges B F g → Elimination.Box.Limits B F g := @H16CutA.t116 _ca
end Hilbert16.Elimination.Scales.Differentiated
namespace Hilbert16.Elimination.Scales.First
private theorem small : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {F : Elimination.Box.Scalar B} (H : Elimination.Scales.First D F),LT.lt (0 : Flags.Exponent n) (order H) → Elimination.Box.Small B F := @H16CutA.t118 _ca
end Hilbert16.Elimination.Scales.First
namespace Hilbert16.Elimination.Scales.Regular
private theorem congr : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f g : Elimination.Box.Scalar B},Elimination.Scales.Regular D f → Filter.EventuallyEq (Elimination.Box.nearby B) f g → Elimination.Scales.Regular D g := @H16CutA.t120 _ca
end Hilbert16.Elimination.Scales.Regular
namespace Hilbert16.Flags
private theorem controls_of_remainder : ∀ {β : Type} {g : Filter β} {x y : β → Real} {c : Real},LT.lt (0 : Real) c → Filter.Tendsto y g Filter.atTop → Asymptotics.IsLittleO g (HSub.hSub x (HSMul.hSMul c y)) y → And (Filter.Eventually (fun (a : β) => And (LE.le (HMul.hMul (HDiv.hDiv c (2 : Real)) (y a)) (x a)) (LE.le (x a) (HMul.hMul (HMul.hMul (2 : Real) c) (y a)))) g) (Asymptotics.IsBigO g y x) := @H16CutA.t402 _ca
@[simp] private theorem point_zero : ∀ (u : Real),Eq (point u (0 : Real)) (Complex.ofReal u) := @H16CutA.t413 _ca
end Hilbert16.Flags
namespace Hilbert16.Flags.Layout
private theorem exists_fixed : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n),Exists fun (M : Real) => Fixed L M := @H16CutA.t336 _ca
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Approach
private theorem comp : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : β → α} {u : β → Real} {π : γ → β},Flags.Layout.Approach L m a u → Filter.Tendsto π s m → Flags.Layout.Approach L s (comp a π) (comp u π) := @H16CutA.t206 _ca
end Hilbert16.Flags.Layout.Approach
namespace Hilbert16.Flags.Layout.Ray.Rates
private theorem W_grows : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))},Flags.Layout.Ray.Rates R i → Filter.Tendsto (Flags.Layout.Ray.W R i) g Filter.atTop := @H16CutA.t265 _ca
private theorem W_small : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i j : Fin (HAdd.hAdd n (1 : Nat))},Flags.Layout.Ray.Rates R i → Flags.Layout.Ray.Rates R j → LT.lt j i → Asymptotics.IsLittleO g (Flags.Layout.Ray.W R j) (Flags.Layout.Ray.W R i) := @H16CutA.t266 _ca
end Hilbert16.Flags.Layout.Ray.Rates
namespace Hilbert16.Flags.Layout.Ray.Smooth
private theorem D_grows : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g},Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Filter.Tendsto (Flags.Layout.Ray.D R i) g Filter.atTop := @H16CutA.t281 _ca
private theorem amplitude : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => And (LE.le (HDiv.hDiv (Flags.Layout.Ray.Z R i (Prod.fst p)) (2 : Real)) (Norm.norm (Flags.sample (Flags.Layout.Ray.cZ R i) p))) (LE.le (Norm.norm (Flags.sample (Flags.Layout.Ray.cZ R i) p)) (HMul.hMul (2 : Real) (Flags.Layout.Ray.Z R i (Prod.fst p))))) (Flags.slab g w) := @H16CutA.t283 _ca
private theorem dep_remainder : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))},Flags.Layout.Ray.Smooth R → Flags.Layout.dep L i → (∀ (j : Fin (HAdd.hAdd n (1 : Nat))),LT.lt j i → Flags.Layout.Ray.Rates R j) → Asymptotics.IsLittleO g (HSub.hSub (Flags.Layout.Ray.D R i) (HSMul.hSMul (Flags.Layout.coeff L i (Flags.Layout.child L i)) (Flags.Layout.Ray.W R (Flags.Layout.child L i)))) (Flags.Layout.Ray.W R (Flags.Layout.child L i)) := @H16CutA.t290 _ca
private theorem rate_order : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i j : Fin (HAdd.hAdd n (1 : Nat))},Flags.Layout.Ray.Smooth R → LE.le j i → Filter.EventuallyLE g (Flags.Layout.Ray.D R j) (Flags.Layout.Ray.D R i) := @H16CutA.t294 _ca
private theorem rates : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g},Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Layout.Ray.Rates R i := @H16CutA.t295 _ca
private theorem width : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → ∀ (C : Real) (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Width g (fun (a : β) => HDiv.hDiv C (Flags.Layout.Ray.D R i a)) (Flags.Layout.Ray.D R i) := @H16CutA.t304 _ca
end Hilbert16.Flags.Layout.Ray.Smooth
namespace Hilbert16.Gluing
private theorem dbar_congr : ∀ {f g : Complex → Complex} {z : Complex},Filter.EventuallyEq (nhds z) f g → Eq (CauchyGreen.dbar f z) (CauchyGreen.dbar g z) := @H16CutA.t431 _ca
end Hilbert16.Gluing
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
section -- module Hilbert16.Transfer.Freeze.Change
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Transfer
variable {α X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  (l : Filter α) (R : α → ℝ) (f g : α → X)
public def Change : Prop := Tendsto (fun x => Real.exp (R x/2) * dist (f x) (g x)) l (𝓝 0)
namespace Change
variable {l R f g} {h k : α → Y} {a : X} {u : Filter α}
lemma mono (H : Change l R f g) (hu : u ≤ l) : Change u R f g := H.mono_left hu
lemma of_dist (hr : Tendsto R l atTop) (he : ∀ᶠ x in l,dist (f x) (g x) ≤ Real.exp (-R x)) :
    Change l R f g := by
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hr.atTop_div_const (by norm_num : (0:ℝ)<2)))
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [he] with x hx
  refine (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans_eq ?_
  simp only [comp_apply,← Real.exp_add]; congr 1; ring
lemma bound (H : Change l R f g) : ∀ᶠ x in l,dist (f x) (g x) ≤ Real.exp (-(R x/2)) := by
  filter_upwards [H.eventually (eventually_le_nhds one_pos)] with x hx
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hx
lemma gap (H : Change l R f g) (hr : Tendsto R l atTop) :
    Tendsto (fun x => f x - g x) l (𝓝 0) :=
  squeeze_zero_norm' (by simpa only [comp_apply,dist_eq_norm] using H.bound)
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hr.atTop_div_const (by norm_num : (0:ℝ)<2))))
lemma left (H : Change l R f g) (hr : Tendsto R l atTop) (hg : Tendsto g l (𝓝 a)) : Tendsto f l (𝓝 a) := by
  simpa only [zero_add,sub_add_cancel] using (H.gap hr).add hg
lemma dominate (H : Change l R f g) {C : ℝ}
    (he : ∀ᶠ x in l,dist (h x) (k x) ≤ C * dist (f x) (g x)) : Change l R h k := by
  have hh : Tendsto (fun x => C*(Real.exp (R x/2)*dist (f x) (g x))) l (𝓝 0) := by
    simpa only [mul_zero] using H.const_mul C
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ hh
  exact he.mono fun _ hx => (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans_eq (mul_left_comm _ _ _)
lemma analytic [NormedSpace ℂ X] [NormedSpace ℂ Y] [CompleteSpace Y] (H : Change l R f g)
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 a)) {F : X → Y} (hF : AnalyticAt ℂ F a) :
    Change l R (fun x => F (f x)) (fun x => F (g x)) := by
  obtain ⟨K,V,hV,hK⟩ := (hF.contDiffAt (n := 1)).exists_lipschitzOnWith
  exact H.dominate ((hf.eventually hV).and (hg.eventually hV) |>.mono fun _ h => hK.dist_le_mul _ h.1 _ h.2)
lemma prod (H : Change l R f g) (H' : Change l R h k) :
    Change l R (fun x => (f x,h x)) (fun x => (g x,k x)) := by
  have hh := H.max H'
  rw [max_self] at hh
  exact hh.congr' (.of_forall fun _ => (mul_max_of_nonneg _ _ (Real.exp_pos _).le).symm)
lemma add {h k : α → X} (H : Change l R f g) (H' : Change l R h k) :
    Change l R (fun x => f x + h x) (fun x => g x + k x) := by
  have hh := Tendsto.add H H'
  rw [add_zero] at hh
  refine squeeze_zero' (.of_forall fun _ => by positivity) (.of_forall fun _ => ?_) hh
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_add_add_le _ _ _ _) (Real.exp_pos _).le
lemma pi {I : Type} [Fintype I] {f g : α → I → X}
    (H : ∀ j,Change l R (fun x => f x j) (fun x => g x j)) : Change l R f g := by
  have hh := tendsto_finsetSum Finset.univ (fun j _ => H j)
  rw [Finset.sum_const_zero] at hh
  refine squeeze_zero' (.of_forall fun _ => by positivity) (.of_forall fun x => ?_) hh
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((dist_pi_le_iff (Finset.sum_nonneg fun _ _ => dist_nonneg)).mpr fun j => ?_)
    (Real.exp_pos _).le
  exact Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ j)
lemma exp_ratio {f g : α → ℂ} (H : Change l R f g) (hr : Tendsto R l atTop) :
    Change l R (fun x => Complex.exp (f x)/Complex.exp (g x)) (fun _ => 1) := by
  have hh : Change l R (fun x => f x-g x) (fun _ => 0) := by
    simpa only [Change,dist_zero_right,dist_eq_norm,sub_zero] using H
  simpa only [Complex.exp_sub,Complex.exp_zero] using hh.analytic (H.gap hr) tendsto_const_nhds analyticAt_cexp
lemma exp {f g : α → ℂ} (H : Change l R f g) (hr : Tendsto R l atTop)
    {C : ℝ} (hc : ∀ᶠ x in l,‖Complex.exp (g x)‖ ≤ C) :
    Change l R (fun x => Complex.exp (f x)) (fun x => Complex.exp (g x)) := by
  refine (H.exp_ratio hr).dominate (C := C) (hc.mono fun x hx => ?_)
  simp only [dist_eq_norm]
  calc
    _ = ‖Complex.exp (g x) * (Complex.exp (f x) / Complex.exp (g x) - 1)‖ := by
      rw [mul_sub,mul_div_cancel₀ _ (Complex.exp_ne_zero _),mul_one]
    _ ≤ _ := by rw [norm_mul]; gcongr
end Change
end Hilbert16.Transfer
end
end -- module Hilbert16.Transfer.Freeze.Change
section -- module Hilbert16.Transfer.Freeze.Affine
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i j : Fin (n+1)} {e : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {c : Fin (n+1) → ℝ} {g : Y → ℂ} {z : Point n Y}
public def affineValue (c : Fin (n+1) → ℝ) (g : Y → ℂ) (z : Point n Y) := (∑ j,(c j:ℂ)*z.1 j) + g z.2
public def depLog (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (j) := affineValue (L.coeff j) (bg j)
public def depScale (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (j) (z : Point n Y) :=
  Complex.exp (L.depLog bg j z)
lemma affine_lower (hc : ∀ j,c j ≠ 0 → j ≤ i) (z : Point n Y) :
    affineValue c g (lowerPoint i z) = affineValue c g z := by
  refine congrArg (fun w => w + g z.2) (Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : c j = 0
  · simp [h]
  rw [show (lowerPoint i z).1 j = z.1 j from if_pos (hc j h)]
lemma Balanced.depScale (h : L.Balanced bg z) (hd : L.dep j) (hi : L.child j ≤ i) :
    L.depScale bg j (lowerPoint i z) = z.1 j := by
  rw [Layout.depScale,depLog,affine_lower (fun _ h => (L.coeff_le_child h).trans hi)]
  exact (h _ hd).symm
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma affine_analytic (hg : AnalyticAt ℂ g z.2) : AnalyticAt ℂ (affineValue c g) z := by
  refine (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ?_).add (hg.comp_of_eq analyticAt_snd rfl)
  exact ((ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst
namespace Moving
variable [m.NeBot] (h : T.Inputs bg J K ord) (i : Fin (n+1)) (e : ℝ)
include h
lemma Inputs.halo_balanced : ∀ᶠ v in T.halo ord i e,L.Balanced bg (T.point ord v.1) :=
  (T.halo_proj ord i e).eventually (h.active_balanced i e)
lemma Inputs.ord_change (hg : AnalyticOnNhd ℂ g J) :
    Change (T.halo ord i e) (fun v => T.re i v.1) (fun v => g v.2.2) (fun v => g (ord v.1)) := by
  have ha := Change.of_dist (T.halo_large ord i e) (T.halo_ord ord i e)
  intro s hs
  exact h.band.halo_compact i e fun u hu y hy ho ht =>
    ((ha.mono hu).analytic ht ho (hg y (h.subset hy))).eventually hs
lemma Inputs.halo_ord_bound (hg : AnalyticOnNhd ℂ g J) :
    ∃ C,∀ᶠ v in T.halo ord i e,AnalyticAt ℂ g v.2.2 ∧ ‖g v.2.2‖ ≤ C := by
  obtain ⟨C,hC⟩ := (h.band.compact.image_of_continuousOn (hg.continuousOn.mono h.subset).norm).bddAbove
  refine ⟨C+1,h.band.halo_compact i e fun u _ y hy _ ht => ?_⟩
  have ha := hg y (h.subset hy)
  exact (ht.eventually ha.eventually_analyticAt).and
    ((ha.continuousAt.norm.tendsto.comp ht).eventually (eventually_le_nhds ((hC (mem_image_of_mem _ hy)).trans_lt (lt_add_one C))))
lemma Inputs.affine_change (hc : ∀ j,c j ≠ 0 → j ≤ i) (hg : AnalyticOnNhd ℂ g J) :
    Change (T.halo ord i e) (fun v => T.re i v.1)
      (fun v => affineValue c g v.2) (fun v => affineValue c g (T.point ord v.1)) := by
  let D := ∑ j, |c j|
  have hs := Change.of_dist (T.halo_large ord i e) (T.halo_mem ord i e)
  have hh : Change (T.halo ord i e) (fun v => T.re i v.1)
      (fun v => ∑ j,(c j:ℂ)*v.2.1 j) (fun v => T.layer c Finset.univ v.1) := by
    refine hs.dominate (C := D) (.of_forall fun v => ?_)
    rw [dist_eq_norm,layer,← Finset.sum_sub_distrib,show D = ∑ j,|c j| from rfl,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    by_cases hj : c j = 0
    · simp [hj]
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,← dist_eq_norm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have he : (lowerPoint i (T.point ord v.1)).1 j = T.Z j v.1 := if_pos (hc j hj)
    rw [← he]
    exact (dist_le_pi_dist _ _ _).trans (le_max_left _ _)
  exact hh.add (h.ord_change i e hg)
lemma Inputs.halo_affine (hA : 0 < A) (hc : ∀ j,c j ≠ 0 → j ≤ i) (hg : AnalyticOnNhd ℂ g J) :
    ∃ C ≥ (0:ℝ),∀ᶠ v in T.halo ord i e,AnalyticAt ℂ (affineValue c g) v.2 ∧
      |(affineValue c g v.2).re| ≤ C*(1+T.re i v.1) := by
  obtain ⟨D,hD,hd⟩ := T.layer_linear c hA (S := Finset.univ) (fun j _ => hc j) 0
  obtain ⟨C,hC⟩ := (h.band.compact.image_of_continuousOn (hg.continuousOn.mono h.subset).norm).bddAbove
  obtain ⟨_,ha⟩ := h.halo_ord_bound i e hg
  have hr := T.halo_large ord i e
  have hh := ((h.affine_change i e hc hg).gap hr).norm
  rw [norm_zero] at hh
  refine ⟨D+|C|+1,by positivity,?_⟩
  filter_upwards [ha,hr.eventually_ge_atTop 0,(T.halo_zone ord i e).eventually hd,
    (T.halo_zone ord i e).eventually (h.band.higher (Fin.zero_le _)).mem,
    hh.eventually (eventually_le_nhds one_pos)] with v ha hr hd hv hh
  have ht : |(affineValue c g (T.point ord v.1)).re| ≤ D*T.re i v.1 + |C| :=
    (abs_add_le _ _).trans (add_le_add hd ((Complex.abs_re_le_norm _).trans ((hC (mem_image_of_mem _ hv)).trans (le_abs_self _))))
  have he := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re] at he
  exact ⟨affine_analytic ha.1,by linarith [abs_sub_abs_le_abs_sub (affineValue c g v.2).re (affineValue c g (T.point ord v.1)).re,
    (mul_nonneg (abs_nonneg C) hr)]⟩
lemma Inputs.scale_ratio (hd : L.dep j) (hc : L.child j ≤ i) (hg : AnalyticOnNhd ℂ (bg j) J) :
    Tendsto (fun v => L.depScale bg j v.2 / T.Z j v.1) (T.halo ord i e) (𝓝 1) := by
  have hr := T.halo_large ord i e
  have hh := (h.affine_change i e (fun _ h => (L.coeff_le_child h).trans hc) hg).exp_ratio hr
  refine (hh.left hr tendsto_const_nhds).congr' ?_
  filter_upwards [h.halo_balanced i e] with v hv
  exact congrArg (fun w => L.depScale bg j v.2/w) (hv j hd).symm
end Moving
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Freeze.Affine
section -- module Hilbert16.Transfer.Gevrey.RadiusJets
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Transfer.Gevrey
open AnalyticSeries
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {F : E → ℂ} {z : E} {D X r : ℝ} {k N : ℕ}
theorem radius_jets (N : ℕ) (D : ℝ) : ∃ M,∀ {F : E → ℂ} {z : E} {X r : ℝ},
    AnalyticAt ℂ F z → 1 ≤ X → Real.exp (-X) ≤ r → (F z).re ≤ D*X →
    Bound (fun w => F w - F z) z r 1 →
    ContDiffAt ℝ N (fun w => Real.exp (F w).re) z ∧
      ∀ k ≤ N,‖iteratedFDeriv ℝ k (fun w => Real.exp (F w).re) z‖ ≤ Real.exp (M*X) := by
  let H := (N:ℝ)*(N+1+1)
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨|(N.factorial:ℝ)|+D+N*H,?_⟩
  intro F z X r ha hX hr he hb
  have hu := zero_le_one.trans hX
  have hF : ContDiffAt ℝ N F z := ha.restrictScalars.contDiffAt
  have hR := Complex.reCLM.contDiff.contDiffAt.comp z hF
  refine ⟨hR.exp,fun k hk => ?_⟩
  have hA : 1 ≤ Real.exp (H*X) := Real.one_le_exp (mul_nonneg hH hu)
  have hC : ‖Complex.reCLM‖ ≤ 1 := Complex.reCLM.opNorm_le_bound zero_le_one (by
    intro x; change |x.re| ≤ 1*‖x‖; rw [one_mul]; exact Complex.abs_re_le_norm x)
  have hh := jet_comp (g := Real.exp) (A := Real.exp (H*X)) (B := Real.exp (D*X)) hR
    Real.contDiff_exp.contDiffAt hk (fun i hi hi' => ?_) (fun i _ => ?_)
  · refine hh.trans ?_
    rw [add_mul,add_mul _ _ X,Real.exp_add,Real.exp_add,show Real.exp ((N:ℝ)*H*X) = Real.exp (H*X)^N by rw [mul_assoc,Real.exp_nat_mul]]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Nat.factorial_le hk)).trans (constant_exp _ hX)) (Real.exp_pos _).le)
      (pow_le_pow_right₀ hA hk) (by positivity) (by positivity)
  · have hi' := hi'.trans hk
    have hb := hb.exp_jet (D := 1) zero_le_one hX (by rwa [one_mul]) hi'
    rw [jet_sub_const hF hi' (by omega),mul_one] at hb
    exact (Complex.reCLM.norm_iteratedFDeriv_comp_left hF (by exact_mod_cast hi')).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hC).trans (hb.trans (by simpa only [pow_one] using pow_le_pow_right₀ hA hi)))
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_eq_iterate,Real.iter_deriv_exp,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr he
end Hilbert16.Transfer.Gevrey
end
end -- module Hilbert16.Transfer.Gevrey.RadiusJets
section -- module Hilbert16.Transfer.Freeze.Radius
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer AnalyticSeries
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i j : Fin (n+1)} {e δ : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {c : Fin (n+1) → ℝ} {g : Y → ℂ}
public def depRadius (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (j) (δ : ℝ) (z : Point n Y) :=
  δ*‖L.depScale bg j z‖
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
namespace Moving
variable [m.NeBot] (h : T.Inputs bg J K ord) (e : ℝ)
include h
lemma Inputs.exp_jets (hA : 0 < A) (hc : ∀ j,c j ≠ 0 → j ≤ i) (hg : AnalyticOnNhd ℂ g J) (N : ℕ) :
    ∃ D,∀ᶠ x in T.points 0 (T.active i e),
      ContDiffAt ℝ N (fun w => Real.exp (affineValue c g w).re) (lowerPoint i (T.point ord x)) ∧
      ∀ k ≤ N,‖iteratedFDeriv ℝ k (fun w => Real.exp (affineValue c g w).re) (lowerPoint i (T.point ord x))‖ ≤
        Real.exp (D*(1+T.re i x)) := by
  obtain ⟨D,_,hd⟩ := h.halo_affine i e hA hc hg
  obtain ⟨M,hM⟩ := Gevrey.radius_jets (E := Point n Y) N D
  have ha := ((h.affine_change i e hc hg).gap (T.halo_large ord i e)).norm
  rw [norm_zero] at ha
  refine ⟨M,?_⟩
  filter_upwards [(T.halo_iff ord i e).mp (hd.and (ha.eventually (eventually_le_nhds one_pos))),
    ((T.re_large i 0).eventually_ge_atTop 0).filter_mono (T.active_zone i e 0)] with x hx hp
  have hh := (hx _ (mem_closedBall_self (Real.exp_pos _).le)).1
  refine hM (r := Real.exp (-T.re i x)) hh.1 (by linarith) (Real.exp_le_exp.mpr (by linarith))
    ((le_abs_self _).trans hh.2) ⟨fun w hw => (hx w hw).1.1.sub analyticAt_const,fun w hw => ?_⟩
  rw [affine_lower hc]
  exact (hx w hw).2
lemma Inputs.radius_jets (hA : 0 < A) (hc : L.child j ≤ i) (hg : AnalyticOnNhd ℂ (bg j) J)
    (hδ : 0 < δ) (N : ℕ) :
    ∃ D,∀ᶠ x in T.points 0 (T.active i e),
      ContDiffAt ℝ N (L.depRadius bg j δ) (lowerPoint i (T.point ord x)) ∧
      ∀ k ≤ N,‖iteratedFDeriv ℝ k (L.depRadius bg j δ) (lowerPoint i (T.point ord x))‖ ≤ Real.exp (D*(1+T.re i x)) := by
  let a := fun y => (Real.log δ:ℂ)+bg j y
  have he : L.depRadius bg j δ = fun w => Real.exp (affineValue (L.coeff j) a w).re := by
    funext w
    unfold depRadius depScale depLog affineValue a
    rw [Complex.norm_exp,add_left_comm _ (↑(Real.log δ):ℂ),Complex.add_re (↑(Real.log δ):ℂ),
      Complex.ofReal_re,Real.exp_add,Real.exp_log hδ]
  rw [he]
  exact h.exp_jets e hA (fun _ ht => (L.coeff_le_child ht).trans hc)
    (fun y hy => analyticAt_const.add (hg y hy)) N
end Moving
variable {M C D : ℝ} {F : Point n Y → ℂ} {W : ℕ → Point n Y → ℂ}
theorem FreezingOn.gated (hM : 0 < M) (hj : L.dep j) (ho : i < j) (hc : L.child j ≤ i)
    (hg : AnalyticOnNhd ℂ (bg j) J) (hδ : 0 < δ) (hD : 0 ≤ D) (hd : D*δ ≤ 1/4) (hC : 0 ≤ C)
    (hr : ∀ z,L.Balanced bg z → F z = Gevrey.realize (L.depRadius bg j δ) W (lowerPoint i z))
    (hw : ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y},M ≤ A → T.Inputs bg J K ord → ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ᶠ v in T.halo ord i e,∀ k,AnalyticAt ℂ (W k) v.2 ∧ ‖W k v.2‖ ≤ Gevrey.major C (D/‖T.Z j v.1‖) k) :
    L.FreezingOn M bg J i F := by
  refine ⟨.gated j none δ (L.depRadius bg j δ) W,fun _ _ => rfl,?_⟩
  intro A hA β m _ B U p T ord K h
  filter_upwards [hw T hA h] with e hw N
  obtain ⟨E,hE⟩ := h.radius_jets e (hM.trans_le hA) hc hg hδ N
  apply T.Frozen_price
  refine T.freeze_cutoff (D := E) hj ho hc (by simp) hδ hD hd hC
    (.of_forall fun _ w hb he => (hr w hb).trans (congrArg _ he)) ?_ ?_ N
    (hE.mono fun _ hx => ⟨hx.1,fun k _ => hx.2 k⟩)
  · filter_upwards [h.active_balanced i e] with x hx
    rw [depRadius,hx.depScale hj hc]
    simp [compensated]
  filter_upwards [hw] with v hv k _
  simpa only [compensated,Option.elim_none,mul_one,Moving.point] using hv k
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Freeze.Radius
section -- module Hilbert16.Transfer.Freeze.Weight
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {L : Layout f l n} {M : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  {F G : Point n Y → ℂ} {c : Fin (n+1) → ℝ} {g : Y → ℂ} {S : Finset (Fin (n+1))}
lemma FreezingOn.of_halo (hr : ∀ z,L.Balanced bg z → F z = G (lowerPoint i z))
    (hw : ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y},M ≤ A → T.Inputs bg J K ord → ∀ᶠ e in 𝓝[>] (0:ℝ),∃ C,
      ∀ᶠ v in T.halo ord i e,AnalyticAt ℂ G v.2 ∧ ‖G v.2‖ ≤ Real.exp (C*(1+T.re i v.1))) :
    L.FreezingOn M bg J i F := by
  refine ⟨.holo G,fun _ _ => rfl,?_⟩
  intro A hA β m _ B U p T ord K h
  filter_upwards [hw T hA h] with e hw N
  obtain ⟨C,hC⟩ := hw
  apply T.Frozen_price
  exact T.freeze_hol (.of_forall fun _ w hb he => (hr w hb).trans (congrArg G he)) hC N
lemma FreezingOn.affine_weight (hM : 0 < M) (hc : ∀ j,c j ≠ 0 → j ≤ i) (hg : AnalyticOnNhd ℂ g J) (d : ℝ) :
    L.FreezingOn M bg J i (Expansion.weight (affineValue c g) d) := by
  refine FreezingOn.of_halo (G := Expansion.weight (affineValue c g) d)
    (fun z _ => congrArg (fun v => Complex.exp ((d:ℂ)*v)) (affine_lower hc z).symm) ?_
  intro β m _ A B U p T ord K hA h
  refine .of_forall fun e => ?_
  obtain ⟨D,_,hd⟩ := h.halo_affine i e (hM.trans_le hA) hc hg
  refine ⟨|d| * D,?_⟩
  filter_upwards [hd] with v hv
  refine ⟨(analyticAt_const.mul hv.1).cexp,?_⟩
  rw [Expansion.norm_weight,Real.exp_le_exp,mul_assoc]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv.2 (abs_nonneg _))
lemma FreezingOn.partial_weight (hM : 0 < M) (hc : ∀ j ∈ S,c j ≠ 0 → j ≤ i)
    (hg : AnalyticOnNhd ℂ g J) (d : ℝ) :
    L.FreezingOn M bg J i (Expansion.weight (fun z => (∑ j ∈ S,(c j:ℂ)*z.1 j)+g z.2) d) := by
  let u := fun j => if j ∈ S then c j else 0
  have hu : ∀ j,u j ≠ 0 → j ≤ i := by
    intro j hj
    by_cases h : j ∈ S
    · exact hc j h (by simpa [u,h] using hj)
    simp [u,h] at hj
  have he : affineValue u g = (fun z => (∑ j ∈ S,(c j:ℂ)*z.1 j)+g z.2) := by
    funext z
    simp only [affineValue,u,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [← he]
  exact FreezingOn.affine_weight hM hu hg d
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Freeze.Weight
section -- module Hilbert16.Flags.Freezing.Atom
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K : ℝ}
open Generated
variable {q : ℕ} {M : ℝ}
lemma raw_charge (h : q+1 ≤ n+1) (a : Exponent (q+1)) (z : Point n Y) :
    charge (rawStack h) a z = affineValue (extend h a) (fun _ => 0) z := by
  rw [affineValue,add_zero]
  have h₀ : charge (rawStack h) a z = ∑ j ∈ Finset.Iic (top h),(extend h a j:ℂ)*z.1 j := by
    refine Finset.sum_bij (fun u _ => down h u) (fun u _ => Finset.mem_Iic.mpr (down_le _ u)) ?_ ?_ ?_
    · intro u _ v _ he
      have ht := congrArg Fin.val he
      simp only [down_val] at ht
      exact Fin.ext (by omega)
    · intro j hj
      obtain ⟨u,hu⟩ := down_exists h (Finset.mem_Iic.mp hj)
      exact ⟨u,Finset.mem_univ _,hu⟩
    intro u _
    rw [extend_down]
    exact Complex.real_smul
  rw [h₀]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have ht : extend h a j = 0 := by_contra fun hn => hj (Finset.mem_Iic.mpr (extend_le h a hn))
  simp [ht]
lemma raw_weight (h : q+1 ≤ n+1) (a : Exponent (q+1)) :
    character (rawStack (Y := Y) h) (.ofAdd a) = Expansion.weight (affineValue (extend h a) (fun _ => 0)) (-1) := by
  funext z
  change Complex.exp (-charge _ _ z) = _
  simp [raw_charge,Expansion.weight]
lemma raw_lower (h : q+1 ≤ n+1) (a : Exponent (q+1)) (z : Point n Y) :
    character (rawStack h) (.ofAdd a) (lowerPoint (top h) z) = character (rawStack h) (.ofAdd a) z := by
  simp only [raw_weight,Expansion.weight,affine_lower (fun _ hx => extend_le h a hx)]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}
variable [IsScalarTower ℝ ℂ Y] {g : Y → ℂ}
lemma FreezingOn.ordinary (hg : AnalyticOnNhd ℂ g J) : L.FreezingOn M bg J i (g ∘ Prod.snd) := by
  refine FreezingOn.of_halo (G := g ∘ Prod.snd) (fun _ _ => rfl) ?_
  intro β m _ A B U p T ord K _ ho
  refine .of_forall fun e => ?_
  obtain ⟨C,hC⟩ := ho.halo_ord_bound i e hg
  refine ⟨|C|,?_⟩
  filter_upwards [hC,(T.halo_large ord i e).eventually_ge_atTop 0] with v hv hh
  exact ⟨hv.1.comp_of_eq analyticAt_snd rfl,hv.2.trans (jet_const_cost (le_add_of_nonneg_right hh) C)⟩
lemma FreezingOn.character (hM : 0 < M) (h : q+1 ≤ n+1) (a : Exponent (q+1)) :
    L.FreezingOn M bg J (top h) (Generated.character (rawStack h) (.ofAdd a)) := by
  rw [raw_weight]
  exact affine_weight hM (fun _ hx => extend_le h a hx) analyticOnNhd_const _
theorem FreezingOnTree.atom (hM : 0 < M) (h : q ≤ n+1) (a : Exponent q)
    (hg : AnalyticOnNhd ℂ g J) : L.FreezingOnTree M bg J (Tree.atom h a g) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨(FreezingOn.character hM h a).mul (.ordinary hg),fun t => ?_⟩
    rw [Tree.atom_next]
    split
    · exact ih _ _
    exact zero _
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Atom
section -- module Hilbert16.Flags.Freezing.Trim
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}
open Generated
variable {k : ℕ} {D : Tree n Y q} {h : q ≤ n+1} {bh : Fin (n+1) → Y → ℂ}
lemma FreezingSinceTree.trim (hf : L.FreezingSinceTree k M bg J D h) : L.FreezingSinceTree k M bg J D.trim h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨hf.1,fun t => ?_⟩
    rcases lt_trichotomy t 0 with ht|rfl|ht
    · rw [Tree.trim_next_neg _ ht];exact zero _
    · rw [Tree.trim_center];exact ih (hf.2 0)
    rw [Tree.trim_next_pos _ ht];exact hf.2 _
lemma FreezingSinceTree.eraseAt [IsScalarTower ℝ ℂ Y] (hf : L.FreezingSinceTree k M bg J D h)
    (hM : 0 < M) (hd : D.Legal J) (v : Exponent q) : L.FreezingSinceTree k M bg J (D.eraseAt h v) h :=
  hf.plus ((FreezingOnTree.atom hM h v (fun _ hy => (hd.analytic_array _ _ hy).neg)).since k)
lemma FrozenAt.change (hf : L.FrozenAt bg i F S N r C z)
    (he : ∀ᶠ y in 𝓝 z.2,∀ j,L.dep j → bg j y = bh j y) : L.FrozenAt bh i F S N r C z := by
  refine ⟨?_,hf.smooth,hf.hol,hf.agrees,hf.growth,hf.error⟩
  filter_upwards [hf.reads,(continuous_snd.tendsto (lowerPoint i z)).eventually he] with w hw he v hv hu
  refine hw v (fun j hj => ?_) hu
  have ht := congrArg Prod.snd hu
  change v.2 = w.2 at ht
  have hp := hv j hj
  rw [← ht] at he
  rw [he j hj]
  exact hp
lemma FreezingSince.change (hf : L.FreezingSince k M bg J i F)
    (he : ∀ y ∈ J,∀ᶠ u in 𝓝 y,∀ j,L.dep j → bg j u = bh j u) : L.FreezingSince k M bh J i F := by
  obtain ⟨S,hs,hS⟩ := hf
  refine ⟨S,hs,?_⟩
  intro A hA β m _ B U p T ord K ho
  filter_upwards [hS A hA T (ho.change (fun y hy => (he y hy).self_of_nhds))] with e ht N
  obtain ⟨r,hr,C,hC⟩ := ht N
  refine ⟨r,hr,C,?_⟩
  have hu := ((ho.band.higher (Fin.zero_le i)).mem.filter_mono (T.active_zone i e 0)).filter_mono (T.later (Nat.zero_le k))
  filter_upwards [hC,hu] with x hx hu
  exact hx.change (he _ (ho.subset hu))
theorem FreezingSinceTree.change (hf : L.FreezingSinceTree k M bg J D h)
    (he : ∀ y ∈ J,∀ᶠ u in 𝓝 y,∀ j,L.dep j → bg j u = bh j u) : L.FreezingSinceTree k M bh J D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.change he,fun t => ih (hf.2 t)⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Trim
section -- module Hilbert16.Flags.Freezing.Resolved
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y I : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)
public structure JetResolved (J : Set Y) (D : Tree n Y (n+1)) : Prop where
  signed : L.Development bg J D
  clean : D.Clean
  frozen : ∃ k M,L.FreezingSinceTree k M bg J D le_rfl
public def LocalJetResolved (D : Tree n Y (n+1)) := ∃ J ∈ 𝓝 y, L.JetResolved bg J D
variable {L bg y} {J K : Set Y} {D E : Tree n Y (n+1)} {G : I → Tree n Y (n+1)}
lemma JetResolved.resolved (h : L.JetResolved bg J D) : L.Resolved bg J D := ⟨h.signed,h.clean⟩
lemma LocalJetResolved.resolved (h : L.LocalJetResolved bg y D) : L.LocalResolved bg y D :=
  ⟨_,h.choose_spec.1,h.choose_spec.2.resolved⟩
lemma JetResolved.restrict (h : L.JetResolved bg J D) (hk : K ⊆ J) : L.JetResolved bg K D :=
  ⟨h.signed.restrict hk,h.clean,by obtain ⟨k,M,hf⟩ := h.frozen; exact ⟨k,M,hf.restrict hk⟩⟩
lemma JetResolved.analytic_center (h : L.JetResolved bg J D) : AnalyticOnNhd ℂ D.centerValue J :=
  h.resolved.analytic_center
lemma JetResolved.limit (h : L.JetResolved bg J D) (hj : J ∈ 𝓝 y) : L.CoreLimit bg y D.root D.centerValue :=
  h.resolved.limit hj
lemma LocalJetResolved.core (h : L.LocalJetResolved bg y D) : L.CoreValue bg y D.root D.centerValue :=
  h.resolved.core
theorem JetResolved.operation [Fintype I] [DecidableEq I] {F : (I → ℂ) → ℂ}
    (h : ∀ i, L.JetResolved bg J (G i)) (hc : IsCompact J) (ha : ∀ y ∈ J, AnalyticAt ℂ F (Tree.tipFeed G y)) :
    L.JetResolved bg J (Tree.operation G (fun i => (h i).clean) F) :=
  ⟨Development.operation (fun i => (h i).signed) _ hc ha,Tree.operation_clean _ _ _,
    FreezingSinceTree.apply (fun i => (h i).signed) _ (fun i => (h i).frozen) hc ha⟩
lemma JetResolved.atom [IsScalarTower ℝ ℂ Y] {e : Exponent (n+1)} (he : 0 ≤ e)
    {g : Y → ℂ} (hg : AnalyticOnNhd ℂ g J) : L.JetResolved bg J (Tree.atom le_rfl e g) :=
  ⟨Development.atom _ hg,Tree.clean_atom _ he _,0,1,(FreezingOnTree.atom one_pos _ _ hg).since 0⟩
lemma LocalJetResolved.clean (h : L.LocalJetResolved bg y D) : D.Clean := h.choose_spec.2.clean
lemma LocalJetResolved.analytic_center (h : L.LocalJetResolved bg y D) : AnalyticAt ℂ D.centerValue y :=
  h.choose_spec.2.analytic_center _ (mem_of_mem_nhds h.choose_spec.1)
lemma LocalJetResolved.common [Finite I] (h : ∀ i, L.LocalJetResolved bg y (G i)) :
    ∃ J ∈ 𝓝 y, ∀ i, L.JetResolved bg J (G i) :=
  ⟨{x | ∀ i, x ∈ (h i).choose},eventually_all.mpr (fun i => (h i).choose_spec.1),
    fun i => (h i).choose_spec.2.restrict (fun _ hu => hu i)⟩
theorem LocalJetResolved.operation [LocallyCompactSpace Y] [Fintype I] [DecidableEq I] {F : (I → ℂ) → ℂ}
    (h : ∀ i, L.LocalJetResolved bg y (G i)) (ha : AnalyticAt ℂ F (Tree.tipFeed G y)) :
    L.LocalJetResolved bg y (Tree.operation G (fun i => (h i).clean) F) := by
  obtain ⟨J,hj,hg⟩ := LocalJetResolved.common h
  have ht := (Tree.analytic_tipFeed G (fun i => (hg i).signed.legal) _ (mem_of_mem_nhds hj)).continuousAt
  let K := {t | AnalyticAt ℂ F (Tree.tipFeed G t)}
  have hk : K ∈ 𝓝 y := ht.tendsto.eventually ha.eventually_analyticAt
  obtain ⟨V,hv,hc,hs⟩ := compact_refine (inter_mem hj hk)
  exact ⟨V,hv,JetResolved.operation (fun i => (hg i).restrict (hs.trans inter_subset_left)) hc (fun _ hx => (hs hx).2)⟩
theorem JetResolved.division (hd : L.JetResolved bg J D) (he : L.JetResolved bg J E) (hc : IsCompact J) (hn : ∀ y ∈ J, E.centerValue y ≠ 0) :
    ∃ H, L.JetResolved bg J H ∧ H.root = D.root/E.root ∧ H.centerValue = D.centerValue/E.centerValue := by
  let G := fun i : Bool => if i then D else E
  have hh (i) : L.JetResolved bg J (G i) := by cases i <;> assumption
  let F := fun u : Bool → ℂ => u true / u false
  have hf (y) (hy : y ∈ J) : AnalyticAt ℂ F (Tree.tipFeed G y) := by
    rw [Tree.center_feed]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) true).analyticAt _).div
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) false).analyticAt _) (hn y hy)
  refine ⟨_,JetResolved.operation hh hc hf,?_,?_⟩
  · rw [Tree.operation_root]; rfl
  funext x
  rw [Tree.center_operation,comp_apply,Tree.center_feed]; rfl
theorem LocalJetResolved.division [LocallyCompactSpace Y] (hd : L.LocalJetResolved bg y D) (he : L.LocalJetResolved bg y E) (hn : E.centerValue y ≠ 0) :
    ∃ H, L.LocalJetResolved bg y H ∧ H.root = D.root/E.root ∧ H.centerValue = D.centerValue/E.centerValue := by
  have h := he.analytic_center.continuousAt.eventually_ne hn
  let J := {t | t ∈ hd.choose ∧ t ∈ he.choose ∧ E.centerValue t ≠ 0}
  have hj : J ∈ 𝓝 y := inter_mem hd.choose_spec.1 (inter_mem he.choose_spec.1 h)
  obtain ⟨V,hv,hc,hs⟩ := compact_refine hj
  obtain ⟨H,hH,hh⟩ := JetResolved.division (hd.choose_spec.2.restrict (K := V) (fun _ hx => (hs hx).1))
    (he.choose_spec.2.restrict (fun _ hx => (hs hx).2.1)) hc (fun _ hx => (hs hx).2.2)
  exact ⟨H,⟨V,hv,hH⟩,hh⟩
variable [IsScalarTower ℝ ℂ Y]
theorem LocalJetResolved.ordinary {g : Y → ℂ} (hg : AnalyticAt ℂ g y) :
    ∃ D, L.LocalJetResolved bg y D ∧ D.root = g ∘ Prod.snd ∧ D.centerValue = g := by
  refine ⟨Tree.atom le_rfl 0 g,⟨_,hg.eventually_analyticAt,JetResolved.atom le_rfl (fun _ hx => hx)⟩,?_,?_⟩
  · rw [Tree.atom_root]; funext x; simp [Tree.atomFn]
  simp [Tree.center_atom]
variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  [CompleteSpace Y] {g : X → Y} {x : X}
theorem LocalJetResolved.mapOrd (h : L.LocalJetResolved bg (g x) D) (hg : AnalyticAt ℂ g x) :
    L.LocalJetResolved (fun i => bg i ∘ g) x (D.mapOrd g) :=
  ⟨_,hg.eventually_analyticAt.and (hg.continuousAt.tendsto.eventually h.choose_spec.1),
    h.choose_spec.2.signed.mapOrd (fun _ hx => hx.1) (fun _ hx => hx.2),h.clean.mapOrd _,by
      obtain ⟨k,M,hf⟩ := h.choose_spec.2.frozen
      exact ⟨k,M,hf.mapOrd (fun _ hx => hx.1) (fun _ hx => hx.2)⟩⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Resolved
section -- module Hilbert16.Flags.Freezing.Contour
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : ℂ} {D H : Tree n (Y × ℂ) (n+1)}
lemma JetResolved.averageDivision {r : ℝ} (hr : 0 < r) {J : Set (Y × ℂ)} (hj : ∀ t ∈ sphere b r, J ∈ 𝓝 (y,t))
    (hd : L.JetResolved (liftBG bg ℂ) J D) (hh : L.JetResolved (liftBG bg ℂ) J H)
    (hn : ∀ t ∈ sphere b r, D.centerValue (y,t) ≠ 0) :
    ∃ G, L.LocalJetResolved bg y G ∧
      (∀ u, G.root u = mean (contour b hr.le) (fun t => fiber H u t / fiber D u t)) ∧
      (∀ u, G.centerValue u = mean (contour b hr.le) (fun t => baseFiber H u t / baseFiber D u t)) := by
  let S := sphere b r
  let W := {u | ∀ t ∈ S, (u,t) ∈ J ∧ D.centerValue (u,t) ≠ 0}
  have hw : W ∈ 𝓝 y := uniform S (P := fun u t => (u,t) ∈ J ∧ D.centerValue (u,t) ≠ 0)
    fun t ht => Filter.Eventually.and (hj _ ht)
      ((hd.analytic_center _ (mem_of_mem_nhds (hj _ ht))).continuousAt.eventually_ne (hn _ ht))
  obtain ⟨V,hv,hV,hW⟩ := compact_refine hw
  have hk : V ×ˢ S ⊆ J := fun _ h => (hW h.1 _ h.2).1
  obtain ⟨G,hg,he,hf⟩ := (hh.restrict hk).division (hd.restrict hk) (hV.prod (isCompact_sphere _ _)) (fun _ h => (hW h.1 _ h.2).2)
  have : Nonempty S := ⟨⟨_,circleMap_mem_sphere b hr.le 0⟩⟩
  refine ⟨G.average (contour b hr.le),⟨V,hv,hg.signed.average _,hg.clean.average _,by
      obtain ⟨k,M,hf⟩ := hg.frozen
      exact ⟨k,M,hf.average _⟩⟩,?_,?_⟩
  · intro u; rw [Tree.average_root,he]; rfl
  intro u; rw [Tree.average_center,hf]; rfl
variable (v : L.CoreSolution bg y b D.root D.centerValue) (hd : L.LocalJetResolved (liftBG bg ℂ) (y,b) D)
include hd
theorem CoreSolution.evaluateJets (hh : L.LocalJetResolved (liftBG bg ℂ) (y,b) H) :
    ∃ G, L.LocalJetResolved bg y G ∧
      G.root =ᶠ[L.interiorFilter bg y] (fun x => fiber H x (v.value x)) ∧
      G.centerValue =ᶠ[𝓝 y] (fun u => baseFiber H u (v.center u)) := by
  let J := hd.choose ∩ hh.choose
  obtain ⟨R,hR,ht⟩ := near_disc (show J ∈ 𝓝 (y,b) from inter_mem hd.choose_spec.1 hh.choose_spec.1)
  let r := min R v.radius
  have hr : 0 < r := lt_min hR v.pos
  have hj : ∀ t ∈ closedBall b r, J ∈ 𝓝 (y,t) :=
    fun _ hu => ht _ (closedBall_subset_closedBall (min_le_left _ _) hu)
  have hc : ∀ t ∈ sphere b r, J ∈ 𝓝 (y,t) := fun _ hu => hj _ (sphere_subset_closedBall hu)
  have hD := hd.choose_spec.2.restrict (K := J) inter_subset_left
  have hH := hh.choose_spec.2.restrict (K := J) inter_subset_right
  obtain ⟨hs,ht⟩ := v.shrink hr (min_le_right _ _)
  have hn : ∀ t ∈ sphere b r, D.centerValue (y,t) ≠ 0 := fun _ hu => ht.self_of_nhds.circle hu
  let A : Tree n (Y × ℂ) (n+1) := Tree.atom le_rfl 0 (fun _ => 1)
  have hA : L.JetResolved (liftBG bg ℂ) J A := JetResolved.atom le_rfl (fun _ _ => analyticAt_const)
  have ha (x) : fiber A x = fun _ => 1 := by
    funext t; simp [fiber,A,Tree.atom_root,Tree.atomFn]
  have hb (u) : baseFiber A u = fun _ => 1 := by funext t; simp [baseFiber,A,Tree.center_atom]
  obtain ⟨P,hP,hp,hp'⟩ := JetResolved.averageDivision hr hc hD hH hn
  obtain ⟨Q,hQ,hq,hq'⟩ := JetResolved.averageDivision hr hc hD hA hn
  have hq₀ : Q.centerValue y ≠ 0 := by
    rw [hq',hb,ht.self_of_nhds.mean (H := fun _ => 1) (fun _ _ => analyticAt_const)]
    exact div_ne_zero one_ne_zero ht.self_of_nhds.simple
  obtain ⟨G,hg,he,hf⟩ := hP.division hQ hq₀
  refine ⟨G,hg,?_,?_⟩
  · filter_upwards [hs,CoreLimit.fiber (fun t ht => hH.limit (hj t ht))] with x hs hh
    rw [he,Pi.div_apply,hp,hq,ha]
    exact hs.read hh
  have hm := uniform (closedBall b r) (P := fun u t => (u,t) ∈ J) hj
  filter_upwards [ht,hm] with u ht hm
  rw [hf,Pi.div_apply,hp',hq',hb]
  exact ht.read (fun t ht => (hH.analytic_center _ (hm _ ht)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
theorem CoreSolution.representsJets :
    ∃ G, L.LocalJetResolved bg y G ∧ G.root =ᶠ[L.interiorFilter bg y] v.value ∧ G.centerValue =ᶠ[𝓝 y] v.center := by
  obtain ⟨H,hh,he,hf⟩ := LocalJetResolved.ordinary (L := L) (bg := liftBG bg ℂ) (y := (y,b)) analyticAt_snd
  obtain ⟨G,hg,hx,hy⟩ := v.evaluateJets hd hh
  simp only [fiber,he,comp_apply,append] at hx
  simp only [baseFiber,hf] at hy
  exact ⟨G,hg,hx,hy⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Contour
section -- module Hilbert16.Flags.Freezing.Trace
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y E Z I : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)
public def JetTrace (F : Point n Y → ℂ) (g : Y → ℂ) := ∃ D, L.LocalJetResolved bg y D ∧
  D.root =ᶠ[L.interiorFilter bg y] F ∧ D.centerValue =ᶠ[𝓝 y] g
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
public def JetTraceMap (F : Point n Y → E) (g : Y → E) :=
  ∀ p : E →L[ℂ] ℂ, L.JetTrace bg y (p ∘ F) (p ∘ g)
variable {L bg y} {F G : Point n Y → ℂ} {g u : Y → ℂ}
lemma LocalJetResolved.germ {D : Tree n Y (n+1)} (h : L.LocalJetResolved bg y D) :
    L.JetTrace bg y D.root D.centerValue := ⟨D,h,.rfl,.rfl⟩
lemma JetTrace.congr (h : L.JetTrace bg y F g) (he : F =ᶠ[L.interiorFilter bg y] G) (hc : g =ᶠ[𝓝 y] u) :
    L.JetTrace bg y G u := by
  obtain ⟨D,hd,hf,hg⟩ := h
  exact ⟨D,hd,hf.trans he,hg.trans hc⟩
lemma JetTrace.trace (h : L.JetTrace bg y F g) : L.TraceValue bg y F g := by
  obtain ⟨D,hd,hh,hg⟩ := h
  exact ⟨D,hd.resolved,hh,hg⟩
lemma JetTrace.analytic (h : L.JetTrace bg y F g) : AnalyticAt ℂ g y := by
  obtain ⟨D,hd,_,he⟩ := h
  exact hd.analytic_center.congr he
lemma JetTrace.limit (h : L.JetTrace bg y F g) : Tendsto F (L.interiorFilter bg y) (𝓝 (g y)) := by
  obtain ⟨D,hd,hf,hg⟩ := h
  rw [← hg.self_of_nhds]
  exact hd.core.at_base.2.2.congr' hf
theorem JetTrace.operation [LocallyCompactSpace Y] [Fintype I] [DecidableEq I]
    {F : Point n Y → I → ℂ} {g : Y → I → ℂ} {u : (I → ℂ) → ℂ}
    (h : ∀ i, L.JetTrace bg y (fun x => F x i) (fun x => g x i)) (ha : AnalyticAt ℂ u (g y)) :
    L.JetTrace bg y (u ∘ F) (u ∘ g) := by
  choose D hd hf hg using h
  have hc : Tree.tipFeed D =ᶠ[𝓝 y] g := by
    filter_upwards [eventually_all.mpr hg] with x hx
    rw [Tree.center_feed]
    exact funext hx
  rw [← hc.self_of_nhds] at ha
  refine ⟨_,LocalJetResolved.operation hd ha,?_,?_⟩
  · rw [Tree.operation_root]
    exact (eventually_all.mpr hf).mono fun _ h => congrArg u (funext h)
  rw [Tree.center_operation]
  exact hc.fun_comp u
lemma JetTrace.apply [LocallyCompactSpace Y] (h : L.JetTrace bg y F g) {v : ℂ → ℂ} (ha : AnalyticAt ℂ v (g y)) :
    L.JetTrace bg y (v ∘ F) (v ∘ g) := by
  let p : (Unit → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj ()
  exact JetTrace.operation (F := fun x _ => F x) (g := fun x _ => g x)
    (u := v ∘ p) (fun _ => h) (ha.comp_of_eq (p.analyticAt _) rfl)
lemma JetTrace.toMap [LocallyCompactSpace Y] (h : L.JetTrace bg y F g) : L.JetTraceMap bg y F g := fun p => h.apply (p.analyticAt _)
lemma JetTraceMap.scalar (h : L.JetTraceMap bg y F g) : L.JetTrace bg y F g := h (ContinuousLinearMap.id ℂ ℂ)
theorem JetTraceMap.pi [LocallyCompactSpace Y] [Fintype I] [DecidableEq I] {F : Point n Y → I → ℂ} {g : Y → I → ℂ}
    (h : ∀ i, L.JetTrace bg y (fun x => F x i) (fun x => g x i)) :
    L.JetTraceMap bg y F g := fun p => JetTrace.operation h (p.analyticAt _)
variable [NormedAddCommGroup Z] [NormedSpace ℂ Z] {V : Point n Y → E} {v : Y → E}
lemma JetTraceMap.map (h : L.JetTraceMap bg y V v) (p : E →L[ℂ] Z) :
    L.JetTraceMap bg y (p ∘ V) (p ∘ v) := fun q => h (q.comp p)
lemma JetTrace.ordinary [IsScalarTower ℝ ℂ Y] (ha : AnalyticAt ℂ g y) :
    L.JetTrace bg y (g ∘ Prod.snd) g := by
  obtain ⟨D,hd,he,hf⟩ := LocalJetResolved.ordinary (L := L) (bg := bg) ha
  rw [← he,← hf]
  exact hd.germ
variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] {x : X} {r : X → Y}
theorem JetTrace.pull (h : L.JetTrace bg (r x) F g) (ha : AnalyticAt ℂ r x) :
    L.JetTrace (fun i => bg i ∘ r) x (F ∘ Prod.map id r) (g ∘ r) := by
  obtain ⟨D,hd,he,hf⟩ := h
  refine ⟨D.mapOrd r,hd.mapOrd ha,?_,?_⟩
  · rw [Tree.mapOrd_root]
    exact he.comp_tendsto (L.interiorFilter_map bg ha)
  rw [Tree.mapOrd_center]
  exact hf.comp_tendsto ha.continuousAt.tendsto
theorem JetTraceMap.pull (h : L.JetTraceMap bg (r x) V v) (ha : AnalyticAt ℂ r x) :
    L.JetTraceMap (fun i => bg i ∘ r) x (V ∘ Prod.map id r) (v ∘ r) := fun p => (h p).pull ha
end Hilbert16.Flags.Layout
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type} {X Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y}
variable {b : ℂ} {r : ℝ}
private lemma _h37818_kernel_ne_zero (hr : 0 < r) {t : ℂ} (ht : t ∈ sphere b r) : (t-b)^2 ≠ 0 := by
  refine pow_ne_zero 2 (sub_ne_zero.mpr ?_)
  rintro rfl
  exact hr.ne' (ht.symm.trans (dist_self _))
private lemma _h37818_mean_derivative (hr : 0 < r) {H : ℂ → ℂ} (hh : AnalyticOnNhd ℂ H (closedBall b r)) :
    mean (contour b hr.le) (fun t => H t / (t-b)^2) = deriv H b := by
  have hc : ContinuousOn (fun t => H t / (t-b)^2) (sphere b r) :=
    (hh.continuousOn.mono sphere_subset_closedBall).div ((continuous_id.sub continuous_const).pow 2).continuousOn
      (fun _ ht => _h37818_kernel_ne_zero hr ht)
  rw [mean_eq _ hc]; unfold RootContour.integral
  have he : (fun t => H t / (t-b)^2) = (fun t => (1 / (t-b)^2) • H t) := by
    funext t; rw [smul_eq_mul,one_div,div_eq_mul_inv,mul_comm]
  rw [he,hh.differentiableOn.deriv_eq_smul_circleIntegral hr,inv_smul_smul₀]
  exact Complex.two_pi_I_ne_zero
theorem JetTrace.derivative {F : Point n (Y × ℂ) → ℂ} {g : Y × ℂ → ℂ}
    (h : L.JetTrace (liftBG bg ℂ) (y,b) F g) :
    L.JetTrace bg y (fun w => deriv (fun t => F (append (w,t))) b)
      (fun u => deriv (fun t => g (u,t)) b) := by
  obtain ⟨D,⟨J,hJ,hD⟩,hf,hg⟩ := h
  obtain ⟨r,hr,hj⟩ := near_disc hJ
  let H : Tree n (Y × ℂ) (n+1) := Tree.atom le_rfl 0 (fun u => (u.2-b)^2)
  have hH : L.JetResolved (liftBG bg ℂ) J H :=
    JetResolved.atom le_rfl (fun _ _ => (analyticAt_snd.sub analyticAt_const).pow 2)
  have hx (x) : fiber H x = fun t => (t-b)^2 := by
    funext t; simp [fiber,H,Tree.atom_root,Tree.atomFn,append]
  have hy (u) : baseFiber H u = fun t => (t-b)^2 := by funext t; simp [baseFiber,H,Tree.center_atom]
  have hn : ∀ t ∈ sphere b r, H.centerValue (y,t) ≠ 0 := by
    intro t ht
    change baseFiber H y t ≠ 0
    rw [hy]; exact _h37818_kernel_ne_zero hr ht
  obtain ⟨P,hP,hp,hp'⟩ := JetResolved.averageDivision hr (fun _ ht => hj _ (sphere_subset_closedBall ht)) hH hD hn
  refine ⟨P,hP,?_,?_⟩
  · filter_upwards [CoreLimit.fiber (fun t ht => hD.limit (hj t ht)),nested_eventual (hf.comp_tendsto (L.interiorFilter_append bg y b))] with w ha he
    change AnalyticOnNhd ℂ (fiber D w) _ at ha
    rw [hp,hx,_h37818_mean_derivative hr ha]
    exact Filter.EventuallyEq.deriv_eq he
  rw [nhds_prod_eq] at hg
  filter_upwards [uniform (closedBall b r) (P := fun u t => (u,t) ∈ J) hj,nested_eventual hg] with u hu he
  have ha : AnalyticOnNhd ℂ (baseFiber D u) (closedBall b r) :=
    fun _ ht => (hD.analytic_center _ (hu _ ht)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  rw [hp',hy,_h37818_mean_derivative hr ha]
  exact Filter.EventuallyEq.deriv_eq he
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Trace
section -- module Hilbert16.Flags.Freezing.Solution
noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (bg : Fin (n+1) → Y → ℂ) (y : Y) (b : E)
variable [NormedSpace ℝ Y] [NormedSpace ℝ E]
public structure JetSolution (F : Point n (Y × E) → E) (g : Y × E → E) where
  value : Point n Y → E
  center : Y → E
  limit : Tendsto value (L.interiorFilter bg y) (𝓝 b)
  base : center y = b
  analytic : AnalyticAt ℂ center y
  unique : ∀ᶠ x in L.interiorFilter (liftBG bg E) (y,b), F x = 0 ↔ value (below x) = x.2.2
  central : ∀ᶠ x in 𝓝 (y,b), g x = 0 ↔ center x.1 = x.2
  eval : ∀ {H h}, L.JetTrace (liftBG bg E) (y,b) H h →
    L.JetTrace bg y (H ∘ insertArg value) (h ∘ graphArg center)
variable {L bg y b} {F : Point n (Y × E) → E} {g : Y × E → E}
namespace JetSolution
variable (s : L.JetSolution bg y b F g)
lemma lift [LocallyCompactSpace E] :
    Tendsto (insertArg s.value) (L.interiorFilter bg y) (L.interiorFilter (liftBG bg E) (y,b)) :=
  L.interiorFilter_insert bg y b s.limit
lemma liftCenter : Tendsto (graphArg s.center) (𝓝 y) (𝓝 (y,b)) := by
  have ha := s.analytic.continuousAt.tendsto
  rw [s.base] at ha
  exact tendsto_id.prodMk_nhds ha
lemma solves [LocallyCompactSpace E] : ∀ᶠ x in L.interiorFilter bg y, F (insertArg s.value x) = 0 :=
  (s.lift.eventually s.unique).mono fun _ h => h.mpr rfl
lemma solves_center : ∀ᶠ x in 𝓝 y, g (graphArg s.center x) = 0 :=
  (s.liftCenter.eventually s.central).mono fun _ h => h.mpr rfl
lemma evalMap [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Point n (Y × E) → Z} {h : Y × E → Z}
    (hu : L.JetTraceMap (liftBG bg E) (y,b) H h) :
    L.JetTraceMap bg y (H ∘ insertArg s.value) (h ∘ graphArg s.center) := fun p => s.eval (hu p)
lemma presented [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E] : L.JetTraceMap bg y s.value s.center :=
  fun p => s.eval (JetTrace.ordinary ((p.analyticAt _).comp analyticAt_snd))
end JetSolution
variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y] {F : Point n (Y × ℂ) → ℂ} {g : Y × ℂ → ℂ} {b : ℂ}
theorem JetTrace.solve (h : L.JetTrace (liftBG bg ℂ) (y,b) F g)
    (hz : g (y,b) = 0) (hd : deriv (fun z => g (y,z)) b ≠ 0) :
    Nonempty (L.JetSolution bg y b F g) := by
  obtain ⟨D,hD,hf,hg⟩ := h
  have he : baseFiber D y =ᶠ[𝓝 b] (fun z => g (y,z)) :=
    hg.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)
  rw [← he.deriv_eq] at hd
  obtain ⟨v⟩ := hD.core.solve (hg.self_of_nhds.trans hz) hd
  have hv := v.admitted.at_base.2.2
  rw [v.base] at hv
  refine ⟨⟨v.value,v.center,hv,v.base,v.admitted.at_base.1,?_,?_,?_⟩⟩
  · have hh := ((L.interiorFilter_below bg y b).prodMk (L.interiorFilter_arg bg y b)).eventually v.unique
    filter_upwards [hf,hh] with x hf hh
    rw [← hf]; exact hh
  · filter_upwards [hg,continuous_fst.continuousAt.tendsto.eventually v.central,
      continuous_snd.continuousAt.tendsto.eventually (ball_mem_nhds b v.pos)] with x hg hv ht
    rw [← hg]
    change baseFiber D x.1 x.2 = 0 ↔ v.center x.1 = x.2
    exact ⟨fun hz => (hv.unique _ (ball_subset_closedBall ht) hz).symm,fun he => by rw [← he]; exact hv.zero⟩
  intro H u hu
  obtain ⟨E,hE,hh,hc⟩ := hu
  obtain ⟨G,hG,hr,ht⟩ := v.evaluateJets hD hE
  have hb := v.admitted.at_base.1.continuousAt.tendsto
  rw [v.base] at hb
  exact ⟨G,hG,hr.trans (hh.comp_tendsto (L.interiorFilter_insert bg y b hv)),
    ht.trans (hc.comp_tendsto (tendsto_id.prodMk_nhds hb))⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Solution
section -- module Hilbert16.Flags.Freezing.Blocks
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n)
public def JetSolvable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] :=
  ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [CompleteSpace Y] [LocallyCompactSpace Y] {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : E}
    {F : Point n (Y × E) → E} {g : Y × E → E},
    L.JetTraceMap (liftBG bg E) (y,b) F g → g (y,b) = 0 →
      HasFDerivAt (fun t => g (y,t)) (ContinuousLinearMap.id ℂ E) b → Nonempty (L.JetSolution bg y b F g)
lemma jetSolvable_scalar : L.JetSolvable ℂ := by
  intro Y _ _ _ _ _ _ bg y b F g h hz hd
  exact h.scalar.solve hz (by rw [hd.hasDerivAt.deriv]; exact one_ne_zero)
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [CompleteSpace E]
lemma jetSolvable_subsingleton [Subsingleton E] : L.JetSolvable E := by
  intro Y _ _ _ _ _ _ bg y b F g _ _ _
  refine ⟨⟨fun _ => b,fun _ => b,tendsto_const_nhds,rfl,analyticAt_const,?_,?_,?_⟩⟩
  · exact Eventually.of_forall fun _ => iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · exact Eventually.of_forall fun _ => iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  intro H h hu
  exact hu.pull (r := fun u : Y => (u,b)) (analyticAt_id.prod analyticAt_const)
variable {L} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
  [CompleteSpace Z] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  [CompleteSpace Y] [LocallyCompactSpace Y] {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : E}
  {F : Point n (Y × E) → E} {g : Y × E → E}
theorem JetSolvable.transform (h : L.JetSolvable Z) (P : Z ≃L[ℂ] E) (Q : E ≃L[ℂ] Z)
    (hf : L.JetTraceMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : HasFDerivAt (fun t => Q (g (y,P t))) (ContinuousLinearMap.id ℂ Z) (P.symm b)) :
    Nonempty (L.JetSolution bg y b F g) := by
  let r := fun x : Y × Z => (x.1,P x.2)
  let t := fun x : Y × E => (x.1,P.symm x.2)
  have hr : AnalyticAt ℂ r (y,P.symm b) := analyticAt_fst.prod ((P.analyticAt _).comp analyticAt_snd)
  have ht : AnalyticAt ℂ t (y,b) := analyticAt_fst.prod ((P.symm.analyticAt _).comp analyticAt_snd)
  have he : r (y,P.symm b) = (y,b) := by simp [r]
  let G := Q ∘ F ∘ Prod.map id r
  let u := Q ∘ g ∘ r
  have hg : L.JetTraceMap (liftBG bg Z) (y,P.symm b) G u := by
    rw [← he] at hf
    exact (hf.pull hr).map Q.toContinuousLinearMap
  have hu : u (y,P.symm b) = 0 := by simp [u,he,hz]
  obtain ⟨v⟩ := h hg hu hd
  refine ⟨⟨P ∘ v.value,P ∘ v.center,?_,?_,(P.analyticAt _).comp v.analytic,?_,?_,?_⟩⟩
  · simpa using P.continuous.continuousAt.tendsto.comp v.limit
  · simp [v.base]
  · have hh := (L.interiorFilter_map (liftBG bg Z) ht).eventually v.unique
    filter_upwards [hh] with x hx
    change Q (F (x.1,x.2.1,P (P.symm x.2.2))) = 0 ↔ v.value (below x) = P.symm x.2.2 at hx
    rw [P.apply_symm_apply,Q.map_eq_zero_iff] at hx
    exact hx.trans P.eq_symm_apply
  · filter_upwards [ht.continuousAt.tendsto.eventually v.central] with x hx
    change Q (g (x.1,P (P.symm x.2))) = 0 ↔ v.center x.1 = P.symm x.2 at hx
    rw [P.apply_symm_apply,Q.map_eq_zero_iff] at hx
    exact hx.trans P.eq_symm_apply
  intro H k hu
  rw [← he] at hu
  exact v.eval (hu.pull hr)
theorem JetSolvable.equiv (h : L.JetSolvable Z) (P : Z ≃L[ℂ] E) : L.JetSolvable E := by
  intro Y _ _ _ _ _ _ bg y b F g hf hz hd
  apply h.transform P P.symm hf hz
  have hv : HasFDerivAt (fun t => g (y,t)) (ContinuousLinearMap.id ℂ E) (P (P.symm b)) := by rwa [P.apply_symm_apply]
  have hu := P.symm.hasFDerivAt.comp (P.symm b) (hv.comp _ P.hasFDerivAt)
  have he : P.symm.toContinuousLinearMap ∘L (ContinuousLinearMap.id ℂ E ∘L P.toContinuousLinearMap) =
      ContinuousLinearMap.id ℂ Z := by ext; simp
  rw [he] at hu
  exact hu
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z]
omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z] in
private lemma _h83316_block_iff {f : E × Z → E × Z} {k : E → Z} {s t : E} {z : Z}
    (h : (f (t,k t)).1 = 0 ↔ s = t) (g : (f (t,z)).2 = 0 ↔ k t = z) :
    f (t,z) = 0 ↔ (s,k s) = (t,z) := by
  constructor
  · intro he
    have hz := g.mp (congrArg Prod.snd he)
    have ht : s = t := by apply h.mp; rw [hz,he]; rfl
    rw [ht,hz]
  intro he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact Prod.ext (h.mpr rfl) (g.mpr rfl)
set_option maxHeartbeats 1250000 in
theorem JetSolvable.blocks [LocallyCompactSpace E] (he : L.JetSolvable E) (hz : L.JetSolvable Z) :
    L.JetSolvable (E × Z) := by
  rintro Y _ _ _ _ _ _ bg y ⟨a,b⟩ F g hf h0 hd
  let r := fun w : (Y × E) × Z => (w.1.1,w.1.2,w.2)
  let t := fun w : Y × (E × Z) => ((w.1,w.2.1),w.2.2)
  have hr : AnalyticAt ℂ r ((y,a),b) := (analyticAt_fst.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have ht : AnalyticAt ℂ t (y,a,b) :=
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)
  let G := F ∘ Prod.map id r
  let k := g ∘ r
  let c := liftBG bg E
  have hc : L.JetTraceMap (liftBG c Z) ((y,a),b) G k := hf.pull (r := r) (x := ((y,a),b)) hr
  let P := ContinuousLinearMap.fst ℂ E Z
  let Q := ContinuousLinearMap.snd ℂ E Z
  have hh : HasFDerivAt (fun w => Q (k ((y,a),w))) (ContinuousLinearMap.id ℂ Z) b := by
    have h := Q.hasFDerivAt.comp b (hd.comp b (hasFDerivAt_prodMk_right a b))
    have he : Q ∘L (ContinuousLinearMap.id ℂ (E × Z) ∘L ContinuousLinearMap.inr ℂ E Z) =
        ContinuousLinearMap.id ℂ Z := rfl
    rw [he] at h
    exact h
  obtain ⟨v⟩ := hz (hc.map Q) (congrArg Prod.snd h0) hh
  let H := P ∘ G ∘ insertArg v.value
  let h := P ∘ k ∘ graphArg v.center
  have hH : L.JetTraceMap c (y,a) H h := v.evalMap (hc.map P)
  have h₀ : h (y,a) = 0 := by
    change (g (y,a,v.center (y,a))).1 = 0
    rw [v.base,h0]; rfl
  have h₁ : HasFDerivAt (fun u => h (y,u)) (ContinuousLinearMap.id ℂ E) a := by
    let z := fun u => v.center (y,u)
    have ha : AnalyticAt ℂ z a := v.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hv := (hasFDerivAt_id (𝕜 := ℂ) a).prodMk ha.differentiableAt.hasFDerivAt
    have hd' : HasFDerivAt (fun t => g (y,t)) (ContinuousLinearMap.id ℂ (E × Z)) (a,z a) := by
      rwa [show z a = b from v.base]
    have hj := P.hasFDerivAt.comp a (HasFDerivAt.comp (f := fun u => (u,z u)) a hd' hv)
    have he : P ∘L (ContinuousLinearMap.id ℂ (E × Z) ∘L ((ContinuousLinearMap.id ℂ E).prod (fderiv ℂ z a))) =
        ContinuousLinearMap.id ℂ E := rfl
    rw [he] at hj
    exact hj
  obtain ⟨u⟩ := he hH h₀ h₁
  let sol := fun w => (u.value w,v.value (insertArg u.value w))
  let base := fun w => (u.center w,v.center (graphArg u.center w))
  have hw : graphArg u.center y = (y,a) := by simp [graphArg,u.base]
  have hg : AnalyticAt ℂ (graphArg u.center) y := analyticAt_id.prod u.analytic
  refine ⟨⟨sol,base,u.limit.prodMk_nhds (v.limit.comp u.lift),?_,
    u.analytic.prod (v.analytic.comp_of_eq hg hw),?_,?_,?_⟩⟩
  · simp [base,hw,u.base,v.base]
  · have ha := L.interiorFilter_map (liftBG c Z) ht
    have hb := (L.interiorFilter_below c (y,a) b).comp ha
    filter_upwards [ha.eventually v.unique,hb.eventually u.unique] with w hv hu
    exact _h83316_block_iff (f := fun p => F (w.1,w.2.1,p)) (k := fun t => v.value (w.1,w.2.1,t))
      (s := u.value (below w)) (t := w.2.2.1) (z := w.2.2.2) hu hv
  · have ha := ht.continuousAt.tendsto
    have hb := continuous_fst.continuousAt.tendsto.comp ha
    filter_upwards [ha.eventually v.central,hb.eventually u.central] with w hv hu
    exact _h83316_block_iff (f := fun p => g (w.1,p)) (k := fun t => v.center (w.1,t))
      (s := u.center w.1) (t := w.2.1) (z := w.2.2) hu hv
  intro F f hf
  exact u.eval (v.eval (hf.pull (r := r) (x := ((y,a),b)) hr))
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
lemma jetSolvable_fin (d : ℕ) : L.JetSolvable (Fin d → ℂ) := by
  induction d with
  | zero => exact L.jetSolvable_subsingleton
  | succ d ih =>
    let P : ((Fin d → ℂ) × ℂ) ≃L[ℂ] (Fin (d+1) → ℂ) := (LinearEquiv.ofFinrankEq ((Fin d → ℂ) × ℂ) (Fin (d+1) → ℂ)
      (show Module.finrank ℂ _ = _ by simp [Module.finrank_prod])).toContinuousLinearEquiv
    have H : L.JetSolvable ((Fin d → ℂ) × ℂ) := ih.blocks L.jetSolvable_scalar
    intro Y _ _ _ _ _ _ bg y b F g hf hz hd
    exact H.equiv P hf hz hd
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
lemma jetSolvable_finite [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] : L.JetSolvable E := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  intro Y _ _ _ _ _ _ bg y b F g hf hz hd
  exact JetSolvable.equiv (L.jetSolvable_fin (Module.finrank ℂ E)) (coordinates (E := E)).symm hf hz hd
variable {L} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {F : Point n Y → E} {g : Y → E}
  (h : L.JetTraceMap bg y F g)
include h
theorem JetTraceMap.analytic : AnalyticAt ℂ g y := by
  let P := coordinates (E := E)
  have ha : AnalyticAt ℂ (P ∘ g) y := AnalyticAt.pi fun i =>
    ((h.map P.toContinuousLinearMap) (ContinuousLinearMap.proj i)).analytic
  have he : P.symm ∘ P ∘ g = g := funext fun _ => P.symm_apply_apply _
  rw [← he]
  exact (P.symm.analyticAt _).comp ha
theorem JetTraceMap.limit : Tendsto F (L.interiorFilter bg y) (𝓝 (g y)) := by
  let P := coordinates (E := E)
  have ha : Tendsto (P ∘ F) (L.interiorFilter bg y) (𝓝 (P (g y))) := tendsto_pi_nhds.mpr fun i =>
    ((h.map P.toContinuousLinearMap) (ContinuousLinearMap.proj i)).limit
  have he : P.symm ∘ P ∘ F = F := funext fun _ => P.symm_apply_apply _
  simpa only [he,ContinuousLinearEquiv.symm_apply_apply] using P.symm.continuous.continuousAt.tendsto.comp ha
omit h
variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {b : E} {F : Point n (Y × E) → E} {g : Y × E → E}
theorem JetTraceMap.solve (hf : L.JetTraceMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : (fderiv ℂ (fun t => g (y,t)) b).IsInvertible) : Nonempty (L.JetSolution bg y b F g) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨D,hD⟩ := hd
  let P := ContinuousLinearEquiv.refl ℂ E
  apply JetSolvable.transform (L.jetSolvable_finite (E := E)) P D.symm hf hz
  have ha : AnalyticAt ℂ (fun t => g (y,t)) b := hf.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hu := D.symm.hasFDerivAt.comp b ha.differentiableAt.hasFDerivAt
  have he : D.symm.toContinuousLinearMap ∘L D.toContinuousLinearMap = ContinuousLinearMap.id ℂ E := by ext; simp
  rw [← hD,he] at hu
  exact hu
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Blocks
section -- module Hilbert16.Flags.Freezing.Displacement
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E I : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)
public def JetDisplaced (F : Point n Y → ℂ) (g : Y → ℂ) :=
  L.JetTrace (liftBG bg (Point n Y)) (y,0) (F ∘ shiftPoint) (g ∘ shiftOrd)
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
public def JetDisplacedMap (F : Point n Y → E) (g : Y → E) :=
  L.JetTraceMap (liftBG bg (Point n Y)) (y,0) (F ∘ shiftPoint) (g ∘ shiftOrd)
variable {L bg y} {F : Point n Y → ℂ} {g : Y → ℂ}
theorem JetDisplaced.operation [LocallyCompactSpace Y] [Fintype I] [DecidableEq I]
    {F : Point n Y → I → ℂ} {g : Y → I → ℂ} {u : (I → ℂ) → ℂ}
    (h : ∀ i, L.JetDisplaced bg y (fun x => F x i) (fun x => g x i)) (ha : AnalyticAt ℂ u (g y)) :
    L.JetDisplaced bg y (u ∘ F) (u ∘ g) :=
  JetTrace.operation (F := F ∘ shiftPoint) (g := g ∘ shiftOrd) h
    (by simpa [shiftOrd] using ha)
lemma JetDisplacedMap.scalar (h : L.JetDisplacedMap bg y F g) : L.JetDisplaced bg y F g := JetTraceMap.scalar h
lemma JetDisplaced.toMap [LocallyCompactSpace Y] (h : L.JetDisplaced bg y F g) : L.JetDisplacedMap bg y F g := JetTrace.toMap h
lemma JetDisplacedMap.pi [LocallyCompactSpace Y] [Fintype I] [DecidableEq I] {F : Point n Y → I → ℂ} {g : Y → I → ℂ}
    (h : ∀ i, L.JetDisplaced bg y (fun x => F x i) (fun x => g x i)) :
    L.JetDisplacedMap bg y F g := JetTraceMap.pi h
variable [IsScalarTower ℝ ℂ Y]
lemma JetDisplaced.ordinary (hg : AnalyticAt ℂ g y) : L.JetDisplaced bg y (g ∘ Prod.snd) g := by
  have ha : AnalyticAt ℂ (shiftOrd : Y × Point n Y → Y) (y,0) :=
    analyticAt_fst.add (analyticAt_snd.comp analyticAt_snd)
  exact JetTrace.ordinary (hg.comp_of_eq ha (add_zero y))
variable [CompleteSpace Y]
lemma JetDisplaced.germ (h : L.JetDisplaced bg y F g) : L.JetTrace bg y F g := by
  have ha : AnalyticAt ℂ (fun t : Y => (t,(0 : Point n Y))) y := analyticAt_id.prod analyticAt_const
  have hd := JetTrace.pull (r := fun t : Y => (t,(0 : Point n Y))) (x := y) h ha
  refine hd.congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro x; exact congrArg F (add_zero x)
  intro u; exact congrArg g (add_zero u)
lemma JetDisplacedMap.germ {F : Point n Y → E} {g : Y → E} (h : L.JetDisplacedMap bg y F g) :
    L.JetTraceMap bg y F g := fun p => JetDisplaced.germ (h p)
theorem JetDisplaced.line [LocallyCompactSpace Y] (h : L.JetDisplaced bg y F g) (v : Point n Y) :
    L.JetDisplaced bg y (fun x => lineDeriv ℂ F x v) (fun t => lineDeriv ℂ g t v.2) := by
  let r := fun t : (Y × Point n Y) × ℂ => (t.1.1,t.1.2 + t.2 • v)
  have hr : AnalyticAt ℂ r ((y,0),0) := (analyticAt_fst.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).add (analyticAt_snd.smul analyticAt_const))
  have he : r ((y,0),0) = (y,0) := by simp [r]
  unfold JetDisplaced at h
  rw [← he] at h
  have hp := h.pull hr
  change L.JetTrace (liftBG (liftBG bg (Point n Y)) ℂ) _ _ _ at hp
  refine hp.derivative.congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro x
    unfold lineDeriv
    apply congrArg (fun k : ℂ → ℂ => deriv k 0)
    funext t
    exact congrArg F (add_assoc (below x) x.2.2 (t • v)).symm
  intro x
  unfold lineDeriv
  apply congrArg (fun k : ℂ → ℂ => deriv k 0)
  funext t
  exact congrArg g (add_assoc x.1 x.2.2 (t • v.2)).symm
omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
theorem JetDisplaced.analytic [LocallyCompactSpace Y] (h : L.JetDisplaced bg y F g) :
    ∀ᶠ x in L.interiorFilter bg y, AnalyticAt ℂ F x := by
  obtain ⟨D,hd,he,_⟩ := h
  have ht := L.interiorFilter_append bg y (0 : Point n Y)
  filter_upwards [nested_eventual (ht.eventually hd.core.at_base.2.1),nested_eventual (ht.eventually he)] with x ha he
  have hu : AnalyticAt ℂ (fun v : Point n Y => (x.1,x.2,v)) 0 :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have hh : AnalyticAt ℂ (fun v => F (x+v)) 0 := (ha.self_of_nhds.comp_of_eq hu rfl).congr he
  have hv : AnalyticAt ℂ (fun w : Point n Y => w-x) x := analyticAt_id.sub analyticAt_const
  exact (hh.comp_of_eq hv (sub_self x)).congr (Eventually.of_forall fun z => congrArg F ((add_comm x (z-x)).trans (sub_add_cancel z x)))
omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
lemma JetDisplaced.displaced (h : L.JetDisplaced bg y F g) : L.Displaced bg y F g :=
  JetTrace.trace h
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Displacement
section -- module Hilbert16.Flags.Freezing.Solve
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] {b : E} {bg : Fin (n+1) → Y → ℂ} {y : Y}
lemma JetDisplaced.input {F : Point n (Y × E) → ℂ} {g : Y × E → ℂ}
    (h : L.JetDisplaced (liftBG bg E) (y,b) F g) :
    L.JetTrace (liftBG (liftBG bg (Point n Y)) E) ((y,0),b) (F ∘ inputPoint) (g ∘ inputOrd) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have ha : AnalyticAt ℂ (fillInput (n := n)) ((y,0),b) :=
    ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod
      ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)).prod
        ((analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_const))
  have he : fillInput (n := n) ((y,0),b) = ((y,b),0) := rfl
  unfold JetDisplaced at h
  rw [← he] at h
  refine (h.pull ha).congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro x
    change F (_,_,x.2.2 + 0) = F (_,_,x.2.2)
    rw [add_zero]; rfl
  intro t
  change g (_,t.2 + 0) = g (_,t.2)
  rw [add_zero]; rfl
lemma JetDisplacedMap.input [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {F : Point n (Y × E) → Z} {g : Y × E → Z}
    (h : L.JetDisplacedMap (liftBG bg E) (y,b) F g) :
    L.JetTraceMap (liftBG (liftBG bg (Point n Y)) E) ((y,0),b) (F ∘ inputPoint) (g ∘ inputOrd) :=
  fun p => JetDisplaced.input (F := p ∘ F) (g := p ∘ g) (h p)
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  {b : E} {bg : Fin (n+1) → Y → ℂ} {y : Y}
  {F : Point n (Y × E) → E} {g : Y × E → E}
public def JetSolution.Strong (s : L.JetSolution bg y b F g) :=
  ∀ {H h}, L.JetDisplaced (liftBG bg E) (y,b) H h →
    L.JetDisplaced bg y (H ∘ insertArg s.value) (h ∘ graphArg s.center)
variable [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E]
lemma JetSolution.Strong.presented {s : L.JetSolution bg y b F g} (hs : s.Strong) :
    L.JetDisplacedMap bg y s.value s.center :=
  fun p => hs (JetDisplaced.ordinary ((p.analyticAt _).comp analyticAt_snd))
variable [CompleteSpace Y] [FiniteDimensional ℂ E]
omit [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] in
public def JetSolution.replace (s : L.JetSolution bg y b F g) (u : Point n Y → E) (he : s.value =ᶠ[L.interiorFilter bg y] u) :
    L.JetSolution bg y b F g where
  value := u
  center := s.center
  limit := s.limit.congr' he
  base := s.base
  analytic := s.analytic
  unique := by
    filter_upwards [s.unique,(L.interiorFilter_below bg y b).eventually he] with x hx hu
    rw [← hu]; exact hx
  central := s.central
  eval {H h} hh := (s.eval hh).congr (he.mono fun x hx => congrArg (fun v => H (append (x,v))) hx) .rfl
theorem JetDisplacedMap.solve_shifted [LocallyCompactSpace Y] (hf : L.JetDisplacedMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : (fderiv ℂ (fun t => g (y,t)) b).IsInvertible) :
    ∃ s : L.JetSolution bg y b F g, s.Strong ∧
      ∀ᶠ x in L.interiorFilter (liftBG bg (Point n Y)) (y,0), F (insertArg s.value (shiftPoint x)) = 0 := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨v⟩ := hf.germ.solve hz hd
  obtain ⟨w⟩ := hf.input.solve (by simpa only [comp_apply,inputOrd_at] using hz)
    (by simpa only [comp_apply,inputOrd_at] using hd)
  let k := L.interiorFilter (liftBG bg (Point n Y)) (y,0)
  have hu : ∀ᶠ p in k ×ˢ 𝓝 b, F (append (shiftPoint p.1,p.2)) = 0 ↔ w.value p.1 = p.2 :=
    (L.interiorFilter_append _ _ b).eventually w.unique
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp hu
  let u (x : Point n Y) := Classical.epsilon (fun t => t ∈ V ∧ F (append (x,t)) = 0)
  have he : w.value =ᶠ[k] u ∘ shiftPoint := by
    filter_upwards [hU,w.limit.eventually hV,w.solves] with x hx hm hs
    have hb : u (shiftPoint x) ∈ V ∧ F (append (shiftPoint x,u (shiftPoint x))) = 0 :=
      (Classical.epsilon_spec (show ∃ t ∈ V, F (append (shiftPoint x,t)) = 0 from ⟨w.value x,hm,hs⟩))
    exact (h (a := (x,u (shiftPoint x))) ⟨hx,hb.1⟩).mp hb.2
  have hq : ∀ᶠ x in L.interiorFilter bg y, ∀ t ∈ V, F (append (x,t)) = 0 ↔ u x = t := by
    apply unshift_interior
    filter_upwards [hU,he] with x hx he t ht
    rw [← show w.value x = u (shiftPoint x) from he]
    exact h (a := (x,t)) ⟨hx,ht⟩
  have hv : v.value =ᶠ[L.interiorFilter bg y] u := by
    filter_upwards [hq,v.limit.eventually hV,v.solves] with x hx hm hs
    exact ((hx _ hm).mp hs).symm
  have hc : w.center =ᶠ[𝓝 (y,0)] v.center ∘ shiftOrd := by
    have ht := (analytic_shiftOrd (y,(0 : Point n Y))).continuousAt.tendsto
    simp only [shiftOrd,Prod.snd_zero,add_zero] at ht
    have hh := w.analytic.continuousAt.tendsto
    rw [w.base] at hh
    filter_upwards [(ht.prodMk_nhds hh).eventually v.central,w.solves_center] with x hx hs
    exact (hx.mp hs).symm
  have hs : ∀ᶠ x in k, F (insertArg u (shiftPoint x)) = 0 := by
    filter_upwards [he,w.solves] with x hx hs
    change F (append (shiftPoint x,u (shiftPoint x))) = 0
    rw [← show w.value x = u (shiftPoint x) from hx]
    exact hs
  refine ⟨v.replace u hv,fun {H h} hh => ?_,hs⟩
  refine (w.eval hh.input).congr ?_ ?_
  · exact he.mono fun x hx => congrArg (fun t => H (append (shiftPoint x,t))) hx
  exact hc.mono fun x hx => congrArg (fun t => h (shiftOrd x,t)) hx
theorem JetDisplacedMap.solve [LocallyCompactSpace Y] (hf : L.JetDisplacedMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : (fderiv ℂ (fun t => g (y,t)) b).IsInvertible) :
    ∃ s : L.JetSolution bg y b F g, s.Strong := by
  obtain ⟨s,hs,_⟩ := hf.solve_shifted hz hd
  exact ⟨s,hs⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Solve
section -- module Hilbert16.Flags.Freezing.Assign
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → Y → ℂ} {y : Y} {e : Exponent (n+1)}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma JetDisplaced.power [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (he : 0 < e) :
    L.JetDisplaced bg y (powerFn e) 0 := by
  let a : Y × Point n Y → ℂ := powerFn e ∘ Prod.snd
  let D : Tree n (Y × Point n Y) (n+1) := Tree.atom le_rfl e a
  have hd : L.JetResolved (liftBG bg (Point n Y)) univ D :=
    JetResolved.atom he.le (fun _ _ => (analytic_powerFn _ _).comp analyticAt_snd)
  refine ⟨D,⟨univ,univ_mem,hd⟩,Eventually.of_forall ?_,?_⟩
  · intro x
    rw [show D = _ from rfl,Tree.atom_root,Tree.atomFn,comp_apply,shift_powerFn]
    rfl
  simp [D,Tree.center_atom,he.ne]
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  {bg : Fin (n+1) → Y → ℂ} {x : X} {y : Y}
  {v : X → Fin (n+1) → ℂ} {k r : X → Y}
theorem JetDisplaced.place {F : Point n Y → ℂ} {g : Y → ℂ} (hf : L.JetDisplaced bg y F g)
    (hk : AnalyticAt ℂ k x) (hr : AnalyticAt ℂ r x) (hv : AnalyticAt ℂ v x)
    (h₁ : k x = y) (h₂ : r x = y) (h₃ : v x = 0) :
    L.JetDisplaced (fun i => bg i ∘ k) x (F ∘ place v r) (g ∘ r) := by
  let u := fun t : X × Point n X => (k t.1,t.2.1 + v (shiftOrd t),r (shiftOrd t)-k t.1)
  have he : u (x,0) = (y,0) := by simp [u,shiftOrd,h₁,h₂,h₃]
  have ha : AnalyticAt ℂ u (x,0) := by
    have hs := analytic_shiftOrd (x,(0 : Point n X))
    have hb : AnalyticAt ℂ (fun t : X × Point n X => k t.1) (x,0) := hk.comp_of_eq analyticAt_fst rfl
    exact hb.prod (((analyticAt_fst.comp analyticAt_snd).add (hv.comp_of_eq hs (add_zero _))).prod
      ((hr.comp_of_eq hs (add_zero _)).sub hb))
  unfold JetDisplaced at hf
  rw [← he] at hf
  refine (hf.pull ha).congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro w
    change F (w.1 + (w.2.2.1 + v (shiftOrd w.2)), k w.2.1 + (r (shiftOrd w.2)-k w.2.1)) =
      F ((w.1+w.2.2.1) + v (shiftOrd w.2),r (shiftOrd w.2))
    rw [add_assoc,add_sub_cancel]
  intro t
  change g (k t.1 + (r (shiftOrd t)-k t.1)) = g (r (shiftOrd t))
  rw [add_sub_cancel]
theorem JetDisplaced.rebase {F : Point n Y → ℂ} {g : Y → ℂ} (hf : L.JetDisplaced bg y F g)
    (hk : AnalyticAt ℂ k x) (hr : AnalyticAt ℂ r x) (h₁ : k x = y) (h₂ : r x = y) :
    L.JetDisplaced (fun i => bg i ∘ k) x (F ∘ Prod.map id r) (g ∘ r) := by
  have hu := hf.place (v := fun _ => 0) hk hr analyticAt_const h₁ h₂ rfl
  have he : Layout.place (n := n) (fun _ => 0) r = Prod.map id r := by funext w; simp [Layout.place,Prod.map]
  rwa [he] at hu
theorem JetDisplacedMap.rebase [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Point n Y → E} {g : Y → E}
    (hf : L.JetDisplacedMap bg y F g)
    (hk : AnalyticAt ℂ k x) (hr : AnalyticAt ℂ r x) (h₁ : k x = y) (h₂ : r x = y) :
    L.JetDisplacedMap (fun i => bg i ∘ k) x (F ∘ Prod.map id r) (g ∘ r) :=
  fun p => JetDisplaced.rebase (F := p ∘ F) (g := p ∘ g) (hf p) hk hr h₁ h₂
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y}
lemma JetDisplaced.sub {F G : Point n Y → ℂ} {g u : Y → ℂ}
    (hf : L.JetDisplaced bg y F g) (hg : L.JetDisplaced bg y G u) :
    L.JetDisplaced bg y (F-G) (g-u) := by
  let T := fun x (i : Bool) => if i then G x else F x
  let t := fun x (i : Bool) => if i then u x else g x
  have ht : ∀ i, L.JetDisplaced bg y (fun w => T w i) (fun w => t w i) := by
    rintro (_|_)
    · exact hf
    exact hg
  let P := (ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ) - ContinuousLinearMap.proj true
  exact JetDisplaced.operation ht (P.analyticAt _)
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Point n Y → E} {u v : Y → E}
lemma JetDisplacedMap.sub (hf : L.JetDisplacedMap bg y U u) (hg : L.JetDisplacedMap bg y V v) :
    L.JetDisplacedMap bg y (U-V) (u-v) := by
  intro p
  have h := JetDisplaced.sub (F := p ∘ U) (g := p ∘ u) (G := p ∘ V) (u := p ∘ v) (hf p) (hg p)
  exact JetTrace.congr h (Eventually.of_forall fun _ => (map_sub p _ _).symm)
    (Eventually.of_forall fun _ => (map_sub p _ _).symm)
lemma JetDisplaced.add {F G : Point n Y → ℂ} {g u : Y → ℂ}
    (hf : L.JetDisplaced bg y F g) (hg : L.JetDisplaced bg y G u) :
    L.JetDisplaced bg y (F+G) (g+u) := by
  let T := fun x (i : Bool) => if i then G x else F x
  let t := fun x (i : Bool) => if i then u x else g x
  have ht : ∀ i, L.JetDisplaced bg y (fun w => T w i) (fun w => t w i) := by
    rintro (_|_)
    · exact hf
    exact hg
  let P := (ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ) + ContinuousLinearMap.proj true
  exact JetDisplaced.operation ht (P.analyticAt _)
lemma JetDisplacedMap.add (hf : L.JetDisplacedMap bg y U u) (hg : L.JetDisplacedMap bg y V v) :
    L.JetDisplacedMap bg y (U+V) (u+v) := by
  intro p
  have h := JetDisplaced.add (F := p ∘ U) (g := p ∘ u) (G := p ∘ V) (u := p ∘ v) (hf p) (hg p)
  exact JetTrace.congr h (Eventually.of_forall fun _ => (map_add p _ _).symm)
    (Eventually.of_forall fun _ => (map_add p _ _).symm)
variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {b : E}
theorem JetDisplacedMap.assign (hf : L.JetDisplacedMap bg y U u) (hb : u y = b)
    {F : Point n (Y × E) → ℂ} {g : Y × E → ℂ} (hg : L.JetDisplaced (liftBG bg E) (y,b) F g) :
    L.JetDisplaced bg y (F ∘ insertArg U) (g ∘ graphArg u) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let H := fun x : Point n (Y × E) => x.2.2 - U (below x)
  let h := fun x : Y × E => x.2 - u x.1
  have ha : L.JetDisplacedMap (liftBG bg E) (y,b) (fun x => x.2.2) Prod.snd :=
    fun p => JetDisplaced.ordinary ((p.analyticAt _).comp analyticAt_snd)
  have hh : L.JetDisplacedMap (liftBG bg E) (y,b) H h :=
    ha.sub (hf.rebase (x := (y,b)) analyticAt_fst analyticAt_fst rfl rfl)
  have hd : (fderiv ℂ (fun t => h (y,t)) b).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℂ E,?_⟩
    exact ((hasFDerivAt_id (𝕜 := ℂ) b).sub_const (u y)).fderiv.symm
  obtain ⟨s,hs,he⟩ := hh.solve_shifted (by simp [h,hb]) hd
  have hc := (analytic_shiftOrd (y,(0 : Point n Y))).continuousAt.tendsto
  simp only [shiftOrd,Prod.snd_zero,add_zero] at hc
  refine JetTrace.congr (hs hg) ?_ ?_
  · filter_upwards [he] with x hx
    exact congrArg (fun z => F (append (shiftPoint x,z))) (sub_eq_zero.mp hx)
  filter_upwards [hc.eventually s.solves_center] with x hx
  exact congrArg (fun z => g (shiftOrd x,z)) (sub_eq_zero.mp hx)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Assign
section -- module Hilbert16.Transfer.Freeze.Action
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i j r : Fin (n+1)} {e ρ : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {c : Fin (n+1) → ℝ} {g : Y → ℂ} {z : Point n Y}
public def depAction (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (r : Fin (n+1)) (c : Fin (n+1) → ℝ)
    (ρ : ℝ) (g : Y → ℂ) (z : Point n Y) :=
  (ρ:ℂ)*L.depScale bg r z + ((∑ j ∈ Finset.Iio r,(c j:ℂ)*L.depScale bg j z) + g z.2)
lemma Balanced.depAction [l.NeBot] (h : L.Balanced bg z) (hd : L.dep r) (hl : L.child r ≤ i)
    (hc : ∀ j < r,c j ≠ 0 → L.dep j) (ρ : ℝ) (g : Y → ℂ) :
    L.depAction bg r c ρ g (lowerPoint i z) = (ρ:ℂ)*z.1 r + ((∑ j ∈ Finset.Iio r,(c j:ℂ)*z.1 j) + g z.2) := by
  rw [Layout.depAction,h.depScale hd hl]
  refine congrArg (fun t => (ρ:ℂ)*z.1 r + (t + g z.2)) (Finset.sum_congr rfl (fun j hj => ?_))
  by_cases h' : c j = 0
  · simp [h']
  have ht := Finset.mem_Iio.mp hj
  have hu := hc j ht h'
  rw [h.depScale hu ((L.head_difference hd hu ht).1.trans hl)]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma depAction_analytic (ha : ∀ j,AnalyticAt ℂ (bg j) z.2) (hg : AnalyticAt ℂ g z.2) :
    AnalyticAt ℂ (L.depAction bg r c ρ g) z :=
  (analyticAt_const.mul (affine_analytic (ha r)).cexp).add
    ((Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (affine_analytic (ha j)).cexp).add
      (hg.comp_of_eq analyticAt_snd rfl))
namespace Moving
variable [l.NeBot] [m.NeBot] (h : T.Inputs bg J K ord) (e : ℝ)
  (hd : L.dep r) (hl : L.child r ≤ i) (hu : i < r) (hc : ∀ j < r,c j ≠ 0 → L.dep j)
  (hA : 0 < A) (hs : L.GapBuffer A) (hb : ∀ j,AnalyticOnNhd ℂ (bg j) J) (hg : AnalyticOnNhd ℂ g J)
include h hd hl hA hs hb
lemma Inputs.scale_smaller (hj : L.dep j) (hr : j < r) :
    Tendsto (fun v => L.depScale bg j v.2 / T.Z r v.1) (T.halo ord i e) (𝓝 0) := by
  have ht := h.scale_ratio i e hj ((L.head_difference hd hj hr).1.trans hl) (hb j)
  obtain ⟨M,hM⟩ := h.control
  have hq := (T.relative_gap hA hs hM hd hj hr hl 0).comp (T.halo_zone ord i e)
  have hp : Tendsto (fun v => T.Z j v.1 / T.Z r v.1) (T.halo ord i e) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hq)).congr' (.of_forall fun v => ?_)
    change Real.exp (-((T.logScale r _).re-(T.logScale j _).re)) = ‖Complex.exp _/Complex.exp _‖
    rw [neg_sub,Real.exp_sub,norm_div,Complex.norm_exp,Complex.norm_exp]; rfl
  have hh := ht.mul hp
  rw [mul_zero] at hh
  exact hh.congr' (.of_forall fun _ => div_mul_div_cancel₀ (Complex.exp_ne_zero _))
include hu hc hg
lemma Inputs.halo_action_ratio (ρ : ℝ) :
    Tendsto (fun v => L.depAction bg r c ρ g v.2 / T.Z r v.1) (T.halo ord i e) (𝓝 (ρ:ℂ)) := by
  have hp := (h.scale_ratio i e hd hl (hb r)).const_mul (ρ:ℂ)
  have ht j (hj : j ∈ Finset.Iio r) :
      Tendsto (fun v => (c j:ℂ)*(L.depScale bg j v.2/T.Z r v.1)) (T.halo ord i e) (𝓝 0) := by
    by_cases h' : c j = 0
    · simp only [h',Complex.ofReal_zero,zero_mul];exact tendsto_const_nhds
    have hu := Finset.mem_Iio.mp hj
    simpa only [mul_zero] using (h.scale_smaller e hd hl hA hs hb (hc j hu h') hu).const_mul (c j:ℂ)
  obtain ⟨C,hC⟩ := h.halo_ord_bound i e hg
  have hr := (T.modulus_large hd hl hu 0).comp (T.halo_zone ord i e)
  have hq : Tendsto (fun v => g v.2.2/T.Z r v.1) (T.halo ord i e) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hr (a := C))
    filter_upwards [hC] with v hv
    rw [norm_div,comp_apply,T.modulus_eq]
    exact div_le_div_of_nonneg_right hv.2 (norm_nonneg _)
  simpa only [depAction,add_div,Finset.sum_div,mul_div_assoc,mul_one,Finset.sum_const_zero,add_zero] using
    hp.add ((tendsto_finsetSum _ ht).add hq)
lemma Inputs.halo_action (hρ : 0 < ρ) :
    ∃ D,∀ᶠ v in T.halo ord i e,AnalyticAt ℂ (L.depAction bg r c ρ g) v.2 ∧
      ρ/2*‖T.Z r v.1‖ ≤ ‖L.depAction bg r c ρ g v.2‖ ∧ ‖L.depAction bg r c ρ g v.2‖ ≤ Real.exp (D*(1+T.re i v.1)) := by
  have hr := (h.halo_action_ratio e hd hl hu hc hA hs hb hg ρ).norm
  rw [Complex.norm_real,Real.norm_of_nonneg hρ.le] at hr
  have hp := hr.eventually (Icc_mem_nhds (half_lt_self hρ) (show ρ < 2*ρ by linarith))
  obtain ⟨M,hM⟩ := h.control
  obtain ⟨E,hE,C,hC,he⟩ := T.dependent_growth hA hd hl hM 0
  have ha : ∀ᶠ v in T.halo ord i e,∀ j,AnalyticAt ℂ (bg j) v.2.2 :=
    eventually_all.mpr fun j => (h.halo_ord_bound i e (hb j)).choose_spec.mono fun _ hx => hx.1
  refine ⟨|2*ρ|+E+C,?_⟩
  filter_upwards [ha,(h.halo_ord_bound i e hg).choose_spec,hp,(T.halo_zone ord i e).eventually he,
    (T.halo_large ord i e).eventually_ge_atTop 0] with v ha hg hp he hu
  have hz : 0 < ‖T.Z r v.1‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  change ‖T.Z r v.1‖ ≤ Real.exp (E * T.re i v.1 + C) at he
  rw [norm_div] at hp
  refine ⟨depAction_analytic ha hg.1,(le_div_iff₀ hz).mp hp.1,((div_le_iff₀ hz).mp hp.2).trans ?_⟩
  rw [add_assoc,add_mul,Real.exp_add]
  exact mul_le_mul (Gevrey.constant_exp _ (by linarith))
    (he.trans (Real.exp_le_exp.mpr (by linarith [mul_nonneg hC hu]))) hz.le (Real.exp_pos _).le
end Moving
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Freeze.Action
section -- module Hilbert16.Flags.Freezing.Endpoint
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.One.Domain
variable {X Y : Type} {l : Filter X} {m : Filter Y} {Q R : X → ℂ} {u : Y → X}
lemma pull (h : Domain l Q) (hu : Tendsto u m l) : Domain m (Q ∘ u) :=
  ⟨h.large.comp hu,h.cone.comp hu⟩
lemma nearby (h : Domain l Q) (hd : Tendsto (fun x => R x-Q x) l (𝓝 0)) : Domain l R := by
  have hz := hd.norm
  rw [norm_zero] at hz
  have hs := hz.eventually (eventually_le_nhds one_pos)
  constructor
  · refine tendsto_atTop.mpr fun C => ?_
    filter_upwards [h.large.eventually_ge_atTop (C+1),hs] with x hx hs
    rw [norm_sub_rev] at hs
    linarith [norm_sub_norm_le (Q x) (R x)]
  refine tendsto_atTop.mpr fun C => ?_
  filter_upwards [h.large.eventually_ge_atTop (Real.exp 1),hs,h.cone.eventually_ge_atTop (2*|C|+1)] with x hx hs hc
  have hQ := norm_nonneg (Q x)
  have hR := norm_nonneg (R x)
  have h₁ : 1 ≤ Real.log (2+‖Q x‖) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have h₂ : 0 < Real.log (2+‖R x‖) := Real.log_pos (by linarith)
  have h₃ : Real.log (2+‖R x‖) ≤ 2*Real.log (2+‖Q x‖) := by
    rw [two_mul,← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith [norm_sub_norm_le (R x) (Q x)])
  have hh := (Complex.abs_re_le_norm (R x-Q x)).trans hs
  rw [Complex.sub_re,abs_le] at hh
  rw [le_div_iff₀ (zero_lt_one.trans_le h₁)] at hc
  rw [le_div_iff₀ h₂]
  linarith [mul_le_mul_of_nonneg_left h₃ (abs_nonneg C),mul_le_mul_of_nonneg_right (le_abs_self C) h₂.le]
end Hilbert16.Transfer.One.Domain
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}
variable {T : L.Moving m A B U p} {ord : β × ℂ → Y} {V : Set Y}
omit [NormedSpace ℝ Y] in
lemma Moving.Inputs.halo_set [m.NeBot] [ProperSpace Y] (ho : T.Inputs bg J V ord) (hJ : IsOpen J) (i e) :
    ∃ K ⊆ J,IsCompact K ∧ ∀ᶠ v in T.halo ord i e,v.2.2 ∈ K := by
  obtain ⟨K,hk,hv,hs⟩ := exists_compact_between ho.band.compact hJ ho.subset
  exact ⟨K,hs,hk,(ho.band.halo_open i e isOpen_interior hv).mono fun _ hx => interior_subset hx⟩
namespace Model
variable (P : L.Model bg J)
omit [NormedSpace ℝ Y] in
lemma action_lower (hi : P.r ≤ i) (z : Point n Y) : P.action (lowerPoint i z) = P.action z := by
  unfold action charge
  rw [show (lowerPoint i z).1 P.r = z.1 P.r from if_pos hi]
  refine congrArg (fun x => P.ρ*z.1 P.r+(x+P.a z.2)) (Finset.sum_congr rfl fun j hj => ?_)
  rw [show (lowerPoint i z).1 j = z.1 j from if_pos ((Finset.mem_Iio.mp hj).le.trans hi)]
omit [NormedSpace ℝ Y] in
lemma action_analytic (hz : z.2 ∈ J) : AnalyticAt ℂ P.action z := by
  have hp (j : Fin (n+1)) : AnalyticAt ℂ (fun u : Point n Y => u.1 j) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt _).comp analyticAt_fst
  exact (analyticAt_const.mul (hp P.r)).add ((Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul (hp j))).add
    ((P.affine _ hz).comp_of_eq analyticAt_snd rfl))
omit [NormedSpace ℝ Y] in
lemma halo_domain [m.NeBot] (ho : T.Inputs bg J V ord) (hs : P.Safe A) (hi : P.r ≤ i) (e : ℝ) :
    One.Domain (T.halo ord i e) (fun v => P.action v.2) := by
  obtain ⟨_,hC⟩ := P.ordinary ho
  have hb := hC.restrict (T.zone_le (Fin.zero_le P.r) 0)
  have hq := T.action_domain P.c hs.1 hs.2.2.1 hb.bound
  refine (hq.pull ((T.halo_zone ord i e).mono_right (T.zone_le hi 0))).nearby ?_
  have ht := (T.coord_gap ord i e hi).const_mul (P.ρ:ℂ)
  have hh := tendsto_finsetSum (Finset.Iio P.r) fun j hj =>
    (T.coord_gap ord i e ((Finset.mem_Iio.mp hj).le.trans hi)).const_mul (P.c j:ℂ)
  have hv := (ho.ord_change i e P.affine).gap (T.halo_large ord i e)
  have hu := ht.add (hh.add hv)
  simp only [mul_zero,Finset.sum_const_zero,add_zero] at hu
  refine hu.congr' (.of_forall fun v => ?_)
  simp only [mul_sub,Finset.sum_sub_distrib,action,charge,Moving.action,Moving.layer,comp_apply]
  ring
omit [NormedSpace ℝ Y] in
lemma local_endpoint {y : Y} (hy : y ∈ J) :
    ∃ N : ℕ, ∀ u ∈ J, dist u y < 1/((N:ℝ)+1) → ∀ Q : ℂ,
      N ≤ ‖Q‖ → N ≤ Q.re / Real.log (2+‖Q‖) →
      AnalyticAt ℂ P.endpt (Q,u) ∧ ‖P.endpt (Q,u)‖ ≤ N := by
  by_contra h
  simp only [not_exists,not_forall] at h
  choose u hu hd Q hQ hh he using h
  have ht : Tendsto u atTop (𝓝 y) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (hd i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have ha : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hq : One.Domain atTop Q := ⟨tendsto_atTop_mono hQ ha,tendsto_atTop_mono hh ha⟩
  obtain ⟨⟨C,hc⟩,_⟩ := P.endpoint u Q hq
    ⟨_,insert_subset hy (range_subset_iff.mpr hu),ht.isCompact_insert_range,.of_forall fun i => mem_insert_of_mem _ (mem_range_self i)⟩
  obtain ⟨i,hi,hc⟩ := ((ha.eventually_ge_atTop C).and hc).exists
  exact he i ⟨hc.1,hc.2.trans hi⟩
theorem freezing_value [IsScalarTower ℝ ℂ Y]
    (hJ : IsOpen J) (hs : ∀ A ≥ M,P.Safe A) (hi : P.r ≤ i) : L.FreezingOn M bg J i P.value := by
  refine FreezingOn.of_halo (G := P.value) (fun z _ => ?_) ?_
  · simp only [value,P.action_lower hi];rfl
  intro β m _ A B U p T ord K hA ho
  refine .of_forall fun e => ?_
  have hq := P.halo_domain ho (hs A hA) hi e
  refine ⟨1,ho.band.halo_compact i e fun u hu y hy _ ht => ?_⟩
  obtain ⟨N,hN⟩ := P.local_endpoint (ho.subset hy)
  filter_upwards [ht.eventually (hJ.mem_nhds (ho.subset hy)),
    ht.eventually (Metric.ball_mem_nhds y (show 0 < 1/((N:ℝ)+1) by positivity)),
    (hq.large.mono_left hu).eventually_ge_atTop N,(hq.cone.mono_left hu).eventually_ge_atTop N,
    ((T.halo_large ord i e).mono_left hu).eventually_ge_atTop N] with v hy hb hq hh hv
  obtain ⟨ha,hr⟩ := hN _ hy hb _ hq hh
  exact ⟨ha.comp_of_eq ((P.action_analytic hy).prod analyticAt_snd) rfl,
    hr.trans (by simpa only [one_mul] using (show (N:ℝ) ≤ Real.exp (1+T.re i v.1) by
      linarith [Real.add_one_le_exp (1+T.re i v.1)]))⟩
end Model
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Endpoint
section -- module Hilbert16.Flags.Freezing.Generated
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}
open Generated
variable [IsScalarTower ℝ ℂ Y] {P I : Type} [Fintype P] [Fintype I] {H : P → Space Y I ℂ → ℂ}
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma Moving.Inputs.halo_character [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y} {K : Set Y}
    (ho : T.Inputs bg J K ord) (h : q+1 ≤ n+1) (hA : 0 < A) {a : Exponent (q+1)}
    (ha : 0 < a) (hb : Buffers A (extend h a)) (e : ℝ) :
    Tendsto (fun v => character (rawStack h) (.ofAdd a) v.2) (T.halo ord (top h) e) (𝓝 0) := by
  let i := top h
  let χ := character (rawStack (Y := Y) h) (.ofAdd a)
  let Q := affineValue (Y := Y) (extend h a) (fun _ => 0)
  have hd := (ho.affine_change i e (g := fun _ => 0) (fun _ hx => extend_le h a hx) analyticOnNhd_const).gap
    (T.halo_large ord i e)
  have ht := (T.character_small h hA ha hb 0).comp (T.halo_zone ord i e)
  have hq : Tendsto (fun v => Complex.exp (-(Q v.2-Q (T.point ord v.1)))) (T.halo ord i e) (𝓝 1) := by
    simpa only [neg_zero,Complex.exp_zero] using hd.neg.cexp
  have hs : Tendsto (fun v => χ (T.point ord v.1)) (T.halo ord i e) (𝓝 0) := ht
  have hh := hq.mul hs
  rw [mul_zero] at hh
  refine hh.congr' (.of_forall fun v => ?_)
  change _*Complex.exp (-charge (rawStack h) a (T.point ord v.1)) = Complex.exp (-charge (rawStack h) a v.2)
  rw [raw_charge,raw_charge,← Complex.exp_add]
  congr 1
  simp only [Q];ring
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma raw_analytic (h : q+1 ≤ n+1) (a : Exponent (q+1)) (z : Point n Y) :
    AnalyticAt ℂ (character (rawStack h) (.ofAdd a)) z := by
  rw [raw_weight]
  exact (analyticAt_const.mul (affine_analytic analyticAt_const)).cexp
omit [Fintype P] in
lemma FreezingOn.generated_fn (hM : 0 < M) (h : q+1 ≤ n+1) (a : Generators (q+1) P I)
    (hb : ∀ A ≥ M,∀ j,Buffers A (extend h (a.step j))) {F : Space Y I ℂ → ℂ}
    (ha : ∀ y ∈ J, AnalyticAt ℂ F (y,0)) :
    L.FreezingOn M bg J (top h) (fun w => F (w.2,a.inputs (Generated.character (rawStack h)) w)) := by
  let i := top h
  let R := a.inputs (Generated.character (rawStack (Y := Y) h))
  let G := fun w => F (w.2,R w)
  refine FreezingOn.of_halo (G := G) (fun w _ => ?_) ?_
  · have he : R (lowerPoint i w) = R w := funext fun j => raw_lower h (a.step j) w
    exact congrArg (fun r => F (w.2,r)) he.symm
  intro β m _ A B U p T ord K hA ho
  refine .of_forall fun e => ?_
  have hr : Tendsto (fun v => R v.2) (T.halo ord i e) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j => ho.halo_character h (hM.trans_le hA) (a.pos j) (hb A hA j) e
  have hF : ContinuousOn (fun y => F (y,0)) K := fun y hy =>
    ((ha y (ho.subset hy)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := ho.band.compact.exists_bound_of_continuousOn hF
  refine ⟨|C+1|,ho.band.halo_compact i e fun u hu y hy _ hY => ?_⟩
  have hW := hY.prodMk_nhds (hr.mono_left hu)
  have hV := ha y (ho.subset hy)
  have hS := (hV.continuousAt.norm.tendsto.comp hW).eventually
    (eventually_le_nhds ((hC y hy).trans_lt (lt_add_one C)))
  filter_upwards [hW.eventually hV.eventually_analyticAt,hS,((T.halo_large ord i e).mono_left hu).eventually_ge_atTop 0]
    with v hv hz hw
  have ht : AnalyticAt ℂ R v.2 := AnalyticAt.pi fun j => raw_analytic h (a.step j) _
  exact ⟨hv.comp_of_eq (analyticAt_snd.prod ht) rfl,hz.trans (jet_const_cost (le_add_of_nonneg_right hw) _)⟩
theorem FreezingOnTree.generated (hM : 0 < M) (h : q ≤ n+1) (a : Generators q P I)
    (hb : ∀ A ≥ M,∀ j,Buffers A (extend h (a.step j)))
    (ha : ∀ y ∈ J, ∀ p, AnalyticAt ℂ (H p) (y,0)) :
    L.FreezingOnTree M bg J (Tree.generated h a H) h := by
  induction q generalizing P I with
  | zero => trivial
  | succ q ih =>
    constructor
    · let χ := character (rawStack (Y := Y) h)
      let C := fun p => χ (.ofAdd (a.shift p)) * (fun w => H p (w.2,a.inputs χ w))
      have he : (Tree.generated h a H).root = ∑ p,C p := by
        funext w
        rw [generated_root,Finset.sum_apply]
        rfl
      rw [he]
      exact FreezingOn.univ_sum fun p => (FreezingOn.character hM h (a.shift p)).mul
        (FreezingOn.generated_fn hM h a hb (fun y hy => ha y hy p))
    intro t
    rw [Tree.generated,Tree.next]
    split
    · refine ih _ _ ?_ (fun _ hy => a.fn_analytic (ha _ hy) t)
      intro A hA j
      change Buffers A (extend _ (Exponent.tail (a.step j.val)))
      rw [extend_tail h j.2]
      exact hb A hA j.val
    exact zero _
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Generated
section -- module Hilbert16.Transfer.Freeze.One
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.Model
open Transfer
variable {α Y : Type} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {L : Layout f l n} {M : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  (P : L.Model bg J) (hJ : IsOpen J) (hs : ∀ A ≥ M,P.Safe A) (hl : L.child P.r ≤ i) (hi : i < P.r)
include hs hl hi
lemma freezing_action (k : ℕ) : L.FreezingOn M bg J i (P.action^k) := by
  let Q := L.depAction bg P.r P.c P.ρ P.a
  refine FreezingOn.of_halo (G := Q^k)
    (fun _ hw => congrArg (· ^ k) (hw.depAction P.dep hl P.support P.ρ P.a).symm) ?_
  intro β m _ A B U p T ord K hA h
  refine .of_forall fun e => ?_
  obtain ⟨D,hD⟩ := h.halo_action e P.dep hl hi P.support (hs A hA).1 (hs A hA).2.1 P.background P.affine P.rate
  refine ⟨k*D,?_⟩
  filter_upwards [hD] with v hv
  refine ⟨hv.1.pow k,?_⟩
  rw [Pi.pow_apply,norm_pow,mul_assoc,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hv.2.2 k
include hJ
lemma freezing_smooth {v u : ℕ} (hu : u ≤ v) :
    L.FreezingOn M bg J i (One.smooth P.E (fun x => ‖x.1 P.r‖) P.action (P.columns Prod.snd) v u) := by
  let Q := L.depAction bg P.r P.c P.ρ P.a
  let W := fun k (x : Point n Y) => P.g v u k x.2 / Q x ^ k
  let E := P.E v
  have hD := div_nonneg E.base (half_pos P.rate).le
  refine FreezingOn.gated (W := W) (hs M le_rfl).1 P.dep hi hl (P.background P.r) E.pos hD E.small E.prefactor ?_ ?_
  · intro z hz
    have he : Q (lowerPoint i z) = P.action z := hz.depAction P.dep hl P.support P.ρ P.a
    unfold Gevrey.realize depRadius W
    rw [he,hz.depScale P.dep hl];rfl
  intro β m _ A B U p T ord K hA h
  refine .of_forall fun e => ?_
  obtain ⟨D,hD⟩ := h.halo_action e P.dep hl hi P.support (hs A hA).1 (hs A hA).2.1 P.background P.affine P.rate
  filter_upwards [hD,h.band.halo_open i e hJ h.subset] with x hx hy k
  have hp : 0 < ‖T.Z P.r x.1‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq : Q x.2 ≠ 0 := norm_pos_iff.mp ((mul_pos (half_pos P.rate) hp).trans_le hx.2.1)
  exact ⟨((P.analytic v u hu k _ hy).comp_of_eq analyticAt_snd rfl).div (hx.1.pow _) (pow_ne_zero _ hq),
    Gevrey.major_div (half_pos P.rate) hp (P.bound v u hu k _ hy) hx.2.1⟩
theorem freezing_row (v : ℕ) : L.FreezingOn M bg J i (P.row i v) := by
  unfold row One.child One.row
  refine FreezingOn.mul (FreezingOn.partial_weight (hs M le_rfl).1 (fun _ h _ => Finset.mem_Iic.mp h) P.affine _) ?_
  exact FreezingOn.sum _ fun k hk => (P.freezing_action hs hl hi k).mul
    (P.freezing_smooth hJ hs hl hi (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
end Hilbert16.Flags.Layout.Model
end
end -- module Hilbert16.Transfer.Freeze.One
section -- module Hilbert16.Flags.Freezing.One
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}
open Generated
namespace Model
variable [IsScalarTower ℝ ℂ Y] [l.NeBot] (P : L.Model bg J)
lemma freezing_coefficient (hs : ∀ A ≥ M,P.Safe A) (v k : ℕ) :
    L.FreezingOnTree M bg J (P.coefficient v k) (L.child P.r).isLt :=
  FreezingOnTree.generated (hs M le_rfl).1 _ _ (fun A hA => (hs A hA).2.2.2) fun _ hy u =>
    analytic_rowFn _ _ _ P.rate (P.affine _ hy) (fun i => P.background i _ hy)
      (P.analytic _ _ (Nat.le_of_lt_succ u.isLt) _ _ hy)
lemma freezing_released (hJ : IsOpen J) (hs : ∀ A ≥ M,P.Safe A) (v : ℕ) :
    L.FreezingOnTree M bg J (P.released v) (L.child P.r).isLt :=
  FreezingOnTree.collect (P.locally_finite v) (P.freezing_row hJ hs le_rfl (L.child_lt P.dep) v)
    (fun k t => (P.freezing_coefficient hs v k).2 t)
public def BuildsFreezing (M : ℝ) (v : ℕ) (i : Fin (n+1)) (F : Point n Y → ℂ) : Prop :=
  ∃ D : Tree n Y (i.val+1), P.Checked v F D i.isLt ∧ L.SideTree bg J D i.isLt ∧ L.FreezingOnTree M bg J D i.isLt
omit [IsScalarTower ℝ ℂ Y] [l.NeBot] in
lemma lower_freezing {v F} (hi : i ≠ 0) (hc : P.BuildsFreezing M v (prev i) F) :
    ∃ D : Tree n Y i.val, P.Checked v F D i.isLt.le ∧ L.SideTree bg J D i.isLt.le ∧ L.FreezingOnTree M bg J D i.isLt.le := by
  have ht : (prev i).val+1 = i.val := by have h : i.val ≠ 0 := fun h => hi (Fin.ext h); unfold prev; simp only; omega
  have h : ∀ q (hq : q ≤ n+1), (prev i).val+1 = q → ∃ D : Tree n Y q, P.Checked v F D hq ∧ L.SideTree bg J D hq ∧ L.FreezingOnTree M bg J D hq := by
    rintro q hq rfl
    exact hc
  exact h _ _ ht
variable (hJ : IsOpen J) (ht : ∀ A ≥ M,P.Safe A)
include hJ ht
lemma checked_freezing_row (v : ℕ) (hi : L.child P.r ≤ i) (hr : i < P.r) : P.BuildsFreezing M v i (P.row i v) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl | hi
    · exact ⟨_,P.checked_released v,P.side_released v,P.freezing_released hJ ht v⟩
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    have hp := prev_lt hz
    obtain ⟨D,hd,hs,hf⟩ := P.lower_freezing hz (ih _ hp (le_prev hi) (hp.trans hr))
    exact ⟨_,P.checked_row_nodes v hi hr D hd,SideTree.index _ (fun _ hk _ => (P.side_peel hr hi v D hd.eq).mono hk)
      (fun _ => hs),FreezingOnTree.index _ (P.freezing_row hJ ht hi.le hr v) (fun _ => hf)⟩
lemma checked_freezing (hi : P.r ≤ i) : P.BuildsFreezing M 0 i P.value := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · have hl := L.child_lt P.dep
      have hz := ((Fin.zero_le _).trans_lt hl).ne'
      choose D hd hs hf using (fun v => P.lower_freezing hz (P.checked_freezing_row hJ ht v (le_prev hl) (prev_lt hz)))
      exact ⟨_,P.checked_rate_nodes D hd,
        SideTree.index _ (fun K hk hc => (P.restrict hk).side_actions hc D (fun v => (hd v).eq)) hs,
        FreezingOnTree.index _ (P.freezing_value hJ ht le_rfl) hf⟩
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    obtain ⟨D,hd,hs,hf⟩ := P.lower_freezing hz (ih _ (prev_lt hz) (le_prev hi))
    exact ⟨_,P.checked_above_nodes hi D hd,
      SideTree.index _ (fun _ hk _ => (SideFit.single_zero D hd.eq (P.side_value hi.le)).mono hk) (fun _ => hs),
      FreezingOnTree.index _ (P.freezing_value hJ ht hi.le) (fun _ => hf)⟩
theorem freezing_family : ∃ D, L.Family bg J D ∧ D.root = P.value ∧ D.centerValue = P.base ∧
    L.SideTree bg J D le_rfl ∧ L.FreezingOnTree M bg J D le_rfl := by
  obtain ⟨D,hd,hs,hf⟩ := P.checked_freezing hJ ht (Fin.le_last P.r)
  have hc := hd.center rfl
  refine ⟨D,⟨⟨hd.legal,P.safe.mono fun _ h => hd.fits _ h⟩,hc.clean,P.safe.mono (fun _ h => hc.concentrates _ h),
    P.safe.mono (fun _ h => hd.joint _ h),?_⟩,hd.eq,hc.center,hs,hf⟩
  rw [hd.eq]
  exact P.safe.mono fun _ h => P.outer h
end Model
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.One
section -- module Hilbert16.Flags.Freezing.Change
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {a : Frame β} {n q : ℕ}
  {L : Layout f l n} {H : Layout a m q}
  {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg bh : Fin (n+1) → Y → ℂ} {y : Y} {F : Point n Y → ℂ} {g : Y → ℂ}
lemma LocalJetResolved.change {D : Tree n Y (n+1)} (hd : L.LocalJetResolved bg y D)
    (he : ∀ᶠ u in 𝓝 y, ∀ i,L.dep i → bg i u = bh i u) : L.LocalJetResolved bh y D := by
  obtain ⟨J,hJ,hD⟩ := hd
  let E := {u | ∀ i,L.dep i → bg i u = bh i u}
  have hs := hD.restrict (K := J ∩ interior E) inter_subset_left
  obtain ⟨k,M,hf⟩ := hs.frozen
  exact ⟨_,inter_mem hJ (interior_mem_nhds.mpr he),hs.signed.change (fun _ hx => interior_subset hx.2),
    hs.clean,k,M,hf.change (fun _ hx => mem_interior_iff_mem_nhds.mp hx.2)⟩
lemma JetTrace.change (h : L.JetTrace bg y F g) (he : ∀ᶠ z in 𝓝 y, ∀ i,L.dep i → bg i z = bh i z) :
    L.JetTrace bh y F g := by
  obtain ⟨D,hD,hf,hg⟩ := h
  exact ⟨D,hD.change he,hf.filter_mono (interiorFilter_change he),hg⟩
lemma JetDisplaced.change (h : L.JetDisplaced bg y F g) (he : ∀ᶠ z in 𝓝 y, ∀ i,L.dep i → bg i z = bh i z) :
    L.JetDisplaced bh y F g :=
  JetTrace.change h ((continuous_fst.tendsto (y,(0:Point n Y))).eventually he)
variable [IsScalarTower ℝ ℂ Y]
theorem Model.jetDisplaced [l.NeBot] {J : Set Y} (P : L.Model bg J) (hj : J ∈ 𝓝 y) :
    L.JetDisplaced bg y P.value P.base := by
  let Q := P.shift.restrict interior_subset
  obtain ⟨M,hM⟩ := eventually_atTop.mp Q.safe
  obtain ⟨D,hD,hr,hc,hs,hf⟩ := Q.freezing_family isOpen_interior hM
  refine ⟨D,⟨_,interior_mem_nhds.mpr (shiftDomain_mem hj),hD.development hs,hD.clean,0,M,hf.since 0⟩,?_,?_⟩
  · change D.root = P.shift.value at hr
    rw [hr]
    refine .of_forall fun x => ?_
    rw [Model.value,P.shift_action]
    rfl
  rw [hc]
  rfl
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Change
section -- module Hilbert16.Flags.UniformAction
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {a : Frame β} {n q : ℕ}
  {L : Layout f l n} {H : Layout a m q}
  {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg bh : Fin (n+1) → Y → ℂ} {y : Y} {F : Point n Y → ℂ} {g : Y → ℂ}
lemma TraceValue.change (h : L.TraceValue bg y F g) (he : ∀ᶠ z in 𝓝 y, ∀ i,L.dep i → bg i z = bh i z) :
    L.TraceValue bh y F g := by
  obtain ⟨D,hD,hf,hg⟩ := h
  exact ⟨D,hD.change he,hf.filter_mono (interiorFilter_change he),hg⟩
lemma Displaced.change (h : L.Displaced bg y F g) (he : ∀ᶠ z in 𝓝 y, ∀ i,L.dep i → bg i z = bh i z) :
    L.Displaced bh y F g :=
  TraceValue.change h ((continuous_fst.tendsto (y,(0:Point n Y))).eventually he)
public def UniformAction (L : Layout f l n) (y : Y) (F : Point n Y → ℂ) (g : Y → ℂ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {a : Frame β} {q : ℕ} {H : Layout a m q}
    (R : L.RateMap H) (_ : R.Faithful) {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
    [IsScalarTower ℝ ℂ X] [ProperSpace X] {c : Fin (q+1) → X → ℂ} {x : X},
      (∀ i,H.dep i → AnalyticAt ℂ (c i) x) →
      H.JetDisplaced (liftBG c Y) (x,y) (F ∘ R.project Prod.snd) (g ∘ Prod.snd)
variable [IsScalarTower ℝ ℂ Y]
theorem Model.uniformAction {J : Set Y} (P : L.Model bg J) (hj : J ∈ 𝓝 y) :
    L.UniformAction y P.value P.base := by
  classical
  intro β m _ a q H R _ X _ _ _ _ _ c x hc
  let d := fun i => if H.dep i then c i else 0
  have hd (i) : AnalyticAt ℂ (d i) x := by
    unfold d
    split
    · exact hc _ ‹_›
    exact analyticAt_const
  let K := {u : X × Y | u.2 ∈ J ∧ ∀ i, AnalyticAt ℂ (d i) u.1}
  have hK : K ∈ 𝓝 (x,y) := ((continuous_snd.tendsto (x,y)).eventually hj).and
    ((continuous_fst.tendsto (x,y)).eventually (eventually_all.mpr fun i => (hd i).eventually_analyticAt))
  let Q := P.embed R (K := K) (bh := liftBG d Y) (p := Prod.snd)
    (fun _ _ => analyticAt_snd) (fun _ h => h.1) (fun i _ h => (h.2 i).comp analyticAt_fst)
  have hu := Q.jetDisplaced hK
  have he : Q.value = P.value ∘ R.project Prod.snd := P.embed_value R _ _ _
  rw [he] at hu
  exact hu.change (.of_forall fun u i hi => by simp [liftBG,d,hi])
variable [ProperSpace Y] (h : L.UniformAction y F g)
include h
theorem UniformAction.jetMapped [m.NeBot] (R : L.RateMap H) (hR : R.Faithful) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [ProperSpace X]
    {c : Fin (q+1) → X → ℂ} {x : X} (hc : ∀ i,H.dep i → AnalyticAt ℂ (c i) x)
    {p : X → Y} (hp : AnalyticAt ℂ p x) (he : p x = y) :
    H.JetDisplaced c x (F ∘ R.project p) (g ∘ p) := by
  have ha : AnalyticAt ℂ (fun u => (u,p u)) x := analyticAt_id.prod hp
  have hb : (x,p x) = (x,y) := congrArg (x,·) he
  exact (h R hR hc).rebase ha ha hb hb
lemma UniformAction.jetDisplaced [l.NeBot] (hc : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y) :
    L.JetDisplaced bg y F g :=
  h.jetMapped ⟨id,strictMono_id,fun _ ht => ht⟩ RateMap.Faithful.refl hc analyticAt_id rfl
theorem UniformAction.mapped [m.NeBot] (R : L.RateMap H) (hR : R.Faithful) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [ProperSpace X]
    {c : Fin (q+1) → X → ℂ} {x : X} (hc : ∀ i,H.dep i → AnalyticAt ℂ (c i) x)
    {p : X → Y} (hp : AnalyticAt ℂ p x) (he : p x = y) :
    H.Displaced c x (F ∘ R.project p) (g ∘ p) := (h.jetMapped R hR hc hp he).displaced
lemma UniformAction.displaced [l.NeBot] (hc : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y) :
    L.Displaced bg y F g :=
  h.mapped ⟨id,strictMono_id,fun _ ht => ht⟩ RateMap.Faithful.refl hc analyticAt_id rfl
theorem UniformAction.line (v : Point n Y) :
    L.UniformAction y (fun w => lineDeriv ℂ F w v) (fun u => lineDeriv ℂ g u v.2) := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  let d : Point q (X × Y) := (v.1 ∘ Function.invFun R.index,0,v.2)
  have he (w : Point q (X × Y)) (t : ℂ) :
      R.project Prod.snd (w+t • d) = R.project Prod.snd w + t • v := by
    refine Prod.ext (funext fun j => ?_) rfl
    change w.1 (R.index j) + t * v.1 (Function.invFun R.index (R.index j)) = _
    rw [Function.leftInverse_invFun R.inc.injective j]
    rfl
  have ht := (h R hR hc).line d
  refine JetTrace.congr ht (.of_forall ?_) .rfl
  intro w
  apply congrArg (fun k : ℂ → ℂ => deriv k 0)
  exact funext fun t => congrArg F (he (shiftPoint w) t)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.UniformAction
section -- module Hilbert16.Flags.Extensible
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
public inductive Extensible : (B.X × B.Y → ℂ) → Prop
  | input {F g} (h : D.M.UniformAction (incline B.Y B.b) F g) : Extensible (F ∘ G.pointAt (incline B.Y) Prod.snd)
  | constant (c : ℂ) : Extensible (fun _ => c)
  | real {f} (h : f ∈ G.chart.universal.full) : Extensible (Complex.ofReal ∘ f)
  | add {f g} (h : Extensible f) (k : Extensible g) : Extensible (f+g)
  | mul {f g} (h : Extensible f) (k : Extensible g) : Extensible (f*g)
  | congr {f g} (h : Extensible f) (he : f =ᶠ[B.nearby] g) : Extensible g
variable {G} {f : B.X × B.Y → ℂ}
lemma Extensible.sum {I : Type} (s : Finset I) {F : I → B.X × B.Y → ℂ}
    (h : ∀ i ∈ s, G.Extensible (F i)) : G.Extensible (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Extensible.constant 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))
variable (h : G.Linked bg)
include h
omit h in
lemma Extensible.covered {β : Type} {E : System β} {J : Box} {H : StateGraph E J} {bh}
    (hf : G.Extensible f) (hh : H.Linked bh) {p} (P : G.chart.Cover H.chart p) :
    ∃ U, E.M.LocalSigned bh (incline J.Y J.b) U ∧
      U.root ∘ H.pointAt (incline J.Y) Prod.snd =ᶠ[J.nearby] f ∘ p := by
  induction hf with
  | @input F g h' =>
    obtain ⟨U,hU,he,_⟩ := (h'.mapped (rateMap P) (rateMap_faithful P) hh.analytic P.analytic P.base).germ
    exact ⟨U,hU.signed,(he.comp_tendsto hh.probe.interior).trans ((rateMap_matches P).fun_comp F)⟩
  | constant c => exact hh.native_rep (Native.const _ _ c)
  | real h' =>
    obtain ⟨U,K,hj,hU,he⟩ := (Box.GermRing.mem h') hh P
    exact ⟨U,⟨K,hj,hU⟩,he⟩
  | add _ _ ih ik =>
    obtain ⟨U,⟨J,hj,hu⟩,he⟩ := ih
    obtain ⟨V,⟨K,hk,hv⟩,hf⟩ := ik
    refine ⟨U.plus V,⟨_,inter_mem hj hk,(hu.restrict inter_subset_left).plus (hv.restrict inter_subset_right)⟩,?_⟩
    rw [Tree.plus_root]
    exact he.add hf
  | mul _ _ ih ik =>
    obtain ⟨U,⟨J,hj,hu⟩,he⟩ := ih
    obtain ⟨V,⟨K,hk,hv⟩,hf⟩ := ik
    refine ⟨U.product V,⟨_,inter_mem hj hk,(hu.restrict inter_subset_left).product (hv.restrict inter_subset_right)⟩,?_⟩
    rw [Tree.product_root]
    exact he.mul hf
  | congr _ he ih =>
    obtain ⟨U,hU,hf⟩ := ih
    exact ⟨U,hU,hf.trans (he.comp_tendsto P.ambient)⟩
lemma Linked.extensible_velocity (v : B.X × B.Y) (p : Point D.n (ComplexSpace B.Y) →L[ℂ] ℂ) :
    G.Extensible (fun x => p (fderiv ℝ (G.pointAt (incline B.Y) Prod.snd) x v)) := by
  let Y := ComplexSpace B.Y
  let ξ := (incline B.Y : B.Y → Y)
  let τ := (Prod.snd : B.X × B.Y → B.Y)
  have hz := eventually_all.mpr fun i => (h.differential i).analytic
  have ha : ∀ᶠ x in B.nearby, AnalyticAt ℝ (ξ ∘ τ) x :=
    .of_forall fun _ => ((incline B.Y).analyticAt _).comp analyticAt_snd
  have hd (i) := Chart.universal_regular (C := G.chart) h.differential ((h.differential i).regular v)
  have hm (P : Y →L[ℂ] ℂ) : G.Extensible (fun x => P (fderiv ℝ (ξ ∘ τ) x v)) := by
    let L := (incline B.Y).comp (ContinuousLinearMap.snd ℝ B.X B.Y)
    change G.Extensible (fun x => P (fderiv ℝ L x v))
    simp only [ContinuousLinearMap.fderiv]
    exact Extensible.constant _
  let u := fun j : Fin (D.n+1) => ((Pi.single j (1:ℂ),0) : Point D.n Y)
  let f := fun j x => (Scales.diff (G.W.Z j.rev) v x : ℂ) * p (u j)
  have hf (j : Fin (D.n+1)) : G.Extensible (f j) :=
    Extensible.mul (.real (hd j.rev)) (Extensible.constant _)
  let P := p.comp (ContinuousLinearMap.inr ℂ _ _)
  refine ((Extensible.sum Finset.univ fun i _ => hf i).add (hm P)).congr ?_
  filter_upwards [hz,ha] with x hz ha
  have hx := (hasFDerivAt_pi.mpr (fun j : Fin (D.n+1) =>
    Complex.ofRealCLM.hasFDerivAt.comp x (hz j.rev).differentiableAt.hasFDerivAt)).prodMk ha.differentiableAt.hasFDerivAt
  have he : fderiv ℝ (G.pointAt ξ τ) x v =
      (fun j => (Scales.diff (G.W.Z j.rev) v x:ℂ),fderiv ℝ (ξ ∘ τ) x v) :=
    congrArg (fun d : B.X × B.Y →L[ℝ] Point D.n Y => d v) hx.fderiv
  let t := fun j : Fin (D.n+1) => (Scales.diff (G.W.Z j.rev) v x:ℂ)
  have hu : (∑ j, t j • u j) = (t,0) := by
    ext j <;> simp [u,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,mul_ite]
  change _ = p (fderiv ℝ (G.pointAt ξ τ) x v)
  rw [he,show (t,fderiv ℝ (ξ ∘ τ) x v) = (∑ j, t j • u j) + (0,fderiv ℝ (ξ ∘ τ) x v) by rw [hu]; simp,
    map_add,map_sum]
  simp only [map_smul,Pi.add_apply,Finset.sum_apply]
  rfl
variable {F : Point D.n (ComplexSpace B.Y) → ℂ} {g : ComplexSpace B.Y → ℂ}
theorem Linked.extensible_analytic_input (hf : D.M.UniformAction (incline B.Y B.b) F g) :
    ∀ᶠ x in B.nearby, AnalyticAt ℝ (F ∘ G.pointAt (incline B.Y) Prod.snd) x := by
  have ha := (standard_linked h.analytic h.agrees).velocity.analytic
  filter_upwards [ha,h.probe.interior.eventually (hf.displaced h.analytic).analytic] with x hx hu
  exact hu.restrictScalars.comp hx
theorem Linked.extensible_diff_input (hf : D.M.UniformAction (incline B.Y B.b) F g) (v : B.X × B.Y) :
    G.Extensible (slope (F ∘ G.pointAt (incline B.Y) Prod.snd) v) := by
  have ha := (standard_linked h.analytic h.agrees).velocity.analytic
  let t := G.pointAt (incline B.Y) Prod.snd
  let b := Module.finBasis ℂ (Point D.n (ComplexSpace B.Y))
  let Q (i) := fun x => b.repr (fderiv ℝ t x v) i * lineDeriv ℂ F (t x) (b i)
  have hQ (i) : G.Extensible (Q i) :=
    (h.extensible_velocity v (b.coord i).toContinuousLinearMap).mul (.input (hf.line (b i)))
  refine (Extensible.sum Finset.univ (fun i _ => hQ i)).congr ?_
  filter_upwards [ha,h.probe.interior.eventually (hf.displaced h.analytic).analytic] with x hx hu
  have hd := ((hu.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x hx.differentiableAt.hasFDerivAt).fderiv
  simp only [slope,hd,Finset.sum_apply,Q,t,hu.differentiableAt.lineDeriv_eq_fderiv]
  change (∑ i, b.repr (fderiv ℝ t x v) i • fderiv ℂ F (t x) (b i)) = fderiv ℂ F (t x) (fderiv ℝ t x v)
  simp only [← map_smul,← map_sum,b.sum_repr]
theorem Linked.extensible_hol (hf : G.Extensible f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x := by
  induction hf with
  | input hf => exact h.extensible_analytic_input hf
  | constant _ => exact .of_forall fun _ => analyticAt_const
  | real h' => exact (Box.GermRing.analytic h').mono fun _ ha => (Complex.ofRealCLM.analyticAt _).comp ha
  | add _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.add hx.2
  | mul _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.mul hx.2
  | congr _ he ih =>
    apply eventually_bind.mpr
    filter_upwards [ih.filter_mono B.ranges_le_nearby,eventually_bind.mp he] with x hx he
    exact (hx.congr he).eventually_analyticAt
theorem Linked.extensible_slope_mem (hf : G.Extensible f) (v : B.X × B.Y) :
    G.Extensible (slope f v) := by
  induction hf with
  | input hf => exact h.extensible_diff_input hf v
  | constant _ => exact (Extensible.constant 0).congr (.of_forall fun _ => by simp [slope])
  | real h' =>
    refine (Extensible.real (Box.GermRing.partials h' v)).congr ?_
    filter_upwards [Box.GermRing.analytic h'] with x hx
    exact (DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v).symm
  | add hf hg ih ik =>
    refine (ih.add ik).congr ?_
    filter_upwards [h.extensible_hol hf,h.extensible_hol hg] with x hx hy
    simp only [Pi.add_apply,slope,fderiv_add hx.differentiableAt hy.differentiableAt,add_apply]
  | mul hf hg ih ik =>
    refine ((hf.mul ik).add (hg.mul ih)).congr ?_
    filter_upwards [h.extensible_hol hf,h.extensible_hol hg] with x hx hy
    simp only [Pi.add_apply,Pi.mul_apply,slope,fderiv_mul hx.differentiableAt hy.differentiableAt,add_apply,smul_apply,smul_eq_mul]
  | congr _ he ih =>
    refine ih.congr (eventually_bind.mpr ?_)
    filter_upwards [eventually_bind.mp he] with x hx
    exact (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hx).mono fun _ ht => congrArg (fun d => d v) ht
theorem Linked.extensible_full {f : B.Scalar} (hf : G.Extensible (Complex.ofReal ∘ f)) : f ∈ G.chart.universal.full := by
  let P := fun f : B.Scalar => G.Extensible (Complex.ofReal ∘ f)
  have ha (f : B.Scalar) (hf : P f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x :=
    (h.extensible_hol hf).mono fun _ hx => (Complex.reCLM.analyticAt _).comp hx
  refine Box.GermRing.closed (P := P) ?_ ha ?_ hf
  · intro f hf β E B H c hg a R
    obtain ⟨U,⟨J,hj,hu⟩,he⟩ := Extensible.covered hf hg R
    exact ⟨U,J,hj,hu,he⟩
  intro f hf v
  refine (h.extensible_slope_mem hf v).congr ?_
  filter_upwards [ha f hf] with x hx
  exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v
theorem Linked.universal_model {f : B.Scalar} {J : Set (ComplexSpace B.Y)} (P : D.M.Model bg J)
    (hj : J ∈ 𝓝 (incline B.Y B.b))
    (he : P.value ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ f) :
    f ∈ G.chart.universal.full :=
  h.extensible_full ((Extensible.input (P.uniformAction hj)).congr he)
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Extensible
section -- module Hilbert16.Flags.CompactJets
noncomputable section
open Filter Function Topology Set
namespace Hilbert16.Flags.JetRate
open Implicit
variable {ι : Type} {X E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {l : Filter ι} {U : ι → ℝ} {x : ι → X} {k : ℕ} {a : ℝ}
  {f : X → E} {g : E → F}
theorem compose (hU : Tendsto U l atTop) (hf : JetRate l U x 0 k 0 f)
    (hg : JetRate l U (f ∘ x) 0 k a g) : JetRate l U x 0 k a (g ∘ f) := by
  induction k generalizing F a with
  | zero => exact hg
  | succ k ih =>
    have hh := (ih hf.lower hg.2.2).bilin hf.2.2 hU (ContinuousLinearMap.compL ℝ X E F)
    simp only [sub_zero,add_zero] at hh
    refine construct hg.1 ?_ (by rw [sub_zero]; exact hh)
    filter_upwards [hf.2.1,hg.2.1] with i hi hj
    have he := hi.self_of_nhds.continuousAt.eventually hj
    filter_upwards [hi,he] with z hz hw
    exact hw.hasFDerivAt.comp z hz.hasFDerivAt
theorem clm (hU : Tendsto U l atTop) (L : X →L[ℝ] E) (h : Rate l U 0 (L ∘ x)) :
    JetRate l U x 0 k 0 L := by
  cases k with
  | zero => exact h
  | succ k =>
    refine construct h (Eventually.of_forall fun _ => Eventually.of_forall fun _ => L.hasFDerivAt)
      ?_
    rw [sub_zero]
    exact const hU L
theorem compact [CompleteSpace E] (hU : Tendsto U l atTop) {K : Set X}
    (hK : IsCompact K) (hx : ∀ᶠ i in l, x i ∈ K)
    (hf : AnalyticOnNhd ℝ f K) : JetRate l U x 0 k 0 f := by
  have hv {Y : Type} [NormedAddCommGroup Y] {g : X → Y} (h : ContinuousOn g K) :
      Rate l U 0 (g ∘ x) := by
    obtain ⟨c,hc⟩ := hK.exists_bound_of_continuousOn h
    exact Rate.bounded hU (hx.mono fun _ hi => hc _ hi)
  induction k generalizing E with
  | zero => exact hv hf.continuousOn
  | succ k ih =>
    refine ⟨hv hf.continuousOn,?_,?_⟩
    · filter_upwards [hx] with i hi
      exact (hf _ hi).eventually_analyticAt.mono fun _ h => h.differentiableAt
    · rw [sub_zero]
      exact ih fun y hy => (hf y hy).fderiv
theorem jets (hf : JetRate l U x 0 k a f) (ha : 0 ≤ a) :
    Jets l U a x x k f (fun _ => 0) := by
  induction k generalizing E with
  | zero => exact Compared.of_zero ha hf.value
  | succ k ih =>
    have hd := hf.2.2
    rw [sub_zero] at hd
    refine Jets.construct (Compared.of_zero ha hf.value) ?_ ?_ (ih hd)
    · exact hf.2.1.mono fun _ hi => hi.mono fun _ hz => hz.hasFDerivAt
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun z => hasFDerivAt_const 0 z
theorem of_jets {y : ι → X} {h : X → E} (hh : Jets l U a x y k f h) :
    JetRate l U x 0 k 0 f := by
  induction k generalizing E with
  | zero => exact hh.value.left
  | succ k ih => exact ⟨hh.1.left,hh.2.1,by rw [sub_zero]; exact ih hh.2.2.2⟩
theorem of_comparison {h : X → E} (hh : Jets l U a x x k f h) :
    JetRate l U x 0 k a (fun z => f z - h z) := by
  induction k generalizing E with
  | zero => exact hh.value.diff
  | succ k ih =>
    refine construct hh.1.diff ?_ (by rw [sub_zero]; exact ih hh.2.2.2)
    filter_upwards [hh.2.1,hh.2.2.1] with i h₁ h₂
    filter_upwards [h₁,h₂] with z hz hw
    exact hz.hasFDerivAt.sub hw.hasFDerivAt
end Hilbert16.Flags.JetRate
end
end -- module Hilbert16.Flags.CompactJets
section -- module Hilbert16.Insertion.JetCore
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Implicit
variable {X E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ι : Type} {l : Filter X} {p : Filter ι} {x : ι → X} {U : ι → ℝ}
  {f : X → E} {k : ℕ}
public structure Core (l : Filter X) (f : X → E) : Prop where
  analytic : ∀ᶠ z in l, AnalyticAt ℝ f z
  bound : ∀ k, ∃ C : ℝ, ∀ᶠ z in l, ‖iteratedFDeriv ℝ k f z‖ ≤ C
namespace Core
theorem value (h : Core l f) : ∃ C, ∀ᶠ z in l, ‖f z‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using h.bound 0
theorem diff [CompleteSpace E] (h : Core l f) : Core l (fderiv ℝ f) := by
  refine ⟨h.analytic.mono fun _ hz => hz.fderiv,fun k => ?_⟩
  simpa only [norm_iteratedFDeriv_fderiv] using h.bound (k+1)
theorem rate [CompleteSpace E] (h : Core l f) (hx : Tendsto x p l) (hu : Tendsto U p atTop) :
    JetRate p U x 0 k 0 f := by
  induction k generalizing E with
  | zero =>
    obtain ⟨C,hc⟩ := h.value
    exact Rate.bounded hu (hx.eventually hc)
  | succ k ih =>
    refine ⟨(ih h).value,?_,by rw [sub_zero]; exact ih h.diff⟩
    exact (hx.eventually h.analytic).mono fun _ hv => hv.eventually_analyticAt.mono fun _ hz => hz.differentiableAt
omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem tower [CompleteSpace E] {S : Reexpansion.Segment F X E} (h : Core l S.leaf)
    (hx : Tendsto x p l) (hu : Tendsto U p atTop) (n : ℕ) : JetRate p U x 0 k 0 (S.derivative n) := by
  induction n generalizing k with
  | zero => exact h.rate hx hu
  | succ n ih =>
    have he := (ih (k := k+1)).2.2
    rw [sub_zero] at he
    exact he.linear hu (ContinuousLinearMap.apply ℝ E S.direction)
end Core
theorem rate_comp {g : E → F} {a : ℝ} (hu : Tendsto U p atTop)
    (hd : NearDiff p x f) (he : JetRate p U x 0 k 0 (fderiv ℝ f))
    (hg : JetRate p U (f ∘ x) 0 k a g) : JetRate p U x 0 k a (g ∘ f) := by
  induction k generalizing F a with
  | zero => exact hg
  | succ k ih =>
    have ht := (ih he.lower hg.2.2).bilin he.lower hu (ContinuousLinearMap.compL ℝ X E F)
    rw [add_zero] at ht
    refine JetRate.construct hg.1 ?_ ht
    filter_upwards [hd,hg.2.1] with i hi hj
    filter_upwards [hi,hi.self_of_nhds.continuousAt.eventually hj] with z hz hw
    exact hw.hasFDerivAt.comp z hz.hasFDerivAt
theorem rate_translate {g : E → F} {a : ℝ} (L : X →L[ℝ] E) (hu : Tendsto U p atTop)
    (hf : JetRate p U x 0 (k+1) 0 f)
    (hg : JetRate p U ((fun z => L z + f z) ∘ x) 0 k a g) :
    JetRate p U x 0 k a (g ∘ fun z => L z + f z) := by
  have hd : ∀ᶠ i in p, ∀ᶠ z in 𝓝 (x i), HasFDerivAt (fun w => L w + f w) (L + fderiv ℝ f z) z :=
    hf.2.1.mono fun _ hi => hi.mono fun _ h => L.hasFDerivAt.add h.hasFDerivAt
  have ht := hf.2.2
  rw [sub_zero] at ht
  exact rate_comp hu (NearDiff.has hd).1 (((JetRate.const hu L).add ht hu).congr (NearDiff.has hd).2) hg
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.JetCore
section -- module Hilbert16.Insertion.CoreOps
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Core
open Flags Implicit
variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {l : Filter X} {f : X → E} {g : X → F}
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem bound_of_all (h : ∀ p ≤ l, ∀ U, Tendsto U p atTop → Rate p U 0 f) :
    ∃ C : ℝ, ∀ᶠ z in l, ‖f z‖ ≤ C := by
  let N := fun z => ‖f z‖
  let p := l ⊓ comap N atTop
  have hv : Tendsto N p atTop := tendsto_comap.mono_left inf_le_right
  have he := h p inf_le_left (Real.log ∘ N) (Real.tendsto_log_atTop.comp hv) (-1/2) (by norm_num)
  have hn : ∅ ∈ p := by
    filter_upwards [he,hv.eventually_gt_atTop 1] with z hz ht
    have hd : Real.exp (-(-1/2)*Real.log (N z)) < N z := by
      calc
        _ < Real.exp (Real.log (N z)) := Real.exp_lt_exp.mpr (by linarith [Real.log_pos ht])
        _ = _ := Real.exp_log (lt_trans zero_lt_one ht)
    exact (hd.not_ge hz).elim
  obtain ⟨s,hs,t,ht,he⟩ := mem_inf_iff_superset.mp hn
  obtain ⟨A,hA,ha⟩ := mem_comap.mp ht
  obtain ⟨C,hC⟩ := eventually_atTop.mp hA
  exact ⟨C,(show ∀ᶠ z in l, z ∈ s from hs).mono fun z hz => le_of_not_gt fun hgt => he (a := z) ⟨hz,ha (hC _ hgt.le)⟩⟩
theorem of_rates (ha : ∀ᶠ z in l, AnalyticAt ℝ f z)
    (h : ∀ p ≤ l, ∀ U, Tendsto U p atTop → ∀ k, JetRate p U id 0 k 0 f) : Core l f := by
  refine ⟨ha,?_⟩
  clear ha
  intro k
  induction k generalizing E with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero] using bound_of_all (f := f) (fun p hp U hu => h p hp U hu 0)
  | succ k ih =>
    have he p hp U hu j := (h p hp U hu (j+1)).2.2
    simp only [sub_zero] at he
    simpa only [norm_iteratedFDeriv_fderiv] using ih he
theorem slope (h : Core l f) : BoundedSlope l f := by
  obtain ⟨C,hC⟩ := h.bound 1
  simp only [norm_iteratedFDeriv_one] at hC
  exact ⟨h.analytic.mono fun _ hz => hz.differentiableAt,max C 0,le_max_right _ _,
    hC.mono fun _ ht => ht.trans (le_max_left _ _)⟩
variable [CompleteSpace E] [CompleteSpace F]
theorem map (h : Core l f) (L : E →L[ℝ] G) : Core l (L ∘ f) :=
  of_rates (h.analytic.mono fun _ hz => (L.analyticAt _).comp hz)
    (fun _ hp _ hu _ => (h.rate (tendsto_id'.mpr hp) hu).linear hu L)
theorem add {v : X → E} (h : Core l f) (hv : Core l v) : Core l (fun x => f x + v x) :=
  of_rates ((h.analytic.and hv.analytic).mono fun _ hz => hz.1.add hz.2)
    (fun _ hp _ hu _ => (h.rate (tendsto_id'.mpr hp) hu).add (hv.rate (tendsto_id'.mpr hp) hu) hu)
theorem pair (h : Core l f) (hg : Core l g) : Core l (fun x => (f x,g x)) := by
  have he := (h.map (ContinuousLinearMap.inl ℝ E F)).add (hg.map (ContinuousLinearMap.inr ℝ E F))
  simpa using he
theorem smul {a : X → ℝ} (h : Core l a) (hf : Core l f) : Core l (fun z => a z • f z) := by
  apply of_rates ((h.analytic.and hf.analytic).mono fun _ hz => hz.1.smul hz.2)
  intro p hp U hu k
  have ht := (h.rate (k := k) (tendsto_id'.mpr hp) hu).bilin (hf.rate (tendsto_id'.mpr hp) hu) hu
    (ContinuousLinearMap.lsmul ℝ ℝ)
  rwa [zero_add] at ht
theorem along {q : Filter E} {g : E → F} (hg : Core q g) (L : X →L[ℝ] E) (hf : Core l f)
    (ht : Tendsto (fun z => L z + f z) l q) : Core l (g ∘ fun z => L z + f z) := by
  apply of_rates
  · filter_upwards [ht.eventually hg.analytic,hf.analytic] with z hz hf
    exact hz.comp_of_eq ((L.analyticAt _).add hf) rfl
  intro p hp U hu k
  exact rate_translate L hu (hf.rate (tendsto_id'.mpr hp) hu) (hg.rate (ht.mono_left hp) hu)
end Hilbert16.Insertion.Core
end
end -- module Hilbert16.Insertion.CoreOps
section -- module Hilbert16.Insertion.AxisSlope
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.Axis
variable {B : Box} (A : B.Axis)
public def turn : (B.X × A.E) × ℝ →L[ℝ] B.X × B.Y :=
  let x := ContinuousLinearMap.fst ℝ (B.X × A.E) ℝ
  let t := ContinuousLinearMap.snd ℝ (B.X × A.E) ℝ
  ((ContinuousLinearMap.fst ℝ _ _).comp x).prod
    (A.e.toContinuousLinearMap.comp (((ContinuousLinearMap.snd ℝ _ _).comp x).prod t))
theorem has_put (z) : HasFDerivAt A.put A.turn z := by
  refine (A.turn.hasFDerivAt.const_add (0,A.origin)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun _ => Prod.ext (zero_add _).symm rfl
theorem first_jet {f : B.Scalar} {z} (h : DifferentiableAt ℝ f (A.put z)) :
    vertical (A.field f) 1 z = fderiv ℝ f (A.put z) (A.turn (0,1)) := by
  have ht := h.hasFDerivAt.comp z (A.has_put z)
  have he : DifferentiableAt ℝ (vertical (A.field f) 0) z := by rw [vertical_zero]; exact ht.differentiableAt
  rw [vertical_succ he,vertical_zero,field,ht.fderiv]
  rfl
theorem first_small {f : B.Scalar} (ha : ∀ᶠ z in B.ranges, DifferentiableAt ℝ f z)
    (ht : Tendsto (fderiv ℝ f) B.ranges (𝓝 0)) :
    Tendsto (vertical (A.field f) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 0) := by
  let T := ContinuousLinearMap.apply ℝ ℝ (A.turn (0,1))
  have hh := (T.continuous.tendsto 0).comp (ht.comp A.put_limit)
  rw [map_zero] at hh
  exact hh.congr' ((A.put_limit.eventually ha).mono fun _ h => (A.first_jet h).symm)
end Hilbert16.Elimination.Box.Axis
end
end -- module Hilbert16.Insertion.AxisSlope
section -- module Hilbert16.Insertion.RootSlope
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : Set V} {f : V × E → E} {A : E →L[ℝ] E} {x : E} {r : ℝ}
theorem slope_root (H : RootBox U f A x r) {p : V} (hp : p ∈ U) :
    ‖fderiv ℝ H.root p‖ ≤ 2 * ‖A‖ * ‖fderiv ℝ f (p,H.root p)‖ := by
  let y := H.root p
  let K := fderiv ℝ f (p,y)
  let J := fderiv ℝ H.root p
  have hy := Metric.ball_subset_closedBall (H.spec hp).1
  have hk : HasFDerivAt f K (p,y) := (H.analytic _ hp _ hy).differentiableAt.hasFDerivAt
  have hj : HasFDerivAt H.root J p := (H.analytic_root _ hp).differentiableAt.hasFDerivAt
  have hh : (fun _ : V => (0:E)) =ᶠ[𝓝 p] (fun z => f (z,H.root z)) :=
    (H.openSet.eventually_mem hp).mono fun _ h => (H.spec h).2.symm
  have he := ((hk.comp p ((hasFDerivAt_id p).prodMk hj)).congr_of_eventuallyEq hh).unique (hasFDerivAt_const 0 p)
  have hb : fderiv ℝ (fun z => f (p,z)) y = K.comp (ContinuousLinearMap.inr ℝ V E) :=
    (hk.comp y (hasFDerivAt_prodMk_right p y)).fderiv
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hc : K (v,J v) = 0 := DFunLike.congr_fun he v
  have ht : K (0,J v) = -K (v,0) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← map_add,show ((0:V),J v) + (v,(0:E)) = (v,J v) by simp]
    exact hc
  have hd := (H.localNewton p hp).linear_bound hy (J v)
  rw [hb] at hd
  change ‖J v‖ ≤ 2 * ‖A (K (0,J v))‖ at hd
  rw [ht,map_neg,norm_neg] at hd
  calc
    _ ≤ 2 * ‖A (K (v,0))‖ := hd
    _ ≤ 2 * (‖A‖ * (‖K‖ * ‖(v,(0:E))‖)) := by
      gcongr
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _))
    _ = _ := by simp only [K,y,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg v),mul_assoc]
theorem bounded_root {l : Filter V} (H : RootBox U f A x r) (hu : U ∈ l)
    (ht : Tendsto H.root l (𝓝 x)) (hf : BoundedSlope (l ×ˢ 𝓝 x) f) : BoundedSlope l H.root := by
  obtain ⟨C,hC,hb⟩ := hf.bound
  refine ⟨?_,2*‖A‖*C,by positivity,?_⟩
  · filter_upwards [hu] with z hz
    exact (H.analytic_root z hz).differentiableAt
  filter_upwards [hu,(tendsto_id.prodMk ht).eventually hb] with z hz hb
  exact (slope_root H hz).trans (mul_le_mul_of_nonneg_left hb (by positivity))
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.RootSlope
section -- module Hilbert16.Insertion.Kernel
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.Extension
open Flags Elimination
variable {α : Type} {D : System α} {w : ℕ → ℝ} (T : Extension D w)
public def high : Set (Space T.E.f) := {q | ∀ j, T.E.M.dep j → 1 ≤ T.E.node j q}
theorem high_of_ordered {ι : Type} {l : Filter ι} {p : ι → Space T.E.f}
    (ho : T.E.Ordered p l) : ∀ᶠ i in l, p i ∈ T.high :=
  eventually_all.mpr fun j => ((ho.grows j).eventually_ge_atTop 1).mono fun _ he _ => he
public def slope (u : Space T.E.f → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ T.high, ∀ v, T.old v = 0 → ‖fderiv ℝ u q v‖ ≤ C * ‖fderiv ℝ T.logWidth q v‖
private def controlled : Submodule ℝ (α × ℝ → ℝ) where
  carrier := {z | ∃ u, Represents T.E.f z u ∧ T.slope u}
  zero_mem' := by
    refine ⟨0,⟨fun _ => analyticAt_const,fun _ _ => rfl⟩,0,le_rfl,?_⟩
    intro q _ v _
    simp
  add_mem' := by
    rintro x y ⟨u,hu,C,hC,hb⟩ ⟨t,ht,B,hB,hc⟩
    refine ⟨u+t,⟨fun z => (hu.1 _).add (ht.1 _),fun a h => congrArg₂ (·+·) (hu.2 a h) (ht.2 a h)⟩,
      C+B,add_nonneg hC hB,?_⟩
    intro q hq v hv
    rw [fderiv_add (hu.1 q).differentiableAt (ht.1 q).differentiableAt,add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hb q hq v hv) (hc q hq v hv))
  smul_mem' := by
    rintro c x ⟨u,hu,C,hC,hb⟩
    refine ⟨c • u,⟨fun z => (hu.1 z).const_smul,fun a h => congrArg (c • ·) (hu.2 a h)⟩,
      ‖c‖*C,mul_nonneg (norm_nonneg _) hC,?_⟩
    intro q hq v hv
    rw [((hu.1 q).differentiableAt.hasFDerivAt.const_smul c).fderiv,smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb q hq v hv) (norm_nonneg _)
theorem slope_node {x : α × ℝ → ℝ} {u : Space T.E.f → ℝ} (hx : x ∈ T.E.f.nodes)
    (hu : Represents T.E.f x u) : T.slope u := by
  have hb : ∀ z ∈ T.E.f.nodes, z ∈ T.controlled := by
    refine T.add.forward _ ?_ ⟨T.logWidth,T.add.log_spec T.E.M.valid,1,zero_le_one,fun _ _ _ _ => by rw [one_mul]⟩ ?_
    · intro z hz
      rw [nodes] at hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨u,hu,hv⟩ := representatives D.M.valid (Submodule.subset_span hx)
      refine ⟨u ∘ T.old,⟨fun y => (hu _).comp (T.old.analyticAt y),fun a ha => hv _ (T.add.active_fst ha)⟩,
        0,le_rfl,?_⟩
      intro q _ v he
      rw [((hu _).differentiableAt.hasFDerivAt.comp q T.old.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply,he,map_zero,norm_zero,zero_mul]
    rintro z hz ⟨u,hu,C,hC,hb⟩
    refine ⟨Real.log ∘ u,⟨fun q => (analyticAt_log (T.E.positive hu hz q)).comp (hu.1 q),
      fun a ha => congrArg Real.log (hu.2 a ha)⟩,C,hC,?_⟩
    obtain ⟨j,hj⟩ := T.E.M.index.surjective ⟨z,T.E.M.valid.dep hz⟩
    have he : T.E.M.scale j = z := congrArg Subtype.val hj
    have hd : T.E.M.dep j := by change T.E.M.scale j ∈ _; rwa [he]
    intro q hq v hv
    have hl : 1 ≤ u q := by rw [T.E.equal hu (he ▸ T.E.spec j)]; exact hq _ hd
    have hh : HasFDerivAt (Real.log ∘ u) ((u q)⁻¹ • fderiv ℝ u q) q :=
      (hu.1 q).differentiableAt.hasFDerivAt.log (zero_lt_one.trans_le hl).ne'
    rw [hh.fderiv,smul_apply,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (u q)⁻¹)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hl)).trans (hb q hq v hv)
  obtain ⟨v,hv,he⟩ := hb x hx
  rwa [T.E.equal hv hu] at he
end Hilbert16.Insertion.Extension
end
end -- module Hilbert16.Insertion.Kernel
section -- module Hilbert16.Insertion.Condition
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.Extension
open Flags Elimination
variable {α : Type} {D : System α} {w : ℕ → ℝ} (T : Extension D w)
theorem slopes {ι : Type} [Finite ι] (u : ι → Space T.E.f →L[ℝ] ℝ) (h : ∀ i, T.slope (u i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ T.high, ∀ v, T.old v = 0 → ∀ i, ‖u i v‖ ≤ C * ‖fderiv ℝ T.logWidth q v‖ := by
  choose c _ hc using h
  obtain ⟨K,hK⟩ := (Set.finite_range c).bddAbove
  refine ⟨max K 0,le_max_right _ _,fun q hq v hv i => ?_⟩
  have hu := hc i q hq v hv
  rw [(u i).fderiv] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right ((hK (mem_range_self i)).trans (le_max_left _ _)) (norm_nonneg _))
theorem kernel_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ T.high, ∀ v, T.old v = 0 →
    ‖v‖ ≤ C * ‖fderiv ℝ T.logWidth q v‖ := by
  have hx (i : ↥T.E.f.free) : T.slope (freeCoord T.E.f i) :=
    T.slope_node (Finset.mem_union_left _ (Finset.mem_sdiff.mp i.2).1) ⟨(freeCoord _ _).analyticAt,fun _ _ => rfl⟩
  have hy (i : ↥T.E.f.ordinary) : T.slope (ordinary T.E.f i) :=
    T.slope_node (Finset.mem_union_right _ i.2) ⟨(ordinary _ _).analyticAt,fun _ _ => rfl⟩
  obtain ⟨a,ha,hx⟩ := T.slopes _ hx
  obtain ⟨b,hb,hy⟩ := T.slopes _ hy
  refine ⟨max a b,ha.trans (le_max_left _ _),fun q hq v hv => ?_⟩
  have hu : ‖v.1‖ ≤ a * ‖fderiv ℝ T.logWidth q v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr (hx _ hq v hv)
  have hh : ‖v.2‖ ≤ b * ‖fderiv ℝ T.logWidth q v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr (hy _ hq v hv)
  rw [Prod.norm_def]
  exact max_le (hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
theorem old_section : ∃ J : Space D.f →L[ℝ] Space T.E.f, RightInverse J T.old := by
  obtain ⟨i,hi⟩ := T.regular.exists
  let p := T.E.box.atHit i
  let e := (LinearEquiv.ofBijective (fderiv ℝ T.back p).toLinearMap hi).toContinuousLinearEquiv
  have he : fderiv ℝ T.back p = T.old.prod (fderiv ℝ T.logWidth p) :=
    (T.old.hasFDerivAt.prodMk ((T.add.log_spec T.E.M.valid).1 p).differentiableAt.hasFDerivAt).fderiv
  refine ⟨e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _),fun v => ?_⟩
  have hu : fderiv ℝ T.back p (e.symm (v,0)) = (v,0) := e.apply_symm_apply _
  rw [he] at hu
  exact congrArg Prod.fst hu
theorem full_bound : ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ q ∈ T.high, ∀ v,
    ‖v‖ ≤ C * ‖fderiv ℝ T.logWidth q v‖ + (C * ‖fderiv ℝ T.logWidth q‖ + 1) * K * ‖T.old v‖ := by
  obtain ⟨C,hC,hb⟩ := T.kernel_bound
  obtain ⟨J,hJ⟩ := T.old_section
  refine ⟨C,‖J‖,hC,norm_nonneg _,fun q hq v => ?_⟩
  let z := J (T.old v)
  let A := fderiv ℝ T.logWidth q
  have he : T.old (v-z) = 0 := by rw [map_sub,show T.old z = _ from hJ _,sub_self]
  have hu : ‖A (v-z)‖ ≤ ‖A v‖ + ‖A‖*‖z‖ := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add_right (A.le_opNorm z) _)
  calc
    ‖v‖ ≤ ‖v-z‖ + ‖z‖ := by simpa only [sub_add_cancel] using norm_add_le (v-z) z
    _ ≤ C * (‖A v‖ + ‖A‖ * ‖z‖) + ‖z‖ :=
      add_le_add_left ((hb _ hq _ he).trans (mul_le_mul_of_nonneg_left hu hC)) _
    _ = C * ‖A v‖ + (C * ‖A‖ + 1) * ‖z‖ := by ring
    _ ≤ C * ‖A v‖ + (C * ‖A‖ + 1) * (‖J‖ * ‖T.old v‖) := by gcongr; exact J.le_opNorm _
    _ = _ := by rw [mul_assoc]
end Hilbert16.Insertion.Extension
end
end -- module Hilbert16.Insertion.Condition
section -- module Hilbert16.Insertion.TargetWidth
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.GraphLift
open Elimination Box Box.Axis Reexpansion
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {L : HitFloor} (P : GraphLift G (clock L)) (A : B.Axis)
public def variableTarget (F : B.Scalar) (ε : ℝ) : P.box.Scalar := fun z => F (P.old z) - ε * P.liftWidth z
theorem smooth_target {F} (ha : ∀ᶠ z in B.ranges, AnalyticAt ℝ F z) (ε) :
    ∀ᶠ z in P.box.ranges, AnalyticAt ℝ (P.variableTarget F ε) z := by
  filter_upwards [P.goes.eventually ha,P.smooth_width] with z ha hb
  exact (ha.comp (P.old.analyticAt z)).sub (analyticAt_const.mul hb)
theorem target_first {F} (ha : ∀ᶠ z in B.ranges, AnalyticAt ℝ F z) (ε) :
    ∀ᶠ z in (P.axis A).rest.ranges ×ˢ 𝓝 (P.axis A).t,
      vertical ((P.axis A).field (P.variableTarget F ε)) 1 z =
        vertical (A.field F) 1 (P.lower A z.1,z.2) - ε * vertical ((P.axis A).field P.liftWidth) 1 z := by
  let H := P.axis A
  filter_upwards [H.put_limit.eventually (P.goes.eventually ha),H.put_limit.eventually P.smooth_width] with z ha hb
  have ht := (ha.comp (P.old.analyticAt _)).differentiableAt
  have hu := hb.differentiableAt
  have he : vertical (A.field F) 1 (P.lower A z.1,z.2) = vertical (H.field (F ∘ P.old)) 1 z := rfl
  have hj := ht.hasFDerivAt.sub (hu.hasFDerivAt.const_smul ε)
  have hv : DifferentiableAt ℝ (P.variableTarget F ε) (H.put z) := hj.differentiableAt
  have hh : fderiv ℝ (P.variableTarget F ε) (H.put z) = _ := hj.fderiv
  rw [he,H.first_jet hv,H.first_jet ht,H.first_jet hu,hh]
  rfl
theorem regular_target {F : B.Scalar} (hg : G.Tame) (ε : ℝ) {c : ℝ} (hc : c ≠ 0)
    (ha : ∀ᶠ z in B.ranges, AnalyticAt ℝ F z)
    (hd : Tendsto (vertical (A.field F) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c))
    (hz : Tendsto (A.field F) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 0)) :
    Nonempty ((P.axis A).Simple (P.variableTarget F ε)) := by
  let H := P.axis A
  have ht : Tendsto (fun z : ((P.box.X × H.E) × ℝ) => (P.lower A z.1,z.2))
      (H.rest.ranges ×ˢ 𝓝 H.t) (A.rest.ranges ×ˢ 𝓝 A.t) :=
    ((P.lower_goes A).comp tendsto_fst).prodMk tendsto_snd
  have hw := (P.width_small (Reexpansion.time L)).comp H.put_limit
  have hu := H.first_small (P.smooth_width.mono fun _ h => h.differentiableAt) (P.slope hg (Reexpansion.time L))
  have h₁ : Tendsto (vertical (H.field (P.variableTarget F ε)) 1) (H.rest.ranges ×ˢ 𝓝 H.t) (𝓝 c) := by
    have hh := (hd.comp ht).sub (hu.const_mul ε)
    rw [mul_zero,sub_zero] at hh
    exact hh.congr' ((P.target_first A ha ε).mono fun _ he => he.symm)
  have h₀ : Tendsto (vertical (H.field (P.variableTarget F ε)) 0) (H.rest.ranges ×ˢ 𝓝 H.t) (𝓝 0) := by
    rw [vertical_zero]
    have hh := (hz.comp ht).sub (hw.const_mul ε)
    rw [mul_zero,sub_zero] at hh
    exact hh
  have hA : ∀ᶠ z in H.rest.ranges ×ˢ 𝓝 H.t, AnalyticAt ℝ (H.field (P.variableTarget F ε)) z :=
    (H.put_limit.eventually (P.smooth_target ha ε)).mono fun z h => h.comp (H.analytic z)
  simpa only [vertical_zero,Nat.sub_self] using contact one_pos hc hA h₁ h₀
end Hilbert16.Insertion.GraphLift
end
end -- module Hilbert16.Insertion.TargetWidth
section -- module Hilbert16.Insertion.ZeroGraph
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.ZeroGraph
open Elimination Box
variable {B : Box} {A : B.Axis} {F : B.Scalar} (C : A.Simple F)
public def embed := A.put ∘ C.centre
theorem goes : Tendsto (embed C) A.rest.ranges B.ranges :=
  A.put_limit.comp (tendsto_id.prodMk (C.limit.comp (tendsto_id.prodMk tendsto_const_nhds)))
theorem large : ∀ᶠ p in A.rest.ranges, (p,0) ∈ C.U := (tendsto_id.prodMk tendsto_const_nhds) C.large
theorem analytic : ∀ᶠ p in A.rest.ranges, AnalyticAt ℝ (embed C) p := by
  filter_upwards [large C] with p hp
  exact (A.analytic _).comp ((C.analytic _ hp).comp (f := fun p => (p,0)) (analyticAt_id.prod analyticAt_const))
theorem vanishes : ∀ᶠ p in A.rest.ranges, ∀ᶠ q in 𝓝 p, F (embed C q) = 0 := by
  filter_upwards [large C] with p hp
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually (C.box.openSet.eventually_mem hp)] with z hz
  exact C.apply_restore hz
theorem injective : Injective (embed C) := by
  intro u v he
  have hh := congrArg Prod.fst (A.injective he)
  exact hh
variable (hz : ∀ᶠ i in atTop, F (B.atHit i) = 0)
include hz in
theorem anchor : ∀ᶠ i in atTop, embed C (A.rest.atHit i) = B.atHit i := by
  have he (i) : A.put (A.rest.atHit i,A.z i) = B.atHit i := Prod.ext rfl (A.read_coords _)
  filter_upwards [A.rest.hits.eventually (large C),A.z_limit.eventually (Metric.closedBall_mem_nhds _ C.pos),hz]
    with i hi hb h
  exact (congrArg A.put (C.recover hi hb ((congrArg F (he i)).trans h))).trans (he i)
public def change : B.Change A.rest where
  σ := id
  inc := strictMono_id
  dim := by have := A.dim; omega
  map := embed C
  hit := anchor C hz
  cont := (A.rest.hits.eventually (analytic C)).mono fun _ h => h.continuousAt
  unique := Eventually.of_forall fun _ => Eventually.of_forall fun _ he => injective C he
  fixed := Eventually.of_forall fun _ => rfl
  ordinary := tendsto_snd.comp ((goes C).comp (A.rest.slice_limit A.rest.b))
variable {α : Type} {D : System α} (G : StateGraph D B)
theorem lower : ∃ H : StateGraph D A.rest, H.c = G.c ∧ H.free = G.free ∧
    ∀ᶠ p in A.rest.ranges, H.push =ᶠ[𝓝 p] G.push ∘ embed C := by
  have ha : ∀ᶠ z in A.rest.ranges, AnalyticAt ℝ (G.state ∘ embed C) z := by
    filter_upwards [analytic C,(goes C).eventually G.analytic] with z h k
    exact k.comp h
  obtain ⟨H,he,hc,hh⟩ := StateGraph.exists_state (J := A.rest) G.free G.inputs G.total _ G.c (G.target.comp (goes C)) ha
  exact ⟨H,hc,he,hh.mono fun _ hx => hx.mono fun z h => Prod.ext (DFunLike.congr_fun he z.1) h⟩
theorem compatible (H : StateGraph D A.rest) (he : ∀ᶠ p in A.rest.ranges, H.push =ᶠ[𝓝 p] G.push ∘ embed C) :
    G.chart.Compatible H.chart (change C hz) := by
  intro a
  have ht : H.chart.Monomial (H.W.monomial a) := ⟨a,H.chart.basic a⟩
  refine ht.congr ?_
  filter_upwards [(A.rest.slice_limit A.rest.b).eventually he] with z h
  change H.W.monomial a _ = G.W.monomial a _
  rw [H.mono,G.mono]
  exact congrArg (D.W.monomial a) h.self_of_nhds
end Hilbert16.Insertion.ZeroGraph
end
end -- module Hilbert16.Insertion.ZeroGraph
section -- module Hilbert16.Insertion.GraphSolution
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Box Reexpansion
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {L : HitFloor} (P : GraphLift G (clock L)) (A : B.Axis) (F : B.Scalar)
public structure GraphSolution where
  ε : ℝ
  sign : ε ≠ 0
  equation : ∀ᶠ i in atTop, P.variableTarget F ε (P.box.atHit i) = 0
  C : (P.axis A).Simple (P.variableTarget F ε)
  H : StateGraph P.E (P.axis A).rest
  c : H.c = P.graph.c
  free : H.free = P.graph.free
  nearby : ∀ᶠ z in (P.axis A).rest.ranges, H.push =ᶠ[𝓝 z] P.graph.push ∘ ZeroGraph.embed C
theorem GraphLift.solution (hg : G.Tame) {g : B.Y → ℝ} (hl : B.Limits F g) (ho : A.Order g 1)
    {ε : ℝ} (hε : ε ≠ 0) (hv : ∀ᶠ i in atTop, F (B.atHit (P.σ i)) = ε * L.r (P.σ i)) : Nonempty (GraphSolution P A F) := by
  have hz := (ho.data hl).2 0 one_pos
  rw [vertical_zero] at hz
  obtain ⟨C⟩ := P.regular_target A hg ε (ho.data hl).1 hl.analytic (A.vertical_limit hl 1) hz
  obtain ⟨H,hc,he,hh⟩ := ZeroGraph.lower C P.graph
  refine ⟨ε,hε,?_,C,H,hc,he,hh⟩
  filter_upwards [P.insert.hit,hv] with i hi he
  exact sub_eq_zero.mpr ((congrArg F hi.1).trans (he.trans (congrArg (ε * ·) hi.2.symm)))
namespace GraphSolution
variable {P A F} (V : GraphSolution P A F)
public abbrev embed := ZeroGraph.embed V.C
public def project := P.old ∘ V.embed
public def height := fun z => V.ε * P.liftWidth (V.embed z)
theorem same : ∀ᶠ z in (P.axis A).rest.ranges, F ∘ V.project =ᶠ[𝓝 z] V.height :=
  (ZeroGraph.vanishes V.C).mono fun _ hz => hz.mono fun _ hh => sub_eq_zero.mp hh
theorem hit : ∀ᶠ i in atTop, V.project ((P.axis A).rest.atHit i) = B.atHit (P.σ i) :=
  (ZeroGraph.anchor V.C V.equation).mono fun i h => (congrArg P.old h).trans (P.hit i)
theorem unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 ((P.axis A).rest.atHit i),
    V.project z = V.project ((P.axis A).rest.atHit i) → z = (P.axis A).rest.atHit i := by
  let J := (P.axis A).rest
  filter_upwards [P.unique,J.hits.eventually (ZeroGraph.analytic V.C),J.hits.eventually V.same,
    ZeroGraph.anchor V.C V.equation] with i hi hc hv ha
  rw [← ha] at hi
  filter_upwards [hc.continuousAt.eventually hi,hv] with z hh hz he
  have hw := hz.symm.trans ((congrArg F he).trans hv.self_of_nhds)
  exact ZeroGraph.injective V.C (hh he (mul_left_cancel₀ V.sign hw))
public def change : B.Change (P.axis A).rest where
  σ := P.σ
  inc := P.inc
  dim := P.rest_dim A
  map := V.project
  hit := V.hit
  cont := ((P.axis A).rest.hits.eventually (ZeroGraph.analytic V.C)).mono fun _ h =>
    P.old.continuous.continuousAt.comp h.continuousAt
  unique := V.unique
  fixed := Eventually.of_forall fun z => P.fixed z.1
  ordinary := tendsto_snd.comp ((P.goes.comp (ZeroGraph.goes V.C)).comp ((P.axis A).rest.slice_limit _))
set_option maxHeartbeats 750000 in
theorem compatible : G.chart.Compatible V.H.chart V.change :=
  by
    intro a
    have ht := (ZeroGraph.compatible V.C V.equation P.graph V.H V.nearby).pull (P.pull_old a)
    exact ht
theorem monomial : V.H.chart.Monomial V.height := by
  have he : V.H.chart.box.Stable (fun _ => V.ε) := ⟨_,V.sign,tendsto_const_nhds⟩
  have hw := (ZeroGraph.compatible V.C V.equation P.graph V.H V.nearby).pull P.insert.mono
  exact (Chart.monomial_of_stable he).mul hw
end GraphSolution
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.GraphSolution
section -- module Hilbert16.Insertion.Signs
noncomputable section
open Function Filter Topology
namespace Hilbert16.Insertion
open Elimination Box
variable {B : Box} {L : HitFloor} {D : Chart} (R : Insert B L D)
public def Insert.sub (σ : ℕ → ℕ) (h : StrictMono σ) : Insert B L (D.sub σ h) where
  σ := R.σ ∘ σ
  inc := R.inc.comp h
  dim := R.dim
  old := R.old
  width := R.width
  hit := h.tendsto_atTop.eventually R.hit
  cont := h.tendsto_atTop.eventually R.cont
  unique := h.tendsto_atTop.eventually R.unique
  fixed := (Change.subseq _ σ h).approach.eventually R.fixed
  ordinary := R.ordinary.comp (Change.subseq _ σ h).approach
  mono := (D.compatible_sub σ h).pull R.mono
  pos := (Change.subseq _ σ h).approach.eventually R.pos
theorem Estimate.sub {u : B.Scalar} {k : ℕ} {R : Insert B L D}
    (he : Estimate R u k) (σ : ℕ → ℕ) (h : StrictMono σ) : Estimate (R.sub σ h) u k := by
  unfold Estimate at *
  exact he.comp (Change.subseq D.box σ h).approach
public structure Signed (R : Insert B L D) (v : ℕ → ℝ) where
  ε : ℝ
  nz : ε ≠ 0
  eqn : ∀ᶠ i in atTop, v (R.σ i) = ε * L.r (R.σ i)
theorem Insert.sign {v : ℕ → ℝ} (h : L.r =ᶠ[atTop] (fun i => |v i|)) :
    ∃ (σ : ℕ → ℕ) (hs : StrictMono σ), Nonempty (Signed (R.sub σ hs) v) := by
  obtain ⟨σ,ε,hs,hn,he⟩ := Reexpansion.External.signed (v ∘ R.σ)
  refine ⟨σ,hs,⟨ε,hn,?_⟩⟩
  filter_upwards [he,(R.inc.comp hs).tendsto_atTop.eventually h] with i he hi
  exact he.trans (congrArg (ε * ·) hi.symm)
namespace Signed
variable {R} {v : ℕ → ℝ} (V : Signed R v)
public def point (z) := (R.old z,V.ε * R.width z)
theorem hits : ∀ᶠ i in atTop, V.point (D.box.atHit i) = (B.atHit (R.σ i),v (R.σ i)) := by
  filter_upwards [R.hit,V.eqn] with i hi he
  rw [point,hi.1,hi.2,he]
theorem cont : ∀ᶠ i in atTop, ContinuousAt V.point (D.box.atHit i) :=
  R.cont.mono fun _ hi => hi.1.prodMk (continuousAt_const.mul hi.2)
theorem _root_.Hilbert16.Insertion.Insert.unit (R : Insert B L D) : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 (D.box.atHit i), R.width z ≠ 0 := by
  filter_upwards [R.hit,R.inc.tendsto_atTop.eventually L.pos,R.cont] with i hi hp hc
  exact hc.2.eventually_ne (hi.2.trans_ne hp.ne')
theorem unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 (D.box.atHit i), V.point z = V.point (D.box.atHit i) →
    z = D.box.atHit i :=
  R.unique.mono fun _ h => h.mono fun _ hu he =>
    hu (congrArg Prod.fst he) (mul_left_cancel₀ V.nz (congrArg Prod.snd he))
theorem height : Tendsto (fun t => (V.point (D.box.slice t)).2) D.box.slices (𝓝 0) := by
  have h := R.small.const_mul V.ε
  rw [mul_zero] at h
  exact h
theorem large : Tendsto (V.point ∘ D.box.slice) D.box.slices (B.ranges ×ˢ 𝓝 0) :=
  R.large.prodMk V.height
theorem transverse : Tendsto (fun t => (V.point (D.box.slice t)).2 / R.width (D.box.slice t))
    D.box.slices (𝓝 V.ε) :=
  tendsto_const_nhds.congr' (R.pos.mono fun _ hp => (mul_div_cancel_right₀ _ hp.ne').symm)
end Signed
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Signs
section -- module Hilbert16.Insertion.Compose
noncomputable section
open Function Filter Topology
namespace Hilbert16.Insertion.Insert
open Elimination Box
variable {B D : Box} {L : HitFloor} {E : Chart} (T : Insert D L E)
public def args (q : ℕ × E.box.Y) := (T.σ q.1,(T.old (E.box.slice q)).2)
theorem approach : Tendsto T.args E.box.slices D.slices :=
  (T.inc.tendsto_atTop.comp tendsto_fst).prodMk T.ordinary
theorem on_slice : T.old ∘ E.box.slice =ᶠ[E.box.slices] D.slice ∘ T.args :=
  T.fixed.mono fun _ he => Prod.ext he rfl
theorem unit_pull {u : D.Scalar} (h : D.Stable u) : E.box.Stable (u ∘ T.old) := by
  obtain ⟨c,hc,ht⟩ := h
  exact ⟨c,hc,(ht.comp T.approach).congr' (T.on_slice.symm.mono fun _ he => congrArg u he)⟩
theorem mono_pull {D : Chart} {T : Insert D.box L E} (h : ∀ a, E.Monomial (D.W.monomial a ∘ T.old))
    {u : D.Scalar} (hm : D.Monomial u) : E.Monomial (u ∘ T.old) := by
  obtain ⟨a,ha⟩ := hm
  refine ((h a).mul (Chart.monomial_of_stable (B := E) (T.unit_pull ha))).congr ?_
  exact Eventually.of_forall fun _ => mul_div_cancel₀ _ (D.W.pos _ _).ne'
public def prepend (R : B.Change D) (T : Insert D (L.pull R.inc.tendsto_atTop) E) : Insert B L E where
  σ := R.σ ∘ T.σ
  inc := R.inc.comp T.inc
  dim := T.dim.trans (Nat.add_le_add_right R.dim 1)
  old := R.map ∘ T.old
  width := T.width
  hit := by
    filter_upwards [T.hit,T.inc.tendsto_atTop.eventually R.hit] with i hi he
    exact ⟨(congrArg R.map hi.1).trans he,hi.2⟩
  cont := by
    filter_upwards [T.hit,T.inc.tendsto_atTop.eventually R.cont,T.cont] with i hi he hc
    rw [← hi.1] at he
    exact ⟨he.comp hc.1,hc.2⟩
  unique := by
    filter_upwards [T.hit,T.inc.tendsto_atTop.eventually R.unique,T.cont,T.unique] with i hi he hc hu
    rw [← hi.1] at he
    filter_upwards [hc.1.eventually he,hu] with z he hu hx hw
    exact hu (he hx) hw
  fixed := by
    filter_upwards [T.approach.eventually R.fixed,T.on_slice] with z he hu
    exact (congrArg (Prod.fst ∘ R.map) hu).trans he
  ordinary := (R.ordinary.comp T.approach).congr' (T.on_slice.symm.mono fun _ he => congrArg (Prod.snd ∘ R.map) he)
  mono := T.mono
  pos := T.pos
end Hilbert16.Insertion.Insert
end
end -- module Hilbert16.Insertion.Compose
section -- module Hilbert16.Insertion.Dominant
noncomputable section
open Filter Function Topology
namespace Hilbert16.Insertion
open Elimination Box Box.Axis Reexpansion.External
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
  {L : HitFloor} {hw : L.Visible S.w} {D : Chart} {P : Language}
public structure Reference (S : Site B F A m) (hw : L.Visible S.w) where
  D : Chart
  R : Insert A.rest (S.floor hw) D
  V : Signed R S.w
  mass : Estimate R S.C.H (2*m.factorial)
theorem reference (h : ∃ D : Chart, ∃ T : Insert A.rest (S.floor hw) D, Estimate T S.C.H (2*m.factorial)) :
    Nonempty (Reference S hw) := by
  obtain ⟨D,T,h⟩ := h
  obtain ⟨σ,hs,⟨V⟩⟩ := T.sign (v := S.w) (Eventually.of_forall fun _ => rfl)
  exact ⟨⟨_,_,V,h.sub σ hs⟩⟩
theorem negligible_reference (ht : Terminals P Placeable) (h : P.Skeleton S.lower S.C.H (S.floor hw)) :
    Nonempty (Reference S hw) := reference (from_centre ht h)
namespace Reference
variable (T : Reference S hw)
public def lift : Calibrated S.C T.D.box :=
  ⟨T.R.σ,T.R.inc,T.V.point,T.R.width,T.V.hits,T.V.cont,T.R.unit,T.V.unique⟩
theorem range : T.lift.Range :=
  ⟨T.R.dim.trans_eq A.dim,T.R.fixed,T.R.ordinary,T.V.height⟩
theorem stable : T.D.box.Stable T.lift.field :=
  Calibrated.stable_dominant T.range T.V.nz T.V.transverse T.mass
theorem monomial : T.D.Monomial (F ∘ T.range.change.map) :=
  Calibrated.promoted T.range T.R.mono T.V.nz T.V.transverse T.mass
set_option maxHeartbeats 800000 in
theorem field_cost {K : HitFloor} (hv : K.Visible (B.values F)) :
    (K.pull T.R.inc.tendsto_atTop).Visible (T.D.values T.R.width) := by
  obtain ⟨b,_,h⟩ := T.stable
  have hm : (K.pull T.R.inc.tendsto_atTop).Moderate (T.D.values T.lift.field) :=
    Floor.moderate_of_limit (h.comp (tendsto_id.prodMk T.D.box.hy))
  have hp : (K.pull T.R.inc.tendsto_atTop).Visible (fun i => T.D.values T.R.width i^m) :=
    (hv.pull T.R.inc.tendsto_atTop).factor hm (T.lift.atHits.mono fun _ he => he.trans (mul_comm _ _))
  have ht := T.R.small.comp (tendsto_id.prodMk T.D.box.hy)
  exact hp.of_pow (by have := S.C.order; omega) ht
public def promote (he : B.Compatible T.D T.range.change)
    (hr : ∀ K : HitFloor, (K.pull T.R.inc.tendsto_atTop).Visible (T.D.values T.R.width) →
      P.records.holds B T.D T.range.change K) : P.Promotion S :=
  ⟨T.D,T.lift,T.range,⟨he,fun K hv => hr K (T.field_cost hv)⟩,T.R.mono,T.V.ε,T.V.nz,T.V.transverse,T.mass⟩
end Reference
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Dominant
section -- module Hilbert16.Insertion.Escape
noncomputable section
open Filter Function Topology
namespace Hilbert16.Insertion
open Elimination Box Box.Axis
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
  {L : HitFloor} {hw : L.Visible S.w} {D : Chart} {P : Language}
  (I : P.Image S) (T : Insert I.D.box ((S.floor hw).pull I.R.inc.tendsto_atTop) D)
theorem relative (h : I.chart.Escapes) (hm : D.Monomial (I.chart.width ∘ T.old)) :
    Tendsto (fun t => I.chart.width (T.old (D.box.slice t)) / T.width (D.box.slice t)) D.box.slices (𝓝 0) := by
  have ha := h.relative.abs.comp T.inc.tendsto_atTop
  rw [abs_zero] at ha
  have ht : Tendsto (fun i => (I.chart.width ∘ T.old) (D.box.atHit i) / T.width (D.box.atHit i)^1)
      atTop (𝓝 0) := by
    refine ha.congr' ?_
    filter_upwards [T.hit] with i hi
    simp only [comp_apply,pow_one,hi.1,hi.2,CentreImage.widths,CentreImage.heights,abs_div,
      abs_of_pos (I.chart.width_pos _),I.index]
    rfl
  simpa only [comp_apply,pow_one] using hm.small_ratio T.mono 1 ht
theorem escape_mass (h : I.chart.Escapes) (hm : D.Monomial (I.chart.width ∘ T.old)) :
    Estimate (T.prepend I.R) S.C.H (2*m.factorial) := by
  have ht := (I.chart.converges.comp T.large).mul ((relative I T h hm).pow (2*m.factorial))
  rw [zero_pow (by positivity),mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  let z := D.box.slice t
  let p := T.old z
  change I.chart.unit p * (I.chart.width p / T.width z)^(2*m.factorial) =
    S.C.H (I.R.map p) / T.width z^(2*m.factorial)
  rw [← I.chart.identity,I.forward,div_pow,div_mul_div_cancel₀ (pow_ne_zero _ (I.chart.width_pos _).ne')]
theorem escape_reference (h : I.chart.Escapes) (hd : Admits I.D) : Nonempty (Reference S hw) := by
  obtain ⟨E,U,hU⟩ := hd ((S.floor hw).pull I.R.inc.tendsto_atTop)
  obtain ⟨a,ha⟩ := I.width
  have hm : E.Monomial (I.chart.width ∘ U.old) := by rw [ha]; exact hU a
  exact reference ⟨E,_,escape_mass I U h hm⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Escape
section -- module Hilbert16.Insertion.Bounded
noncomputable section
open Function Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Box.Axis
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
  {P : Language} (I : P.Image S)
public def SmoothScales (D : Chart) : Prop :=
  ∀ a, ∀ᶠ i in atTop, ContinuousAt (D.W.monomial a) (D.box.atHit i)
theorem localChart (h : SmoothScales I.D) : I.chart.LocalChart := by
  obtain ⟨a,ha⟩ := I.width
  constructor
  · rw [I.forward,ha]
    exact I.R.cont.and (h a)
  · rw [I.forward]
    exact I.R.unique
namespace Product
variable (V : I.chart.BoundedLift)
public abbrev residual : Residual ℝ := ⟨I.chart.ratio ∘ V.φ,V.u,V.lim⟩
public abbrev chart := (residual I V).chart (I.D.sub V.φ V.inc)
theorem box : (chart I V).box = V.box := rfl
theorem monomial : (chart I V).Monomial V.width := by
  obtain ⟨a,ha⟩ := I.width
  have h : (I.D.sub V.φ V.inc).Monomial I.chart.width := by
    rw [ha]
    exact ⟨a,(I.D.sub V.φ V.inc).basic a⟩
  exact (residual I V).mono h
theorem small : Tendsto (V.width ∘ V.box.atHit) atTop (𝓝 0) :=
  (I.chart.small.comp I.D.box.hits).comp V.inc.tendsto_atTop
theorem mass : Tendsto (fun i => S.mass (I.chart.σ (V.φ i)) / V.width (V.box.atHit i)^(2*m.factorial))
    atTop (𝓝 I.chart.limit) := I.chart.unit_ratio.comp V.inc.tendsto_atTop
theorem lower_limit :
    Tendsto (fun t : ℕ × V.box.Y => (V.φ t.1,t.2.1)) V.box.slices I.D.box.slices :=
  (V.inc.tendsto_atTop.comp tendsto_fst).prodMk ((continuous_fst.tendsto _).comp tendsto_snd)
variable (h : I.chart.LocalChart)
theorem range : (V.product h).Range where
  dim := V.dim I.R.dim
  fixed := by
    filter_upwards [(lower_limit I V).eventually I.R.fixed] with t ht
    change (I.chart.forward (I.D.box.slice (V.φ t.1,t.2.1))).1 = B.box.x (I.chart.σ (V.φ t.1))
    rw [I.forward,I.index]
    exact ht
  param := by
    have ht := tendsto_snd.comp (I.chart.large.comp (lower_limit I V))
    exact ht
  height := by
    have ht : Tendsto (fun t : ℕ × V.box.Y => t.2.2) V.box.slices (𝓝 V.u) :=
      (continuous_snd.tendsto _).comp tendsto_snd
    have hs := ((I.chart.small.comp (I.D.box.slice_limit _)).comp (lower_limit I V)).mul ht
    rw [zero_mul] at hs
    exact hs
theorem mass_cost {L : HitFloor} (hm : L.Visible S.mass) :
    (L.pull (V.product h).inc.tendsto_atTop).Visible (V.width ∘ V.box.atHit) :=
  (I.chart.width_visible hm).pull V.inc.tendsto_atTop
theorem field_cost {L : HitFloor} (hm : L.Visible (B.values F)) :
    (L.pull (V.product h).inc.tendsto_atTop).Visible (V.width ∘ V.box.atHit) := by
  obtain ⟨c,hc⟩ := V.reference.bounded
  have hb : ∀ᶠ i in atTop, ‖(V.product h).field (V.box.atHit i)‖ ≤ c := by
    filter_upwards [(tendsto_id.prodMk V.box.hy).eventually hc] with i hi
    simp only [SectionWidth.numerator,SectionWidth.size,horizontal,height,CentreImage.BoundedLift.coords] at hi
    exact hi
  have hu : (L.pull (V.product h).inc.tendsto_atTop).Visible (fun i => V.width (V.box.atHit i)^m) :=
    (hm.pull (V.product h).inc.tendsto_atTop).factor (Floor.moderate_of_bounded hb)
      ((V.product h).atHits.mono fun _ he => he.trans (mul_comm _ _))
  exact hu.of_pow (by have := S.C.order; omega) (small I V)
end Product
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Bounded
section -- module Hilbert16.Insertion.Simple
noncomputable section
open Function Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Box.Axis
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {L : HitFloor} {D : Chart}
  {P : Language} (C : A.Simple F) {R : Insert A.rest L D} (V : Signed R (B.values F))
namespace Simple
public def project := A.put ∘ C.restore ∘ V.point
theorem anchor : ∀ᶠ i in atTop, V.point (D.box.atHit i) ∈ C.U ∧
    project C V (D.box.atHit i) = B.box.atHit (R.σ i) := by
  have hz := V.height.comp (tendsto_id.prodMk D.box.hy)
  have hw : Tendsto (fun i => A.field F (A.rest.atHit (R.σ i),A.z (R.σ i))) atTop (𝓝 0) := by
    refine hz.congr' ?_
    filter_upwards [V.hits] with i hi
    exact (congrArg Prod.snd hi).trans (congrArg F (Prod.ext rfl (A.read_coords _).symm))
  have ha := C.anchor (A.rest.hits.comp R.inc.tendsto_atTop) (A.z_limit.comp R.inc.tendsto_atTop) hw
  filter_upwards [ha,V.hits] with i ha hi
  let p := A.rest.atHit (R.σ i)
  let z := A.z (R.σ i)
  have he : A.put (p,z) = B.box.atHit (R.σ i) := Prod.ext rfl (A.read_coords _)
  have hi' : V.point (D.box.atHit i) = (p,A.field F (p,z)) :=
    hi.trans (congrArg (Prod.mk p) (congrArg F he.symm))
  simp only [project,comp_apply,hi']
  exact ⟨ha.1,(congrArg A.put ha.2).trans he⟩
public def change : B.box.Change D.box where
  σ := R.σ
  inc := R.inc
  dim := R.dim.trans_eq A.dim
  map := project C V
  hit := (anchor C V).mono fun _ h => h.2
  cont := by
    filter_upwards [anchor C V,V.cont] with i hi hc
    exact (A.analytic _).continuousAt.comp ((C.analytic _ hi.1).continuousAt.comp hc)
  unique := by
    filter_upwards [anchor C V,V.cont,V.unique] with i hi hc hu
    filter_upwards [hc.eventually (C.box.openSet.eventually_mem hi.1),hu] with z hz hu he
    exact hu (C.injOn hz hi.1 (A.injective he))
  fixed := R.fixed
  ordinary := by
    have hh := A.put_limit.comp (R.large.prodMk (C.limit.comp V.large))
    have he := tendsto_snd.comp hh
    exact he
theorem monomial : D.Monomial (Prod.snd ∘ V.point) := by
  have he : D.box.Stable (fun _ => V.ε) := ⟨V.ε,V.nz,tendsto_const_nhds⟩
  exact (Chart.monomial_of_stable (B := D) he).mul R.mono
public def lift (h : P.records.Valid B D (change C V) F) : P.SimpleLift C :=
  ⟨D,change C V,h,V.point,V.large,Eventually.of_forall fun _ => rfl,monomial V⟩
include C in
theorem exists_change (hn : ∀ᶠ i in atTop, B.values F i ≠ 0) (ht : Tendsto (B.values F) atTop (𝓝 0)) :
    ∃ (E : Chart) (T : B.box.Change E.box), E.Monomial (F ∘ T.map) := by
  let M : HitFloor := ⟨fun i => |B.values F i|,hn.mono fun _ hi => abs_pos.mpr hi,by simpa using ht.abs⟩
  let T := raw A.rest M
  obtain ⟨σ,hs,⟨V⟩⟩ := T.sign (v := B.values F) (Eventually.of_forall fun _ => rfl)
  refine ⟨_,change C V,(monomial V).congr ?_⟩
  filter_upwards [V.large.eventually C.large] with q hq
  exact (C.apply_restore hq).symm
end Simple
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Simple
section -- module Hilbert16.Insertion.RegularLift
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Reexpansion
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {L : HitFloor} {P : GraphLift G (clock L)} {A : B.Axis} {F : B.Scalar}
theorem StateGraph.select (G : StateGraph D B) (v : ℕ → ℝ) (L : HitFloor)
    (h : L.r =ᶠ[atTop] fun i => |v i|) :
    ∃ (P : GraphLift G (clock L)) (ε : ℝ), ε ≠ 0 ∧ ∀ᶠ i in atTop, v (P.σ i) = ε * L.r (P.σ i) := by
  obtain ⟨τ,ε,hm,hn,he⟩ := External.signed v
  obtain ⟨R⟩ := D.reanchor G.total ((G.goes.comp B.hits).comp hm.tendsto_atTop)
  let U : Reanchor D (G.push ∘ B.atHit) :=
    ⟨R.total,τ ∘ R.σ,hm.comp R.inc,R.x,R.hit,R.motion,R.decided⟩
  obtain ⟨T⟩ := extension U.shifted (clock L ∘ U.σ)
  let P : GraphLift G (clock L) := ⟨U,T⟩
  refine ⟨P,ε,hn,?_⟩
  filter_upwards [(R.inc.comp T.inc).tendsto_atTop.eventually he,P.inc.tendsto_atTop.eventually h] with i h₁ h₂
  exact h₁.trans (congrArg (ε * ·) h₂.symm)
theorem StateGraph.simple {g : B.Y → ℝ} (hg : G.Tame) (hl : B.Limits F g) (ho : A.Order g 1)
    (hn : ∀ᶠ i in atTop, F (B.atHit i) ≠ 0) (ht : Tendsto (F ∘ B.atHit) atTop (𝓝 0)) :
    ∃ (L : HitFloor) (P : GraphLift G (clock L)), Nonempty (GraphSolution P A F) := by
  let L : HitFloor := ⟨fun i => |F (B.atHit i)|,hn.mono fun _ h => abs_pos.mpr h,
    by simpa only [comp_apply,abs_zero] using ht.abs⟩
  obtain ⟨P,ε,hε,he⟩ := G.select (F ∘ B.atHit) L .rfl
  exact ⟨L,P,P.solution A F hg hl ho hε he⟩
namespace GraphSolution
variable (V : GraphSolution P A F)
public def input := fun z => (P.lower A z,V.height z)
theorem large : Tendsto V.input (P.axis A).rest.ranges (A.rest.ranges ×ˢ 𝓝 0) := by
  have h := ((P.width_small (Reexpansion.time L)).comp (ZeroGraph.goes V.C)).const_mul V.ε
  rw [mul_zero] at h
  exact (P.lower_goes A).prodMk h
theorem restores (C : A.Simple F) : ∀ᶠ z in (P.axis A).rest.ranges,
    V.project z = A.put (C.restore (V.input z)) := by
  have ht : Tendsto (fun z => V.C.box.root (z,0)) (P.axis A).rest.ranges (𝓝 A.t) :=
    V.C.limit.comp (tendsto_id.prodMk tendsto_const_nhds)
  filter_upwards [V.large.eventually C.large,ht.eventually (Metric.closedBall_mem_nhds _ C.pos),V.same] with z hz hb he
  have hh : A.field F (P.lower A z,V.C.box.root (z,0)) = V.height z := he.self_of_nhds
  exact congrArg A.put (C.recover hz hb hh).symm
public def simpleLift (C : A.Simple F) (K : Language)
    (h : ∀ U : HitFloor, U.Visible (G.chart.values F) → K.records.holds G.chart V.H.chart V.change U) :
    K.SimpleLift (Q := G.chart) C :=
  ⟨V.H.chart,V.change,⟨V.compatible,h⟩,V.input,V.large.comp ((P.axis A).rest.slice_limit _),
    ((P.axis A).rest.slice_limit _).eventually (V.restores C),V.monomial⟩
theorem returns : V.H.chart.Monomial (F ∘ V.change.map) :=
  V.monomial.congr ((((P.axis A).rest.slice_limit _).eventually V.same).mono fun _ h => h.self_of_nhds.symm)
end GraphSolution
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.RegularLift
section -- module Hilbert16.Insertion.ControlMaps
noncomputable section
open Function Filter Set Topology
namespace Hilbert16
open Elimination
variable {ι : Type} {l : Filter ι} {L : Floor l}
variable {V E F U : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
theorem Elimination.Floor.Moderate.mul {f g : ι → ℝ} (h : L.Moderate f) (k : L.Moderate g) :
    L.Moderate (fun i => f i * g i) := h.product k (Eventually.of_forall fun _ => (norm_mul _ _).le)
omit [NormedSpace ℝ E] in
theorem Elimination.Floor.Moderate.pull {f : ι → E} {τ : Type} {t : Filter τ} {σ : τ → ι}
    (hf : L.Moderate f) (hs : Tendsto σ t l) : (L.pull hs).Moderate (f ∘ σ) := by
  obtain ⟨n,c,hc,h⟩ := hf
  exact ⟨n,c,hc,hs.eventually h⟩
namespace Insertion
public def Controls (L : Floor l) (J : ι → V →L[ℝ] E) (K : ι → V →L[ℝ] F) : Prop :=
  ∃ M : ι → ℝ, L.Moderate M ∧ ∀ᶠ i in l, 0 ≤ M i ∧ ∀ v, ‖K i v‖ ≤ M i * ‖J i v‖
namespace Controls
variable {J : ι → V →L[ℝ] E} {K : ι → V →L[ℝ] F} {T : ι → V →L[ℝ] U}
theorem refl (J : ι → V →L[ℝ] E) : Controls L J J :=
  ⟨fun _ => 1,Floor.moderate_const _,Eventually.of_forall fun _ => ⟨zero_le_one,fun _ => by rw [one_mul]⟩⟩
theorem congr (h : Controls L J K) {A : ι → V →L[ℝ] E} {B : ι → V →L[ℝ] F}
    (hJ : J =ᶠ[l] A) (hK : K =ᶠ[l] B) : Controls L A B := by
  obtain ⟨M,hM,h⟩ := h
  exact ⟨M,hM,(h.and (hJ.and hK)).mono fun _ hx => by rw [← hx.2.1,← hx.2.2]; exact hx.1⟩
theorem trans (h : Controls L J K) (k : Controls L K T) : Controls L J T := by
  obtain ⟨M,hM,h⟩ := h
  obtain ⟨N,hN,k⟩ := k
  refine ⟨_,hN.mul hM,?_⟩
  filter_upwards [h,k] with i hi hk
  exact ⟨mul_nonneg hk.1 hi.1,fun v => (hk.2 v).trans ((mul_le_mul_of_nonneg_left (hi.2 v) hk.1).trans_eq
    (mul_assoc _ _ _).symm)⟩
theorem post (h : Controls L J K) {A : ι → F →L[ℝ] U} (ha : L.Moderate A) :
    Controls L J (fun i => (A i).comp (K i)) :=
  h.trans ⟨_,ha.norm,Eventually.of_forall fun i => ⟨norm_nonneg _,fun v => (A i).le_opNorm (K i v)⟩⟩
theorem pre (h : Controls L J K) (A : ι → U →L[ℝ] V) :
    Controls L (fun i => (J i).comp (A i)) (fun i => (K i).comp (A i)) := by
  obtain ⟨M,hM,h⟩ := h
  exact ⟨M,hM,h.mono fun i hi => ⟨hi.1,fun v => hi.2 (A i v)⟩⟩
theorem pair (h : Controls L J K) (k : Controls L J T) : Controls L J (fun i => (K i).prod (T i)) := by
  obtain ⟨M,hM,h⟩ := h
  obtain ⟨N,hN,k⟩ := k
  refine ⟨_,hM.add hN,?_⟩
  filter_upwards [h,k] with i hi hk
  refine ⟨add_nonneg hi.1 hk.1,fun v => ?_⟩
  rw [Prod.norm_def]
  exact max_le ((hi.2 v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hk.1) (norm_nonneg _)))
    ((hk.2 v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hi.1) (norm_nonneg _)))
theorem pull {τ : Type} {t : Filter τ} {σ : τ → ι} (h : Controls L J K) (hs : Tendsto σ t l) :
    Controls (L.pull hs) (J ∘ σ) (K ∘ σ) := by
  obtain ⟨M,hM,h⟩ := h
  exact ⟨_,hM.pull hs,hs.eventually h⟩
end Controls
end Insertion
end Hilbert16
end
end -- module Hilbert16.Insertion.ControlMaps
section -- module Hilbert16.Insertion.Jacobian
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.Extension
open Elimination
variable {α : Type} {D : System α} {w : ℕ → ℝ} (T : Extension D w)
  {ι : Type} {l : Filter ι} {p : ι → Space T.E.f} {L : Floor l}
theorem width_norm (q v) :
    ‖fderiv ℝ T.logWidth q v‖ = (T.width q)⁻¹ * ‖fderiv ℝ T.width q v‖ := by
  have ha := ((T.add.log_spec T.E.M.valid).1 q).differentiableAt
  have he : fderiv ℝ T.width q = T.width q • (-fderiv ℝ T.logWidth q) :=
    ha.hasFDerivAt.neg.exp.fderiv
  have hp : 0 < T.width q := Real.exp_pos _
  rw [he,smul_apply,neg_apply,norm_smul,norm_neg,Real.norm_of_nonneg hp.le,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
theorem log_jet (ho : T.E.Ordered p l) (hb : L.Moderate (Prod.snd ∘ p)) (hv : L.Visible (T.width ∘ p))
    (hg : Tendsto (T.logWidth ∘ p) l atTop) (k : ℕ) : Paired L p p k T.logWidth := by
  have hm : L.Moderate (T.logWidth ∘ p) := by
    apply hv.inverse.of_le
    filter_upwards [hg.eventually_ge_atTop 0] with i hi
    change ‖T.logWidth (p i)‖ ≤ ‖(Real.exp (-T.logWidth (p i)))⁻¹‖
    rw [Real.exp_neg,inv_inv,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (show 0 ≤ T.logWidth (p i) from hi)]
    exact (lt_add_one _).le.trans (Real.add_one_le_exp _)
  have h : T.E.Comparison L p p := ⟨ho,Floor.negligible_of_zero (Eventually.of_forall fun _ => sub_self _),hb⟩
  exact h.form T.log_form hm
public def jacobian (q : Space T.E.f) := T.old.prod (fderiv ℝ T.width q)
theorem controls (ho : T.E.Ordered p l) (hb : L.Moderate (Prod.snd ∘ p)) (hv : L.Visible (T.width ∘ p))
    (hg : Tendsto (T.logWidth ∘ p) l atTop) :
    Controls L (T.jacobian ∘ p) (fun _ => ContinuousLinearMap.id ℝ (Space T.E.f)) := by
  obtain ⟨C,K,hC,hK,ht⟩ := T.full_bound
  have hm : L.Moderate (fun i => ‖fderiv ℝ T.logWidth (p i)‖) :=
    (T.log_jet ho hb hv hg 1).2.2.2.value.bound.norm
  let a := fun i => C*(T.width (p i))⁻¹
  let b := fun i => (C*‖fderiv ℝ T.logWidth (p i)‖ + 1)*K
  have ha : L.Moderate a := (Floor.moderate_const C).mul hv.inverse
  have hh : L.Moderate b := (((Floor.moderate_const C).mul hm).add (Floor.moderate_const 1)).mul (Floor.moderate_const K)
  refine ⟨_,ha.add hh,?_⟩
  filter_upwards [T.high_of_ordered ho] with i hi
  have ha : 0 ≤ a i := mul_nonneg hC (inv_nonneg.mpr (Real.exp_pos _).le)
  have hb : 0 ≤ b i := by unfold b; positivity
  refine ⟨add_nonneg ha hb,fun v => ?_⟩
  have h := ht (p i) hi v
  rw [T.width_norm,← mul_assoc] at h
  apply h.trans
  change a i * ‖fderiv ℝ T.width (p i) v‖ + b i * ‖T.old v‖ ≤
    (a i + b i) * ‖(T.old v,fderiv ℝ T.width (p i) v)‖
  rw [add_mul,Prod.norm_def]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha) (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
end Hilbert16.Insertion.Extension
end
end -- module Hilbert16.Insertion.Jacobian
section -- module Hilbert16.Insertion.LinearControl
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination
variable {ι : Type} {l : Filter ι} {L : Floor l}
variable {V E F U : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
theorem BoundedSlope.moderate {s : Filter V} {f : V → E} (h : BoundedSlope s f)
    {p : ι → V} (hp : Tendsto p l s) : L.Moderate (fderiv ℝ f ∘ p) :=
  Floor.moderate_of_bounded (hp.eventually h.bound.choose_spec.2)
namespace Controls
variable {J : ι → V →L[ℝ] E} {K : ι → V →L[ℝ] F} {T : ι → V →L[ℝ] U}
theorem fst (J : ι → V →L[ℝ] E) (K : ι → V →L[ℝ] F) : Controls L (fun i => (J i).prod (K i)) J :=
  ⟨_,Floor.moderate_const 1,Eventually.of_forall fun _ => ⟨zero_le_one,fun _ => by rw [one_mul]; exact le_max_left _ _⟩⟩
theorem snd (J : ι → V →L[ℝ] E) (K : ι → V →L[ℝ] F) : Controls L (fun i => (J i).prod (K i)) K :=
  ⟨_,Floor.moderate_const 1,Eventually.of_forall fun _ => ⟨zero_le_one,fun _ => by rw [one_mul]; exact le_max_right _ _⟩⟩
theorem linear (h : Controls L J K) (A : F →L[ℝ] U) : Controls L J (fun i => A.comp (K i)) :=
  h.post (Floor.moderate_const A)
theorem reconstruct (h : Controls L J K) (g : Controls L J T)
    (A : F × U →L[ℝ] V) (he : ∀ᶠ i in l, ∀ v, A (K i v,T i v) = v) :
    Controls L J (fun _ => ContinuousLinearMap.id ℝ V) :=
  ((h.pair g).linear A).congr .rfl (he.mono fun _ hh => ContinuousLinearMap.ext hh)
theorem recover {A : ι → U →L[ℝ] F} (ha : Controls L A (fun _ => ContinuousLinearMap.id ℝ U))
    (h : Controls L J (fun i => (A i).comp (T i))) : Controls L J T :=
  h.trans (ha.pre T)
theorem injective (h : Controls L J (fun _ => ContinuousLinearMap.id ℝ V)) :
    ∀ᶠ i in l, Injective (J i) := by
  obtain ⟨_,_,h⟩ := h
  filter_upwards [h] with i hi x y he
  have ht := hi.2 (x-y)
  simp only [ContinuousLinearMap.id_apply,map_sub,he,sub_self,norm_zero,mul_zero] at ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ht)
theorem inverse {A : ι → E →L[ℝ] V} (h : Controls L J (fun _ => ContinuousLinearMap.id ℝ V))
    (ha : ∀ᶠ i in l, RightInverse (A i) (J i)) : L.Moderate A := by
  obtain ⟨M,hM,h⟩ := h
  refine hM.of_le ?_
  filter_upwards [h,ha] with i hi ha
  rw [Real.norm_of_nonneg hi.1]
  refine (A i).opNorm_le_bound hi.1 fun v => ?_
  have he := hi.2 (A i v)
  rwa [ContinuousLinearMap.id_apply,ha] at he
end Controls
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.LinearControl
section -- module Hilbert16.Insertion.GraphControl
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.GraphLift
open Elimination Reexpansion
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {L : HitFloor} (P : GraphLift G (clock L))
public def join : Space P.E.f × (B.X × B.Y) →L[ℝ] P.box.X × P.box.Y :=
  let a := ContinuousLinearMap.fst ℝ (Space P.E.f) (B.X × B.Y)
  let b := ContinuousLinearMap.snd ℝ (Space P.E.f) (B.X × B.Y)
  ((ContinuousLinearMap.fst ℝ _ _).comp a).prod
    (((ContinuousLinearMap.snd ℝ _ _).comp b).prod
      (P.T.add.take.comp ((ContinuousLinearMap.snd ℝ _ _).comp a)))
theorem reconstruct (x) : P.join (P.push x,P.old x) = x :=
  Prod.ext rfl (Prod.ext rfl (P.T.add.take_fill _ _))
theorem derivative (x) (h : DifferentiableAt ℝ P.push x) (v) :
    P.join (fderiv ℝ P.push x v,P.old v) = v := by
  have he : id =ᶠ[𝓝 x] (P.join ∘ fun z => (P.push z,P.old z)) :=
    Eventually.of_forall fun z => (P.reconstruct z).symm
  have hu := ((P.join.hasFDerivAt.comp x (h.hasFDerivAt.prodMk P.old.hasFDerivAt)).congr_of_eventuallyEq he).unique
    (hasFDerivAt_id x)
  exact DFunLike.congr_fun hu v
public def jacobian (x : P.box.X × P.box.Y) := P.old.prod (fderiv ℝ P.liftWidth x)
theorem commute {x} (h : DifferentiableAt ℝ P.push x) (k : DifferentiableAt ℝ G.push (P.old x)) :
    (P.T.jacobian (P.push x)).comp (fderiv ℝ P.push x) =
      ((fderiv ℝ G.push (P.old x)).comp P.old).prod (fderiv ℝ P.liftWidth x) := by
  have he : G.push ∘ P.old =ᶠ[𝓝 x] P.T.old ∘ P.push := Eventually.of_forall fun z => (P.square z).symm
  have hh := ((P.T.old.hasFDerivAt.comp x h.hasFDerivAt).congr_of_eventuallyEq he).unique
    (k.hasFDerivAt.comp x P.old.hasFDerivAt)
  have hv : DifferentiableAt ℝ P.T.width (P.push x) := ((P.T.add.log_spec P.E.M.valid).1 _).neg.rexp.differentiableAt
  have hu := (hv.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  exact ContinuousLinearMap.ext fun v => Prod.ext (DFunLike.congr_fun hh v) (DFunLike.congr_fun hu.symm v)
variable {ι : Type} {l : Filter ι} {U : Floor l} {p : ι → P.box.X × P.box.Y}
set_option maxHeartbeats 500000 in
theorem controls (hg : G.Tame) (hp : Tendsto p l P.box.ranges) (hv : U.Visible (P.liftWidth ∘ p)) :
    Controls U (P.jacobian ∘ p) (fun _ => ContinuousLinearMap.id ℝ (P.box.X × P.box.Y)) := by
  let s := P.push ∘ p
  have hs : Tendsto s l P.E.box.ranges := P.graph.goes.comp hp
  have hT := P.T.controls (P.E.ordered hs) (Floor.moderate_of_limit (tendsto_snd.comp hs)) hv
    ((P.T.grows ((Reexpansion.time L).comp P.R.inc.tendsto_atTop) _).comp hs)
  let a := fun _ : ι => P.old
  let b := fderiv ℝ P.liftWidth ∘ p
  have ha : Controls U (P.jacobian ∘ p) a := Controls.fst a b
  have hb : Controls U (P.jacobian ∘ p) b := Controls.snd a b
  have hu : ∀ᶠ i in l, DifferentiableAt ℝ P.push (p i) := hp.eventually (P.tame hg).push.diff
  have hc := (ha.post (hg.push.moderate (P.goes.comp hp))).pair hb
  have ht : Controls U (P.jacobian ∘ p) (fderiv ℝ P.push ∘ p) := by
    apply hT.recover
    apply hc.congr .rfl
    filter_upwards [hu,(P.goes.comp hp).eventually hg.push.diff] with i hi he
    exact (P.commute hi he).symm
  exact ht.reconstruct ha P.join (hu.mono fun _ hi => P.derivative _ hi)
end Hilbert16.Insertion.GraphLift
end
end -- module Hilbert16.Insertion.GraphControl
section -- module Hilbert16.Insertion.CentreJacobian
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.ZeroGraph
open Elimination
variable {B : Box} {A : B.Axis} {F : B.Scalar} (C : A.Simple F)
public def left (A : B.Axis) : B.X × B.Y →L[ℝ] B.X × A.E :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (A.e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _)))
theorem projects (z) : left A (embed C z) = left A (0,A.origin) + z := by
  refine Prod.ext (zero_add _).symm ?_
  change (A.e.symm (A.origin + A.e (z.2,_))).1 = (A.e.symm A.origin).1 + z.2
  rw [map_add,A.e.symm_apply_apply]
  rfl
theorem derivative {z} (hz : DifferentiableAt ℝ (embed C) z) :
    (left A).comp (fderiv ℝ (embed C) z) = ContinuousLinearMap.id ℝ (B.X × A.E) := by
  have he : (fun p => left A (0,A.origin) + p) =ᶠ[𝓝 z] left A ∘ embed C :=
    Eventually.of_forall fun _ => (projects C _).symm
  exact (((left A).hasFDerivAt.comp z hz.hasFDerivAt).congr_of_eventuallyEq he).unique
    ((hasFDerivAt_id z).const_add _)
theorem controls {ι : Type} {l : Filter ι} {U : Floor l} {p : ι → B.X × A.E} (hp : Tendsto p l A.rest.ranges) :
    Controls U (fderiv ℝ (embed C) ∘ p) (fun _ => ContinuousLinearMap.id ℝ (B.X × A.E)) :=
  ((Controls.refl _).linear (left A)).congr .rfl
    ((hp.eventually (analytic C)).mono fun _ h => derivative C h.differentiableAt)
end Hilbert16.Insertion.ZeroGraph
end
end -- module Hilbert16.Insertion.CentreJacobian
section -- module Hilbert16.Insertion.GraphDimension
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {w : ℕ → ℝ}
public def rank (B : Box) := Module.finrank ℝ (B.X × B.Y)
theorem Addition.extra_rank {f : Flags.Frame α} {g : Flags.Frame (α × ℝ)} (h : Addition f g) :
    Module.finrank ℝ (Y g) = Module.finrank ℝ (Y f) + Module.finrank ℝ h.Extra := by
  have he : Bijective h.fill := by
    refine ⟨?_,fun v => ⟨_,h.fill_take v⟩⟩
    rintro ⟨x,u⟩ ⟨y,v⟩ hh
    exact Prod.ext (by simpa only [h.project_fill] using congrArg h.second hh)
      (by simpa only [h.take_fill] using congrArg h.take hh)
  rw [← (LinearEquiv.ofBijective h.fill.toLinearMap he).finrank_eq,Module.finrank_prod]
theorem GraphLift.full_rank (P : GraphLift G w) : rank P.box = rank B + 1 := by
  have hr := (P.T.add.regular P.R.shifted.M.valid P.E.M.valid P.T.projects P.R.shifted.full).1
  have hg := G.free.toLinearEquiv.finrank_eq
  change Module.finrank ℝ (Space P.E.f) = Module.finrank ℝ (Space D.f × ℝ) at hr
  simp only [Space,Module.finrank_prod,Module.finrank_self] at hr
  have hh : Module.finrank ℝ (Y P.E.f) = Module.finrank ℝ (Y D.f) + Module.finrank ℝ P.T.add.Extra :=
    P.T.add.extra_rank
  change Module.finrank ℝ (X P.E.f × (B.Y × P.T.add.Extra)) = Module.finrank ℝ (B.X × B.Y) + 1
  simp only [Module.finrank_prod]
  omega
theorem rank_axis (A : B.Axis) : rank A.rest + 1 = rank B := by
  rw [rank,rank,Module.finrank_prod,Module.finrank_prod]
  change Module.finrank ℝ B.X + A.rest.dim + 1 = Module.finrank ℝ B.X + B.dim
  rw [Nat.add_assoc,A.dim]
theorem GraphLift.solved_rank (P : GraphLift G w) (A : B.Axis) : rank (P.axis A).rest = rank B :=
  Nat.add_right_cancel ((rank_axis _).trans P.full_rank)
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.GraphDimension
section -- module Hilbert16.Insertion.SimpleJacobian
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphSolution
open Elimination Box Reexpansion
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {L : HitFloor} {P : GraphLift G (clock L)} {A : B.Axis} {F : B.Scalar}
  (V : GraphSolution P A F)
theorem goes : Tendsto V.project (P.axis A).rest.ranges B.ranges := P.goes.comp (ZeroGraph.goes V.C)
theorem analytic : ∀ᶠ z in (P.axis A).rest.ranges, AnalyticAt ℝ V.project z :=
  (ZeroGraph.analytic V.C).mono fun _ h => (P.old.analyticAt _).comp h
theorem jacobian (hf : BoundedSlope B.ranges F) :
    ∀ᶠ z in (P.axis A).rest.ranges,
      (P.jacobian (V.embed z)).comp (fderiv ℝ V.embed z) =
        (fderiv ℝ V.project z).prod ((V.ε⁻¹ • fderiv ℝ F (V.project z)).comp (fderiv ℝ V.project z)) := by
  filter_upwards [ZeroGraph.analytic V.C,V.same,(ZeroGraph.goes V.C).eventually P.smooth_width,
    V.goes.eventually hf.diff] with z he hs hw hf
  have ha := P.old.hasFDerivAt.comp z he.differentiableAt.hasFDerivAt
  have hk : (P.liftWidth ∘ V.embed) =ᶠ[𝓝 z] (V.ε⁻¹ • F) ∘ V.project := by
    filter_upwards [hs] with y hy
    change _ = V.ε⁻¹ * (F ∘ V.project) y
    rw [hy,height,← mul_assoc,inv_mul_cancel₀ V.sign,one_mul]
    rfl
  have h₁ := (hf.hasFDerivAt.const_smul V.ε⁻¹).comp z ha.differentiableAt.hasFDerivAt
  have h₂ := hw.differentiableAt.hasFDerivAt.comp z he.differentiableAt.hasFDerivAt
  have h := h₂.unique (h₁.congr_of_eventuallyEq hk)
  exact ContinuousLinearMap.ext fun v => Prod.ext (DFunLike.congr_fun ha.fderiv.symm v) (DFunLike.congr_fun h v)
variable {ι : Type} {l : Filter ι} {U : Floor l} {p : ι → (P.axis A).rest.X × (P.axis A).rest.Y}
set_option maxHeartbeats 600000 in
theorem controls (hg : G.Tame) (hf : BoundedSlope B.ranges F) (hp : Tendsto p l (P.axis A).rest.ranges)
    (hv : U.Visible (F ∘ V.project ∘ p)) :
    Controls U (fderiv ℝ V.project ∘ p) (fun _ => ContinuousLinearMap.id ℝ _) := by
  let x := V.embed ∘ p
  have hx : Tendsto x l P.box.ranges := (ZeroGraph.goes V.C).comp hp
  have hw : U.Visible (P.liftWidth ∘ x) :=
    hv.factor (Floor.moderate_const V.ε) ((hp.eventually V.same).mono fun _ h => h.self_of_nhds)
  have ha := P.controls hg hx hw
  let J := fderiv ℝ V.project ∘ p
  have hu : U.Moderate (fun i => V.ε⁻¹ • fderiv ℝ F (V.project (p i))) :=
    (Floor.moderate_const V.ε⁻¹).product (hf.moderate (V.goes.comp hp))
      (Eventually.of_forall fun _ => (norm_smul _ _).le)
  have hb : Controls U J (fderiv ℝ V.embed ∘ p) := by
    apply ha.recover
    exact ((Controls.refl J).pair ((Controls.refl J).post hu)).congr .rfl
      ((hp.eventually (V.jacobian hf)).mono fun _ h => h.symm)
  exact hb.trans (ZeroGraph.controls V.C hp)
theorem inverse_bound (hg : G.Tame) (hf : BoundedSlope B.ranges F) (U : HitFloor)
    (hv : U.Visible (G.chart.values F)) :
    Controls (U.pull P.inc.tendsto_atTop) (fderiv ℝ V.change.map ∘ (P.axis A).rest.atHit)
      (fun _ => ContinuousLinearMap.id ℝ _) :=
  V.controls hg hf (P.axis A).rest.hits
    ((hv.pull P.inc.tendsto_atTop).congr (V.hit.mono fun _ h => congrArg F h.symm))
end Hilbert16.Insertion.GraphSolution
end
end -- module Hilbert16.Insertion.SimpleJacobian
section -- module Hilbert16.Insertion.SolveSlope
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
namespace BoundedSlope
variable {l : Filter V} {f g : V → E}
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem sub (h : BoundedSlope l f) (k : BoundedSlope l g) : BoundedSlope l (f-g) :=
  (h.pair k).map (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem germ (h : BoundedSlope l f) (he : ∀ᶠ p in l, g =ᶠ[𝓝 p] f) : BoundedSlope l g := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨(he.and h.diff).mono (fun _ hx => hx.2.congr_of_eventuallyEq hx.1),C,hC,?_⟩
  filter_upwards [he,hb] with z he hb
  rwa [he.fderiv_eq]
theorem coordinate {u : V × E → E} {x : E} (C : Coordinate l u x)
    (h : BoundedSlope (l ×ˢ 𝓝 x) u) : BoundedSlope (l ×ˢ 𝓝 0) C.restore := by
  let s := ContinuousLinearMap.fst ℝ (V × E) E
  let t := ContinuousLinearMap.snd ℝ (V × E) E
  let w := (ContinuousLinearMap.snd ℝ V E).comp s
  let a := ((ContinuousLinearMap.fst ℝ V E).comp s).prod t
  have ha : Tendsto a ((l ×ˢ 𝓝 (0:E)) ×ˢ 𝓝 x) (l ×ˢ 𝓝 x) :=
    (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
  have ht : BoundedSlope ((l ×ˢ 𝓝 (0:E)) ×ˢ 𝓝 x) (target u) := (h.comp (linear a) ha).sub (linear w)
  exact (linear (ContinuousLinearMap.fst ℝ V E)).pair (bounded_root C.box C.large C.limit ht)
theorem centre {u : V × E → E} {x : E} (C : Coordinate l u x)
    (h : BoundedSlope (l ×ˢ 𝓝 x) u) : BoundedSlope l C.centre :=
  (coordinate C h).comp (linear (ContinuousLinearMap.inl ℝ V E)) (tendsto_id.prodMk tendsto_const_nhds)
theorem axis {B : Box} (A : B.Axis) : BoundedSlope (A.rest.ranges ×ˢ 𝓝 A.t) A.put :=
  ⟨Eventually.of_forall fun z => (A.has_put z).differentiableAt,‖A.turn‖,norm_nonneg _,
    Eventually.of_forall fun z => by rw [(A.has_put z).fderiv]⟩
end BoundedSlope
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {L : HitFloor} {P : GraphLift G (Reexpansion.clock L)} {A : B.Axis} {F : B.Scalar}
theorem ZeroGraph.slope (C : A.Simple F) (h : BoundedSlope B.ranges F) :
    BoundedSlope A.rest.ranges (ZeroGraph.embed C) :=
  (BoundedSlope.axis A).comp (BoundedSlope.centre C (h.comp (BoundedSlope.axis A) A.put_limit))
    (tendsto_id.prodMk (C.limit.comp (tendsto_id.prodMk tendsto_const_nhds)))
theorem GraphLift.target_slope (P : GraphLift G (Reexpansion.clock L)) (hg : G.Tame) (hf : BoundedSlope B.ranges F)
    (ε : ℝ) : BoundedSlope P.box.ranges (P.variableTarget F ε) := by
  have ht := (P.slope hg (Reexpansion.time L)).norm
  rw [norm_zero] at ht
  have hw : BoundedSlope P.box.ranges P.liftWidth :=
    ⟨P.smooth_width.mono (fun _ h => h.differentiableAt),1,zero_le_one,ht.eventually (eventually_le_nhds zero_lt_one)⟩
  exact (hf.comp (BoundedSlope.linear P.old) P.goes).sub (hw.map (ContinuousLinearMap.mul ℝ ℝ ε))
namespace GraphSolution
variable (W : GraphSolution P A F) (hg : G.Tame) (hf : BoundedSlope B.ranges F)
include hg hf
theorem forward : BoundedSlope (P.axis A).rest.ranges W.project :=
  (ZeroGraph.slope W.C (P.target_slope hg hf _)).map P.old
theorem tame : W.H.Tame := by
  have he := ZeroGraph.slope W.C (P.target_slope hg hf _)
  have hu := ((P.tame hg).push.comp he (ZeroGraph.goes W.C)).germ W.nearby
  exact hu.map (ContinuousLinearMap.snd ℝ _ _)
end GraphSolution
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.SolveSlope
section -- module Hilbert16.Insertion.Records
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box
variable {B D E : Box} {L : HitFloor}
public structure Conditioned (R : B.Change D) (L : HitFloor) : Prop where
  rank_eq : rank D = rank B
  goes : Tendsto R.map D.ranges B.ranges
  free : ∃ A : D.X →L[ℝ] B.X, ∀ z, (R.map z).1 = A z.1
  analytic : ∀ᶠ z in D.ranges, AnalyticAt ℝ R.map z
  forward : BoundedSlope D.ranges R.map
  inverse : Controls (L.pull R.inc.tendsto_atTop) (fderiv ℝ R.map ∘ D.atHit) (fun _ => ContinuousLinearMap.id ℝ _)
namespace Conditioned
variable {R : B.Change D} {S : D.Change E}
theorem subseq (B : Box) (σ : ℕ → ℕ) (hs : StrictMono σ) (L : HitFloor) :
    Conditioned (Change.subseq B σ hs) L := by
  let I := ContinuousLinearMap.id ℝ (B.X × B.Y)
  refine ⟨rfl,tendsto_id,⟨ContinuousLinearMap.id ℝ _,fun _ => rfl⟩,Eventually.of_forall fun _ => analyticAt_id,
    BoundedSlope.linear I,?_⟩
  refine (Controls.refl (fun _ : ℕ => I)).congr ?_ .rfl
  exact Eventually.of_forall fun _ => (hasFDerivAt_id _).fderiv.symm
theorem compose (h : Conditioned R L) (k : Conditioned S (L.pull R.inc.tendsto_atTop)) :
    Conditioned (R.compose S) L := by
  obtain ⟨r,hr⟩ := h.free
  obtain ⟨s,hs⟩ := k.free
  refine ⟨k.rank_eq.trans h.rank_eq,h.goes.comp k.goes,⟨r.comp s,?_⟩,?_,h.forward.comp k.forward k.goes,?_⟩
  · exact fun z => (hr _).trans (congrArg r (hs z))
  · filter_upwards [k.goes.eventually h.analytic,k.analytic] with z ha hb
    exact ha.comp hb
  let J := fderiv ℝ S.map ∘ E.atHit
  have he := (h.inverse.pull S.inc.tendsto_atTop).pre J
  refine (he.trans k.inverse).congr ?_ .rfl
  filter_upwards [S.hit,E.hits.eventually k.analytic,(k.goes.comp E.hits).eventually h.analytic] with i hi hc ha
  change (fderiv ℝ R.map (D.atHit (S.σ i))).comp (J i) = fderiv ℝ (R.map ∘ S.map) (E.atHit i)
  rw [← hi]
  change AnalyticAt ℝ R.map (S.map (E.atHit i)) at ha
  exact (ha.differentiableAt.hasFDerivAt.comp _ hc.differentiableAt.hasFDerivAt).fderiv.symm
public def records : Elimination.Records where
  holds _ _ := Conditioned
  sub B := subseq B.box
  compose _ _ _ _ _ _ := compose
theorem regular (h : Conditioned R L) : ∀ᶠ i in atTop, Bijective (fderiv ℝ R.map (D.atHit i)) := by
  filter_upwards [h.inverse.injective] with i hi
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h.rank_eq
    (f := (fderiv ℝ R.map (D.atHit i)).toLinearMap)).mp hi⟩
theorem estimates (h : Conditioned R L) :
    ∃ J : ℕ → (B.X × B.Y) →L[ℝ] D.X × D.Y,
      (L.pull R.inc.tendsto_atTop).Moderate J ∧ ∀ᶠ i in atTop,
        LeftInverse (J i) (fderiv ℝ R.map (D.atHit i)) ∧ RightInverse (J i) (fderiv ℝ R.map (D.atHit i)) := by
  classical
  let f := fderiv ℝ R.map ∘ D.atHit
  let J := fun i => if h : Bijective (f i) then
    (LinearEquiv.ofBijective (f i).toLinearMap h).symm.toContinuousLinearEquiv.toContinuousLinearMap else 0
  have he : ∀ᶠ i in atTop, LeftInverse (J i) (f i) ∧ RightInverse (J i) (f i) := by
    filter_upwards [h.regular] with i hi
    change Bijective (f i) at hi
    simp only [J,dif_pos hi]
    let e := LinearEquiv.ofBijective (f i).toLinearMap hi
    exact ⟨e.symm_apply_apply,e.apply_symm_apply⟩
  exact ⟨J,h.inverse.inverse (he.mono fun _ h => h.2),he⟩
end Conditioned
theorem GraphSolution.valid {α : Type} {M : System α} {G : StateGraph M B} {P : GraphLift G (Reexpansion.clock L)}
    {A : B.Axis} {F : B.Scalar} (V : GraphSolution P A F) (hg : G.Tame) (hf : BoundedSlope B.ranges F) :
    Conditioned.records.Valid G.chart V.H.chart V.change F :=
  ⟨V.compatible,fun U hv => ⟨P.solved_rank A,V.goes,⟨P.fst,fun _ => rfl⟩,V.analytic,
    V.forward hg hf,V.inverse_bound hg hf U hv⟩⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Records
section -- module Hilbert16.Insertion.Square
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Square
open Elimination
variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f : V × ℝ → ℝ} {p : V × ℝ}
theorem first (h : DifferentiableAt ℝ f p) : vertical f 1 p = fderiv ℝ f p (0,1) := by
  simpa only [vertical_zero] using vertical_succ (m := 0) (f := f) (by rw [vertical_zero]; exact h)
theorem square_first (h : AnalyticAt ℝ f p) : vertical (f*f) 1 p = 2 * (f p * vertical f 1 p) := by
  rw [first (h.differentiableAt.mul h.differentiableAt),first h.differentiableAt,
    (h.differentiableAt.hasFDerivAt.mul h.differentiableAt.hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring
theorem square_second (h : AnalyticAt ℝ f p) :
    vertical (f*f) 2 p = 2 * (f p * vertical f 2 p + vertical f 1 p * vertical f 1 p) := by
  have hj := (analytic_vertical h 1).differentiableAt
  have he : vertical (f*f) 1 =ᶠ[𝓝 p] (2:ℝ) • (f * vertical f 1) :=
    h.eventually_analyticAt.mono fun _ h => square_first h
  have hk := ((h.differentiableAt.hasFDerivAt.mul hj.hasFDerivAt).const_smul (2:ℝ)).congr_of_eventuallyEq he
  rw [vertical_succ hk.differentiableAt,vertical_succ hj,hk.fderiv,first h.differentiableAt]
  simp only [smul_apply,add_apply,smul_eq_mul]
variable {B : Box} {A : B.Axis} {F : B.Scalar} {g : B.Y → ℝ} {c : ℝ}
theorem contacts (hl : B.Limits F g) (hz : Tendsto F B.ranges (𝓝 0)) (hc : c ≠ 0)
    (hd : Tendsto (vertical (A.field F) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c)) :
    Nonempty (A.Contacts (F*F) 2) := by
  let f := A.field F
  have ha := A.analytic_field hl
  have h₀ : Tendsto f (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 0) := hz.comp A.put_limit
  have h₂ := A.vertical_limit hl 2
  change Nonempty (Contact A.rest.ranges (f*f) A.t 2)
  refine exists_contact le_rfl (g := 2*(c*c)) (by exact mul_ne_zero two_ne_zero (mul_ne_zero hc hc))
    (ha.mono fun _ h => h.mul h) ?_ ?_
  · have ht := ((h₀.mul h₂).add (hd.mul hd)).const_mul 2
    rw [zero_mul,zero_add] at ht
    exact ht.congr' (ha.mono fun _ h => (square_second h).symm)
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rw [vertical_zero]
    have hh := h₀.mul h₀
    rw [mul_zero] at hh
    exact hh
  have ht := (h₀.mul hd).const_mul 2
  rw [zero_mul,mul_zero] at ht
  exact ht.congr' (ha.mono fun _ h => (square_first h).symm)
end Hilbert16.Insertion.Square
end
end -- module Hilbert16.Insertion.Square
section -- module Hilbert16.Insertion.ZeroCentre
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Square
open Elimination
variable {B : Box} {A : B.Axis} {F : B.Scalar} (S : A.Simple F) (C : A.Contacts (F*F) 2)
theorem agree (ha : ∀ᶠ z in B.ranges, AnalyticAt ℝ F z) :
    StateGraph.embed C =ᶠ[A.rest.nearby] ZeroGraph.embed S := by
  let z := fun p : B.X × A.E => S.box.root (p,0)
  have ht : Tendsto z A.rest.ranges (𝓝 A.t) := S.limit.comp (tendsto_id.prodMk tendsto_const_nhds)
  have hk : ∀ᶠ p in A.rest.ranges, (p,0) ∈ C.chart.U := (tendsto_id.prodMk tendsto_const_nhds) C.chart.large
  refine eventually_bind.mpr ?_
  filter_upwards [hk,ZeroGraph.large S,(ZeroGraph.goes S).eventually ha,
    ht.eventually (Metric.ball_mem_nhds _ C.chart.pos)] with p hp hs ha hz
  let I := fun p : B.X × A.E => (p,(0:ℝ))
  have hI : ContinuousAt I p := continuousAt_id.prodMk continuousAt_const
  have hu : ContinuousAt z p := (S.box.analytic_root _ hs).continuousAt.comp (f := I) hI
  change AnalyticAt ℝ F (A.put (p,z p)) at ha
  have hF : AnalyticAt ℝ (A.field F) (p,z p) := ha.comp (A.analytic _)
  filter_upwards [hI.eventually (C.chart.box.openSet.eventually_mem hp),
    hI.eventually (S.box.openSet.eventually_mem hs),hu.eventually (Metric.isOpen_ball.eventually_mem hz),
    (continuousAt_id.prodMk hu).eventually hF.eventually_analyticAt] with q hq hw hb hf
  have hh : A.field F (q,z q) = 0 := S.apply_restore hw
  have hd : vertical (A.field (F*F)) (2-1) (q,z q) = 0 := by
    change vertical (A.field F * A.field F) 1 (q,z q) = 0
    change AnalyticAt ℝ (A.field F) (q,z q) at hf
    rw [square_first hf,hh,zero_mul,mul_zero]
  exact congrArg A.put (C.chart.recover hq (Metric.ball_subset_closedBall hb) hd)
variable {α : Type} {D : System α} (G : StateGraph D B) (H : StateGraph D A.rest)
theorem free_eq (h : H.push =ᶠ[A.rest.nearby] G.push ∘ ZeroGraph.embed S) : H.free = G.free := by
  obtain ⟨p,hp⟩ := ((A.rest.hits.eventually (eventually_bind.mp h))).exists
  have he : (H.free : B.X → X D.f) =ᶠ[𝓝 (B.x p)] G.free := by
    have ht : ContinuousAt (fun q : B.X => (q,A.y p)) (B.x p) := continuousAt_id.prodMk continuousAt_const
    exact (ht.eventually hp).mono fun z hz => congrArg Prod.fst hz
  apply ContinuousLinearEquiv.ext
  funext x
  have hh : AnalyticOnNhd ℝ H.free univ := fun x _ => H.free.analyticAt x
  exact hh.eqOn_of_preconnected_of_eventuallyEq (fun x _ => G.free.analyticAt x) isPreconnected_univ
    (mem_univ _) he (mem_univ x)
end Hilbert16.Insertion.Square
end
end -- module Hilbert16.Insertion.ZeroCentre
section -- module Hilbert16.Insertion.SignedWidth
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Reexpansion
variable (K : GraphRules)
public structure WidthRules : Prop where
  tame : ∀ {α D B} (G : StateGraph (α := α) D B), K.good G → G.Tame
  slope : ∀ {B F}, K.Signed B F → B.box.BoundedValues F → BoundedSlope B.box.ranges F
  germ : ∀ {B : Chart} {F H}, F ∈ K.algebra B → F =ᶠ[B.box.nearby] H → H ∈ K.algebra B
  insert : ∀ {α D B} (G : StateGraph (α := α) D B), K.good G → ∀ (L : HitFloor) (P : GraphLift G (clock L)),
    K.good P.graph ∧ P.liftWidth ∈ K.algebra P.graph.chart ∧
      ∀ f ∈ K.algebra G.chart, f ∘ P.old ∈ K.algebra P.graph.chart
namespace WidthRules
variable {K} (W : K.WidthRules) {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  (hg : K.good G) {F : B.Scalar} (hf : F ∈ K.algebra G.chart)
  {A : B.Axis} {c : ℝ}
include W hg hf
theorem simple_graph (C : A.Simple F) (hz : Tendsto F B.ranges (𝓝 0))
    (hc : c ≠ 0) (hd : Tendsto (vertical (A.field F) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c)) :
    ∃ H : StateGraph D A.rest, K.good H ∧ H.c = G.c ∧ H.free = G.free ∧
      H.push =ᶠ[A.rest.nearby] G.push ∘ ZeroGraph.embed C ∧
      ∀ f ∈ K.algebra G.chart, f ∘ ZeroGraph.embed C ∈ K.algebra H.chart := by
  obtain ⟨g,_,hl⟩ := (Signed.intro G hg hf).differentiated.bounded (Box.bounded_of_limit hz)
  obtain ⟨T⟩ := Square.contacts hl hz hc hd
  obtain ⟨H,hh,hhc,hen,hpull⟩ := K.lower G hg ((K.algebra _).mul_mem hf hf) T
  have he := Square.agree C T hl.analytic
  have hu := hen.trans (he.fun_comp G.push)
  exact ⟨H,hh,hhc,Square.free_eq C G H hu,hu,fun f h => W.germ (hpull f h) (he.fun_comp f)⟩
theorem target {L : HitFloor} (P : GraphLift G (clock L)) (ε : ℝ) :
    P.variableTarget F ε ∈ K.algebra P.graph.chart := by
  obtain ⟨hu,hw,ht⟩ := W.insert G hg L P
  have he := K.ordinary P.graph hu (g := fun _ => ε) analyticAt_const
  exact (K.algebra _).sub_mem (ht _ hf) ((K.algebra _).mul_mem he hw)
end WidthRules
end Hilbert16.Insertion.GraphRules
end
end -- module Hilbert16.Insertion.SignedWidth
section -- module Hilbert16.Insertion.SimpleRoot
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.ZeroGraph
open Elimination Box
variable {B : Box} {A : B.Axis} {F : B.Scalar} (C : A.Simple F)
public abbrev central : A.rest.Scalar := fun z => C.box.root (z,0)
theorem root {c : ℝ} (hz : Tendsto F B.ranges (𝓝 0)) (hc : c ≠ 0)
    (hd : Tendsto (vertical (A.field F) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c)) :
    A.RootGraph F (central C) :=
  ⟨C.limit.comp (tendsto_id.prodMk tendsto_const_nhds),
    (large C).mono fun _ hs => (C.box.analytic_root _ hs).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl,
    eventually_bind.mpr (vanishes C),hz,c,hc,A.jets_limit hd⟩
end Hilbert16.Insertion.ZeroGraph
namespace Hilbert16.Insertion.GraphRules
open Elimination Box
variable {α : Type} {M : System α} {B : Box} {A : B.Axis} {F : B.Scalar}
public structure Section (K : GraphRules) (G : StateGraph M B) (H : StateGraph M A.rest) (C : A.Simple F) : Prop where
  solves : A.RootGraph F (ZeroGraph.central C)
  pull : ∀ f ∈ K.algebra G.chart, f ∘ ZeroGraph.embed C ∈ K.algebra H.chart
end Hilbert16.Insertion.GraphRules
end
end -- module Hilbert16.Insertion.SimpleRoot
section -- module Hilbert16.Insertion.SignedSolve
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules.WidthRules
open Elimination Box Reexpansion
variable {K : GraphRules} (W : K.WidthRules) {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  (hg : K.good G) {F : B.Scalar} (hf : F ∈ K.algebra G.chart)
  {A : B.Axis} {c : ℝ} {L : HitFloor} (P : GraphLift G (clock L))
include W hg hf
theorem solution_full (hz : Tendsto F B.ranges (𝓝 0)) (hc : c ≠ 0)
    (hd : Tendsto (vertical (A.field F) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c))
    {ε : ℝ} (hε : ε ≠ 0) (hv : ∀ᶠ i in atTop, F (B.atHit (P.σ i)) = ε * L.r (P.σ i)) :
    ∃ V : GraphSolution P A F, K.good V.H ∧ K.Section P.graph V.H V.C ∧
      K.Pull G.chart V.H.chart V.change := by
  let H := P.axis A
  let Y := P.variableTarget F ε
  have ha := K.analytic G hg hf
  have hG := W.tame G hg
  have hY : Tendsto Y P.box.ranges (𝓝 0) := by
    have he := (hz.comp P.goes).sub ((P.width_small (time L)).const_mul ε)
    rw [mul_zero,sub_zero] at he
    exact he
  have hZ : Tendsto (vertical (H.field Y) 1) (H.rest.ranges ×ˢ 𝓝 H.t) (𝓝 c) := by
    have ht : Tendsto (fun z : ((P.box.X × H.E) × ℝ) => (P.lower A z.1,z.2))
        (H.rest.ranges ×ˢ 𝓝 H.t) (A.rest.ranges ×ˢ 𝓝 A.t) :=
      ((P.lower_goes A).comp tendsto_fst).prodMk tendsto_snd
    have hu := H.first_small (P.smooth_width.mono fun _ h => h.differentiableAt) (P.slope hG (time L))
    have he := (hd.comp ht).sub (hu.const_mul ε)
    rw [mul_zero,sub_zero] at he
    exact he.congr' ((P.target_first A ha ε).mono fun _ he => he.symm)
  obtain ⟨C⟩ := P.regular_target A hG ε hc ha hd (hz.comp A.put_limit)
  obtain ⟨he,_,hr⟩ := W.insert G hg L P
  have hnz := hc
  obtain ⟨J,hJ,hc,hx,hh,hp⟩ := W.simple_graph he (W.target hg hf P ε) C hY hc hZ
  have hj : ∀ᶠ i in atTop, Y (P.box.atHit i) = 0 := by
    filter_upwards [P.insert.hit,hv] with i hi he
    exact sub_eq_zero.mpr ((congrArg F hi.1).trans (he.trans (congrArg (ε * ·) hi.2.symm)))
  let V : GraphSolution P A F := ⟨ε,hε,hj,C,J,hc,hx,eventually_bind.mp hh⟩
  exact ⟨V,hJ,⟨ZeroGraph.root C hY hnz hZ,hp⟩,
    fun {_} hk => Signed.intro J hJ (hp _ (hr _ hk.mem))⟩
theorem solution (hz : Tendsto F B.ranges (𝓝 0)) (hc : c ≠ 0)
    (hd : Tendsto (vertical (A.field F) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c))
    {ε : ℝ} (hε : ε ≠ 0) (hv : ∀ᶠ i in atTop, F (B.atHit (P.σ i)) = ε * L.r (P.σ i)) :
    ∃ V : GraphSolution P A F, K.good V.H ∧ K.Pull G.chart V.H.chart V.change := by
  obtain ⟨V,hJ,_,ht⟩ := W.solution_full hg hf P hz hc hd hε hv
  exact ⟨V,hJ,ht⟩
omit hg hf in
theorem simple (B : Chart) (F : B.Scalar) (h : (K.language Conditioned.records).normal B F) (A : B.box.Axis)
    (ht : ∃ g, B.box.Limits F g ∧ A.Order g 1) (hn : ∀ᶠ i in atTop, B.values F i ≠ 0)
    (hz : Tendsto (B.values F) atTop (𝓝 0)) :
    ∃ C : A.Simple F, Nonempty ((K.language Conditioned.records).SimpleLift C) := by
  cases h with
  | @intro α D B G hg F hf =>
    obtain ⟨g,hl,ho⟩ := ht
    have hv : Tendsto F G.chart.box.ranges (𝓝 0) := by
      have he := tendsto_nhds_unique (hl.values.comp G.chart.box.hits) hz
      exact he ▸ hl.values
    let L : HitFloor := ⟨fun i => |G.chart.values F i|,hn.mono fun _ hi => abs_pos.mpr hi,by simpa using hz.abs⟩
    obtain ⟨P,ε,hε,hs⟩ := G.select (G.chart.values F) L .rfl
    obtain ⟨V,_,hk⟩ := W.solution hg hf P hv (ho.data hl).1 (A.vertical_limit hl 1) hε hs
    have hV := V.valid (W.tame G hg) (W.slope (Signed.intro G hg hf) (Box.bounded_of_limit hv))
    obtain ⟨C⟩ := ho.simple hl
    exact ⟨C,⟨V.simpleLift C _ (fun U hu => ⟨hV.2 U hu,hk⟩)⟩⟩
end Hilbert16.Insertion.GraphRules.WidthRules
end
end -- module Hilbert16.Insertion.SignedSolve
section -- module Hilbert16.Flags.RegularWidth
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}
theorem GraphLift.graph_regular {w : ℕ → ℝ} (P : GraphLift G w) (h : G.Regular) : P.graph.Regular := by
  have hs := P.regular_state h
  refine ⟨StateGraph.differential_of_state (fun i _ => hs.map (P.E.bg_analytic i)) ?_,hs⟩
  intro i _
  let A := (P.E.affine_bg i).choose.comp P.T.add.fill
  let L := A.comp (ContinuousLinearMap.inl ℝ _ _)
  let M := A.comp (ContinuousLinearMap.inr ℝ _ _)
  let c := (P.E.affine_bg i).choose_spec.choose
  have hl := P.pull_derivatives ((h.2.map L.analyticAt).regular.derivatives h.1)
  have hm : AnalyticAt ℝ (fun y : P.box.Y => M y.2 + c) P.box.b :=
    ((M.analyticAt _).comp analyticAt_snd).add analyticAt_const
  refine (hl.add (Scales.Derivatives.ordinary P.graph.W hm)).congr (.of_forall fun z => ?_)
  change A (G.state (P.old z),0) + (A (0,z.2.2) + c) = A (G.state (P.old z),z.2.2) + c
  rw [← add_assoc,← map_add]
  simp
theorem regular_widthRules : regularRules.WidthRules where
  tame _ h := StateGraph.Regular.tame h
  slope := by
    intro B F h hb
    cases h with
    | intro G hg hf =>
      exact (StateGraph.Regular.tame hg).read (Scales.Regular.read hf G.scales_analytic hb)
  germ := fun h he => Scales.Regular.congr h he
  insert G h L P := ⟨P.graph_regular h,P.regular_width h,fun _ hf =>
    P.regular_pull.regular G.scales_analytic P.graph.scales_analytic hf⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Flags.RegularWidth
section -- module Hilbert16.Insertion.TransverseSolve
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Reexpansion
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
public abbrev pivot (_C : A.Contacts F m) := Scales.jet F (m-1) A.dir
theorem read_pivot (i : ℕ) : pivot C (B.atHit i) = A.w F m i := by
  have he : A.put (A.rest.atHit i,A.z i) = B.atHit i := Prod.ext rfl (A.read_coords _)
  rw [← he]
  exact congrFun (A.jets _) _
namespace GraphRules.WidthRules
variable {K : GraphRules} (W : K.WidthRules) {α : Type} {D : System α} {G : StateGraph D B}
  (hg : K.good G) (hf : F ∈ K.algebra G.chart)
include W hg hf
theorem promote {L : HitFloor} (hL : L.r =ᶠ[atTop] fun i => |A.w F m i|) :
    ∃ (P : GraphLift G (clock L)) (V : GraphSolution P A (pivot C)), K.good V.H ∧
      (K.records Conditioned.records).Valid G.chart V.H.chart V.change (pivot C) := by
  have ht := A.root_contact C
  obtain ⟨c,hc,hd⟩ := ht.simple
  have hd' := hd.comp A.put_limit
  rw [A.jets] at hd'
  have hp := K.jet G hg hf (m-1) A.dir
  have hl : L.r =ᶠ[atTop] fun i => |pivot C (B.atHit i)| := hL.mono fun i hi => hi.trans (congrArg abs (read_pivot C i).symm)
  obtain ⟨P,ε,hε,hs⟩ := G.select (pivot C ∘ B.atHit) L hl
  obtain ⟨V,hg',hk⟩ := W.solution hg hp P ht.base hc hd' hε hs
  have hv := V.valid (W.tame G hg) (W.slope (Signed.intro G hg hp) (Box.bounded_of_limit ht.base))
  exact ⟨P,V,hg',hv.1,fun U hu => ⟨hv.2 U hu,hk⟩⟩
end GraphRules.WidthRules
namespace GraphSolution
variable {α : Type} {D : System α} {G : StateGraph D B} {L : HitFloor} {P : GraphLift G (clock L)}
  (V : GraphSolution P A (pivot C))
theorem height_nz (z) : V.height z ≠ 0 := mul_ne_zero V.sign (Real.exp_ne_zero _)
theorem point : ∀ᶠ z in (P.axis A).rest.ranges, ∀ᶠ y in 𝓝 z,
    A.put (C.chart.restore (V.input y)) = V.project y := by
  have he : A.field (pivot C) = vertical (A.field F) (m-1) := A.jets _
  let Z := fun z => V.C.box.root (z,0)
  have ht : Tendsto Z (P.axis A).rest.ranges (𝓝 A.t) := V.C.limit.comp (tendsto_id.prodMk tendsto_const_nhds)
  have ha : ∀ᶠ z in (P.axis A).rest.ranges, ContinuousAt V.input z := by
    filter_upwards [ZeroGraph.analytic V.C,(ZeroGraph.goes V.C).eventually P.smooth_width] with z h h'
    exact (P.lower A).continuous.continuousAt.prodMk (continuousAt_const.mul (h'.continuousAt.comp h.continuousAt))
  filter_upwards [V.large.eventually C.chart.large,ha,ht.eventually (Metric.ball_mem_nhds _ C.chart.pos),
    V.same,ZeroGraph.large V.C] with z hz ha ht heq hV
  have hu : ContinuousAt Z z := (V.C.box.analytic_root _ hV).continuousAt.comp
    (f := fun u => (u,0)) (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [ha.eventually (C.chart.box.openSet.eventually_mem hz),
    hu.eventually (Metric.isOpen_ball.eventually_mem ht),heq] with y hy hb heq
  have hh : vertical (A.field F) (m-1) (P.lower A y,Z y) = V.height y := by rw [← he]; exact heq
  exact congrArg A.put (C.chart.recover hy (Metric.ball_subset_closedBall hb) hh)
end GraphSolution
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.TransverseSolve
section -- module Hilbert16.Insertion.PivotLift
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.GraphSolution
open Elimination Box Reexpansion
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
  {α : Type} {D : System α} {G : StateGraph D B} {L : HitFloor} {P : GraphLift G (clock L)}
  (V : GraphSolution P A (pivot C))
theorem input_hit : ∀ᶠ i in atTop,
    V.input ((P.axis A).rest.atHit i) = (A.rest.atHit (P.σ i),A.w F m (P.σ i)) := by
  filter_upwards [V.hit,(P.axis A).rest.hits.eventually V.same] with i hi hv
  let z := (P.axis A).rest.atHit i
  have he : A.put (A.rest.atHit (P.σ i),A.z (P.σ i)) = B.atHit (P.σ i) := Prod.ext rfl (A.read_coords _)
  have he' : A.put (P.lower A z,V.C.box.root (z,0)) = A.put (A.rest.atHit (P.σ i),A.z (P.σ i)) :=
    hi.trans he.symm
  have hx := congrArg Prod.fst (A.injective he')
  exact Prod.ext hx (hv.self_of_nhds.symm.trans ((congrArg (pivot C) hi).trans (read_pivot C _)))
public def calibrated : Axis.Calibrated C (P.axis A).rest where
  σ := P.σ
  inc := P.inc
  forward := V.input
  width := V.height
  hit := input_hit C V
  continuous := by
    have hh : ∀ᶠ z in (P.axis A).rest.ranges, ContinuousAt V.input z := by
      filter_upwards [ZeroGraph.analytic V.C,(ZeroGraph.goes V.C).eventually P.smooth_width] with z h h'
      exact (P.lower A).continuous.continuousAt.prodMk (continuousAt_const.mul (h'.continuousAt.comp h.continuousAt))
    exact (P.axis A).rest.hits.eventually hh
  unit := Eventually.of_forall fun _ => Eventually.of_forall fun z => height_nz C V z
  unique := by
    filter_upwards [V.unique,(P.axis A).rest.hits.eventually (point C V)] with i hi he
    filter_upwards [hi,he] with z hz hj hv
    exact hz (hj.symm.trans ((congrArg (A.put ∘ C.chart.restore) hv).trans he.self_of_nhds))
theorem range : (calibrated C V).Range where
  dim := P.rest_dim A
  fixed := Eventually.of_forall fun z => P.fixed z.1
  param := tendsto_snd.comp (tendsto_fst.comp (V.large.comp ((P.axis A).rest.slice_limit _)))
  height := tendsto_snd.comp (V.large.comp ((P.axis A).rest.slice_limit _))
theorem same_change : (range C V).change.map =ᶠ[(P.axis A).rest.nearby] V.change.map :=
  eventually_bind.mpr (point C V)
theorem transverse : Tendsto (fun q => ((calibrated C V).inputs q).2 /
    (calibrated C V).width ((P.axis A).rest.slice q)) (P.axis A).rest.slices (𝓝 1) :=
  tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (div_self (height_nz C V _)).symm)
end Hilbert16.Insertion.GraphSolution
end
end -- module Hilbert16.Insertion.PivotLift
section -- module Hilbert16.Insertion.RecordGerm
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box
variable {B D : Chart} {R S : B.box.Change D.box} {L : HitFloor}
theorem Conditioned.germ {B D : Box} {R S : B.Change D} (h : Conditioned R L)
    (hi : S.σ = R.σ) (hf : ∀ z, (S.map z).1 = (R.map z).1) (he : S.map =ᶠ[D.nearby] R.map) :
    Conditioned S L := by
  have hk : ∀ᶠ q in D.ranges, S.map =ᶠ[𝓝 q] R.map := eventually_bind.mp he
  obtain ⟨A,hA⟩ := h.free
  refine ⟨h.rank_eq,h.goes.congr' (he.symm.filter_mono D.ranges_le_nearby),⟨A,fun z => (hf z).trans (hA z)⟩,
    (h.analytic.and hk).mono fun _ hx => hx.1.congr hx.2.symm,h.forward.germ hk,?_⟩
  have hu : L.pull S.inc.tendsto_atTop = L.pull R.inc.tendsto_atTop := by simp only [Floor.pull,hi]
  rw [hu]
  exact h.inverse.congr ((D.hits.eventually hk).mono fun _ he => he.fderiv_eq.symm) .rfl
theorem compatible_germ (h : B.Compatible D R) (he : S.map =ᶠ[D.box.nearby] R.map) : B.Compatible D S :=
  fun a => (h a).congr (((D.box.slice_limit _).eventually (he.filter_mono D.box.ranges_le_nearby)).mono
    fun _ hh => congrArg (B.W.monomial a) hh.symm)
namespace GraphRules
variable {K : GraphRules}
theorem Signed.germ (h : K.WidthRules) {f g : D.Scalar} (hf : K.Signed D f) (he : f =ᶠ[D.box.nearby] g) :
    K.Signed D g := by
  cases hf with
  | intro G hg hk => exact .intro G hg (h.germ hk he)
theorem WidthRules.valid_germ (W : K.WidthRules) {F : B.Scalar} (h : (K.records Conditioned.records).Valid B D R F)
    (hi : S.σ = R.σ) (hf : ∀ z, (S.map z).1 = (R.map z).1) (he : S.map =ᶠ[D.box.nearby] R.map) :
    (K.records Conditioned.records).Valid B D S F := by
  refine ⟨compatible_germ h.1 he,fun L hv => ?_⟩
  obtain ⟨hu,hs⟩ := h.2 L hv
  exact ⟨Conditioned.germ hu hi hf he,fun {f} hg => Signed.germ W (hs hg) (he.symm.fun_comp f)⟩
end GraphRules
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.RecordGerm
section -- module Hilbert16.Insertion.Promotion
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.GraphSolution
open Elimination Box Reexpansion
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ}
  {α : Type} {D : System α} {G : StateGraph D B} {L : HitFloor} {P : GraphLift G (clock L)}
  {S : Site G.chart F A m} (V : GraphSolution P A (pivot S.C))
public def Dominates : Prop :=
  Tendsto (fun q => S.C.H (P.lower A ((P.axis A).rest.slice q)) / V.height ((P.axis A).rest.slice q)^(2*m.factorial))
    (P.axis A).rest.slices (𝓝 0)
theorem dominant_cost {C : A.Contacts F m} {J : Box} {R : Axis.Calibrated C J}
    (h : R.Range) (hw : Tendsto (fun t => (R.inputs t).2 / R.width (J.slice t)) J.slices (𝓝 1))
    (hm : Tendsto (fun q => C.H (R.inputs q).1 / R.width (J.slice q)^(2*m.factorial)) J.slices (𝓝 0))
    (ht : Tendsto (R.width ∘ J.atHit) atTop (𝓝 0)) {U : HitFloor} (hU : U.Visible (F ∘ B.atHit)) :
    (U.pull R.inc.tendsto_atTop).Visible (R.width ∘ J.atHit) := by
  obtain ⟨c,_,hc⟩ := Axis.Calibrated.stable_dominant h one_ne_zero hw hm
  have hh : Tendsto (R.field ∘ J.atHit) atTop (𝓝 c) := hc.comp (tendsto_id.prodMk J.hy)
  have hv : (U.pull R.inc.tendsto_atTop).Visible (fun i => R.width (J.atHit i)^m) := by
    refine (hU.pull R.inc.tendsto_atTop).factor (Floor.moderate_of_limit hh) ?_
    exact R.atHits.mono fun _ h => h.trans (mul_comm _ _)
  exact hv.of_pow (by have := C.order; omega) ht
theorem height_cost (hm : V.Dominates) {U : HitFloor} (hU : U.Visible (G.chart.values F)) :
    (U.pull P.inc.tendsto_atTop).Visible (pivot S.C ∘ V.project ∘ (P.axis A).rest.atHit) := by
  let J := (P.axis A).rest
  have ht : Tendsto (V.height ∘ J.atHit) atTop (𝓝 0) := tendsto_snd.comp (V.large.comp J.hits)
  have hh : (U.pull P.inc.tendsto_atTop).Visible (V.height ∘ J.atHit) :=
    dominant_cost (range S.C V) (transverse S.C V) hm ht hU
  exact hh.congr ((J.hits.eventually V.same).mono fun _ h => h.self_of_nhds.symm)
variable {K : GraphRules} (W : K.WidthRules) (hg : K.good G) (hf : F ∈ K.algebra G.chart)
include W hg hf in
theorem promotion (hm : V.Dominates) (hp : K.Pull G.chart V.H.chart V.change) :
    Nonempty ((K.language Conditioned.records).Promotion S) := by
  have ha := W.tame G hg
  have hb := W.slope (GraphRules.Signed.intro G hg (K.jet G hg hf (m-1) A.dir))
    (Box.bounded_of_limit (A.root_contact S.C).base)
  have ht : (K.records Conditioned.records).Valid G.chart V.H.chart V.change F := by
    refine ⟨V.compatible,fun U h => ⟨?_,hp⟩⟩
    exact ⟨P.solved_rank A,V.goes,⟨P.fst,fun _ => rfl⟩,V.analytic,V.forward ha hb,
      V.controls ha hb (P.axis A).rest.hits (V.height_cost hm h)⟩
  have hu := W.valid_germ (S := (range S.C V).change) ht rfl (fun _ => rfl) (same_change S.C V)
  exact ⟨⟨V.H.chart,calibrated S.C V,range S.C V,hu,V.monomial,1,one_ne_zero,transverse S.C V,hm⟩⟩
end Hilbert16.Insertion.GraphSolution
end
end -- module Hilbert16.Insertion.Promotion
section -- module Hilbert16.Insertion.Secant
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Insertion
variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {l : Filter V} {f : V × ℝ → ℝ}
theorem secant (ha : ∀ᶠ z in l ×ˢ 𝓝 (0:ℝ), DifferentiableAt ℝ f z)
    (hd : Tendsto (fderiv ℝ f) (l ×ˢ 𝓝 0) (𝓝 0)) :
    Tendsto (fun z => (f z - f (z.1,0)) / z.2) (l ×ˢ 𝓝 0) (𝓝 0) := by
  let K := ContinuousLinearMap.inr ℝ V ℝ
  have hj : Tendsto (fun z => ‖(fderiv ℝ f z).comp K‖) (l ×ˢ 𝓝 0) (𝓝 0) := by
    have he : Continuous (fun a : (V × ℝ) →L[ℝ] ℝ => ‖a.comp K‖) := by fun_prop
    have hh := (he.tendsto 0).comp hd
    simpa only [ContinuousLinearMap.zero_comp,norm_zero,comp_def] using hh
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  obtain ⟨U,hU,S,hS,h⟩ := mem_prod_iff.mp (ha.and (hj.eventually (eventually_le_nhds (half_pos he))))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hS
  filter_upwards [prod_mem_prod hU (ball_mem_nhds 0 hr)] with z hz
  have hv (t) (ht : t ∈ ball (0:ℝ) r) :
      DifferentiableAt ℝ (fun s => f (z.1,s)) t ∧ ‖fderiv ℝ (fun s => f (z.1,s)) t‖ ≤ e/2 := by
    obtain ⟨hk,hm⟩ := h (show (z.1,t) ∈ U ×ˢ S from ⟨hz.1,hb ht⟩)
    have hi := hk.hasFDerivAt.comp t (hasFDerivAt_prodMk_right z.1 t)
    refine ⟨hi.differentiableAt,?_⟩
    exact (congrArg norm hi.fderiv).le.trans hm
  have h₀ := (convex_ball (0:ℝ) r).norm_image_sub_le_of_norm_fderiv_le (fun t ht => (hv t ht).1)
    (fun t ht => (hv t ht).2) (mem_ball_self hr) hz.2
  rw [sub_zero] at h₀
  rw [dist_zero_right,norm_div]
  by_cases hu : z.2 = 0
  · rw [hu,norm_zero,div_zero]; exact he
  exact ((div_le_iff₀ (norm_pos_iff.mpr hu)).mpr h₀).trans_lt (half_lt_self he)
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Secant
section -- module Hilbert16.Insertion.ShiftRoot
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Flags
variable {α : Type} {D : System α} {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ}
  {G : StateGraph D B} {a : Exponent (D.n+1)}
theorem System.monomial_analytic (D : System α) (a : Exponent (D.n+1)) (q : Space D.f) :
    AnalyticAt ℝ (D.W.monomial a) q := by
  have he : D.W.charge a = fun z => ∑ i, ofLex a i * D.node i.rev z := by
    funext z
    simp only [Scales.charge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  have h : AnalyticAt ℝ (D.W.charge a) q := by
    rw [he]
    exact Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul ((D.spec _).1 q)
  exact h.neg.rexp
theorem System.monomial_slope (ha : 0 < a) (c : Y D.f) :
    Tendsto (fderiv ℝ (D.W.monomial a)) (D.box.free ×ˢ 𝓝 c) (𝓝 0) := by
  have hm : D.W.charge a ∈ D.W.forms := D.W.forms.sum_mem fun i _ => D.W.forms.smul_mem _ (D.W.scale_mem i)
  have h := D.damped (p := id) (D.ordered tendsto_id) tendsto_snd hm (D.W.charge_grows ha c) 1
  exact (Vanishes.small (Vanishes.derivative (k := 0) h)).null
theorem StateGraph.monomial_slope (hg : G.Tame) (ha : 0 < a) :
    Tendsto (fderiv ℝ (G.W.monomial a)) B.ranges (𝓝 0) := by
  rw [G.mono]
  exact hg.push.vanish G.goes (Eventually.of_forall fun z => (D.monomial_analytic a z).differentiableAt)
    (System.monomial_slope ha _)
variable (C : A.Contacts F m)
public def realize := A.put ∘ C.chart.restore
theorem realize_limit : Tendsto (realize C) (A.rest.ranges ×ˢ 𝓝 0) B.ranges :=
  A.put_limit.comp (tendsto_fst.prodMk C.chart.limit)
theorem realize_slope (h : BoundedSlope B.ranges (pivot C)) : BoundedSlope (A.rest.ranges ×ˢ 𝓝 0) (realize C) := by
  have hh : BoundedSlope (A.rest.ranges ×ˢ 𝓝 A.t) (vertical (A.field F) (m-1)) := by
    rw [← A.jets]
    exact h.comp (BoundedSlope.axis A) A.put_limit
  exact (BoundedSlope.axis A).comp (BoundedSlope.coordinate C.chart hh) (tendsto_fst.prodMk C.chart.limit)
theorem offset (h : BoundedSlope B.ranges (pivot C)) (hg : G.Tame) (ha : 0 < a) :
    Tendsto (fun z => (G.W.monomial a (realize C z) - G.W.monomial a (StateGraph.embed C z.1))/z.2)
      (A.rest.ranges ×ˢ 𝓝 0) (𝓝 0) := by
  have ha' : ∀ᶠ q in B.ranges, DifferentiableAt ℝ (G.W.monomial a) q := by
    rw [G.mono]
    exact G.smooth.mono fun q h => ((D.monomial_analytic _ _).comp h).differentiableAt
  have hs := realize_slope C h
  refine secant (f := G.W.monomial a ∘ realize C) ?_
    (hs.vanish (realize_limit C) ha' (StateGraph.monomial_slope hg ha))
  filter_upwards [hs.diff,(realize_limit C).eventually ha'] with z hz he
  exact he.comp z hz
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ShiftRoot
section -- module Hilbert16.Insertion.ParameterTarget
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {K : GraphRules}
public def GraphRules.Parameters (K : GraphRules) : Prop :=
  ∀ {α D B} (G : StateGraph (α := α) D B), K.good G → ∀ P : Parameter,
    K.good (P.graph G) ∧ ∀ f ∈ K.algebra G.chart, f ∘ P.old B ∈ K.algebra (P.graph G).chart
theorem GraphRules.weight (hg : K.good G) (a : Exponent (D.n+1)) : G.W.monomial a ∈ K.algebra G.chart := by
  have he : G.W.normalize (-a) 1 = G.W.monomial a := by
    funext z
    simp [Scales.normalize,Scales.monomial,Scales.charge_neg,Real.exp_neg]
  rw [← he]
  exact K.normalize G hg (K.algebra _).one_mem _
namespace Parameter
variable (P : Parameter) (G : StateGraph D B) (a : Exponent (D.n+1))
public def scale := G.W.monomial a ∘ P.old B
public def offset : (P.box B).Scalar := fun q => P.scale G a q * P.value B q
public def target (f : B.Scalar) := f ∘ P.old B - P.offset G a
theorem scale_eq : P.scale G a = (P.graph G).W.monomial a := by
  rw [scale,G.mono,(P.graph G).mono]; rfl
theorem offset_mem (hg : K.good (P.graph G)) : P.offset G a ∈ K.algebra (P.graph G).chart := by
  have he : P.scale G a ∈ K.algebra (P.graph G).chart := by rw [P.scale_eq]; exact K.weight hg a
  have hu := K.ordinary (P.graph G) hg (g := Prod.snd) analyticAt_snd
  exact (K.algebra _).mul_mem he hu
theorem offset_limit (hg : K.good (P.graph G)) (ha : 0 < a) :
    (P.box B).Limits (P.offset G a) (fun _ => 0) := by
  have hh := (GraphRules.Signed.intro (P.graph G) hg (P.offset_mem G a hg)).differentiated
  refine hh.limits analyticAt_const (Eventually.of_forall fun y => ?_)
  have hv : Tendsto (P.value B) (B.free ×ˢ 𝓝 y) (𝓝 y.2) :=
    (continuous_snd.tendsto y).comp tendsto_snd
  have hs := ((P.graph G).W.small ha y).mul hv
  rw [zero_mul,← P.scale_eq] at hs
  exact hs
variable (A : B.Axis) {f : B.Scalar} {c : ℝ}
theorem target_first (hg : K.good (P.graph G)) (ha : 0 < a)
    (hf : ∀ᶠ z in B.ranges, AnalyticAt ℝ f z)
    (hd : Tendsto (vertical (A.field f) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c)) :
    Tendsto (vertical ((P.axis A).field (P.target G a f)) 1)
      ((P.axis A).rest.ranges ×ˢ 𝓝 (P.axis A).t) (𝓝 c) := by
  let H := P.axis A
  have ht : Tendsto (fun z : ((B.X × H.E) × ℝ) => (P.lower A z.1,z.2))
      (H.rest.ranges ×ˢ 𝓝 H.t) (A.rest.ranges ×ˢ 𝓝 A.t) :=
    ((P.lower_goes A).comp tendsto_fst).prodMk tendsto_snd
  have ho := P.offset_limit G a hg ha
  have hu : Tendsto (vertical (H.field (P.offset G a)) 1) (H.rest.ranges ×ˢ 𝓝 H.t) (𝓝 0) := by
    have hh : H.profile (fun _ => 0) = (fun _ => 0) := rfl
    simpa [hh,Elimination.jet] using H.vertical_limit ho 1
  have hh := (hd.comp ht).sub hu
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [H.put_limit.eventually ((P.goes B).eventually hf),H.put_limit.eventually ho.analytic] with z h h'
  have hv := (h.comp ((P.old B).analyticAt _)).differentiableAt
  have hx := h'.differentiableAt
  change vertical (H.field (f ∘ P.old B)) 1 z - vertical (H.field (P.offset G a)) 1 z =
    vertical (H.field (f ∘ P.old B - P.offset G a)) 1 z
  rw [H.first_jet (hv.sub hx),H.first_jet hv,H.first_jet hx,fderiv_sub hv hx]
  rfl
end Parameter
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ParameterTarget
section -- module Hilbert16.Insertion.ParameterSolve
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ}
  (P : Parameter) (G : StateGraph D B) (a : Exponent (D.n+1)) (C : A.Contacts F m)
public structure Solution where
  pos : 0 < a
  eqn : ∀ᶠ i in atTop, P.target G a (pivot C) ((P.box B).atHit i) = 0
  Z : (P.axis A).Simple (P.target G a (pivot C))
  H : StateGraph D (P.axis A).rest
  agrees : H.push =ᶠ[(P.axis A).rest.nearby] (P.graph G).push ∘ ZeroGraph.embed Z
  slope : BoundedSlope (P.box B).ranges (P.target G a (pivot C))
namespace Solution
variable {P G a C} (V : P.Solution G a C)
public abbrev embed := ZeroGraph.embed V.Z
public def project := P.old B ∘ V.embed
public def width := G.W.monomial a ∘ V.project
public def height := P.offset G a ∘ V.embed
public def input := fun z => (P.lower A z,V.height z)
theorem height_eq (z) : V.height z = V.width z * z.2.2 := by
  change V.width z * (0 + z.2.2) = _
  rw [zero_add]
theorem same : ∀ᶠ z in (P.axis A).rest.ranges, pivot C ∘ V.project =ᶠ[𝓝 z] V.height :=
  (ZeroGraph.vanishes V.Z).mono fun _ hz => hz.mono fun _ hh => sub_eq_zero.mp hh
theorem hit : ∀ᶠ i in atTop, V.project ((P.axis A).rest.atHit i) = B.atHit (P.σ i) :=
  (ZeroGraph.anchor V.Z V.eqn).mono fun _ h => congrArg (P.old B) h
theorem mono (b : Exponent (D.n+1)) :
    V.H.W.monomial b =ᶠ[(P.axis A).rest.nearby] G.W.monomial b ∘ V.project := by
  rw [V.H.mono,G.mono]
  exact V.agrees.fun_comp (D.W.monomial b)
theorem goes : Tendsto V.project (P.axis A).rest.ranges B.ranges :=
  (P.goes B).comp (ZeroGraph.goes V.Z)
theorem smooth : ∀ᶠ z in (P.axis A).rest.ranges, AnalyticAt ℝ V.project z :=
  (ZeroGraph.analytic V.Z).mono fun _ h => ((P.old B).analyticAt _).comp h
theorem small : Tendsto V.width (P.axis A).rest.ranges (𝓝 0) := (G.W.small V.pos _).comp V.goes
end Solution
variable {K : GraphRules} (W : K.WidthRules) (U : K.Parameters)
include W U
set_option maxHeartbeats 600000 in
theorem solve_full (hg : K.good G) (hf : F ∈ K.algebra G.chart) (ha : 0 < a)
    (hu : ∀ᶠ i in atTop, P.u i = A.w F m (P.σ i) / G.W.monomial a (B.atHit (P.σ i))) :
    ∃ V : P.Solution G a C, K.good V.H ∧ K.Section (P.graph G) V.H V.Z ∧
      ∀ f ∈ K.algebra G.chart, f ∘ V.project ∈ K.algebra V.H.chart := by
  let H := P.axis A
  let f := pivot C
  let Y := P.target G a f
  obtain ⟨hp,hh⟩ := U G hg P
  have hk := K.jet G hg hf (m-1) A.dir
  have hY : Y ∈ K.algebra (P.graph G).chart := (K.algebra _).sub_mem (hh _ hk) (P.offset_mem G a hp)
  have ht := A.root_contact C
  obtain ⟨c,hc,hd⟩ := ht.simple
  have hd' := hd.comp A.put_limit
  rw [A.jets] at hd'
  have h₁ := P.target_first G a A hp ha (K.analytic G hg hk) hd'
  have h₀ : Tendsto Y (P.box B).ranges (𝓝 0) := by
    have hx := (ht.base.comp (P.goes B)).sub (P.offset_limit G a hp ha).values
    rw [sub_zero] at hx
    exact hx
  have hv : ∀ᶠ z in H.rest.ranges ×ˢ 𝓝 H.t, AnalyticAt ℝ (H.field Y) z :=
    (H.put_limit.eventually (K.analytic _ hp hY)).mono fun z hz => hz.comp (H.analytic z)
  have he : Nonempty (H.Simple Y) := by
    have hx : Tendsto (vertical (H.field Y) 0) (H.rest.ranges ×ˢ 𝓝 H.t) (𝓝 0) := by
      rw [vertical_zero]; exact h₀.comp H.put_limit
    simpa only [vertical_zero,Nat.sub_self] using contact one_pos hc hv h₁ hx
  obtain ⟨Z⟩ := he
  obtain ⟨J,hJ,_,_,hj,hr⟩ := W.simple_graph hp hY Z h₀ hc h₁
  have hy : ∀ᶠ i in atTop, Y ((P.box B).atHit i) = 0 := by
    filter_upwards [hu] with i hi
    change pivot C (B.atHit (P.σ i)) - G.W.monomial a (B.atHit (P.σ i)) * P.u i = 0
    rw [hi,mul_div_cancel₀ _ (G.W.pos _ _).ne',read_pivot,sub_self]
  let V : P.Solution G a C := ⟨ha,hy,Z,J,hj,W.slope (.intro _ hp hY) (Box.bounded_of_limit h₀)⟩
  exact ⟨V,hJ,⟨ZeroGraph.root Z h₀ hc h₁,hr⟩,fun _ hs => hr _ (hh _ hs)⟩
theorem solve (hg : K.good G) (hf : F ∈ K.algebra G.chart) (ha : 0 < a)
    (hu : ∀ᶠ i in atTop, P.u i = A.w F m (P.σ i) / G.W.monomial a (B.atHit (P.σ i))) :
    ∃ V : P.Solution G a C, K.good V.H ∧ ∀ f ∈ K.algebra G.chart, f ∘ V.project ∈ K.algebra V.H.chart := by
  obtain ⟨V,hJ,_,ht⟩ := P.solve_full G a C W U hg hf ha hu
  exact ⟨V,hJ,ht⟩
end Hilbert16.Insertion.Parameter
end
end -- module Hilbert16.Insertion.ParameterSolve
section -- module Hilbert16.Insertion.ParameterLift
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter.Solution
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
  {P : Parameter} (V : Parameter.Solution P G a C)
theorem positive (z) : 0 < V.width z := G.W.pos a _
theorem height_limit : Tendsto V.height (P.axis A).rest.ranges (𝓝 0) := by
  have hh := V.small.mul ((continuous_snd.tendsto (P.axis A).rest.b).comp tendsto_snd)
  rw [zero_mul] at hh
  exact hh.congr' (Eventually.of_forall fun z => (V.height_eq z).symm)
theorem large : Tendsto V.input (P.axis A).rest.ranges (A.rest.ranges ×ˢ 𝓝 0) :=
  (P.lower_goes A).prodMk V.height_limit
theorem cont : ∀ᶠ z in (P.axis A).rest.ranges, ContinuousAt V.input z := by
  have hm : ∀ᶠ z in B.ranges, ContinuousAt (G.W.monomial a) z := by
    rw [G.mono]
    exact G.smooth.mono fun _ h => ((D.monomial_analytic a _).comp h).continuousAt
  filter_upwards [V.smooth,V.goes.eventually hm] with z h h'
  have hh : V.height = fun y => V.width y * y.2.2 := funext V.height_eq
  unfold input
  rw [hh]
  exact (P.lower A).continuous.continuousAt.prodMk ((h'.comp h.continuousAt).mul continuousAt_snd.snd)
theorem unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 ((P.axis A).rest.atHit i),
    V.project z = V.project ((P.axis A).rest.atHit i) → z = (P.axis A).rest.atHit i := by
  filter_upwards [(P.axis A).rest.hits.eventually V.same] with i hv
  filter_upwards [hv] with z hz he
  let t := (P.axis A).rest.atHit i
  have hw : V.height z = V.height t := hz.symm.trans ((congrArg (pivot C) he).trans hv.self_of_nhds)
  have hu : V.width z = V.width t := congrArg (G.W.monomial a) he
  rw [V.height_eq,V.height_eq,hu] at hw
  have hr := mul_left_cancel₀ (V.positive t).ne' hw
  have he' : A.put (P.lower A z,V.Z.box.root (z,0)) = A.put (P.lower A t,V.Z.box.root (t,0)) := he
  have hj := congrArg Prod.fst (A.injective he')
  have h₁ := congrArg Prod.fst hj
  have h₂ := congrArg Prod.snd hj
  exact Prod.ext h₁ (Prod.ext h₂ hr)
theorem point : ∀ᶠ z in (P.axis A).rest.ranges, ∀ᶠ y in 𝓝 z,
    A.put (C.chart.restore (V.input y)) = V.project y := by
  have he : A.field (pivot C) = vertical (A.field F) (m-1) := A.jets _
  let Z := fun z => V.Z.box.root (z,0)
  have ht : Tendsto Z (P.axis A).rest.ranges (𝓝 A.t) := V.Z.limit.comp (tendsto_id.prodMk tendsto_const_nhds)
  have ha := V.cont
  filter_upwards [V.large.eventually C.chart.large,ha,ht.eventually (Metric.ball_mem_nhds _ C.chart.pos),
    V.same,ZeroGraph.large V.Z] with z hz ha ht heq hV
  have hu : ContinuousAt Z z := (V.Z.box.analytic_root _ hV).continuousAt.comp
    (f := fun u => (u,0)) (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [ha.eventually (C.chart.box.openSet.eventually_mem hz),
    hu.eventually (Metric.isOpen_ball.eventually_mem ht),heq] with y hy hb heq
  have hh : vertical (A.field F) (m-1) (P.lower A y,Z y) = V.height y := by rw [← he]; exact heq
  exact congrArg A.put (C.chart.recover hy (Metric.ball_subset_closedBall hb) hh)
theorem input_hit : ∀ᶠ i in atTop,
    V.input ((P.axis A).rest.atHit i) = (A.rest.atHit (P.σ i),A.w F m (P.σ i)) := by
  filter_upwards [V.hit,(P.axis A).rest.hits.eventually V.same] with i hi hv
  let z := (P.axis A).rest.atHit i
  have he : A.put (A.rest.atHit (P.σ i),A.z (P.σ i)) = B.atHit (P.σ i) := Prod.ext rfl (A.read_coords _)
  have he' : A.put (P.lower A z,V.Z.box.root (z,0)) = A.put (A.rest.atHit (P.σ i),A.z (P.σ i)) :=
    hi.trans he.symm
  have hx := congrArg Prod.fst (A.injective he')
  exact Prod.ext hx (hv.self_of_nhds.symm.trans ((congrArg (pivot C) hi).trans (read_pivot C _)))
public def calibrated : Axis.Calibrated C (P.axis A).rest where
  σ := P.σ
  inc := P.inc
  forward := V.input
  width := V.width
  hit := V.input_hit
  continuous := (P.axis A).rest.hits.eventually V.cont
  unit := Eventually.of_forall fun _ => Eventually.of_forall fun z => (V.positive z).ne'
  unique := by
    filter_upwards [V.unique,(P.axis A).rest.hits.eventually V.point] with i hi he
    filter_upwards [hi,he] with z hz hj hv
    exact hz (hj.symm.trans ((congrArg (A.put ∘ C.chart.restore) hv).trans he.self_of_nhds))
theorem range : V.calibrated.Range where
  dim := (P.dim A).le
  fixed := Eventually.of_forall fun _ => rfl
  param := tendsto_snd.comp (tendsto_fst.comp (V.large.comp ((P.axis A).rest.slice_limit _)))
  height := tendsto_snd.comp (V.large.comp ((P.axis A).rest.slice_limit _))
theorem germ : V.calibrated.project =ᶠ[(P.axis A).rest.nearby] V.project := eventually_bind.mpr V.point
end Hilbert16.Insertion.Parameter.Solution
end
end -- module Hilbert16.Insertion.ParameterLift
section -- module Hilbert16.Insertion.RecoveryCost
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Floor
variable {ι : Type} {l : Filter ι} {L : Floor l}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ι → E}
  {f g : E → ℝ}
theorem Moderate.scalar {u : ι → ℝ} {v : ι → E} (h : L.Moderate u) (k : L.Moderate v) :
    L.Moderate (fun i => u i • v i) :=
  h.product k (Eventually.of_forall fun _ => (norm_smul _ _).le)
theorem quotient_derivative (hu : L.Moderate (f ∘ p)) (hv : L.Visible (g ∘ p))
    (hf : L.Moderate (fderiv ℝ f ∘ p)) (hg : L.Moderate (fderiv ℝ g ∘ p))
    (ha : ∀ᶠ i in l, DifferentiableAt ℝ f (p i) ∧ DifferentiableAt ℝ g (p i) ∧ g (p i) ≠ 0) :
    L.Moderate (fderiv ℝ (f / g) ∘ p) := by
  have hi := hv.inverse
  have hm := hi.mul hi
  have ht := (hu.scalar (hm.neg.scalar hg)).add (hi.scalar hf)
  refine ht.congr ?_
  filter_upwards [ha] with i h
  have hh := (hasDerivAt_inv h.2.2).comp_hasFDerivAt (p i) h.2.1.hasFDerivAt
  have he := (h.1.hasFDerivAt.mul hh).fderiv
  rw [div_eq_mul_inv,show g⁻¹ = (fun y => y⁻¹) ∘ g from rfl]
  simpa only [comp_apply,← pow_two,inv_pow] using he.symm
end Hilbert16.Elimination.Floor
end
end -- module Hilbert16.Insertion.RecoveryCost
section -- module Hilbert16.Insertion.ParameterInverse
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter.Solution
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
  {P : Parameter} (V : Parameter.Solution P G a C)
public def back (_V : P.Solution G a C) (q : B.X × B.Y) : (P.axis A).rest.X × (P.axis A).rest.Y :=
  (q.1,(A.coords q.2).1,pivot C q / G.W.monomial a q)
theorem recover : ∀ᶠ z in (P.axis A).rest.ranges, V.back ∘ V.project =ᶠ[𝓝 z] id := by
  filter_upwards [V.same] with z hz
  filter_upwards [hz] with y hy
  have hu : pivot C (V.project y) / V.width y = y.2.2 := by
    rw [show pivot C (V.project y) = _ from hy,V.height_eq,mul_div_cancel_left₀ _ (V.positive y).ne']
  have hv : (A.coords (V.project y).2).1 = y.2.1 := by
    change (A.coords (A.read (y.2.1,_))).1 = _
    rw [A.coords_read]
  exact Prod.ext rfl (Prod.ext hv hu)
theorem back_jet {q : B.X × B.Y} (h : DifferentiableAt ℝ (pivot C / G.W.monomial a) q) :
    HasFDerivAt V.back ((ContinuousLinearMap.fst ℝ B.X B.Y).prod
      (((ContinuousLinearMap.fst ℝ A.E ℝ).comp (A.e.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ B.X B.Y))).prod (fderiv ℝ (pivot C / G.W.monomial a) q))) q := by
  have ht := (ContinuousLinearMap.snd ℝ B.X B.Y).hasFDerivAt (x := q)
  have hu := A.e.symm.hasFDerivAt.comp q (ht.sub_const A.origin)
  exact (ContinuousLinearMap.fst ℝ B.X B.Y).hasFDerivAt.prodMk (hu.fst.prodMk h.hasFDerivAt)
private theorem pair {L : HitFloor} {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J] (k : B.X × B.Y →L[ℝ] E)
    {j : ℕ → B.X × B.Y →L[ℝ] J} (hj : L.Moderate j) : L.Moderate (fun i => k.prod (j i)) :=
  ((Floor.moderate_const k).prodMk hj).of_le (Eventually.of_forall fun _ => by rw [ContinuousLinearMap.opNorm_prod])
set_option maxHeartbeats 400000 in
theorem back_cost (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) {L : HitFloor}
    {p : ℕ → B.X × B.Y} (hp : Tendsto p atTop B.ranges) (hv : L.Visible (G.W.monomial a ∘ p)) :
    L.Moderate (fderiv ℝ V.back ∘ p) ∧ ∀ᶠ i in atTop, DifferentiableAt ℝ V.back (p i) := by
  have ha : ∀ᶠ i in atTop, DifferentiableAt ℝ (pivot C) (p i) ∧
      DifferentiableAt ℝ (G.W.monomial a) (p i) ∧ G.W.monomial a (p i) ≠ 0 := by
    filter_upwards [hp.eventually hf.diff,hp.eventually G.smooth] with i hi hu
    refine ⟨hi,?_,(G.W.pos _ _).ne'⟩
    rw [G.mono]
    exact ((D.monomial_analytic _ _).comp hu).differentiableAt
  have hd : L.Moderate (fderiv ℝ (pivot C / G.W.monomial a) ∘ p) :=
     Floor.quotient_derivative (Floor.moderate_of_limit ((A.root_contact C).base.comp hp))
    (show L.Visible (G.W.monomial a ∘ p) from hv) (hf.moderate hp)
    (Floor.moderate_of_limit ((StateGraph.monomial_slope hg V.pos).comp hp)) ha
  have hi : ∀ᶠ i in atTop, DifferentiableAt ℝ (pivot C / G.W.monomial a) (p i) := by
    filter_upwards [ha] with i hi
    rw [div_eq_mul_inv]
    exact hi.1.mul (hi.2.1.inv hi.2.2)
  have hb := hi.mono fun _ h => V.back_jet h
  let k := (ContinuousLinearMap.fst ℝ A.E ℝ).comp (A.e.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.snd ℝ B.X B.Y))
  let j := fderiv ℝ (pivot C / G.W.monomial a) ∘ p
  let s := fun i => k.prod (j i)
  let t := fun i => (ContinuousLinearMap.fst ℝ B.X B.Y).prod (s i)
  have hs : L.Moderate s := pair (B := B) (L := L) k (j := j) hd
  have ht : L.Moderate t := pair (B := B) (L := L) (ContinuousLinearMap.fst ℝ B.X B.Y) (j := s) hs
  have heq : t =ᶠ[atTop] fderiv ℝ V.back ∘ p := hb.mono fun _ hi => hi.fderiv.symm
  have he := ht.congr heq
  exact ⟨he,hb.mono fun _ h => h.differentiableAt⟩
theorem inverse_bound (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) {L : HitFloor}
    (hv : L.Visible (V.width ∘ (P.axis A).rest.atHit)) :
    Controls L (fderiv ℝ V.project ∘ (P.axis A).rest.atHit) (fun _ => ContinuousLinearMap.id ℝ _) := by
  let p := V.project ∘ (P.axis A).rest.atHit
  have hp : Tendsto p atTop B.ranges := V.goes.comp (P.axis A).rest.hits
  obtain ⟨he,hb⟩ := V.back_cost hg hf hp hv
  refine ((Controls.refl (fderiv ℝ V.project ∘ (P.axis A).rest.atHit)).post he).congr .rfl ?_
  filter_upwards [hb,(P.axis A).rest.hits.eventually V.recover,(P.axis A).rest.hits.eventually V.smooth]
    with i hi hr hs
  exact ((hi.hasFDerivAt.comp ((P.axis A).rest.atHit i) hs.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
    hr.symm).unique (hasFDerivAt_id _)
end Hilbert16.Insertion.Parameter.Solution
end
end -- module Hilbert16.Insertion.ParameterInverse
section -- module Hilbert16.Insertion.ParameterRecord
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter.Solution
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
  {P : Parameter} (V : Parameter.Solution P G a C)
theorem rank_eq (_V : P.Solution G a C) : rank (P.axis A).rest = rank B := by
  have h (J : Box) : rank J = Module.finrank ℝ J.X + J.dim := Module.finrank_prod
  rw [h,h,P.dim]
theorem conditioned (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) {L : HitFloor}
    (hv : (L.pull P.inc.tendsto_atTop).Visible (V.width ∘ (P.axis A).rest.atHit)) : Conditioned V.range.change L := by
  have he : ∀ᶠ z in (P.axis A).rest.ranges, V.range.change.map =ᶠ[𝓝 z] V.project := eventually_bind.mp V.germ
  have ha : BoundedSlope (P.axis A).rest.ranges V.project := (ZeroGraph.slope V.Z V.slope).map (P.old B)
  refine ⟨V.rank_eq,V.goes.congr' (V.germ.symm.filter_mono (P.axis A).rest.ranges_le_nearby),
    ⟨ContinuousLinearMap.id ℝ _,fun _ => rfl⟩,?_,ha.germ he,?_⟩
  · exact (V.smooth.and he).mono fun _ h => h.1.congr h.2.symm
  exact (V.inverse_bound hg hf hv).congr (((P.axis A).rest.hits.eventually he).mono fun _ h => h.fderiv_eq.symm) .rfl
theorem factor (b : Exponent (D.n+1)) {f : (P.axis A).rest.Scalar}
    (h : V.H.W.monomial b =ᶠ[(P.axis A).rest.nearby] f) : V.H.chart.Monomial f :=
  (show V.H.chart.Monomial (V.H.W.monomial b) from ⟨b,V.H.chart.basic b⟩).congr
    (((P.axis A).rest.slice_limit _).eventually (h.filter_mono (P.axis A).rest.ranges_le_nearby))
theorem compatible : G.chart.Compatible V.H.chart V.range.change :=
  fun b => V.factor b ((V.mono b).trans (V.germ.symm.fun_comp (G.W.monomial b)))
theorem monomial : V.H.chart.Monomial V.calibrated.width := V.factor a (V.mono a)
variable {K : GraphRules} (W : K.WidthRules) (hg : K.good V.H)
  (hp : ∀ f ∈ K.algebra G.chart, f ∘ V.project ∈ K.algebra V.H.chart)
include W hg hp
theorem pull : K.Pull G.chart V.H.chart V.range.change :=
  fun {f} hf => .intro V.H hg (W.germ (hp f hf.mem) (V.germ.symm.fun_comp f))
theorem normal (hf : F ∈ K.algebra G.chart) : K.Signed V.H.chart V.calibrated.field := by
  refine .intro V.H hg (W.germ (K.normalize V.H hg (hp _ hf) (m • a)) ?_)
  filter_upwards [V.germ,V.mono a] with z hz hm
  change F (V.project z) / V.H.W.monomial (m • a) z = F (V.calibrated.project z) / V.width z^m
  rw [hz,Scales.monomial_nat,Pi.pow_apply,hm]; rfl
end Hilbert16.Insertion.Parameter.Solution
end
end -- module Hilbert16.Insertion.ParameterRecord
section -- module Hilbert16.Insertion.Divided
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Contact
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {l : Filter P} {f : P × ℝ → ℝ} {t : ℝ} {m : ℕ} (C : Contact l f t m)
  {ι : Type} {s : Filter ι} {p : ι → P} {r u v : ι → ℝ} {a M : ℝ}
theorem divided_change (hp : Tendsto p s l) (hr : Tendsto r s (𝓝 0)) (hn : ∀ᶠ i in s, r i ≠ 0)
    (hu : Tendsto u s (𝓝 a)) (hv : Tendsto v s (𝓝 a))
    (hM : ∀ᶠ i in s, C.H (p i) / r i^(2*m.factorial) ≤ M) :
    Tendsto (fun i => C.divided (p i) (r i) (u i) - C.divided (p i) (r i) (v i)) s (𝓝 0) := by
  intro S hS
  rw [mem_map]
  refine mem_iff_ultrafilter.mpr fun U hU => ?_
  let q j i := quotients m (C.coeff (p i)) (r i) j
  have hh (j : ℕ) : ∃ c : ℝ, j < m-1 → Tendsto (q j) (U : Filter ι) (𝓝 c) := by
    by_cases hj : j < m-1
    swap
    · exact ⟨0,fun h => (hj h).elim⟩
    have he : ∀ᶠ i in (U : Filter ι), q j i ∈ Icc (-max 1 M) (max 1 M) := by
      filter_upwards [hM.filter_mono hU] with i hi
      apply abs_le.mp
      have hk : mass m (quotients m (C.coeff (p i)) (r i)) ≤ M := by rw [mass_rescale]; exact hi
      exact bounded_coeff hj hk
    obtain ⟨b,_,hb⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (q j)) he
    exact ⟨b,fun _ => hb⟩
  choose c hc using hh
  have ht {w : ι → ℝ} (hw : Tendsto w s (𝓝 a)) :=
    C.divided_limit (hp.mono_left hU) (hr.mono_left hU) (hn.filter_mono hU) (hw.mono_left hU) hc
  have hz := (ht hu).sub (ht hv)
  rw [sub_self] at hz
  exact hz hS
end Hilbert16.Elimination.Contact
end
end -- module Hilbert16.Insertion.Divided
section -- module Hilbert16.Insertion.RelativeWidth
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
  {ι : Type} {l : Filter ι} {p : ι → B.X × A.E} {w : ι → ℝ} {v : ℝ}
public def baseWidth (G : StateGraph D B) (a : Exponent (D.n+1)) := G.W.monomial a ∘ StateGraph.embed C
public def movedWidth (G : StateGraph D B) (a : Exponent (D.n+1)) := G.W.monomial a ∘ realize C
variable (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) (ha : 0 < a)
  (hp : Tendsto p l A.rest.ranges) (hw : Tendsto w l (𝓝 0))
include hg hf ha hp hw
theorem width_error {r : ι → ℝ} (h : Tendsto (fun i => w i / r i) l (𝓝 v)) :
    Tendsto (fun i => (movedWidth C G a (p i,w i) - baseWidth C G a (p i)) / r i) l (𝓝 0) := by
  have he := ((offset C hf hg ha).comp (hp.prodMk hw)).mul h
  rw [zero_mul] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  change (movedWidth C G a (p i,w i) - baseWidth C G a (p i)) / w i * (w i / r i) =
    (movedWidth C G a (p i,w i) - baseWidth C G a (p i)) / r i
  by_cases h₀ : w i = 0
  · rw [h₀,show movedWidth C G a (p i,0) = baseWidth C G a (p i) from rfl,sub_self,zero_div,zero_mul,zero_div]
  exact div_mul_div_cancel₀ h₀
theorem relative_base (h : Tendsto (fun i => w i / baseWidth C G a (p i)) l (𝓝 v)) :
    Tendsto (fun i => movedWidth C G a (p i,w i) / baseWidth C G a (p i)) l (𝓝 1) := by
  have he := (width_error C hg hf ha hp hw h).add_const 1
  rw [zero_add] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  have hn : baseWidth C G a (p i) ≠ 0 := (G.W.pos _ _).ne'
  rw [sub_div,div_self hn,sub_add_cancel]
theorem relative_moved (h : Tendsto (fun i => w i / movedWidth C G a (p i,w i)) l (𝓝 v)) :
    Tendsto (fun i => movedWidth C G a (p i,w i) / baseWidth C G a (p i)) l (𝓝 1) := by
  have he := (width_error C hg hf ha hp hw h).const_sub 1
  rw [sub_zero] at he
  have ht := he.inv₀ one_ne_zero
  rw [inv_one] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  have hn : movedWidth C G a (p i,w i) ≠ 0 := (G.W.pos _ _).ne'
  rw [sub_div,div_self hn,sub_sub_cancel,inv_div]
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.RelativeWidth
section -- module Hilbert16.Insertion.ParameterEstimates
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter.Solution
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
  {P : Parameter} (V : Parameter.Solution P G a C)
variable {ι : Type} {l : Filter ι} {q : ι → (P.axis A).rest.X × (P.axis A).rest.Y} {v : ℝ}
public structure Trial (q : ι → (P.axis A).rest.X × (P.axis A).rest.Y) (l : Filter ι) (v : ℝ) : Prop where
  large : Tendsto (P.lower A ∘ q) l A.rest.ranges
  small : Tendsto (V.width ∘ q) l (𝓝 0)
  value : Tendsto (fun i => (q i).2.2) l (𝓝 v)
  equal : ∀ᶠ i in l, V.calibrated.project (q i) = V.project (q i)
public abbrev radius (_V : P.Solution G a C) := baseWidth C G a ∘ P.lower A
namespace Trial
variable {V} (T : V.Trial q l v)
include T
theorem shifted : Tendsto (V.height ∘ q) l (𝓝 0) := by
  have ht := T.small.mul T.value
  rw [zero_mul] at ht
  exact ht.congr' (Eventually.of_forall fun i => (V.height_eq (q i)).symm)
theorem base_small : Tendsto (V.radius ∘ q) l (𝓝 0) :=
  (G.W.small V.pos _).comp ((realize_limit C).comp (T.large.prodMk tendsto_const_nhds))
variable (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C))
include hg hf
theorem relative : Tendsto (fun i => V.width (q i) / V.radius (q i)) l (𝓝 1) := by
  let s := fun i => movedWidth C G a (P.lower A (q i),V.height (q i))
  have he : s =ᶠ[l] V.width ∘ q := T.equal.mono fun _ h => congrArg (G.W.monomial a) h
  have ht : Tendsto (fun i => V.height (q i) / s i) l (𝓝 v) := by
    refine T.value.congr' ?_
    filter_upwards [he] with i hi
    rw [hi,comp_apply,V.height_eq,mul_div_cancel_left₀ _ (V.positive _).ne']
  have hu := relative_moved C hg hf V.pos T.large T.shifted ht
  exact hu.congr' (he.mono fun i h => congrArg (· / V.radius (q i)) h)
theorem ratio : Tendsto (fun i => V.height (q i) / V.radius (q i)) l (𝓝 v) := by
  have ht := (T.relative hg hf).mul T.value
  rw [one_mul] at ht
  exact ht.congr' (Eventually.of_forall fun i => by simp only [V.height_eq,div_mul_eq_mul_div])
variable {c : ℝ} (hc : Tendsto (fun p => C.H p / baseWidth C G a p ^ (2*m.factorial)) A.rest.ranges (𝓝 c))
include hc
theorem mass : Tendsto (fun i => C.H (P.lower A (q i)) / V.width (q i)^(2*m.factorial)) l (𝓝 c) := by
  have hh := (hc.comp T.large).div ((T.relative hg hf).pow (2*m.factorial)) (by simp)
  rw [one_pow,div_one] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  change C.H _ / V.radius (q i)^_ / (V.width (q i) / V.radius (q i))^_ = _
  have hn : V.radius (q i) ≠ 0 := (G.W.pos _ _).ne'
  rw [div_pow,div_div_div_cancel_right₀ (pow_ne_zero _ hn)]; rfl
theorem error : Tendsto (fun i => (F (V.calibrated.project (q i)) -
    A.field F (C.chart.restore (P.lower A (q i),V.radius (q i)*v))) / V.radius (q i)^m) l (𝓝 0) := by
  have hn (i : ι) : V.radius (q i) ≠ 0 := (G.W.pos _ _).ne'
  have he := C.divided_change T.large T.base_small (Eventually.of_forall hn)
    (T.ratio hg hf) tendsto_const_nhds ((hc.comp T.large).eventually (eventually_le_nhds (lt_add_one _)))
  refine he.congr' (Eventually.of_forall fun i => ?_)
  simp only [Contact.divided,comp_apply,sub_div]
  have hx : baseWidth C G a (P.lower A (q i)) ≠ 0 := hn i
  rw [mul_div_cancel₀ _ hx]
  rfl
end Trial
end Hilbert16.Insertion.Parameter.Solution
end
end -- module Hilbert16.Insertion.ParameterEstimates
section -- module Hilbert16.Insertion.ParameterTrial
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter.Solution
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
  {P : Parameter} (V : Parameter.Solution P G a C)
theorem at_base : V.Trial id (P.axis A).rest.ranges P.c := by
  have ht := (continuous_snd.tendsto (P.axis A).rest.b).comp
    (show Tendsto Prod.snd (P.axis A).rest.ranges (𝓝 (P.axis A).rest.b) from tendsto_snd)
  rw [P.base A] at ht
  exact ⟨P.lower_goes A,V.small,ht,V.germ.filter_mono (P.axis A).rest.ranges_le_nearby⟩
public abbrev sample (_V : P.Solution G a C) (v : ℝ) (i : ℕ) : (P.axis A).rest.X × (P.axis A).rest.Y :=
  (B.x (P.σ i),A.y (P.σ i),v)
theorem on_line (v : ℝ) : Axis.Calibrated.trial (P.trial A) v = V.sample v := by
  funext i
  change (B.x (P.σ i),(P.trial A).read (((P.trial A).coords ((P.axis A).rest.y i)).1,v)) = _
  rw [P.coords,P.anchor,P.read]
theorem trials : ∀ᶠ v in 𝓝 (P.trial A).t, V.Trial (V.sample v) atTop v := by
  let J := (P.axis A).rest
  have h : ∀ᶠ y in 𝓝 J.b, ∀ᶠ q in J.free ×ˢ 𝓝 y,
      V.H.W.monomial a q = V.width q ∧ V.calibrated.project q = V.project q :=
    Box.ordinary_near (((V.mono a).and V.germ).filter_mono J.ranges_le_nearby)
  have ht : (P.trial A).t = P.c := by rw [Axis.t,P.coords,P.base]
  have hb : Tendsto (fun v => (A.b,v)) (𝓝 (P.trial A).t) (𝓝 J.b) := by
    rw [ht,show J.b = _ from P.base A]
    exact tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hb.eventually h] with v hv
  have hp : Tendsto (V.sample v) atTop (J.free ×ˢ 𝓝 (A.b,v)) :=
    (B.hx.comp P.inc.tendsto_atTop).prodMk ((A.rest.hy.comp P.inc.tendsto_atTop).prodMk_nhds tendsto_const_nhds)
  refine ⟨A.rest.hits.comp P.inc.tendsto_atTop,?_,tendsto_const_nhds,(hp.eventually hv).mono fun _ h => h.2⟩
  exact ((V.H.W.small V.pos _).comp hp).congr' ((hp.eventually hv).mono fun _ h => h.1)
variable (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C))
  {c : ℝ} (hc : Tendsto (fun p => C.H p / baseWidth C G a p ^ (2*m.factorial)) A.rest.ranges (𝓝 c))
include hg hf hc
theorem bounded : (P.axis A).rest.BoundedValues V.calibrated.field := by
  have hh := V.at_base.mass hg hf hc
  obtain ⟨M,hM⟩ := C.divided_bound (P.lower_goes A) V.small (Eventually.of_forall fun z => (V.positive z).ne')
    V.at_base.value (hh.eventually (eventually_le_nhds (lt_add_one c)))
  apply Box.bounded_slice (M := M)
  filter_upwards [((P.axis A).rest.slice_limit _).eventually hM] with z hz
  let t := (P.axis A).rest.slice z
  change |A.field F (C.chart.restore (P.lower A t,V.height t)) / V.width t^m| ≤ M
  rw [V.height_eq]; exact hz
theorem hit_mass : Tendsto (fun i => C.H (A.rest.atHit (P.σ i)) /
    V.width ((P.axis A).rest.atHit i)^(2*m.factorial)) atTop (𝓝 c) := by
  have ht := (V.at_base.mass hg hf hc).comp (P.axis A).rest.hits
  have he (i) : P.lower A ((P.axis A).rest.atHit i) = A.rest.atHit (P.σ i) := by
    change (B.x (P.σ i),((P.axis A).rest.y i).1) = _
    rw [P.anchor]; rfl
  simp only [comp_def,id_eq,he] at ht
  exact ht
public def reference (hpos : 0 < c) : V.calibrated.Reference (P.trial A) where
  param := A.rest.atHit ∘ P.σ
  scale := baseWidth C G a ∘ A.rest.atHit ∘ P.σ
  lower := c/2
  upper := c+1
  positive := half_pos hpos
  large := A.rest.hits.comp P.inc.tendsto_atTop
  small := by
    have ht := V.at_base.base_small.comp (P.axis A).rest.hits
    refine ht.congr' ?_
    filter_upwards [V.input_hit] with i hi
    exact congrArg (fun p => baseWidth C G a p.1) hi
  mass := (hc.comp (A.rest.hits.comp P.inc.tendsto_atTop)).eventually (Icc_mem_nhds (half_lt_self hpos) (lt_add_one c))
  relative := by
    filter_upwards [V.trials] with v hv
    rw [V.on_line v]
    exact hv.relative hg hf
  error := by
    filter_upwards [V.trials] with v hv
    rw [V.on_line v]
    exact hv.error hg hf hc
end Hilbert16.Insertion.Parameter.Solution
end
end -- module Hilbert16.Insertion.ParameterTrial
section -- module Hilbert16.Insertion.ParameterRescaling
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter.Solution
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} {S : Site G.chart F A m}
  {P : Parameter} (V : P.Solution G a S.C) {K : GraphRules}
set_option maxHeartbeats 700000 in
theorem rescaling (W : K.WidthRules) (hg : K.good G) (hf : F ∈ K.algebra G.chart)
    (hJ : K.good V.H) (hp : ∀ f ∈ K.algebra G.chart, f ∘ V.project ∈ K.algebra V.H.chart)
    {c : ℝ} (hpos : 0 < c)
    (hc : Tendsto (fun p => S.C.H p / baseWidth S.C G a p ^ (2*m.factorial)) A.rest.ranges (𝓝 c)) :
    Nonempty ((K.language Conditioned.records).Rescaling S) := by
  let J := (P.axis A).rest
  let R := V.calibrated
  have ha := W.tame G hg
  have hb := W.slope (GraphRules.Signed.intro G hg (K.jet G hg hf (m-1) A.dir))
    (Box.bounded_of_limit (A.root_contact S.C).base)
  have ht := V.bounded ha hb hc
  have hh := V.hit_mass ha hb hc
  have hu := V.small.comp J.hits
  have he := V.normal W hJ hp hf
  have hd := he.differentiated
  have hr : K.Pull G.chart V.H.chart V.range.change := V.pull W hJ hp
  refine ⟨⟨V.H.chart,R,V.range,P.trial A,V.reference ha hb hc hpos,ht,hd,he,V.compatible,?_,
    V.monomial,hu,⟨c,hpos,hh⟩,?_⟩⟩
  · intro L hL
    have hk : (L.pull P.inc.tendsto_atTop).Visible (fun i => V.width (J.atHit i)^(2*m.factorial)) := by
      refine (hL.pull P.inc.tendsto_atTop).factor (Floor.moderate_of_limit hh) ?_
      exact Eventually.of_forall fun i => (div_mul_cancel₀ _ (pow_ne_zero _ (V.positive _).ne')).symm
    exact ⟨V.conditioned ha hb (hk.of_pow (by positivity) hu),hr⟩
  intro L hL
  obtain ⟨g,_,hl⟩ := hd.bounded ht
  have hk : (L.pull P.inc.tendsto_atTop).Visible (fun i => V.width (J.atHit i)^m) := by
    refine (hL.pull P.inc.tendsto_atTop).factor (Floor.moderate_of_limit (hl.values.comp J.hits)) ?_
    exact R.atHits.mono fun _ hi => hi.trans (mul_comm _ _)
  exact ⟨V.conditioned ha hb (hk.of_pow (by have := S.C.order; omega) hu),hr⟩
end Hilbert16.Insertion.Parameter.Solution
end
end -- module Hilbert16.Insertion.ParameterRescaling
section -- module Hilbert16.Insertion.Direct
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Site
open Flags Box
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)
public def Direct : Prop := A.rest.Identical S.C.H ∨ ∃ (a : Exponent S.n) (c : ℝ), 0 < a ∧
  Tendsto (S.W.normalize a S.C.H) A.rest.ranges (𝓝 c) ∧
    Tendsto (fun i => S.W.monomial a (A.rest.atHit i) / S.w i^(2*m.factorial)) atTop (𝓝 0)
theorem direct_of_small (T : S.W.First S.C.H) {L : HitFloor} (hw : L.Visible S.w)
    (h : L.Negligible (S.lower.values (S.W.monomial T.order))) : S.Direct := by
  have ha : 0 < T.order := by
    rcases lt_trichotomy T.order 0 with ha|he|ha
    · have ht := (S.W.large ha _).comp A.rest.hits
      exact (not_tendsto_nhds_of_tendsto_atTop ht 0 h.zero).elim
    · have ht : Tendsto (S.lower.values (S.W.monomial T.order)) atTop (𝓝 1) := by
        rw [he,S.W.one]; exact tendsto_const_nhds
      exact (one_ne_zero (tendsto_nhds_unique ht h.zero)).elim
    exact ha
  exact Or.inr ⟨_,_,ha,T.limit.self_of_nhds,(h.div (hw.pow _)).zero⟩
theorem direct_of_unit (T : S.W.First S.C.H) (hc : T.coeff A.rest.b ≠ 0)
    (h : Tendsto (fun i => S.mass i / S.w i^(2*m.factorial)) atTop (𝓝 0)) : S.Direct := by
  have ht : Tendsto (fun i => S.mass i / S.W.monomial T.order (A.rest.atHit i)) atTop (𝓝 (T.coeff A.rest.b)) :=
    T.limit.self_of_nhds.comp A.rest.hits
  have hg : Tendsto (S.W.monomial T.order ∘ A.rest.atHit) atTop (𝓝 0) := by
    have hh := (S.C.mass_limit.comp A.rest.hits).div ht hc
    rw [zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [ht.eventually_ne hc] with i hi
    have hn : S.mass i ≠ 0 := fun h => hi (by rw [h,zero_div])
    exact div_div_cancel₀ hn
  have ha : 0 < T.order := by
    rcases lt_trichotomy T.order 0 with ha|he|ha
    · exact (not_tendsto_nhds_of_tendsto_atTop ((S.W.large ha _).comp A.rest.hits) 0 hg).elim
    · rw [he,S.W.one] at hg
      exact (one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℝ))) hg)).elim
    exact ha
  refine Or.inr ⟨_,_,ha,T.limit.self_of_nhds,?_⟩
  have hh := h.div ht hc
  rw [zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually_ne hc] with i hi
  have hn : S.mass i ≠ 0 := fun h => hi (by rw [h,zero_div])
  change S.mass i / _ / (S.mass i / _) = _
  rw [div_right_comm,div_div_cancel₀ hn]
end Hilbert16.Elimination.Site
end
end -- module Hilbert16.Insertion.Direct
section -- module Hilbert16.Insertion.Ratios
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags
variable {ι : Type} {l : Filter ι} {u v w : ι → ℝ} {k : ℕ}
theorem power_zero (hk : 0 < k) : Tendsto (fun i => u i ^ k) l (𝓝 0) ↔ Tendsto u l (𝓝 0) := by
  constructor
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp h (ε ^ k) (pow_pos hε _)] with i hi
    rw [dist_zero_right,norm_pow] at hi
    rw [dist_zero_right]
    exact lt_of_not_ge fun hn => hi.not_ge (pow_le_pow_left₀ hε.le hn _)
  intro h
  simpa only [zero_pow hk.ne'] using h.pow k
theorem ratio_transfer (h : Tendsto (fun i => (u i - v i) / w i) l (𝓝 0)) {c : ℝ} :
    Tendsto (fun i => u i / w i) l (𝓝 c) ↔ Tendsto (fun i => v i / w i) l (𝓝 c) := by
  constructor
  · intro hu
    simpa only [sub_div,sub_sub_cancel,sub_zero] using hu.sub h
  intro hv
  simpa only [sub_div,sub_add_cancel,zero_add] using h.add hv
theorem ratio_power_change (hk : 0 < k) (h : Tendsto (fun i => (u i - v i)/w i) l (𝓝 0)) :
    Tendsto (fun i => u i ^ k / w i ^ k) l (𝓝 0) ↔ Tendsto (fun i => v i ^ k / w i ^ k) l (𝓝 0) := by
  simp only [← div_pow,power_zero hk]
  exact ratio_transfer h
theorem fraction_power {B : Box} {n : ℕ} (W : Scales B n) (a : Exponent n) (hk : 0 < k) (z) :
    W.monomial (Scales.fraction a k) z ^ k = W.monomial a z := by
  have he := W.monomial_nat (Scales.fraction a k) k
  rw [Scales.nat_fraction _ hk] at he
  exact congrFun he.symm z
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Ratios
section -- module Hilbert16.Insertion.CentreRatio
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.GraphSolution
open Elimination Box Reexpansion Flags
variable {α : Type} {D : System α} {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
  {G : StateGraph D B} {L : HitFloor} {P : GraphLift G (clock L)} (V : GraphSolution P A (pivot C))
  {a : Exponent (D.n+1)} (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) (ha : 0 < a)
  {k : ℕ} (hk : 0 < k)
include hg hf ha hk
theorem centre_ratio {ι : Type} {l : Filter ι} {p : ι → (P.axis A).rest.X × (P.axis A).rest.Y}
    (hp : Tendsto p l (P.axis A).rest.ranges) :
    Tendsto (fun i => G.W.monomial a (V.project (p i)) / V.height (p i)^k) l (𝓝 0) ↔
    Tendsto (fun i => G.W.monomial a (StateGraph.embed C (P.lower A (p i))) / V.height (p i)^k) l (𝓝 0) := by
  let b := Scales.fraction a k
  have ht := (offset C hf hg (Scales.fraction_pos ha hk)).comp (V.large.comp hp)
  have he : Tendsto (fun i => (G.W.monomial b (V.project (p i)) -
        G.W.monomial b (StateGraph.embed C (P.lower A (p i)))) / V.height (p i)) l (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [hp.eventually (point C V)] with i hi
    exact congrArg (fun u => (G.W.monomial b u -
      G.W.monomial b (StateGraph.embed C (P.lower A (p i)))) / V.height (p i)) hi.self_of_nhds
  simpa only [b,fraction_power _ _ hk] using ratio_power_change hk he
theorem slice_ratio (ht : Tendsto (fun i => G.W.monomial a (StateGraph.embed C (A.rest.atHit (P.σ i))) /
      A.w F m (P.σ i)^k) atTop (𝓝 0)) :
    Tendsto (fun q => G.W.monomial a (StateGraph.embed C (P.lower A ((P.axis A).rest.slice q))) /
      V.height ((P.axis A).rest.slice q)^k) (P.axis A).rest.slices (𝓝 0) := by
  let J := (P.axis A).rest
  apply (centre_ratio C V hg hf ha hk (J.slice_limit J.b)).mp
  have h := (V.compatible a).small_ratio V.monomial k
  apply h
  apply (centre_ratio C V hg hf ha hk J.hits).mpr
  refine ht.congr' ?_
  filter_upwards [input_hit C V] with i hi
  exact congrArg (fun z => G.W.monomial a (StateGraph.embed C z.1) / z.2^k) hi.symm
end Hilbert16.Insertion.GraphSolution
end
end -- module Hilbert16.Insertion.CentreRatio
section -- module Hilbert16.Insertion.TerminalMass
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.GraphSolution
open Elimination Box Reexpansion Flags
variable {α : Type} {D : System α} {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ}
  {G : StateGraph D B} {L : HitFloor} {P : GraphLift G (clock L)}
  {S : Site G.chart F A m} (V : GraphSolution P A (pivot S.C))
theorem identical (h : A.rest.Identical S.C.H) : V.Dominates := by
  let J := (P.axis A).rest
  let x := fun t : ℕ × J.Y => (P.σ t.1,(P.lower A (J.slice t)).2)
  have hx : Tendsto x J.slices A.rest.slices :=
    (P.inc.tendsto_atTop.comp tendsto_fst).prodMk (tendsto_snd.comp ((P.lower_goes A).comp (J.slice_limit _)))
  have he (t) : P.lower A (J.slice t) = A.rest.slice (x t) := Prod.ext (P.fixed _) rfl
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hx.eventually (External.spreads (External.analytic_mass S.C)),
    (tendsto_fst.comp hx).eventually h] with t ht heq
  rw [he,ht heq,zero_div]
variable {a : Exponent (D.n+1)} (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot S.C))
  (ha : 0 < a) {c : ℝ}
include hg hf ha
theorem principal
    (ht : Tendsto (fun z => S.C.H z / G.W.monomial a (StateGraph.embed S.C z)) A.rest.ranges (𝓝 c))
    (hu : Tendsto (fun i => G.W.monomial a (StateGraph.embed S.C (A.rest.atHit i)) / A.w F m i^(2*m.factorial))
      atTop (𝓝 0)) : V.Dominates := by
  let J := (P.axis A).rest
  have hh := ht.comp ((P.lower_goes A).comp (J.slice_limit J.b))
  have hc := slice_ratio S.C V hg hf ha (by positivity : 0 < 2*m.factorial) (hu.comp P.inc.tendsto_atTop)
  have he := hh.mul hc
  rw [mul_zero] at he
  refine he.congr' (Eventually.of_forall fun t => ?_)
  dsimp only [comp_apply]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (G.W.pos _ _).ne']
end Hilbert16.Insertion.GraphSolution
end
end -- module Hilbert16.Insertion.TerminalMass
section -- module Hilbert16.Insertion.DirectExit
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Reexpansion Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {A : B.Axis} {F : B.Scalar}
  {m : ℕ} (C : A.Contacts F m) {H : StateGraph D A.rest}
theorem StateGraph.aligned (he : H.push =ᶠ[A.rest.nearby] G.push ∘ StateGraph.embed C)
    (a : Exponent (D.n+1)) : H.W.monomial a =ᶠ[A.rest.ranges] G.W.monomial a ∘ StateGraph.embed C := by
  rw [H.mono,G.mono]
  exact (he.filter_mono A.rest.ranges_le_nearby).fun_comp (D.W.monomial a)
namespace GraphRules.WidthRules
variable {K : GraphRules} (W : K.WidthRules)
include W
set_option maxHeartbeats 800000 in
theorem direct {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)
    (hs : K.Placed S) {L : HitFloor} (hw : L.Visible S.w) (ht : S.Direct) :
    Nonempty ((K.language Conditioned.records).Promotion S) := by
  cases hs with
  | @intro α D B G hg F hf A m C H hh hc he hT =>
    let S : Site G.chart F A m := ⟨C,_,H.W⟩
    obtain ⟨P,V,_,hV⟩ := promote C W hg hf (L := S.floor hw) .rfl
    have hv : L.Visible (G.chart.values (pivot C)) :=
      hw.congr (Eventually.of_forall fun i => (read_pivot C i).symm)
    have hp : K.Pull G.chart V.H.chart V.change := (hV.2 L hv).2
    refine GraphSolution.promotion (S := S) V W hg hf ?_ hp
    rcases ht with hi | ⟨a,c,ha,hr,ht⟩
    · exact GraphSolution.identical V hi
    have hb := W.slope (Signed.intro G hg (K.jet G hg hf (m-1) A.dir))
      (Box.bounded_of_limit (A.root_contact C).base)
    refine GraphSolution.principal (S := S) V (W.tame G hg) hb ha (c := c) ?_ ?_
    · refine hr.congr' ?_
      filter_upwards [StateGraph.aligned C he a] with z hz
      exact congrArg (C.H z / ·) hz
    refine ht.congr' ?_
    filter_upwards [A.rest.hits.eventually (StateGraph.aligned C he a)] with i hi
    exact congrArg (· / A.w F m i ^ (2*m.factorial)) hi
end GraphRules.WidthRules
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.DirectExit
section -- module Hilbert16.Insertion.ParameterSelect
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
theorem realize_hit : ∀ᶠ i in atTop, realize C (A.rest.atHit i,A.w F m i) = B.atHit i := by
  filter_upwards [C.chart.anchor A.rest.hits A.z_limit (Axis.w_limit C)] with i hi
  unfold realize
  simp only [comp_apply,Axis.w,hi.2]
  exact Prod.ext rfl (A.read_coords _)
theorem selectParameter (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) (ha : 0 < a)
    {σ : ℕ → ℕ} (hs : StrictMono σ) {v : ℝ}
    (hv : Tendsto (fun i => A.w F m (σ i) / baseWidth C G a (A.rest.atHit (σ i))) atTop (𝓝 v)) :
    ∃ P : Parameter, ∀ᶠ i in atTop, P.u i = A.w F m (P.σ i) / G.W.monomial a (B.atHit (P.σ i)) := by
  have hr := relative_base C hg hf ha (A.rest.hits.comp hs.tendsto_atTop)
    ((Axis.w_limit C).comp hs.tendsto_atTop) hv
  have he := hv.div hr one_ne_zero
  rw [div_one] at he
  let u := fun i => A.w F m (σ i) / G.W.monomial a (B.atHit (σ i))
  have ht : Tendsto u atTop (𝓝 v) := by
    refine he.congr' ?_
    filter_upwards [hs.tendsto_atTop.eventually (realize_hit C)] with i hi
    change _ / baseWidth C G a (A.rest.atHit (σ i)) /
      (G.W.monomial a (realize C (A.rest.atHit (σ i),A.w F m (σ i))) /
        baseWidth C G a (A.rest.atHit (σ i))) = _
    rw [hi,div_div_div_cancel_right₀ (show baseWidth C G a _ ≠ 0 from (G.W.pos _ _).ne')]
  exact ⟨⟨σ,hs,u,v,ht⟩,Eventually.of_forall fun _ => rfl⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ParameterSelect
section -- module Hilbert16.Insertion.UnitCentre
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.Axis
open Flags
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  {n : ℕ} {W : Scales A.rest n}
public def immediate (T : W.First C.H) (hc : T.coeff A.rest.b ≠ 0) : CentreImage C A.rest where
  σ := id
  inc := strictMono_id
  forward := id
  hit := Eventually.of_forall fun _ => rfl
  large := A.rest.slice_limit _
  n := n
  scales := W
  first := T
  regular := hc
namespace CentreImage
variable (R : CentreImage C D)
theorem escapes_mass (h : R.Escapes) : Tendsto (fun i =>
    C.H (A.rest.atHit (R.σ i)) / (A.w F m (R.σ i))^(2*m.factorial)) atTop (𝓝 0) := by
  have he := R.unit_ratio.mul (h.relative.pow (2*m.factorial))
  rw [zero_pow (by positivity),mul_zero] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  have hn : R.widths i ≠ 0 := (R.width_pos _).ne'
  rw [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ hn)]
  rfl
theorem immediate_lift (V : R.BoundedLift) (T : W.First C.H) (hc : T.coeff A.rest.b ≠ 0) :
    Nonempty (immediate T hc).BoundedLift := by
  let I := immediate T hc
  rcases I.alternatives with h | h
  · exact h
  let σ := R.σ ∘ V.φ
  have ht := (I.escapes_mass h).comp (R.inc.comp V.inc).tendsto_atTop
  have hh := ht.mul (V.lim.pow (2*m.factorial))
  rw [zero_mul] at hh
  have hz : Tendsto (fun i => C.H (A.rest.atHit (σ i)) / R.widths (V.φ i)^(2*m.factorial)) atTop (𝓝 0) := by
    refine hh.congr' ?_
    have he := (h.comp (R.inc.comp V.inc).tendsto_atTop).eventually_ge_atTop 1
    filter_upwards [he] with i hi
    have hw : A.w F m (σ i) ≠ 0 := by
      intro hw
      change 1 ≤ |A.w F m (σ i) / I.widths (σ i)| at hi
      rw [hw,zero_div,abs_zero] at hi
      exact zero_lt_one.not_ge hi
    change _ / A.w F m (σ i)^_ * (A.w F m (σ i) / R.widths (V.φ i))^_ = _
    rw [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ hw)]
    rfl
  exact (R.positive.ne' (tendsto_nhds_unique (R.unit_ratio.comp V.inc.tendsto_atTop) hz)).elim
end CentreImage
end Hilbert16.Elimination.Box.Axis
end
end -- module Hilbert16.Insertion.UnitCentre
section -- module Hilbert16.Insertion.UnitBounded
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Insertion.GraphRules.WidthRules
open Elimination Box Flags
variable {K : GraphRules} (W : K.WidthRules) (U : K.Parameters)
  {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)
include W U
set_option maxHeartbeats 700000 in
theorem unit_bounded (hs : K.Placed S) (T : S.W.First S.C.H) (hc : T.coeff A.rest.b ≠ 0)
    (h : Nonempty (Axis.immediate T hc).BoundedLift) :
    Nonempty ((K.language Conditioned.records).Rescaling S) := by
  cases hs with
  | @intro α D B G hg F hf A m C H hH hh he hT =>
    let S : Site G.chart F A m := ⟨C,_,H.W⟩
    let I := Axis.immediate T hc
    let a := Scales.fraction T.order (2*m.factorial)
    have ha : 0 < a := Scales.fraction_pos I.strict (by positivity)
    have hw : I.width =ᶠ[A.rest.ranges] baseWidth C G a := StateGraph.aligned C he a
    have ht : Tendsto (fun p => C.H p / baseWidth C G a p ^ (2*m.factorial))
        A.rest.ranges (𝓝 I.limit) := by
      refine I.converges.congr' ?_
      filter_upwards [hw] with z hz
      exact (I.identity z).symm.trans (congrArg (fun r => C.H z / r ^ (2*m.factorial)) hz)
    obtain ⟨V⟩ := h
    have hlim : Tendsto (fun i => A.w F m (V.φ i) / baseWidth C G a (A.rest.atHit (V.φ i))) atTop (𝓝 V.u) := by
      refine V.lim.congr' ?_
      filter_upwards [(A.rest.hits.comp V.inc.tendsto_atTop).eventually hw] with i hi
      exact congrArg (A.w F m (V.φ i) / ·) hi
    have hb := W.slope (Signed.intro G hg (K.jet G hg hf (m-1) A.dir))
      (Box.bounded_of_limit (A.root_contact C).base)
    obtain ⟨P,hP⟩ := selectParameter C (W.tame G hg) hb ha V.inc hlim
    obtain ⟨J,hJ,hp⟩ := P.solve G a C W U hg hf ha hP
    exact Parameter.Solution.rescaling (S := S) J W hg hf hJ hp I.positive ht
end Hilbert16.Insertion.GraphRules.WidthRules
end
end -- module Hilbert16.Insertion.UnitBounded
section -- module Hilbert16.Insertion.UnitEscape
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Language
open Box
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
  {σ : ℕ → ℕ} {hs : StrictMono σ} {P : Language}
theorem Promotion.of_sub (T : P.Promotion (S.sub σ hs)) : Nonempty (P.Promotion S) := by
  let R : Axis.Calibrated S.C T.D.box :=
    ⟨σ ∘ T.R.σ,hs.comp T.R.inc,T.R.forward,T.R.width,T.R.hit,T.R.continuous,T.R.unit,T.R.unique⟩
  have h : R.Range := ⟨T.range.dim,T.range.fixed,T.range.param,T.range.height⟩
  refine ⟨⟨T.D,R,h,?_,T.monomial,T.v,T.nonzero,T.transverse,T.mass⟩⟩
  let U := Change.subseq B.box σ hs
  have he : h.change = U.compose T.range.change := by rfl
  rw [he]
  exact ⟨(B.compatible_sub σ hs).compose T.record.1,
    fun L hl => P.records.compose B (B.sub σ hs) T.D U T.range.change L (P.records.sub _ _ _ _)
      (T.record.2 _ (hl.pull hs.tendsto_atTop))⟩
end Hilbert16.Elimination.Language
namespace Hilbert16.Insertion.GraphRules.WidthRules
open Elimination Box Flags
variable {K : GraphRules} (W : K.WidthRules)
  {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)
include W
theorem unit_escape (hs : K.Placed S) (T : S.W.First S.C.H) (hc : T.coeff A.rest.b ≠ 0)
    {L : HitFloor} (hw : L.Visible S.w) {D : Box} (I : Axis.CentreImage S.C D) (ht : I.Escapes) :
    Nonempty ((K.language Conditioned.records).Promotion S) := by
  let U := S.sub I.σ I.inc
  let R : U.W.First U.C.H := ⟨T.order,T.coeff,T.analytic,T.nonzero,T.limit⟩
  have hd := U.direct_of_unit R hc (I.escapes_mass ht)
  obtain ⟨V⟩ := W.direct U (hs.sub _ _) (hw.pull I.inc.tendsto_atTop) hd
  exact V.of_sub
theorem unit_narrow (hs : K.Placed S) (T : S.W.First S.C.H) (hc : T.coeff A.rest.b ≠ 0)
    {L : HitFloor} (hw : L.Visible S.w) (hm : (S.floor hw).Negligible S.mass) :
    Nonempty ((K.language Conditioned.records).Promotion S) :=
  W.direct S hs hw (S.direct_of_unit T hc (hm.div ((S.floor_w hw).pow _)).zero)
end Hilbert16.Insertion.GraphRules.WidthRules
end
end -- module Hilbert16.Insertion.UnitEscape
section -- module Hilbert16.Insertion.OneOrdinary
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box
variable {K : GraphRules} (W : K.WidthRules) (U : K.Parameters)
theorem unit_of_dim {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ}
    (S : Site B F A m) (T : S.W.First S.C.H) (h : B.box.dim ≤ 1) : T.coeff A.rest.b ≠ 0 := by
  have he : A.rest.dim = 0 := by have := A.dim; omega
  have : Subsingleton A.rest.Y := Module.finrank_zero_iff.mp he
  intro hc
  exact T.nonzero (Eventually.of_forall fun y => (congrArg T.coeff (Subsingleton.elim y A.rest.b)).trans hc)
theorem mass_first {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ}
    (S : Site B F A m) (h : K.Placed S) (hv : ∃ L : HitFloor, L.Visible S.mass) : Nonempty (S.W.First S.C.H) := by
  rcases (K.mass Conditioned.records S h).1.order with hz | ht
  · obtain ⟨L,hl⟩ := hv
    obtain ⟨i,hi,hh⟩ := ((A.rest.hits.eventually (hz.filter_mono A.rest.ranges_le_nearby)).and hl.nonzero).exists
    exact (hh hi).elim
  exact ht
public def oneOrdinary (K : GraphRules) (B : Box) (F : B.Scalar) := B.dim ≤ 1 ∧ Language.unbundle K.Signed B F
public def oneCalculus (K : GraphRules) (W : K.WidthRules) (U : K.Parameters) : Calculus where
  eligible := K.oneOrdinary
  normalized := K.oneOrdinary
  first := by
    rintro B F ⟨hd,n,M,h⟩
    rcases h.order with hi | ⟨⟨T⟩⟩
    · exact ⟨id,strictMono_id,Or.inl (Box.identical_of_nearby hi)⟩
    have hk := h.normalize T.order
    exact ⟨id,strictMono_id,Or.inr ⟨_,_,⟨hd,n,M,hk⟩,M.same _ _,
      hk.differentiated.limits T.analytic T.limit,T.nonzero⟩⟩
  operations := by
    rintro B F ⟨hd,n,M,h⟩ g A m _ _ _ hc
    obtain ⟨S,hs⟩ := K.site Conditioned.records ⟨B,n,M⟩ F h A m hc
    refine ⟨S.C,?_,?_⟩
    · intro σ hσ _
      have hd' : A.rest.dim ≤ 1 := by have := A.dim; omega
      exact ⟨hd',_,(S.sub σ hσ).W,((K.restrict Conditioned.records S hs).1.sub σ hσ)⟩
    intro ht
    obtain ⟨T⟩ := mass_first S hs ⟨_,ht.visible⟩
    have hu := unit_of_dim S T hd
    obtain ⟨J⟩ := W.unit_bounded U S hs T hu ((Axis.immediate T hu).boundedLift ht)
    obtain ⟨u,hu,hl⟩ := J.expanded.bounded J.bounded
    exact ⟨J.D.box,J.E,J.R.field,u,J.range.dim,⟨J.range.dim.trans hd,_,J.D.W,J.normal⟩,
      ⟨J.R.lift⟩,hl,⟨J.reference.comparison hu⟩⟩
include W U in
theorem exact_one {B : Chart} {F : B.Scalar} (h : K.Signed B F) (hd : B.box.dim ≤ 1) : ¬ B.box.Isolated F :=
  (K.oneCalculus W U).exact B.box F ⟨hd,_,B.W,h⟩
end Hilbert16.Insertion.GraphRules
end
end -- module Hilbert16.Insertion.OneOrdinary
section -- module Hilbert16.Insertion.Recursive
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box
variable (K : GraphRules)
public abbrev conditioned := K.language Conditioned.records
/-- Lift obligations when the ordinary base zeros a nonzero leading germ. -/
public structure Recursive : Prop where
  bounded : ∀ {B F A m} (S : Site B F A m), K.Placed S → (∃ L : HitFloor, L.Visible S.mass) →
    ∀ T : S.W.First S.C.H, T.coeff A.rest.b = 0 → ∀ I : K.conditioned.Image S,
    Nonempty I.chart.BoundedLift → Nonempty (K.conditioned.Rescaling S)
  escape : ∀ {B F A m} (S : Site B F A m), K.Placed S → ∀ (L : HitFloor) (hw : L.Visible S.w),
    (S.floor hw).Visible S.mass → ∀ T : S.W.First S.C.H, T.coeff A.rest.b = 0 →
    ∀ I : K.conditioned.Image S, I.chart.Escapes → Nonempty (K.conditioned.Promotion S)
  narrow : ∀ {B F A m} (S : Site B F A m), K.Placed S → ∀ (L : HitFloor) (hw : L.Visible S.w),
    (S.floor hw).Negligible S.mass → ∀ T : S.W.First S.C.H, T.coeff A.rest.b = 0 →
    ¬ (S.floor hw).Negligible (S.lower.values (S.W.monomial T.order)) →
    K.conditioned.Skeleton S.lower S.C.H (S.floor hw) → Nonempty (K.conditioned.Promotion S)
variable {K} (W : K.WidthRules) (U : K.Parameters) (V : K.Recursive)
include W U V
theorem constructions : K.conditioned.Constructions where
  first := K.first _
  normal_sub _ _ h := Signed.sub h
  simple := W.simple
  site := K.site _
  site_sub _ h := Placed.sub h
  mass := K.mass _
  restrict S h _ := K.restrict _ S h
  expanded S hs hv D r hr a _ := K.expanded _ S hs hv D r hr a
  bounded S hs hv I h := by
    obtain ⟨T⟩ := mass_first S hs hv
    by_cases hc : T.coeff S.lower.box.b = 0
    · exact V.bounded S hs hv T hc I h
    obtain ⟨R⟩ := h
    exact W.unit_bounded U S hs T hc (I.chart.immediate_lift R T hc)
  escape S hs L hw hv I h := by
    obtain ⟨T⟩ := mass_first S hs ⟨_,hv⟩
    by_cases hc : T.coeff S.lower.box.b = 0
    · exact V.escape S hs L hw hv T hc I h
    exact W.unit_escape S hs T hc hw I.chart h
  realize S hs L hw hn h := by
    rcases (K.mass Conditioned.records S hs).1.order with hz | ⟨⟨T⟩⟩
    · exact W.direct S hs hw (Or.inl (Box.identical_of_nearby hz))
    by_cases hc : T.coeff S.lower.box.b = 0
    swap
    · exact W.unit_narrow S hs T hc hw hn
    by_cases he : (S.floor hw).Negligible (S.lower.values (S.W.monomial T.order))
    · exact W.direct S hs hw (S.direct_of_small T (S.floor_w hw) he)
    exact V.narrow S hs L hw hn T hc he h
theorem exact_signed {B : Chart} {F : B.Scalar} (h : K.Signed B F) : ¬ B.box.Isolated F := by
  intro hi
  rcases h.order with hz | ⟨⟨T⟩⟩
  · exact (Box.identical_of_nearby hz).not_isolated hi
  exact (constructions W U V).exact (B := B) (F := B.W.normalize T.order F)
    ⟨h.normalize T.order,Box.bounded_of_limit T.limit.self_of_nhds⟩ (hi.transfer (B.W.same _ _))
end Hilbert16.Insertion.GraphRules
end
end -- module Hilbert16.Insertion.Recursive
section -- module Hilbert16.Insertion.RegularParameter
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Elimination
variable {α : Type} {D : System α} {B : Box} (P : Parameter) (G : StateGraph D B)
theorem Parameter.regular_pull : G.W.Pull (P.graph G).W (P.old B) where
  ambient := Box.nearby_map (P.goes B) (Eventually.of_forall fun _ => (P.old B).continuous.continuousAt)
  ordinary := (P.graph G).W.read_ordinary analyticAt_fst
  scales i := Scales.forms_le_corrected ((P.graph G).W.scale_mem i)
theorem Parameter.regular (hg : G.Regular) : (P.graph G).Regular := by
  have hp := P.regular_pull G
  refine ⟨?_,hp.read G.scales_analytic (P.graph G).scales_analytic hg.2⟩
  intro i
  have hi := hp.ambient.eventually (hg.1 i).analytic
  refine ⟨hi.mono (fun _ h => h.comp ((P.old B).analyticAt _)),fun v => ?_⟩
  refine (hp.regular G.scales_analytic (P.graph G).scales_analytic ((hg.1 i).regular (P.old B v))).congr ?_
  filter_upwards [hi] with z hz
  exact congrArg (fun d : (P.box B).X × (P.box B).Y →L[ℝ] ℝ => d v)
    (hz.differentiableAt.hasFDerivAt.comp z (P.old B).hasFDerivAt).fderiv.symm
theorem regular_parameters : regularRules.Parameters :=
  fun G h P => ⟨P.regular G h,fun _ hf => (P.regular_pull G).regular G.scales_analytic (P.graph G).scales_analytic hf⟩
theorem StateGraph.exact_regular_one {G : StateGraph D B} (hg : G.Regular) {F : B.Scalar} (hf : G.W.Regular F)
    (hd : B.dim ≤ 1) : ¬ B.Isolated F :=
  GraphRules.exact_one regular_widthRules regular_parameters (GraphRules.Signed.intro G hg hf) hd
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.RegularParameter
section -- module Hilbert16.Insertion.AlgebraCore
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags
variable {B : Chart} {K : GraphRules}
public structure GraphRules.Differential (K : GraphRules) : Prop where
  partials : ∀ {B : Chart} {f}, K.Signed B f → ∀ v, K.Signed B (Scales.diff f v)
  inv : ∀ {B : Chart} {f}, K.Signed B f → B.box.Stable f → K.Signed B f⁻¹
theorem regular_differential : regularRules.Differential where
  partials := by
    intro B f h v
    cases h with
    | intro G hg hf => exact .intro G hg ((Scales.Regular.derivatives hf hg.1).regular v)
  inv := by
    intro B f h hx
    cases h with
    | intro G hg hf =>
      refine .intro G hg (Scales.Regular.inv (a := 0) hf G.scales_analytic ?_)
      rwa [Scales.normalize_zero]
theorem partial_bounded {B : Box} {f : B.Scalar} (h : BoundedSlope B.ranges f) (v : B.X × B.Y) :
    B.BoundedValues (Scales.diff f v) := by
  obtain ⟨M,_,hm⟩ := h.bound
  apply Box.bounded_slice (M := M*‖v‖)
  filter_upwards [(B.slice_limit _).eventually hm] with z hz
  exact ((fderiv ℝ f _).le_opNorm v).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
private theorem sum_rate {I X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Finset I} {f : I → X → Y}
    {p : Filter X} {U : X → ℝ} {k : ℕ} (hu : Tendsto U p atTop)
    (h : ∀ i ∈ s, JetRate p U id 0 k 0 (f i)) : JetRate p U id 0 k 0 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact JetRate.const hu _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hu
theorem GraphRules.Differential.core (D : K.Differential) (W : K.WidthRules) {f : B.Scalar}
    (h : K.Signed B f) (hb : B.box.BoundedValues f) : Core B.box.ranges f := by
  apply Core.of_rates h.differentiated.analytic
  intro p hp U hu k
  induction k generalizing f with
  | zero =>
    obtain ⟨g,_,hg⟩ := h.differentiated.bounded hb
    exact Implicit.Rate.bounded hu ((hg.values.mono_left hp).norm.eventually (eventually_le_nhds (lt_add_one _)))
  | succ k ih =>
    refine ⟨(ih h hb).value,(h.differentiated.analytic.filter_mono hp).mono
      fun _ haz => haz.eventually_analyticAt.mono fun _ h' => h'.differentiableAt,?_⟩
    rw [sub_zero]
    let X := B.box.X × B.box.Y
    let b := Module.finBasis ℝ X
    let a := fun i => ContinuousLinearMap.smulRightL ℝ X ℝ (b.coord i).toContinuousLinearMap
    have he : fderiv ℝ f = fun z => ∑ i, a i (Scales.diff f (b i) z) := by
      funext z
      apply ContinuousLinearMap.ext
      intro v
      rw [sum_apply]
      change fderiv ℝ f z v = ∑ i, b.repr v i • fderiv ℝ f z (b i)
      simp only [← map_smul,← map_sum,b.sum_repr]
    rw [he]
    exact sum_rate hu fun i _ => (ih (D.partials h _) (partial_bounded (W.slope h hb) _)).linear hu (a i)
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.AlgebraCore
section -- module Hilbert16.Flags.StationaryRules
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Flags Elimination Complexify
variable {α : Type} {D : System α} {B : Box}
public def StateGraph.Stationary (G : StateGraph D B) := ∃ c : Fin (D.n+1) → ℂ, G.Linked (fun i _ => c i)
theorem StateGraph.Linked.sub {G : StateGraph D B} {bg} (h : G.Linked bg) (σ : ℕ → ℕ) (hs : StrictMono σ) :
    (G.sub σ hs).Linked bg := ⟨h.analytic,h.agrees⟩
public def stationaryRules : GraphRules where
  algebra B := B.universal.full
  good := StateGraph.Stationary
  subseq G h σ hs := by
    obtain ⟨c,hc⟩ := h
    exact ⟨⟨c,hc.sub σ hs⟩,Chart.universal_sub (C := G.chart) σ hs⟩
  ordinary G h _ hg := Chart.universal_regular (C := G.chart) h.choose_spec.differential (G.W.regular_ordinary hg)
  analytic _ _ _ hf := (Box.GermRing.analytic hf).filter_mono (Box.ranges_le_nearby _)
  jet _ _ _ hf k v := Box.GermRing.jet hf k v
  normalize _ h _ hf a := h.choose_spec.universal_normalize hf a
  order G h _ hf := h.choose_spec.probe.presented_order (Box.GermRing.mem (h.choose_spec.universal_le hf))
  lower G h _ hf _ _ C := by
    obtain ⟨c,hc⟩ := h
    obtain ⟨H,he,hu,hh,hp⟩ := hc.universal_lower C hf (.of_forall fun _ _ _ => rfl)
    exact ⟨H,⟨c,hh⟩,he,hu,hp⟩
theorem stationary_differential : stationaryRules.Differential where
  partials := by
    intro B f h v
    cases h with
    | intro G hg hf => exact .intro G hg (Box.GermRing.partials hf v)
  inv := by
    intro B f h hs
    cases h with
    | intro G hg hf => exact .intro G hg (hg.choose_spec.universal_inv hf hs)
theorem stationary_parameters : stationaryRules.Parameters := by
  intro α D B G hg P
  obtain ⟨c,hc⟩ := hg
  exact ⟨⟨c,P.linked G hc⟩,fun _ hf => P.universal G hf⟩
end Hilbert16.Insertion
namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
public abbrev universalRing := (baseGraph C).chart.universal.full
theorem regular_universalRing {f : C.box.Scalar} (h : C.weights.Regular f) : f ∈ universalRing C := by
  rw [← base_weight] at h
  exact Chart.universal_regular (C := (baseGraph C).chart) (System.start C).differential h
public def universalRings : Rings := ⟨@universalRing _ca,@regular_universalRing _ca⟩
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Flags.StationaryRules
section -- module Hilbert16.Flags.VicinityTest
noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Insertion.System.Vicinity
open Flags Layout Elimination
variable {α β : Type} {D : System α} {q : β → Space D.f} {m : Ultrafilter β}
  (U : D.Vicinity q (m : Filter β)) (hD : D.Total)
include U hD
theorem tests (d : ℕ) :
    ∀ᶠ A in atTop, ∃ (B : ℝ) (T : D.M.Moving (m : Filter β) A B 2 2),
      (∀ x, T.stage d x ≤ 0) ∧
      (∀ᶠ x in (m : Filter β), T.b x = fun j _ => (D.bg j (q x).2:ℂ)) ∧
      (∃ M,∀ᶠ x in (m : Filter β),D.M.Holo B M (T.b x)) ∧
      ∀ᶠ x in (m : Filter β), ∀ i, (T.D x).scale i 0 = D.node i (q x) := by
  choose a ha he using fun i => hD (q i)
  have hu : D.Vicinity (read D.f ∘ a) (m : Filter β) := by
    rw [show read D.f ∘ a = q from funext he]
    exact U
  let G := (hu.motion (.of_forall ha)).layout (D.f.decided_ultra (m.map a))
  have h : G.SameRule D.M := ⟨rfl,rfl,rfl⟩
  let b := fun i x => D.bg i (q x).2
  have ht (i) : Tendsto (b i) (m : Filter β) (𝓝 (D.bg i U.c)) :=
    (D.bg_analytic _ _).continuousAt.tendsto.comp U.snd
  have hb (i) (_ : G.dep i) : b i =O[(m : Filter β)] fun _ => (1:ℝ) :=
    (ht i).isBigO_one ℝ
  let R := G.perturb tendsto_map b hb
  have hs (i) : R.Z i =ᶠ[(m : Filter β)] D.node i ∘ q := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : D.M.dep i
      · have hv : ∀ᶠ x in (m : Filter β), ∀ j, j < i → R.Z j x = D.node j (q x) := by
          refine eventually_all.mpr fun j => ?_
          by_cases hj : j < i
          · exact (ih j hj).mono fun _ h _ => h
          exact .of_forall fun _ h => (hj h).elim
        filter_upwards [hv] with x hv
        have hp := congrFun (R.eq_dep hi) x
        simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hp
        change R.F i x = (∑ j,D.M.coeff i j * R.Z j x) + D.bg i (q x).2 at hp
        change Real.exp (R.F i x) = D.node i (q x)
        rw [hp,D.dependent hi]
        refine congrArg (fun s => Real.exp (s + D.bg i (q x).2)) (Finset.sum_congr rfl fun j _ => ?_)
        by_cases hj : D.M.coeff i j = 0
        · simp [hj]
        rw [hv j ((D.M.coeff_le_child hj).trans_lt (D.M.child_lt hi))]
      refine (G.perturb_free tendsto_map b hb hi).trans (.of_forall fun x => ?_)
      exact ((D.spec i).2 _ (ha x)).symm.trans (congrArg _ (he x))
  let B := 10*(d:ℝ)+1
  let S : G.Ray (m : Filter β) := { R with
    height := fun _ => 1-B
    far := .inl tendsto_map
    backstep := B
    lower := Eventually.of_forall fun _ => by linarith
    real := fun _ _ _ => rfl
    bounded := R.bounded }
  obtain ⟨Y,hY⟩ := (finite_range (fun i => ‖D.bg i U.c‖+1)).bddAbove
  have hh : ∀ᶠ x in (m : Filter β), G.Holo (B+1) (max Y 0) (S.test x) := by
    filter_upwards [eventually_all.mpr fun i => (ht i).norm.eventually_le_const (lt_add_one _)] with x hx
    change G.Holo _ _ (fun i _ => (b i x:ℂ))
    refine ⟨fun _ _ _ _ => analyticAt_const,by simp,fun _ _ i _ => ?_,by simp⟩
    rw [Complex.norm_real]
    exact (hx i).trans ((hY (mem_range_self i)).trans (le_max_left _ _))
  obtain ⟨M,hM⟩ := G.exists_fixed
  filter_upwards [eventually_ge_atTop M] with A hA
  obtain ⟨T,_,hd,hT⟩ := hM.moving hA (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩ S
    (fun _ => show -B < 1-B by linarith) tendsto_map hh
  refine ⟨B,h.moving T,?_,hT.mono (fun _ hx => hx.2),⟨max Y 0,?_⟩,?_⟩
  · intro x
    change T.d x + 10*d ≤ 0
    rw [hd]
    change 1-B + 10*d ≤ 0
    unfold B
    linarith
  · filter_upwards [hT,hh] with x hx hh
    change D.M.Holo _ _ (T.b x)
    rw [hx.2]
    have hh := hh.on_smaller (B' := B) (by linarith)
    exact ⟨hh.analytic,hh.symmetric,hh.bounded,hh.rate⟩
  filter_upwards [hT,eventually_all.mpr hs] with x hx hs i
  change Real.exp (D.M.realPath (T.a x) (T.b x) i 0) = _
  rw [← h.realPath,hx.1,hx.2]
  exact hs i
end Hilbert16.Insertion.System.Vicinity
end
end -- module Hilbert16.Flags.VicinityTest
section -- module Hilbert16.Insertion.Thick
noncomputable section
open Filter Set Function Topology Asymptotics
namespace Hilbert16.Elimination.Box
variable (B : Box)
public def translate (p : ℕ × B.X) := B.x p.1 + p.2
public def drift := map B.translate (atTop ×ˢ 𝓝 0)
theorem translates {ι : Type} {l : Filter ι} {σ : ι → ℕ} (hσ : Tendsto σ l atTop) {p : ι → B.X}
    (hp : Tendsto (fun i => p i - B.x (σ i)) l (𝓝 0)) : Tendsto p l B.drift := by
  refine ((tendsto_map (f := B.translate)).comp (hσ.prodMk hp)).congr' ?_
  exact Eventually.of_forall fun _ => add_sub_cancel _ _
public abbrev thick : Box := {B with free := B.drift, hx := B.translates tendsto_id (by simp)}
theorem thick_at (y : B.Y) :
    B.drift ×ˢ 𝓝 y = map (Prod.map B.translate id) ((atTop ×ˢ 𝓝 0) ×ˢ 𝓝 y) :=
  prod_map_left _ _ _
theorem drift_map (D : Box) (A : D.X →L[ℝ] B.X) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (he : Tendsto (fun i => A (D.x i) - B.x (σ i)) atTop (𝓝 0)) :
    Tendsto A D.drift B.drift := by
  rw [show D.drift = map _ _ from rfl,tendsto_map'_iff]
  apply B.translates (hσ.comp tendsto_fst)
  have hs : Tendsto (fun p : ℕ × D.X => A p.2) (atTop ×ˢ 𝓝 0) (𝓝 0) :=
    by simpa only [map_zero,comp_def] using (A.continuous.tendsto 0).comp
        (show Tendsto Prod.snd (atTop ×ˢ 𝓝 (0:D.X)) (𝓝 0) from tendsto_snd)
  have h := (he.comp tendsto_fst).add hs
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun p => by dsimp [translate]; rw [map_add]; abel)
variable {B}
theorem Correction.displacement (H : Correction B) :
    Tendsto (fun i => H.q i - B.atHit i) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [← dist_eq_norm,dist_comm] using H.small)
theorem Correction.free_shift (H : Correction B) :
    Tendsto (fun i => H.box.x i - B.x i) atTop (𝓝 0) :=
  (continuous_fst.tendsto 0).comp H.displacement
theorem Correction.thick (H : Correction B) : H.box.drift = B.drift := by
  have ht : Tendsto (fun i => B.x i - H.box.x i) atTop (𝓝 0) := by
    simpa only [neg_sub,neg_zero] using H.free_shift.neg
  have h₁ := B.drift_map H.box (ContinuousLinearMap.id ℝ _) tendsto_id H.free_shift
  have h₂ := H.box.drift_map B (ContinuousLinearMap.id ℝ _) tendsto_id ht
  exact le_antisymm (tendsto_id'.mp h₁) (tendsto_id'.mp h₂)
theorem Correction.ranges_thick (H : Correction B) : H.box.ranges ≤ B.thick.ranges :=
  prod_mono_left _ (B.translates tendsto_id H.free_shift)
end Hilbert16.Elimination.Box
namespace Hilbert16.Insertion.System
open Flags Elimination
variable {α : Type} (D : System α)
theorem thick_ordered (y : Y D.f) : D.Ordered id (D.box.drift ×ˢ 𝓝 y) := by
  let q := Prod.map D.box.translate (@id (Y D.f))
  let U : D.Vicinity q ((atTop ×ˢ 𝓝 0) ×ˢ 𝓝 y) :=
    ⟨_,tendsto_fst.comp tendsto_fst,y,tendsto_snd,by
      simpa only [q,Prod.map_fst,Box.translate,comp_apply,add_sub_cancel_left] using
        (show Tendsto (fun p : (ℕ × X D.f) × Y D.f => p.1.2) ((atTop ×ˢ 𝓝 0) ×ˢ 𝓝 y) (𝓝 0) from
          tendsto_snd.comp tendsto_fst)⟩
  rw [D.box.thick_at]
  exact ⟨fun j => tendsto_map'_iff.mpr (U.ordered.grows j),fun h => isLittleO_map.mpr (U.ordered.less h)⟩
public def thickScales : Scales D.box.thick (D.n+1) where
  Z := D.W.Z
  grows y i := (D.thick_ordered y).grows i.rev
  separated y _ _ h := (D.thick_ordered y).less (Fin.rev_lt_rev.mpr h)
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Insertion.Thick
section -- module Hilbert16.Flags.ThickInterior
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.System
open Flags Layout Elimination
variable {α β Y : Type} {D : System α} {q : β → Space D.f}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [LocallyCompactSpace Y]
  {ord : β → Y} {bg : Fin (D.n+1) → Y → ℂ} {y : Y}
theorem Vicinity.interior {m : Ultrafilter β} (U : D.Vicinity q (m : Filter β)) (hD : D.Total)
    (hy : Tendsto ord (m : Filter β) (𝓝 y)) (hl : ∀ᶠ w in (m : Filter β), D.linked id bg (q w,ord w)) :
    Tendsto (fun w => D.sensed id (q w,ord w)) (m : Filter β) (D.M.interiorFilter bg y) := by
  rintro s ⟨J,hJ,d,hA⟩
  obtain ⟨K,hk,hc,hs⟩ := compact_refine hJ
  obtain ⟨A,hA,B,T,hd,hb,hM,he⟩ := (hA.and (U.tests hD d)).exists
  let o := fun w : β × ℂ => ord w.1
  have hi : T.Inputs bg J K o := by
    refine ⟨hs,⟨hc,(hy.comp (T.anchor _ _)).eventually hk,.of_forall fun w =>
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ord w.1) w.2)⟩,?_,hM⟩
    filter_upwards [(T.anchor _ _).eventually hl,(T.anchor _ _).eventually hb] with w hw hb i hi
    rw [hb]
    exact hw i hi
  change ∀ᶠ w in (m : Filter β),D.sensed id (q w,ord w) ∈ s
  filter_upwards [he,T.every.mp (hA T hi)] with w he ha
  have hb := (T.back d w).le.trans (hd w)
  have hp : T.point o (w,0) = D.sensed id (q w,ord w) := by
    refine Prod.ext (funext fun i => ?_) rfl
    change _ = (D.node i.rev.rev (q w):ℂ)
    rw [Fin.rev_rev]
    exact ((T.D w).scale_ray _ hb).trans (congrArg Complex.ofReal (he i))
  rw [← hp]
  exact ha 0 (((T.D w).core_iff ⟨one_pos,le_rfl⟩).mpr ⟨(T.D w).ray_sector _ hb,(T.D w).ray_margin _ hb⟩) (hd w)
theorem thick_interior {l : Filter β} {b : D.box.Y} (hD : D.Total)
    (hq : Tendsto q l (D.box.drift ×ˢ 𝓝 b)) (hy : Tendsto ord l (𝓝 y))
    (hl : ∀ᶠ w in l, D.linked id bg (q w,ord w)) :
    Tendsto (fun w => D.sensed id (q w,ord w)) l (D.M.interiorFilter bg y) := by
  let S := {w | D.linked id bg w}
  have ht : Tendsto (fun w => (q w,ord w)) l (((D.box.drift ×ˢ 𝓝 b) ×ˢ 𝓝 y) ⊓ 𝓟 S) :=
    tendsto_inf.mpr ⟨hq.prodMk hy,tendsto_principal.mpr hl⟩
  refine Tendsto.comp (g := D.sensed id) ?_ ht
  let u := Prod.map D.box.translate (@id D.box.Y)
  let k := ((atTop : Filter ℕ) ×ˢ 𝓝 (0:D.box.X)) ×ˢ 𝓝 b
  let U : D.Vicinity u k := ⟨_,tendsto_fst.comp tendsto_fst,b,tendsto_snd,by
    simpa only [u,Prod.map_fst,Box.translate,comp_apply,add_sub_cancel_left] using
      (show Tendsto (fun p : (ℕ × D.box.X) × D.box.Y => p.1.2) k (𝓝 0) from tendsto_snd.comp tendsto_fst)⟩
  rw [D.box.thick_at,prod_map_left,← map_inf_principal_preimage,tendsto_map'_iff,Tendsto,map_le_iff_le_comap,le_iff_ultrafilter]
  intro m hm
  rw [← map_le_iff_le_comap]
  exact (U.comp (tendsto_fst.mono_left (hm.trans inf_le_left))).interior hD
    (tendsto_snd.mono_left (hm.trans inf_le_left)) (le_principal_iff.mp (hm.trans inf_le_right))
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [LocallyCompactSpace Y] in
theorem add_drift {l : Filter β} {x v : β → D.box.X} (hx : Tendsto x l D.box.free) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun w => x w + v w) l D.box.drift := by
  refine Tendsto.comp (g := fun w : D.box.X × D.box.X => w.1 + w.2) ?_ (hx.prodMk hv)
  rw [show D.box.free = map D.box.x atTop from rfl,prod_map_left,tendsto_map'_iff]
  exact tendsto_map
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Flags.ThickInterior
section -- module Hilbert16.Flags.FreeSpan
noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Elimination.Scales
open Flags
variable {B : Box} {n : ℕ} (D : Scales B (n+1)) {a : Exponent (n+1)}
lemma outgrows_last (h : a < 0) (y : B.Y) : Tendsto (D.monomial a / D.Z (Fin.last n)) (B.free ×ˢ 𝓝 y) atTop := by
  let j := Fin.last n
  obtain ⟨i,hi,hp⟩ := neg_pos.mpr h
  change 0 < ofLex (-a) i at hp
  have hs (k : Fin (n+1)) (hk : k ≠ i) (hn : ofLex (-a) k ≠ 0) : D.Z k =o[B.free ×ˢ 𝓝 y] D.Z i := by
    rcases lt_or_gt_of_ne hk with he | he
    · exact (hn (hi k he).symm).elim
    exact D.separated y i k he
  have hj : D.Z j =O[B.free ×ˢ 𝓝 y] D.Z i := by
    rcases (Fin.le_last i).eq_or_lt with he|he
    · rw [he]
    exact (D.separated y i j he).isBigO
  have hz := D.grows y j
  have hl := ((log_littleO hz).trans_isBigO hj).neg_left
  have ht := grows_of_remainder (D.grows y i) hp (dominant_sum hl hs)
  change Tendsto (D.charge (-a) + (-log (D.Z j))) _ _ at ht
  rw [charge_neg] at ht
  refine (Real.tendsto_exp_atTop.comp ht).congr' ?_
  filter_upwards [hz.eventually_gt_atTop 0] with w hw
  change Real.exp (-D.charge a w + -Real.log (D.Z j w)) = _
  rw [← sub_eq_add_neg,Real.exp_sub,Real.exp_log hw]
  rfl
end Hilbert16.Elimination.Scales
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Transfer
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
public def horizontal (v : B.X) (w : B.X × B.Y) (t : ℝ) := (w.1 + t • v,w.2)
public def span (v : B.X) (w : (B.X × B.Y) × ℝ) : Space D.f := (G.free (w.1.1 + w.2 • v),G.state w.1)
public def spanPoint (v : B.X) (w : (B.X × B.Y) × ℝ) := D.sensed id (G.span v w,incline B.Y w.1.2)
public def alongFree (B : Box) (y : B.Y) := (B.free ×ˢ 𝓝 y) ×ˢ 𝓝 (0:ℝ)
lemma span_drift (v : B.X) (y : B.Y) : Tendsto (Prod.fst ∘ G.span v) (alongFree B y) D.box.drift := by
  have hs : Tendsto (fun t : ℝ => t • G.free v) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_smul] using ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).smul_const (G.free v))
  have ht : Tendsto (fun w : (B.X × B.Y) × ℝ => G.free w.1.1) (alongFree B y) D.box.free :=
    G.inputs.comp (tendsto_fst.comp tendsto_fst)
  exact (System.add_drift ht (hs.comp tendsto_snd)).congr' (.of_forall fun _ => by simp [span])
lemma span_snd (v : B.X) {y : B.Y} (m : Ultrafilter ((B.X × B.Y) × ℝ)) (hm : (m : Filter _) ≤ alongFree B y) :
    ∃ c, Tendsto (G.span v) (m : Filter _) (D.box.drift ×ˢ 𝓝 c) := by
  obtain ⟨K,hK,hb⟩ := G.bounded y
  have ht : K ∈ m.map (Prod.snd ∘ G.span v) := hm (tendsto_fst.eventually hb)
  obtain ⟨c,_,hc⟩ := hK.ultrafilter_le_nhds' _ ht
  exact ⟨c,((G.span_drift v y).mono_left hm).prodMk hc⟩
lemma span_growth (v : B.X) (y : B.Y) {e : Exponent (D.n+1)} (he : e < 0) :
    Tendsto ((D.W.monomial e / D.W.Z (Fin.last D.n)) ∘ G.span v) (alongFree B y) atTop := by
  rw [Tendsto,map_le_iff_le_comap,le_iff_ultrafilter]
  intro m hm
  rw [← map_le_iff_le_comap]
  obtain ⟨c,hc⟩ := G.span_snd v m hm
  exact (D.thickScales.outgrows_last he c).comp hc
variable {G} (h : G.Linked bg)
include h
theorem Linked.span_interior (v : B.X) :
    ∀ᶠ y in 𝓝 B.b, Tendsto (G.spanPoint v) (alongFree B y) (D.M.interiorFilter bg (incline B.Y y)) := by
  filter_upwards [Box.ordinary_near (h.agrees.filter_mono B.ranges_le_nearby)] with y he
  rw [Tendsto,map_le_iff_le_comap,le_iff_ultrafilter]
  intro m hm
  rw [← map_le_iff_le_comap]
  obtain ⟨c,hc⟩ := G.span_snd v m hm
  have ht : Tendsto Prod.fst (m : Filter ((B.X × B.Y) × ℝ)) (B.free ×ˢ 𝓝 y) := (show Tendsto Prod.fst (alongFree B y) _ from tendsto_fst).mono_left hm
  exact System.thick_interior G.total hc (((incline B.Y).continuous.tendsto y).comp (tendsto_snd.comp ht)) (ht.eventually he)
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.FreeSpan
section -- module Hilbert16.Flags.SlopeContradiction
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Insertion
variable {X : Type} {l : Filter X} [l.NeBot] {f g : X → ℝ → ℝ} {r : X → ℝ} {a : ℝ}
lemma slope_contradiction
    (hf : ∀ᶠ w in l ×ˢ 𝓝 (0:ℝ),AnalyticAt ℝ (f w.1) w.2)
    (hg : ∀ᶠ w in l ×ˢ 𝓝 (0:ℝ),AnalyticAt ℝ (g w.1) w.2)
    (he : ∀ᶠ w in l,deriv (f w) =ᶠ[𝓝 0] g w)
    (ht : Tendsto (uncurry f) (l ×ˢ 𝓝 0) (𝓝 a))
    (hr : Tendsto r l atTop)
    (hl : ∀ᶠ w in l ×ˢ 𝓝 (0:ℝ),r w.1 ≤ |g w.1 w.2|) : False := by
  have hz := ht.eventually (ball_mem_nhds a (by norm_num : (0:ℝ)<1/2))
  obtain ⟨U,hU,J,hJ,hc⟩ := mem_prod_iff.mp (hf.and (hg.and (hl.and hz)))
  obtain ⟨R,hR,hK⟩ := Metric.mem_nhds_iff.mp hJ
  have hd := (tendsto_inv_atTop_zero.comp hr).eventually (ball_mem_nhds (0:ℝ) hR)
  obtain ⟨x,hx,he,hr,hd⟩ := (Filter.Eventually.and hU (he.and ((hr.eventually_gt_atTop 0).and hd))).exists
  let b := (r x)⁻¹
  have hp : 0 < b := inv_pos.mpr hr
  have hI : Icc 0 b ⊆ J := by
    intro t ht
    refine hK ?_
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    change b ∈ ball 0 R at hd
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp] at hd
    exact ht.2.trans_lt hd
  have h (t) (ht : t ∈ Icc 0 b) := hc (show (x,t) ∈ U ×ˢ J from ⟨hx,hI ht⟩)
  have ha : AnalyticOnNhd ℝ (f x) (Icc 0 b) := fun t ht => (h t ht).1
  have hg : AnalyticOnNhd ℝ (g x) (Icc 0 b) := fun t ht => (h t ht).2.1
  have hd : AnalyticOnNhd ℝ (deriv (f x)) (Icc 0 b) := fun t ht =>
    ((ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).analyticAt _).comp (ha _ ht).fderiv
  have h₀ : 0 ∈ Icc (0:ℝ) b := ⟨le_rfl,hp.le⟩
  have hb : b ∈ Icc (0:ℝ) b := ⟨hp.le,le_rfl⟩
  have heq := hd.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Icc h₀ he
  obtain ⟨t,ht,hs⟩ := exists_deriv_eq_slope (f x) hp ha.continuousOn
    (ha.differentiableOn.mono Ioo_subset_Icc_self)
  have ht := Ioo_subset_Icc_self ht
  have hv : r x ≤ |g x t| := (h t ht).2.2.1
  rw [← heq ht,hs,sub_zero,abs_div,abs_of_pos hp,le_div_iff₀ hp,show r x * b = 1 from mul_inv_cancel₀ hr.ne'] at hv
  have h₁ : dist (f x 0) a < 1/2 := (h 0 h₀).2.2.2
  have h₂ : dist (f x b) a < 1/2 := (h b hb).2.2.2
  rw [← Real.dist_eq] at hv
  linarith [dist_triangle_right (f x b) (f x 0) a]
end Hilbert16.Insertion
end
end -- module Hilbert16.Flags.SlopeContradiction
section -- module Hilbert16.Flags.SpanReading
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Transfer Elimination Complexify
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B) (v : B.X)
public def spanRead (U : Tree D.n (ComplexSpace B.Y) (D.n+1)) (w : B.X × B.Y) (t : ℝ) :=
  (U.root (G.spanPoint v (w,t))).re
public def spanPower (e : Exponent (D.n+1)) (w : B.X × B.Y) (t : ℝ) := D.W.monomial e (G.span v (w,t))
lemma analytic_span (w : B.X × B.Y) (t : ℝ) : AnalyticAt ℝ (fun t => G.span v (w,t)) t := by
  have ht : AnalyticAt ℝ (fun t : ℝ => w.1 + t • v) t :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact ((G.free.analyticAt _).comp ht).prod (analyticAt_const (v := G.state w))
lemma analytic_spanPoint (w : B.X × B.Y) (t : ℝ) : AnalyticAt ℝ (fun t => G.spanPoint v (w,t)) t := by
  change AnalyticAt ℝ (fun t => (fun i : Fin (D.n+1) => (D.node i.rev.rev (G.span v (w,t)):ℂ),incline B.Y w.2)) t
  refine (AnalyticAt.pi fun i : Fin (D.n+1) => ?_).prod analyticAt_const
  exact (Complex.ofRealCLM.analyticAt _).comp (((D.spec i.rev.rev).1 _).comp (G.analytic_span v w t))
lemma analytic_spanPower (e : Exponent (D.n+1)) (w : B.X × B.Y) (t : ℝ) :
    AnalyticAt ℝ (G.spanPower v e w) t :=
  (D.W.analytic_monomial (fun i => (D.spec i.rev).1 _) e).comp (G.analytic_span v w t)
lemma deriv_horizontal (w : B.X × B.Y) (t : ℝ) : HasDerivAt (horizontal v w) (v,0) t := by
  have he : horizontal v w = fun t => w + t • (v,0) := by ext <;> simp [horizontal]
  rw [he]
  simpa only [one_smul,id_eq] using (((hasDerivAt_id t).smul_const ((v,0) : B.X × B.Y)).const_add w)
lemma horizontal_zero (w : B.X × B.Y) : Tendsto (horizontal v w) (𝓝 0) (𝓝 w) := by
  have ht := (deriv_horizontal v w 0).continuousAt.tendsto
  rwa [show horizontal v w 0 = w by simp [horizontal]] at ht
variable {G} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {U : Tree D.n (ComplexSpace B.Y) (D.n+1)} {f : B.Scalar}
include h
lemma Linked.span_eq : ∀ᶠ w in B.ranges, ∀ᶠ t in 𝓝 (0:ℝ),
    G.spanPoint v (w,t) = G.pointAt (incline B.Y) Prod.snd (horizontal v w t) := by
  filter_upwards [eventually_bind.mp h.agrees] with w hw
  filter_upwards [(horizontal_zero v w).eventually hw] with t ht
  have he (i) (hi : D.M.dep i) : D.bg i (G.state w) = D.bg i (G.state (horizontal v w t)) :=
    Complex.ofReal_injective ((hw.self_of_nhds _ hi).symm.trans (ht _ hi))
  refine Prod.ext (funext fun i => ?_) rfl
  exact congrArg Complex.ofReal (System.same_nodes (p := G.span v (w,t))
    (q := G.push (horizontal v w t)) rfl he i.rev.rev)
lemma Linked.span_power_eq (e : Exponent (D.n+1)) :
    ∀ᶠ w in B.ranges,G.spanPower v e w =ᶠ[𝓝 0] G.W.monomial e ∘ horizontal v w := by
  filter_upwards [h.span_eq v] with w hw
  filter_upwards [hw] with t ht
  have he (i) : D.W.Z i (G.span v (w,t)) = G.W.Z i (horizontal v w t) := by
    have ha := Complex.ofReal_injective (congrFun (congrArg Prod.fst ht) i.rev)
    change D.W.Z i.rev.rev _ = G.W.Z i.rev.rev _ at ha
    rwa [Fin.rev_rev] at ha
  simp only [spanPower,comp_apply,Scales.monomial,Scales.charge,Finset.sum_apply,Pi.smul_apply,he]
lemma Linked.span_read_eq (he : U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ f) :
    ∀ᶠ w in B.ranges, G.spanRead v U w =ᶠ[𝓝 0] f ∘ horizontal v w := by
  filter_upwards [h.span_eq v,eventually_bind.mp he] with w hw he
  filter_upwards [hw,(horizontal_zero v w).eventually he] with t ht he
  rw [spanRead,ht]
  exact congrArg Complex.re he
lemma Linked.span_limit (hu : D.M.LocalResolved bg (incline B.Y B.b) U) :
    ∀ᶠ y in 𝓝 B.b, (∀ᶠ w in alongFree B y, AnalyticAt ℝ (G.spanRead v U w.1) w.2) ∧
      Tendsto (uncurry (G.spanRead v U)) (alongFree B y) (𝓝 (U.centerValue (incline B.Y y)).re) := by
  filter_upwards [h.span_interior v,((incline B.Y).continuous.tendsto _).eventually hu.core] with y ht hu
  refine ⟨?_,Complex.continuous_re.continuousAt.tendsto.comp (hu.2.2.comp ht)⟩
  filter_upwards [ht.eventually hu.2.1] with w ha
  exact (Complex.reCLM.analyticAt _).comp ((ha.restrictScalars (𝕜 := ℝ)).comp_of_eq (G.analytic_spanPoint v w.1 w.2) rfl)
lemma Linked.span_derivative {V : Tree D.n (ComplexSpace B.Y) (D.n+1)} {e : Exponent (D.n+1)}
    (ha : ∀ᶠ w in B.nearby, AnalyticAt ℝ f w)
    (he : U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ f)
    (hf : V.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby]
      Complex.ofReal ∘ G.W.normalize e (Scales.diff f (v,0))) :
    ∀ᶠ w in B.ranges,deriv (G.spanRead v U w) =ᶠ[𝓝 0] G.spanPower v e w * G.spanRead v V w := by
  filter_upwards [h.span_read_eq v he,h.span_read_eq v hf,h.span_power_eq v e,eventually_bind.mp ha] with w hu hv hp ha
  filter_upwards [hu.deriv,hv,hp,(horizontal_zero v w).eventually ha] with t hu hv hp ha
  have ht := (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t (deriv_horizontal v w t)).deriv
  rw [hu,ht,Pi.mul_apply,hv,hp,comp_apply,comp_apply,Scales.normalize,Pi.div_apply,mul_div_cancel₀ _ (G.W.pos _ _).ne']
  rfl
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.SpanReading
section -- module Hilbert16.Flags.SpanGrowth
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Transfer Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B) (v : B.X)
lemma span_last (w : (B.X × B.Y) × ℝ) :
    D.W.Z (Fin.last D.n) (G.span v w) = G.W.Z (Fin.last D.n) w.1 + w.2 * G.free v (D.index D.M.zero_free) := by
  change D.node (Fin.last D.n).rev _ = D.node (Fin.last D.n).rev _ + _
  rw [Fin.rev_last,D.free_node D.M.zero_free]
  change G.free (w.1.1 + w.2 • v) _ = G.free w.1.1 _ + w.2 * G.free v _
  simp
lemma span_last_large (y : B.Y) :
    ∀ᶠ w in alongFree B y, 0 < D.W.Z (Fin.last D.n) (G.span v w) ∧
      G.W.Z (Fin.last D.n) w.1 ≤ 2*D.W.Z (Fin.last D.n) (G.span v w) := by
  have ha : Tendsto (fun w => w.2 * G.free v (D.index D.M.zero_free)) (alongFree B y) (𝓝 0) := by
    have ht : Tendsto Prod.snd (alongFree B y) (𝓝 (0:ℝ)) := tendsto_snd
    simpa only [zero_mul] using ht.mul_const (G.free v (D.index D.M.zero_free))
  have hb : Tendsto (fun w => G.W.Z (Fin.last D.n) w.1) (alongFree B y) atTop :=
    (G.W.grows y _).comp tendsto_fst
  filter_upwards [ha.eventually_const_lt (by norm_num : (-1:ℝ)<0),hb.eventually_gt_atTop 2] with w ha hb
  rw [G.span_last v]
  constructor <;> linarith
lemma span_growth_bound {e : Exponent (D.n+1)} (he : e < 0)
    {y : B.Y} {s : (B.X × B.Y) × ℝ → ℝ} {c : ℝ}
    (hs : Tendsto s (alongFree B y) (𝓝 c)) (hc : c ≠ 0) :
    ∀ᶠ w in alongFree B y, G.W.Z (Fin.last D.n) w.1 ≤ |G.spanPower v e w.1 w.2 * s w| := by
  have ht := (G.span_growth v y he).atTop_mul_pos (abs_pos.mpr hc) hs.abs
  filter_upwards [G.span_last_large v y,ht.eventually_ge_atTop 2] with w hw ht
  rw [abs_mul,show |G.spanPower v e w.1 w.2| = D.W.monomial e (G.span v w) from abs_of_pos (D.W.pos _ _)]
  refine hw.2.trans ?_
  change 2 ≤ D.W.monomial e (G.span v w) / D.W.Z (Fin.last D.n) (G.span v w) * |s w| at ht
  rwa [div_mul_eq_mul_div,le_div_iff₀ hw.1] at ht
variable {G} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg) {f : B.Scalar}
include h
theorem Linked.horizontal_nonnegative (hf : f ∈ (G.presented bg).full) (hb : B.BoundedValues f)
    (H : G.W.First (Scales.diff f (v,0))) : 0 ≤ H.order := by
  by_contra! hn
  have hp := h.probe
  obtain ⟨U,hU,hu⟩ := hp.bounded_trim (mem hf) hb
  have hr := hp.presented_normalize h.differential (partials hf (v,0)) H.order
  obtain ⟨V,hV,hv⟩ := hp.bounded_trim (mem hr) (Box.bounded_of_limit H.limit.self_of_nhds)
  have hd := h.span_derivative v (Box.GermRing.analytic hf) hu hv
  apply H.nonzero
  filter_upwards [h.span_limit v hU,h.span_limit v hV,Box.ordinary_near hd,H.limit,hp.core_limit hV.core hv]
    with y hF hZ hd hl hu
  have : (B.free ×ˢ 𝓝 y).NeBot := (B.hx.prodMk (tendsto_const_nhds (x := y))).neBot
  have he : H.coeff y = (V.centerValue (incline B.Y y)).re := tendsto_nhds_unique hl hu
  rw [he,Pi.zero_apply]
  by_contra hc
  let g := fun w => G.spanPower v H.order w * G.spanRead v V w
  have ha : ∀ᶠ w in alongFree B y, AnalyticAt ℝ (g w.1) w.2 :=
    hZ.1.mono fun w hw => (G.analytic_spanPower v _ w.1 w.2).mul hw
  exact slope_contradiction hF.1 ha hd hF.2 (G.W.grows y _) (G.span_growth_bound v hn hZ.2 hc)
theorem Linked.horizontal_limit (hf : f ∈ (G.presented bg).full) (hb : B.BoundedValues f) :
    ∃ c, Tendsto (Scales.diff f (v,0)) B.ranges (𝓝 c) := by
  rcases h.probe.presented_order (mem (partials hf (v,0))) with he|⟨⟨H⟩⟩
  · exact ⟨0,tendsto_const_nhds.congr' (he.filter_mono B.ranges_le_nearby).symm⟩
  rcases (h.horizontal_nonnegative v hf hb H).eq_or_lt with h₀|hp
  · have ht := H.limit.self_of_nhds
    rw [← h₀,Scales.normalize_zero] at ht
    exact ⟨_,ht⟩
  exact ⟨0,(H.small hp).self_of_nhds⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.SpanGrowth
section -- module Hilbert16.Flags.LinkedSlope
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Elimination Complexify Box.GermRing
private theorem _h48501_sum_rate {I X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Finset I} {f : I → X → Y}
    {p : Filter X} {U : X → ℝ} {k : ℕ} (hu : Tendsto U p atTop)
    (h : ∀ i ∈ s, JetRate p U id 0 k 0 (f i)) : JetRate p U id 0 k 0 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact JetRate.const hu _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hu
namespace StateGraph
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {f : B.Scalar} (hf : f ∈ (G.presented bg).full) (hb : B.BoundedValues f)
include h hf hb
theorem Linked.partial_limit (v : B.X × B.Y) : ∃ c, Tendsto (Scales.diff f v) B.ranges (𝓝 c) := by
  obtain ⟨c,hc⟩ := h.horizontal_limit v.1 hf hb
  obtain ⟨g,_,hg⟩ := (h.probe.presented_differentiated hf).bounded hb
  have hu : Tendsto (Scales.diff f (0,v.2)) B.ranges (𝓝 (axial g 1 v.2 B.b)) :=
    (hg.jets 1 v.2).congr' (hg.analytic.mono fun w hw => Scales.jet_one_eq_diff hw.differentiableAt _)
  refine ⟨_,(hc.add hu).congr' (.of_forall fun w => ?_)⟩
  unfold Scales.diff
  rw [← map_add]
  simp
theorem Linked.derivative_limit : ∃ T, Tendsto (fderiv ℝ f) B.ranges (𝓝 T) := by
  let X := B.X × B.Y
  let b := Module.finBasis ℝ X
  let a := fun i => ContinuousLinearMap.smulRightL ℝ X ℝ (b.coord i).toContinuousLinearMap
  have he : fderiv ℝ f = fun z => ∑ i, a i (Scales.diff f (b i) z) := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    change fderiv ℝ f z v = ∑ i, b.repr v i • fderiv ℝ f z (b i)
    simp only [← map_smul,← map_sum,b.sum_repr]
  rw [he]
  choose c hc using fun i => h.partial_limit hf hb (b i)
  exact ⟨∑ i, a i (c i),tendsto_finsetSum _ (fun i _ => ((a i).continuous.tendsto _).comp (hc i))⟩
theorem Linked.slope : BoundedSlope B.ranges f := by
  obtain ⟨T,hT⟩ := h.derivative_limit hf hb
  exact ⟨((Box.GermRing.analytic hf).filter_mono B.ranges_le_nearby).mono fun _ hx => hx.differentiableAt,
    ‖T‖+1,by positivity,hT.norm.eventually_le_const (lt_add_one _)⟩
theorem Linked.core : Core B.ranges f := by
  apply Core.of_rates (h.probe.presented_differentiated hf).analytic
  intro p hp U hu k
  induction k generalizing f with
  | zero =>
    obtain ⟨g,_,hg⟩ := (h.probe.presented_differentiated hf).bounded hb
    exact Implicit.Rate.bounded hu ((hg.values.mono_left hp).norm.eventually (eventually_le_nhds (lt_add_one _)))
  | succ k ih =>
    refine ⟨(ih hf hb).value,((h.probe.presented_differentiated hf).analytic.filter_mono hp).mono
      fun _ haz => haz.eventually_analyticAt.mono fun _ h' => h'.differentiableAt,?_⟩
    rw [sub_zero]
    let X := B.X × B.Y
    let b := Module.finBasis ℝ X
    let a := fun i => ContinuousLinearMap.smulRightL ℝ X ℝ (b.coord i).toContinuousLinearMap
    have he : fderiv ℝ f = fun z => ∑ i, a i (Scales.diff f (b i) z) := by
      funext z
      apply ContinuousLinearMap.ext
      intro v
      rw [sum_apply]
      change fderiv ℝ f z v = ∑ i, b.repr v i • fderiv ℝ f z (b i)
      simp only [← map_smul,← map_sum,b.sum_repr]
    rw [he]
    exact _h48501_sum_rate hu fun i _ => (ih (partials hf _) (partial_bounded (h.slope hf hb) _)).linear hu (a i)
end StateGraph
theorem stationary_slope {B : Chart} {F} (h : stationaryRules.Signed B F) (hb : B.box.BoundedValues F) :
    BoundedSlope B.box.ranges F := by
  cases h with
  | intro G hg hf => exact hg.choose_spec.slope (hg.choose_spec.universal_le hf) hb
end Hilbert16.Insertion
end
end -- module Hilbert16.Flags.LinkedSlope
section -- module Hilbert16.Flags.DeltaRing
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.GermRing
open Scales
variable {B : Box} {R : B.GermRing} {k : ℕ} {f g : B.Scalar}
public def complete (R : B.GermRing) : B.GermRing where
  ring := R.full
  constants c k := Layer.constants _ k c
  germ := GermRing.congr
lemma Operates.complete (h : R.Operates) : R.complete.Operates :=
  fun hf ht hs => operation h hf ht hs
lemma Layer.smul (h : R.Layer k f) (c : ℝ) : R.Layer k (c • f) :=
  (Layer.constants R k c).mul h
public structure Delta (R : B.GermRing) (k : ℕ) (f : B.Scalar) : Prop where
  analytic : ∀ᶠ q in B.nearby, AnalyticAt ℝ f q
  regular : ∀ v, R.Layer k (diff f v)
namespace Delta
theorem congr (hf : R.Delta k f) (he : f =ᶠ[B.nearby] g) : R.Delta k g := by
  have he' : ∀ᶠ q in B.ranges, f =ᶠ[𝓝 q] g := eventually_bind.mp he
  constructor
  · apply eventually_bind.mpr
    filter_upwards [hf.analytic.filter_mono B.ranges_le_nearby,he'] with q hq ha
    exact (hq.congr ha).eventually_analyticAt
  intro v
  refine (hf.regular v).congr (eventually_bind.mpr ?_)
  filter_upwards [he'] with q hq
  exact (hq.fderiv (𝕜 := ℝ)).mono (fun t ht => congrArg (fun d => d v) ht)
theorem affine (R : B.GermRing) (k : ℕ) (L : B.X × B.Y →L[ℝ] ℝ) (c : ℝ) :
    R.Delta k (fun q => L q + c) where
  analytic := .of_forall fun q => (L.analyticAt q).add analyticAt_const
  regular v := (Layer.constants R k (L v)).congr (.of_forall fun q => by
    simp [diff])
theorem smul (hf : R.Delta k f) (c : ℝ) : R.Delta k (c • f) where
  analytic := hf.analytic.mono fun _ ha => ha.const_smul
  regular v := ((hf.regular v).smul c).congr (hf.analytic.mono fun _ ha => by
    simp only [Pi.smul_apply,diff,fderiv_const_smul ha.differentiableAt,smul_apply])
theorem add (hf : R.Delta k f) (hg : R.Delta k g) : R.Delta k (f+g) where
  analytic := (hf.analytic.and hg.analytic).mono fun _ h => h.1.add h.2
  regular v := ((hf.regular v).add (hg.regular v)).congr ((hf.analytic.and hg.analytic).mono fun _ h => by
    simp only [Pi.add_apply,diff,fderiv_add h.1.differentiableAt h.2.differentiableAt,add_apply])
theorem sum {I : Type} {F : I → B.Scalar} (s : Finset I)
    (h : ∀ i ∈ s, R.Delta k (F i)) : R.Delta k (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hh := affine R k 0 0
    simpa only [zero_apply,add_zero,Finset.sum_empty,Pi.zero_def] using hh
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem exp (hf : R.Delta k f) (hr : R.Layer k (Real.exp ∘ f)) :
    R.Delta k (Real.exp ∘ f) where
  analytic := hf.analytic.mono fun _ h => h.rexp
  regular v := (hr.mul (hf.regular v)).congr (hf.analytic.mono fun _ h => by
    simp only [comp_def,Pi.mul_apply,diff,fderiv_exp h.differentiableAt,smul_apply,smul_eq_mul])
end Delta
lemma delta (h : f ∈ R.full) (k : ℕ) : R.Delta k f :=
  ⟨analytic h,fun v => partials h v k⟩
end Hilbert16.Elimination.Box.GermRing
end
end -- module Hilbert16.Flags.DeltaRing
section -- module Hilbert16.Flags.RecordedState
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)
  {f : B.Scalar} {h : D.box.Scalar}
public def Recorded := ∀ p : D.box.Y →L[ℝ] ℝ, p ∘ G.state ∈ G.chart.universal.full
lemma regular_layer (hf : G.W.Regular f) : G.chart.universal.Layer 0 f := by
  refine ⟨?_,hf.analytic G.scales_analytic⟩
  intro γ E C H bg h g P
  exact h.probe.regular_signed (P.regular_pull.regular G.scales_analytic H.scales_analytic hf)
theorem ordinary_full {s : B.Y → ℝ} (hs : AnalyticAt ℝ s B.b) : s ∘ Prod.snd ∈ G.chart.universal.full := by
  refine Operates.apply (R := G.chart.universal.complete) (Operates.complete G.chart.universal_operations) ?_ (Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)) hs
  intro p k
  induction k with
  | zero => exact G.regular_layer (G.W.regular_ordinary (p.analyticAt _))
  | succ k ih =>
    have hu := Delta.affine G.chart.universal k (p.comp (ContinuousLinearMap.snd ℝ _ _)) 0
    exact ⟨ih,(hu.congr (.of_forall fun _ => add_zero _)).regular⟩
public structure Recording (R : B.GermRing) : Prop where
  coordinate : ∀ p : D.box.Y →L[ℝ] ℝ, p ∘ G.state ∈ R.full
  operates : R.Operates
  power : ∀ e, G.W.monomial e ∈ R.ring
variable {G} {R : B.GermRing} (hr : G.Recording R)
include hr
theorem Recording.state {s : D.box.Y → ℝ} (hs : AnalyticAt ℝ s G.c) : s ∘ G.state ∈ R.full :=
  Operates.apply (R := R.complete) (Operates.complete hr.operates) hr.coordinate
    (Box.tendsto_nearby G.target (G.analytic.mono fun _ h => h.continuousAt)) hs
lemma Recording.exp_layer {k : ℕ} (hp : ∀ e, R.Layer k (G.W.monomial e))
    (hh : h ∈ D.W.forms) : R.Layer k ((Real.exp ∘ h) ∘ G.push) := by
  obtain ⟨a,p,c,he⟩ := hh
  have hu := hr.state (s := fun y => Real.exp (p y + c)) (((p.analyticAt _).add analyticAt_const).rexp)
  refine ((hp a).mul (hu k)).congr (.of_forall fun z => ?_)
  rw [G.mono]
  simp only [Pi.mul_apply,comp_apply,he,Scales.monomial,Real.exp_add,push]
lemma Recording.node_delta {k : ℕ} (hp : ∀ e, R.Layer k (G.W.monomial e))
    (i : Fin (D.n+1)) : R.Delta k (D.node i ∘ G.push) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : D.M.dep i
    · have hh (j) : R.Delta k (D.M.coeff i j • (D.node j ∘ G.push)) := by
        by_cases hc : D.M.coeff i j = 0
        · rw [hc,zero_smul]
          simpa only [zero_apply,add_zero,Pi.zero_def] using Delta.affine R k 0 0
        exact (ih j ((D.M.coeff_le_child hc).trans_lt (D.M.child_lt hi))).smul _
      have hb : D.bg i ∘ G.state ∈ R.full :=
        hr.state (((D.affine_bg i).choose.analyticAt _).add analyticAt_const)
      have ha : R.Delta k (D.logForm i ∘ G.push) := by
        refine ((Delta.sum Finset.univ fun j _ => hh j).add (delta hb k)).congr (.of_forall fun z => ?_)
        simp only [System.logForm,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,comp_apply,push]
      rw [D.exp_form hi]
      exact ha.exp (hr.exp_layer hp (D.log_form_mem i))
    rw [D.free_node hi]
    let L := ((ContinuousLinearMap.proj (D.index hi)).comp G.free.toContinuousLinearMap).comp
      (ContinuousLinearMap.fst ℝ B.X B.Y)
    exact (Delta.affine R k L 0).congr (.of_forall fun _ => add_zero _)
theorem Recording.monomial (a : Exponent (D.n+1)) : G.W.monomial a ∈ R.full := by
  intro k
  induction k generalizing a with
  | zero => exact ⟨hr.power a,(G.W.regular_monomial a).analytic G.scales_analytic⟩
  | succ k ih =>
    have hu : R.Delta k (G.W.charge a) :=
      Delta.sum _ fun i _ => (hr.node_delta ih i.rev).smul _
    have hv : R.Delta k (-G.W.charge a) := by simpa using hu.smul (-1)
    exact ⟨ih a,(hv.exp (ih a)).regular⟩
theorem Recording.exponential (hh : h ∈ D.W.forms) : (Real.exp ∘ h) ∘ G.push ∈ R.full :=
  fun k => hr.exp_layer (fun e => hr.monomial e k) hh
lemma Recording.derivative (i : Fin (D.n+1)) (v) : Scales.diff (G.W.Z i) v ∈ R.full :=
  fun k => (hr.node_delta (fun e => hr.monomial e k) i.rev).regular v
theorem Recording.normalize (hf : f ∈ R.full) (e : Exponent (D.n+1)) : G.W.normalize e f ∈ R.full := by
  refine Box.GermRing.congr (R.full.mul_mem hf (hr.monomial (-e))) (.of_forall fun w => ?_)
  change f w * G.W.monomial (-e) w = f w / G.W.monomial e w
  rw [eq_div_iff (G.W.pos _ _).ne',mul_assoc,← Pi.mul_apply,← Scales.add,neg_add_cancel,Scales.one,Pi.one_apply,mul_one]
omit hr
lemma Recorded.recording (h : G.Recorded) : G.Recording G.chart.universal :=
  ⟨h,G.chart.universal_operations,fun a => (G.regular_layer (G.W.regular_monomial a)).1⟩
theorem Recorded.monomial (hr : G.Recorded) (a : Exponent (D.n+1)) : G.W.monomial a ∈ G.chart.universal.full :=
  hr.recording.monomial a
theorem Recorded.exponential (hr : G.Recorded) (hh : h ∈ D.W.forms) :
    (Real.exp ∘ h) ∘ G.push ∈ G.chart.universal.full :=
  hr.recording.exponential hh
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.RecordedState
section -- module Hilbert16.Flags.RecordedWidth
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
lemma StateGraph.recorded_initial (ht : D.Total) : (StateGraph.initial D ht).Recorded :=
  fun p => (StateGraph.initial D ht).ordinary_full (p.analyticAt _)
lemma StateGraph.Recorded.sub (h : G.Recorded) (σ : ℕ → ℕ) (hs : StrictMono σ) : (G.sub σ hs).Recorded := by
  intro p
  change p ∘ G.state ∈ (G.chart.sub σ hs).universal.full
  rw [Chart.universal_sub]
  exact h p
lemma Parameter.recorded (P : Parameter) (h : G.Recorded) : (P.graph G).Recorded :=
  fun p => P.universal G (h p)
lemma StateGraph.Recorded.restrict {E : Box} {H : StateGraph D E} {e : E.X × E.Y → B.X × B.Y}
    (h : G.Recorded) (he : H.push =ᶠ[E.nearby] G.push ∘ e)
    (hp : ∀ f ∈ G.chart.universal.full, f ∘ e ∈ H.chart.universal.full) : H.Recorded :=
  fun p => Box.GermRing.congr (hp _ (h p)) (he.symm.fun_comp (p ∘ Prod.snd))
theorem GraphLift.recorded {w} (P : GraphLift G w) (h : G.Recorded) : P.graph.Recorded := by
  intro p
  let q := p.comp P.T.add.fill
  let u := q.comp (ContinuousLinearMap.inl ℝ D.box.Y P.T.add.Extra)
  let v := q.comp (ContinuousLinearMap.inr ℝ D.box.Y P.T.add.Extra)
  let y := v.comp (ContinuousLinearMap.snd ℝ B.Y P.T.add.Extra)
  have hu := P.universal (h u)
  have hv := P.graph.ordinary_full (y.analyticAt _)
  refine Box.GermRing.congr (P.graph.chart.universal.full.add_mem hu hv) (.of_forall fun z => ?_)
  change q (G.state (P.old z),0) + q (0,z.2.2) = q (G.state (P.old z),z.2.2)
  rw [← map_add]
  simp
theorem GraphLift.intrinsic_width {L : HitFloor} (P : GraphLift G (Reexpansion.clock L)) (h : G.Recorded) :
    P.liftWidth ∈ P.graph.chart.universal.full :=
  (P.recorded h).exponential (P.E.W.forms.neg_mem P.T.log_form)
theorem StateGraph.Recorded.tame {bg} (h : G.Recorded) (hl : G.Linked bg) : G.Tame := by
  let b := Module.finBasis ℝ D.box.Y
  let a := fun i => (b.coord i).toContinuousLinearMap
  have hu (i) : BoundedSlope B.ranges (a i ∘ G.state) :=
    hl.slope (hl.universal_le (h _)) (Box.bounded_of_limit (((a i).continuous.tendsto _).comp G.target))
  have hs (s : Finset (Fin (Module.finrank ℝ D.box.Y))) :
      BoundedSlope B.ranges (fun w => ∑ i ∈ s,a i (G.state w) • b i) := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact BoundedSlope.linear (0 : B.X × B.Y →L[ℝ] D.box.Y)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have ht := (hu i).map ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i))
      exact (ht.pair ih).map (ContinuousLinearMap.fst ℝ D.box.Y D.box.Y + ContinuousLinearMap.snd ℝ D.box.Y D.box.Y)
  have he : (fun w => ∑ i,a i (G.state w) • b i) = G.state := funext fun w => b.sum_repr _
  change BoundedSlope B.ranges G.state
  rw [← he]
  exact hs Finset.univ
end Hilbert16.Insertion
end
end -- module Hilbert16.Flags.RecordedWidth
section -- module Hilbert16.Flags.Freezing.TraceAssign
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y}
lemma JetTrace.sub {F G : Point n Y → ℂ} {g u : Y → ℂ}
    (hf : L.JetTrace bg y F g) (hg : L.JetTrace bg y G u) :
    L.JetTrace bg y (F-G) (g-u) := by
  let T := fun x (i : Bool) => if i then G x else F x
  let t := fun x (i : Bool) => if i then u x else g x
  have ht : ∀ i, L.JetTrace bg y (fun w => T w i) (fun w => t w i) := by
    rintro (_|_)
    · exact hf
    exact hg
  let P := (ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ) - ContinuousLinearMap.proj true
  exact JetTrace.operation ht (P.analyticAt _)
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Point n Y → E} {u v : Y → E}
lemma JetTraceMap.sub (hf : L.JetTraceMap bg y U u) (hg : L.JetTraceMap bg y V v) :
    L.JetTraceMap bg y (U-V) (u-v) := by
  intro p
  have h := JetTrace.sub (F := p ∘ U) (g := p ∘ u) (G := p ∘ V) (u := p ∘ v) (hf p) (hg p)
  exact JetTrace.congr h (Eventually.of_forall fun _ => (map_sub p _ _).symm)
    (Eventually.of_forall fun _ => (map_sub p _ _).symm)
lemma JetTrace.add {F G : Point n Y → ℂ} {g u : Y → ℂ}
    (hf : L.JetTrace bg y F g) (hg : L.JetTrace bg y G u) :
    L.JetTrace bg y (F+G) (g+u) := by
  let T := fun x (i : Bool) => if i then G x else F x
  let t := fun x (i : Bool) => if i then u x else g x
  have ht : ∀ i, L.JetTrace bg y (fun w => T w i) (fun w => t w i) := by
    rintro (_|_)
    · exact hf
    exact hg
  let P := (ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ) + ContinuousLinearMap.proj true
  exact JetTrace.operation ht (P.analyticAt _)
lemma JetTraceMap.add (hf : L.JetTraceMap bg y U u) (hg : L.JetTraceMap bg y V v) :
    L.JetTraceMap bg y (U+V) (u+v) := by
  intro p
  have h := JetTrace.add (F := p ∘ U) (g := p ∘ u) (G := p ∘ V) (u := p ∘ v) (hf p) (hg p)
  exact JetTrace.congr h (Eventually.of_forall fun _ => (map_add p _ _).symm)
    (Eventually.of_forall fun _ => (map_add p _ _).symm)
variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {b : E}
theorem JetTraceMap.assign (hf : L.JetTraceMap bg y U u) (hb : u y = b)
    {F : Point n (Y × E) → ℂ} {g : Y × E → ℂ} (hg : L.JetTrace (liftBG bg E) (y,b) F g) :
    L.JetTrace bg y (F ∘ insertArg U) (g ∘ graphArg u) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let H := fun x : Point n (Y × E) => x.2.2 - U (below x)
  let h := fun x : Y × E => x.2 - u x.1
  have ha : L.JetTraceMap (liftBG bg E) (y,b) (fun x => x.2.2) Prod.snd :=
    fun p => JetTrace.ordinary ((p.analyticAt _).comp analyticAt_snd)
  have hh : L.JetTraceMap (liftBG bg E) (y,b) H h :=
    ha.sub (hf.pull (x := (y,b)) (r := Prod.fst) analyticAt_fst)
  have hd : (fderiv ℂ (fun t => h (y,t)) b).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℂ E,?_⟩
    exact ((hasFDerivAt_id (𝕜 := ℂ) b).sub_const (u y)).fderiv.symm
  obtain ⟨s⟩ := hh.solve (by simp [h,hb]) hd
  refine (s.eval hg).congr ?_ ?_
  · filter_upwards [s.solves] with x hx
    exact congrArg (fun z => F (append (x,z))) (sub_eq_zero.mp hx)
  filter_upwards [s.solves_center] with x hx
  exact congrArg (fun z => g (x,z)) (sub_eq_zero.mp hx)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.TraceAssign
section -- module Hilbert16.Flags.TraceAssign
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y}
lemma TraceValue.sub {F G : Point n Y → ℂ} {g u : Y → ℂ}
    (hf : L.TraceValue bg y F g) (hg : L.TraceValue bg y G u) :
    L.TraceValue bg y (F-G) (g-u) := by
  let T := fun x (i : Bool) => if i then G x else F x
  let t := fun x (i : Bool) => if i then u x else g x
  have ht : ∀ i, L.TraceValue bg y (fun w => T w i) (fun w => t w i) := by
    rintro (_|_)
    · exact hf
    exact hg
  let P := (ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ) - ContinuousLinearMap.proj true
  exact TraceValue.operation ht (P.analyticAt _)
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Point n Y → E} {u v : Y → E}
lemma TraceMap.sub (hf : L.TraceMap bg y U u) (hg : L.TraceMap bg y V v) :
    L.TraceMap bg y (U-V) (u-v) := by
  intro p
  have h := TraceValue.sub (F := p ∘ U) (g := p ∘ u) (G := p ∘ V) (u := p ∘ v) (hf p) (hg p)
  exact TraceValue.congr h (Eventually.of_forall fun _ => (map_sub p _ _).symm)
    (Eventually.of_forall fun _ => (map_sub p _ _).symm)
lemma TraceValue.add {F G : Point n Y → ℂ} {g u : Y → ℂ}
    (hf : L.TraceValue bg y F g) (hg : L.TraceValue bg y G u) :
    L.TraceValue bg y (F+G) (g+u) := by
  let T := fun x (i : Bool) => if i then G x else F x
  let t := fun x (i : Bool) => if i then u x else g x
  have ht : ∀ i, L.TraceValue bg y (fun w => T w i) (fun w => t w i) := by
    rintro (_|_)
    · exact hf
    exact hg
  let P := (ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ) + ContinuousLinearMap.proj true
  exact TraceValue.operation ht (P.analyticAt _)
lemma TraceMap.add (hf : L.TraceMap bg y U u) (hg : L.TraceMap bg y V v) :
    L.TraceMap bg y (U+V) (u+v) := by
  intro p
  have h := TraceValue.add (F := p ∘ U) (g := p ∘ u) (G := p ∘ V) (u := p ∘ v) (hf p) (hg p)
  exact TraceValue.congr h (Eventually.of_forall fun _ => (map_add p _ _).symm)
    (Eventually.of_forall fun _ => (map_add p _ _).symm)
variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {b : E}
theorem TraceMap.assign (hf : L.TraceMap bg y U u) (hb : u y = b)
    {F : Point n (Y × E) → ℂ} {g : Y × E → ℂ} (hg : L.TraceValue (liftBG bg E) (y,b) F g) :
    L.TraceValue bg y (F ∘ insertArg U) (g ∘ graphArg u) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let H := fun x : Point n (Y × E) => x.2.2 - U (below x)
  let h := fun x : Y × E => x.2 - u x.1
  have ha : L.TraceMap (liftBG bg E) (y,b) (fun x => x.2.2) Prod.snd :=
    fun p => TraceValue.ordinary ((p.analyticAt _).comp analyticAt_snd)
  have hh : L.TraceMap (liftBG bg E) (y,b) H h :=
    ha.sub (hf.pull (x := (y,b)) (r := Prod.fst) analyticAt_fst)
  have hd : (fderiv ℂ (fun t => h (y,t)) b).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℂ E,?_⟩
    exact ((hasFDerivAt_id (𝕜 := ℂ) b).sub_const (u y)).fderiv.symm
  obtain ⟨s⟩ := hh.solve (by simp [h,hb]) hd
  refine (s.eval hg).congr ?_ ?_
  · filter_upwards [s.solves] with x hx
    exact congrArg (fun z => F (append (x,z))) (sub_eq_zero.mp hx)
  filter_upwards [s.solves_center] with x hx
  exact congrArg (fun z => g (x,z)) (sub_eq_zero.mp hx)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.TraceAssign
section -- module Hilbert16.Flags.TraceMotion
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {a : Frame β} {n q : ℕ}
  {L : Layout f l n} {H : Layout a m q}
  {X Y E : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [LocallyCompactSpace X]
  {c : Fin (q+1) → X → ℂ} {x : X} {y : Y}
section
omit [NormedSpace ℝ Y] in
lemma JetTraceMap.prod [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Point q X → E} {g : X → E} {U : Point q X → Y} {u : X → Y}
    (h : H.JetTraceMap c x F g) (k : H.JetTraceMap c x U u) :
    H.JetTraceMap c x (fun w => (F w,U w)) (fun w => (g w,u w)) := by
  intro p
  have hh := (h (p.comp (ContinuousLinearMap.inl ℂ E Y))).add
    (k (p.comp (ContinuousLinearMap.inr ℂ E Y)))
  have he (v : E) (z : Y) : p (v,0) + p (0,z) = p (v,z) := by rw [← map_add]; simp
  exact hh.congr (.of_forall fun _ => he _ _) (.of_forall fun _ => he _ _)
variable [IsScalarTower ℝ ℂ X] [ProperSpace X] [IsScalarTower ℝ ℂ Y] [FiniteDimensional ℂ Y]
omit [LocallyCompactSpace X] in
theorem UniformAction.jetMove [m.NeBot] {F : Point n Y → ℂ} {u : Y → ℂ}
    (h : L.UniformAction y F u) (R : L.RateMap H) (hR : R.Faithful) (hc : ∀ i,H.dep i → AnalyticAt ℂ (c i) x)
    {V : Point q X → Point q Y} {v : X → Point q Y}
    (hv : H.JetTraceMap c x V v) (he : v x = (0,y)) :
    H.JetTrace c x (fun w => F ((w.1 + (V w).1) ∘ R.index,(V w).2)) (fun z => u (v z).2) := by
  have : ProperSpace Y := FiniteDimensional.proper ℂ Y
  let r := fun w : X × Point q Y => ((w.1,(w.2.1,(0 : X))),w.2.2)
  have hr : AnalyticAt ℂ r (x,(0,y)) :=
    (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod analyticAt_const)).prod
      (analyticAt_snd.comp analyticAt_snd)
  exact hv.assign he ((h R hR hc).input.pull (r := r) hr)
end
omit [NormedSpace ℝ Y] in
lemma TraceMap.prod [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Point q X → E} {g : X → E} {U : Point q X → Y} {u : X → Y}
    (h : H.TraceMap c x F g) (k : H.TraceMap c x U u) :
    H.TraceMap c x (fun w => (F w,U w)) (fun w => (g w,u w)) := by
  intro p
  have hh := (h (p.comp (ContinuousLinearMap.inl ℂ E Y))).add
    (k (p.comp (ContinuousLinearMap.inr ℂ E Y)))
  have he (v : E) (z : Y) : p (v,0) + p (0,z) = p (v,z) := by rw [← map_add]; simp
  exact hh.congr (.of_forall fun _ => he _ _) (.of_forall fun _ => he _ _)
variable [IsScalarTower ℝ ℂ X] [ProperSpace X] [IsScalarTower ℝ ℂ Y] [FiniteDimensional ℂ Y]
omit [LocallyCompactSpace X] in
theorem UniformAction.move [m.NeBot] {F : Point n Y → ℂ} {u : Y → ℂ}
    (h : L.UniformAction y F u) (R : L.RateMap H) (hR : R.Faithful) (hc : ∀ i,H.dep i → AnalyticAt ℂ (c i) x)
    {V : Point q X → Point q Y} {v : X → Point q Y}
    (hv : H.TraceMap c x V v) (he : v x = (0,y)) :
    H.TraceValue c x (fun w => F ((w.1 + (V w).1) ∘ R.index,(V w).2)) (fun z => u (v z).2) := by
  have : ProperSpace Y := FiniteDimensional.proper ℂ Y
  let r := fun w : X × Point q Y => ((w.1,(w.2.1,(0 : X))),w.2.2)
  have hr : AnalyticAt ℂ r (x,(0,y)) :=
    (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod analyticAt_const)).prod
      (analyticAt_snd.comp analyticAt_snd)
  exact hv.assign he ((h R hR hc).displaced.input.pull (r := r) hr)
end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α I : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
include h
lemma Linked.trace_tuple [Fintype I] {u : B.X × B.Y → I → ℝ} {v : I → ℝ}
    (hm : ∀ i, (fun w => u w i) ∈ (G.presented bg).ring)
    (ht : Tendsto u B.nearby (𝓝 v)) :
    ∃ U V, D.M.TraceMap bg (incline B.Y B.b) U V ∧ V (incline B.Y B.b) = (fun i => (v i : ℂ)) ∧
      U ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] fun w i => (u w i : ℂ) := by
  classical
  have hh := tendsto_pi_nhds.mp ht
  choose T hT he using fun i => h.probe.bounded_trim (hm i) (Box.bounded_of_limit ((hh i).mono_left B.ranges_le_nearby))
  refine ⟨fun w i => (T i).root w,fun z i => (T i).centerValue z,TraceMap.pi (fun i => (hT i).germ),?_,?_⟩
  · have : B.nearby.NeBot := (B.hits.mono_right B.ranges_le_nearby).neBot
    funext i
    exact tendsto_nhds_unique (((hT i).germ.limit.comp h.probe.interior).congr' (he i))
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hh i))
  exact (eventually_all.mpr he).mono fun _ he => funext he
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.TraceMotion
section -- module Hilbert16.Flags.Slide
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Chart
open Flags Complexify Insertion Box.GermRing
variable {α : Type} {D : System α} {B : Box}
  (C : Chart) (G : StateGraph D B) (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ)
public structure Slide (g : B.X × B.Y → C.box.X × C.box.Y) where
  ambient : Tendsto g B.nearby C.box.nearby
  goes : Tendsto g B.ranges C.box.ranges
  index : Fin C.n → Fin (D.n+1)
  inc : StrictMono index
  dep : ∀ i, C.positive i → G.chart.positive (index i)
  offset : ∀ i, C.W.Z i.rev ∘ g - G.W.Z (index i).rev ∈ (G.presented bg).ring
  small : ∀ i, Tendsto (C.W.Z i.rev ∘ g - G.W.Z (index i).rev) B.nearby (𝓝 0)
  ordinary : ∀ p : C.box.Y →L[ℝ] ℝ, (p ∘ Prod.snd) ∘ g ∈ (G.presented bg).ring
variable {C G bg} {g : B.X × B.Y → C.box.X × C.box.Y} (P : C.Slide G bg g) (h : G.Linked bg)
include P in
lemma Slide.ord_limit : Tendsto (Prod.snd ∘ g) B.nearby (𝓝 C.box.b) :=
  (Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)).comp P.ambient
include P h in
lemma Slide.apply {s : C.box.Y → ℝ} (hs : AnalyticAt ℝ s C.box.b) :
    (s ∘ Prod.snd) ∘ g ∈ (G.presented bg).ring :=
  Operates.apply h.probe.operates P.ordinary P.ord_limit hs
variable {E : Chart} {r : C.box.X × C.box.Y → E.box.X × E.box.Y}
public def Cover.slide (Q : C.Cover G.chart g) : C.Slide G bg g where
  ambient := Q.ambient
  goes := Q.goes
  index := Q.index
  inc := Q.inc
  dep := Q.dep
  offset i := (G.presented bg).germ (G.presented bg).ring.zero_mem ((Q.scale i).mono fun _ h => (sub_eq_zero.mpr h).symm)
  small i := tendsto_const_nhds.congr' ((Q.scale i).mono fun _ h => (sub_eq_zero.mpr h).symm)
  ordinary p := by
    let L := project C.box.Y Complex.reCLM
    have ht := (p.analyticAt _).comp ((L.analyticAt _).comp
      ((Q.analytic.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _)))
    refine (G.presented bg).germ (mem (h.probe.presented_ordinary ht)) ?_
    exact Q.real.mono fun _ he => congrArg p ((congrArg L he).trans (project_re _ _))
public def Slide.comp (Q : E.Cover C r) : E.Slide G bg (r ∘ g) where
  ambient := Q.ambient.comp P.ambient
  goes := Q.goes.comp P.goes
  index := P.index ∘ Q.index
  inc := P.inc.comp Q.inc
  dep i hi := P.dep _ (Q.dep _ hi)
  offset i := (G.presented bg).germ (P.offset _) (((Q.scale i).symm.comp_tendsto P.ambient).sub .rfl)
  small i := (P.small _).congr' (((Q.scale i).symm.comp_tendsto P.ambient).sub .rfl)
  ordinary p := by
    let L := project E.box.Y Complex.reCLM
    have ht := (p.analyticAt _).comp ((L.analyticAt _).comp
      ((Q.analytic.restrictScalars (𝕜 := ℝ)).comp ((incline C.box.Y).analyticAt _)))
    refine (G.presented bg).germ (P.apply h ht) ?_
    exact (P.ambient.eventually Q.real).mono fun _ he => congrArg p ((congrArg L he).trans (project_re _ _))
end Hilbert16.Elimination.Chart
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β : Type} {B J : Box} {D : System α} {V : System β}
  {G : StateGraph D B} {H : StateGraph V J} {bh : Fin (V.n+1) → ComplexSpace J.Y → ℂ}
  {g : J.X × J.Y → B.X × B.Y} (P : G.chart.Slide H bh g)
public def rateSlide : D.M.RateMap V.M :=
  ⟨P.index,P.inc,fun i h => (H.positive_iff _).mp (P.dep _ ((G.positive_iff i).mpr h))⟩
lemma faithful_slide : (rateSlide P).Faithful :=
  faithful_of_shift _ P.goes fun i => ⟨0,(P.small i).mono_left J.ranges_le_nearby⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Slide
section -- module Hilbert16.Flags.MobileRing
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Chart
open Flags Complexify Insertion Box.GermRing
variable (C : Chart)
public def Mobile (f : C.Scalar) : Prop :=
  ∀ {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {bg}, G.Linked bg →
    ∀ {g}, C.Slide G bg g → f ∘ g ∈ (G.presented bg).ring
public def mobile : C.box.GermRing where
  ring :=
    { carrier := C.Mobile
      zero_mem' := by intro α D B G bg h g p; exact (G.presented bg).ring.zero_mem
      one_mem' := by intro α D B G bg h g p; exact (G.presented bg).ring.one_mem
      add_mem' := by intro f k hf hk α D B G bg h g p; exact (G.presented bg).ring.add_mem (hf h p) (hk h p)
      neg_mem' := by intro f hf α D B G bg h g p; exact (G.presented bg).ring.neg_mem (hf h p)
      mul_mem' := by intro f k hf hk α D B G bg h g p; exact (G.presented bg).ring.mul_mem (hf h p) (hk h p) }
  constants := by intro c α D B G bg h g p; exact (G.presented bg).constants c
  germ := by intro f k hf he α D B G bg h g p; exact (G.presented bg).germ (hf h p) (he.comp_tendsto p.ambient)
lemma mobile_operations : C.mobile.Operates := by
  intro I _ F b s hf ht hs α D B G bg h g P
  exact h.probe.operates (F := F ∘ g) (fun i => hf i h P) (ht.comp P.ambient) hs
variable {C} {E : Chart} {g : E.box.X × E.box.Y → C.box.X × C.box.Y} (P : C.Cover E g) {f : C.Scalar}
include P in
lemma Cover.mobile (h : f ∈ C.mobile.ring) : f ∘ g ∈ E.mobile.ring := by
  intro α D B G bg hg k Q
  exact h hg (Q.comp hg P)
lemma Cover.mobile_linear {a : E.box.X × E.box.Y →L[ℝ] C.box.X × C.box.Y} (P : C.Cover E a)
    (hf : f ∈ C.mobile.full) : f ∘ a ∈ E.mobile.full := by
  intro k
  induction k generalizing f with
  | zero => exact ⟨P.mobile (mem hf),(P.ambient.eventually (Box.GermRing.analytic hf)).mono (fun _ hx => hx.comp (a.analyticAt _))⟩
  | succ k ih =>
    refine ⟨ih hf,fun v => (ih (partials hf (a v))).congr ?_⟩
    filter_upwards [P.ambient.eventually (Box.GermRing.analytic hf)] with x hx
    exact (DFunLike.congr_fun (hx.differentiableAt.hasFDerivAt.comp x a.hasFDerivAt).fderiv v).symm
theorem mobile_le_universal : C.mobile.full ≤ C.universal.full := by
  intro f hf
  refine closed (P := fun g => g ∈ C.mobile.full) ?_ (fun _ h => Box.GermRing.analytic h)
    (fun _ h => partials h) hf
  exact fun _ h α D B G bg hg g P => (mem h) hg (P.slide hg)
theorem mobile_power (a : Exponent C.n) : C.W.monomial a ∈ C.mobile.ring := by
  intro α D B G bg h g P
  let R := G.presented bg
  let F := fun (i : Fin C.n) w => Real.exp (-ofLex a i * C.W.Z i (g w))
  have ht (i : Fin C.n) : F i ∈ R.ring := by
    let c := -ofLex a i
    let z := G.W.Z (P.index i.rev).rev
    let f := C.W.Z i ∘ g - z
    have hf := P.offset i.rev
    have hs := P.small i.rev
    rw [Fin.rev_rev] at hf hs
    have hz := h.probe.regular_signed (G.W.regular_exp (G.W.forms.smul_mem c (G.W.scale_mem (P.index i.rev).rev)))
    let p : (_root_.Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
    have hu := h.probe.operates (F := fun w _ => f w) (b := fun _ => 0) (s := fun y => Real.exp (c * p y))
      (fun _ => hf) (tendsto_pi_nhds.mpr fun _ => hs) ((analyticAt_const.mul (p.analyticAt _)).rexp)
    refine R.germ (R.ring.mul_mem hu hz) (.of_forall fun w => ?_)
    change Real.exp (c * (C.W.Z i (g w) - z w)) * Real.exp (c * z w) = Real.exp (c * C.W.Z i (g w))
    rw [← Real.exp_add,← mul_add,sub_add_cancel]
  refine R.germ (R.ring.prod_mem (t := Finset.univ) (fun i _ => ht i)) (.of_forall fun w => ?_)
  simp only [Scales.monomial,Scales.charge,comp_apply,Finset.prod_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    ← Finset.sum_neg_distrib,Real.exp_sum,neg_mul,F]
theorem mobile_ordinary {s : C.box.Y → ℝ} (hs : AnalyticAt ℝ s C.box.b) : s ∘ Prod.snd ∈ C.mobile.full := by
  refine Operates.apply (R := C.mobile.complete) (Operates.complete C.mobile_operations) ?_
    (Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)) hs
  intro p k
  induction k with
  | zero => exact ⟨fun {α D B G bg} _ {g} P => P.ordinary p,.of_forall fun _ => (p.analyticAt _).comp analyticAt_snd⟩
  | succ k ih =>
    have hu := Delta.affine C.mobile k (p.comp (ContinuousLinearMap.snd ℝ _ _)) 0
    exact ⟨ih,(hu.congr (.of_forall fun _ => add_zero _)).regular⟩
theorem mobile_sub (σ : ℕ → ℕ) (hs : StrictMono σ) : (C.sub σ hs).mobile.full = C.mobile.full := by
  let a := ContinuousLinearMap.id ℝ (C.box.X × C.box.Y)
  have h : C.Cover (C.sub σ hs) a := ⟨tendsto_id,tendsto_id,id,fun _ h => h,fun _ => .rfl,id,analyticAt_id,rfl,.of_forall fun _ => rfl⟩
  have k : (C.sub σ hs).Cover C a := ⟨tendsto_id,tendsto_id,id,fun _ h => h,fun _ => .rfl,id,analyticAt_id,rfl,.of_forall fun _ => rfl⟩
  exact le_antisymm (fun _ hf => k.mobile_linear hf) (fun _ hf => h.mobile_linear hf)
end Hilbert16.Elimination.Chart
end
end -- module Hilbert16.Flags.MobileRing
section -- module Hilbert16.Flags.MobileState
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
namespace StateGraph
public def Motion (G : StateGraph D B) := ∀ p : D.box.Y →L[ℝ] ℝ, p ∘ G.state ∈ G.chart.mobile.full
lemma Motion.recording (h : G.Motion) : G.Recording G.chart.mobile :=
  ⟨h,G.chart.mobile_operations,fun e => Chart.mobile_power (C := G.chart) e⟩
lemma Motion.recorded (h : G.Motion) : G.Recorded := fun _ => Chart.mobile_le_universal (h _)
theorem Motion.composition {I : Type} [Fintype I] (h : G.Motion) {s : I → Exponent (D.n+1)} (hs : ∀ i, 0 < s i)
    {g : B.Y × (I → ℝ) → ℝ} (hg : AnalyticAt ℝ g (B.b,0)) :
    g ∘ G.W.args s ∈ G.chart.mobile.full := by
  have ht := G.W.args_limit G.scales_analytic hs
  refine Operates.apply (R := G.chart.mobile.complete) (Operates.complete G.chart.mobile_operations) (fun p => ?_) ht hg
  let p₁ := p.comp (ContinuousLinearMap.inl ℝ B.Y (I → ℝ))
  let p₂ := p.comp (ContinuousLinearMap.inr ℝ B.Y (I → ℝ))
  have h₁ := Chart.mobile_ordinary (C := G.chart) (p₁.analyticAt _)
  have h₂ : p₂ ∘ (Prod.snd ∘ G.W.args s) ∈ G.chart.mobile.full :=
    operation G.chart.mobile_operations (fun i => h.recording.monomial (s i))
      (continuous_snd.continuousAt.tendsto.comp ht) (p₂.analyticAt _)
  refine Box.GermRing.congr (G.chart.mobile.full.add_mem h₁ h₂) (.of_forall fun w => ?_)
  change p ((G.W.args s w).1,0) + p (0,(G.W.args s w).2) = p (G.W.args s w)
  rw [← map_add]
  simp
theorem Motion.regular (h : G.Motion) {f : B.Scalar} (hf : G.W.Regular f) : f ∈ G.chart.mobile.full := by
  obtain ⟨P,I,hP,hI,A,t,ht,he⟩ := hf
  refine Box.GermRing.congr ?_ he
  rw [Scales.generated_eq_sum]
  exact G.chart.mobile.full.sum_mem (fun i _ => G.chart.mobile.full.mul_mem
    (h.recording.monomial _) (h.composition A.pos (ht i)))
end StateGraph
lemma Parameter.mobile (P : Parameter) (G : StateGraph D B) {f : B.Scalar} (hf : f ∈ G.chart.mobile.full) :
    f ∘ P.old B ∈ (P.graph G).chart.mobile.full := (P.cover G).mobile_linear hf
theorem GraphLift.mobile {w} (P : GraphLift G w) {f : B.Scalar} (hf : f ∈ G.chart.mobile.full) :
    f ∘ P.old ∈ P.graph.chart.mobile.full := P.cover.mobile_linear hf
lemma StateGraph.motion_initial (ht : D.Total) : (StateGraph.initial D ht).Motion :=
  fun p => (StateGraph.initial D ht).chart.mobile_ordinary (p.analyticAt _)
lemma StateGraph.Motion.sub (h : G.Motion) (σ : ℕ → ℕ) (hs : StrictMono σ) : (G.sub σ hs).Motion := by
  intro p
  change p ∘ G.state ∈ (G.chart.sub σ hs).mobile.full
  rw [Chart.mobile_sub]
  exact h p
lemma Parameter.motion (P : Parameter) (h : G.Motion) : (P.graph G).Motion :=
  fun p => P.mobile G (h p)
lemma StateGraph.Motion.restrict {E : Box} {H : StateGraph D E} {e : E.X × E.Y → B.X × B.Y}
    (h : G.Motion) (he : H.push =ᶠ[E.nearby] G.push ∘ e)
    (hp : ∀ f ∈ G.chart.mobile.full, f ∘ e ∈ H.chart.mobile.full) : H.Motion :=
  fun p => Box.GermRing.congr (hp _ (h p)) (he.symm.fun_comp (p ∘ Prod.snd))
theorem GraphLift.motion {w} (P : GraphLift G w) (h : G.Motion) : P.graph.Motion := by
  intro p
  let q := p.comp P.T.add.fill
  let u := q.comp (ContinuousLinearMap.inl ℝ D.box.Y P.T.add.Extra)
  let v := q.comp (ContinuousLinearMap.inr ℝ D.box.Y P.T.add.Extra)
  let y := v.comp (ContinuousLinearMap.snd ℝ B.Y P.T.add.Extra)
  have hu := P.mobile (h u)
  have hv := P.graph.chart.mobile_ordinary (y.analyticAt _)
  refine Box.GermRing.congr (P.graph.chart.mobile.full.add_mem hu hv) (.of_forall fun z => ?_)
  change q (G.state (P.old z),0) + q (0,z.2.2) = q (G.state (P.old z),z.2.2)
  rw [← map_add]
  simp
theorem GraphLift.mobile_width {L : HitFloor} (P : GraphLift G (Reexpansion.clock L)) (h : G.Motion) :
    P.liftWidth ∈ P.graph.chart.mobile.full :=
  (P.motion h).recording.exponential (P.E.W.forms.neg_mem P.T.log_form)
end Hilbert16.Insertion
namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
public abbrev mobileRing := (baseGraph C).chart.mobile.full
theorem regular_mobileRing {f : C.box.Scalar} (h : C.weights.Regular f) : f ∈ mobileRing C := by
  rw [← base_weight] at h
  exact (StateGraph.motion_initial (System.total_start C)).regular h
public def mobileRings : Rings := ⟨@mobileRing _ca,@regular_mobileRing _ca⟩
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Flags.MobileState
section -- module Hilbert16.Flags.MotionRead
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β : Type} {B J : Box} {D : System α} {E : System β}
  {G : StateGraph D B} {H : StateGraph E J} {bh : Fin (E.n+1) → ComplexSpace J.Y → ℂ}
  {g : J.X × J.Y → B.X × B.Y} (P : G.chart.Slide H bh g) (h : H.Linked bh)
include P h
theorem Linked.action_read {F : Point D.n (ComplexSpace B.Y) → ℂ} {u : ComplexSpace B.Y → ℂ}
    (hf : D.M.UniformAction (incline B.Y B.b) F u) :
    ∃ U, E.M.LocalResolved bh (incline J.Y J.b) U ∧
      U.root ∘ H.pointAt (incline J.Y) Prod.snd =ᶠ[J.nearby] F ∘ G.pointAt (incline B.Y) Prod.snd ∘ g := by
  let R := rateSlide P
  let j := invFun R.index
  have he : ∀ i, j (R.index i) = i := leftInverse_invFun R.inc.injective
  let f := fun w k => (G.W.Z (j k).rev ∘ g - H.W.Z (R.index (j k)).rev) w
  have ht : Tendsto f J.nearby (𝓝 0) := tendsto_pi_nhds.mpr fun i => P.small (j i)
  obtain ⟨S,s,hS,hs,ha⟩ := h.trace_tuple (fun i => P.offset (j i)) ht
  let k := realCoords B.Y
  have hy := (k.continuous.tendsto _).comp P.ord_limit
  obtain ⟨T,t,hT,hb,hc⟩ := h.trace_tuple (fun i => P.ordinary ((ContinuousLinearMap.proj i).comp k.toContinuousLinearMap)) hy
  have hw : (s (incline J.Y J.b),t (incline J.Y J.b)) = (0,incline B.Y B.b) := by
    rw [hs,hb]
    exact Prod.ext (funext fun _ => Complex.ofReal_zero) rfl
  obtain ⟨U,hU,hu,_⟩ := hf.move R (faithful_slide P) h.analytic (hS.prod hT) hw
  refine ⟨U,hU,(hu.comp_tendsto h.probe.interior).trans ?_⟩
  filter_upwards [ha,hc] with w ha hc
  let z := H.pointAt (incline J.Y) Prod.snd w
  change F ((z.1 + S z) ∘ R.index,T z) = F (G.pointAt (incline B.Y) Prod.snd (g w))
  refine congrArg F (Prod.ext (funext fun i => ?_) hc)
  change (H.W.Z (R.index i).rev w : ℂ) + S z (R.index i) = (G.W.Z i.rev (g w):ℂ)
  change S z = _ at ha
  rw [congrFun ha]
  change _ + (f w (R.index i):ℂ) = _
  simp only [f,he,Pi.sub_apply,comp_apply,Complex.ofReal_sub,add_sub_cancel]
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.MotionRead
section -- module Hilbert16.Flags.ShiftProxy
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Box.GermRing Transfer
variable {α : Type} {D : System α} {B : Box}
  {G H : StateGraph D B} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {f : B.Scalar}
public structure Approximates (G H : StateGraph D B) (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ) : Prop where
  linked : H.Linked bg
  offset : ∀ i, G.W.Z i - H.W.Z i ∈ (H.presented bg).ring
  small : ∀ i, Tendsto (G.W.Z i - H.W.Z i) B.nearby (𝓝 0)
theorem Linked.approximates (h : G.Linked bg) : G.Approximates G bg :=
  ⟨h,fun _ => by simp,fun _ => by rw [sub_self]; exact tendsto_const_nhds⟩
namespace Approximates
variable (P : G.Approximates H bg)
include P
public def slide : G.chart.Slide H bg id where
  ambient := tendsto_id
  goes := tendsto_id
  index := id
  inc := strictMono_id
  dep i hi := (H.positive_iff _).mpr ((G.positive_iff i).mp hi)
  offset i := P.offset i.rev
  small i := P.small i.rev
  ordinary p := mem (P.linked.probe.presented_ordinary (p.analyticAt _))
theorem ring_le : G.chart.mobile.full ≤ (H.presented bg).full := by
  intro f hf
  refine closed (P := fun g => g ∈ G.chart.mobile.full) ?_ (fun _ h => Box.GermRing.analytic h)
    (fun _ h => partials h) hf
  exact fun _ h => (mem h) P.linked P.slide
theorem charge (a : Exponent (D.n+1)) : ∃ u, AnalyticAt ℝ u B.b ∧
    B.Converges (G.W.charge a - H.W.charge a) u := by
  let R := H.presented bg
  let v := fun i => G.W.Z i - H.W.Z i
  have he : G.W.charge a - H.W.charge a = ∑ i, ofLex a i • v i := by
    simp only [Scales.charge,v,smul_sub,Finset.sum_sub_distrib]
  let s := G.W.charge a - H.W.charge a
  have ht : Tendsto s B.ranges (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ => ((P.small i).mono_left B.ranges_le_nearby).const_smul (ofLex a i))
    simp only [smul_zero,Finset.sum_const_zero] at h
    refine h.congr' (.of_forall fun w => ?_)
    simp only [s,he,Finset.sum_apply,Pi.smul_apply,v]
  have hs : s ∈ R.ring := by
    unfold s
    rw [he]
    exact R.ring.sum_mem (fun i _ => R.ring.mul_mem (R.constants (ofLex a i)) (P.offset i))
  obtain ⟨U,hU,hF⟩ := P.linked.probe.bounded_trim hs (Box.bounded_of_limit ht)
  exact ⟨_,(Complex.reCLM.analyticAt _).comp
    ((hU.analytic_center.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _)),P.linked.probe.core_limit hU.core hF⟩
theorem first (h : H.W.First f) : Nonempty (G.W.First f) := by
  obtain ⟨u,hu,ht⟩ := P.charge h.order
  refine ⟨⟨h.order,fun y => h.coeff y * Real.exp (u y),h.analytic.mul hu.rexp,?_,?_⟩⟩
  · intro he
    apply h.nonzero
    exact he.mono fun _ hx => (mul_eq_zero.mp hx).resolve_right (Real.exp_ne_zero _)
  filter_upwards [h.limit,ht] with y hy ht
  refine (hy.mul (Real.continuous_exp.continuousAt.tendsto.comp ht)).congr' (.of_forall fun w => ?_)
  change f w / Real.exp (-H.W.charge h.order w) * Real.exp (G.W.charge h.order w-H.W.charge h.order w)
    = f w / Real.exp (-G.W.charge h.order w)
  rw [Real.exp_sub,Real.exp_neg,Real.exp_neg]
  field_simp
theorem order (hf : f ∈ G.chart.mobile.ring) : f =ᶠ[B.nearby] 0 ∨ Nonempty (G.W.First f) := by
  rcases P.linked.probe.presented_order (hf P.linked P.slide) with he|⟨⟨h⟩⟩
  · exact Or.inl he
  exact Or.inr (P.first h)
theorem slope (hf : f ∈ G.chart.mobile.full) (hb : B.BoundedValues f) : BoundedSlope B.ranges f :=
  P.linked.slope (P.ring_le hf) hb
theorem core (hf : f ∈ G.chart.mobile.full) (hb : B.BoundedValues f) : Core B.ranges f :=
  P.linked.core (P.ring_le hf) hb
theorem inverse (hf : f ∈ G.chart.mobile.full) (hs : B.Stable f) : f⁻¹ ∈ G.chart.mobile.full := by
  obtain ⟨c,hc,ht⟩ := hs
  have hb := Box.bounded_slice (G := f) (ht.abs.eventually (eventually_le_nhds (lt_add_one _)))
  obtain ⟨a,ha⟩ := P.linked.probe.bounded_limit (mem (P.ring_le hf)) hb
  have : B.slices.NeBot := by unfold Box.slices; infer_instance
  have he := tendsto_nhds_unique ht ((ha.mono_left B.ranges_le_nearby).comp (B.slice_limit B.b))
  exact Box.GermRing.inverse G.chart.mobile_operations hf ha (he ▸ hc)
end Approximates
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.ShiftProxy
section -- module Hilbert16.Flags.MotionHol
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {F : Point n Y → ℂ} {g : Y → ℂ}
theorem Displaced.analytic_near (h : L.Displaced bg y F g) :
    ∀ᶠ w in L.interiorFilter bg y ×ˢ 𝓝 (0:Point n Y), AnalyticAt ℂ F (w.1 + w.2) := by
  obtain ⟨D,hd,he,_⟩ := h
  have ht := L.interiorFilter_append bg y (0 : Point n Y)
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp (ht.eventually (hd.core.at_base.2.1.and he))
  filter_upwards [tendsto_fst.eventually hU,tendsto_snd.eventually (eventually_eventually_nhds.mpr hV)] with w hw hv
  let x := w.1
  let t := w.2
  have hu : AnalyticAt ℂ (fun v : Point n Y => (x.1,x.2,v)) t :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have ha := (h (a := w) ⟨hw,hv.self_of_nhds⟩).1
  have hh : AnalyticAt ℂ (fun v => F (x+v)) t :=
    (ha.comp_of_eq hu rfl).congr (hv.mono fun v hv => (h (a := (x,v)) ⟨hw,hv⟩).2)
  have hz : AnalyticAt ℂ (fun w : Point n Y => w-x) (x+t) := analyticAt_id.sub analyticAt_const
  exact (hh.comp_of_eq hz (by abel)).congr (Eventually.of_forall fun z => congrArg F ((add_comm x (z-x)).trans (sub_add_cancel z x)))
end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Box.GermRing Transfer
variable {α : Type} {D : System α} {B : Box}
  (G : StateGraph D B) {H : StateGraph D B} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
lemma point_analytic : ∀ᶠ w in B.nearby, AnalyticAt ℝ (G.pointAt (incline B.Y) Prod.snd) w := by
  apply eventually_bind.mpr
  filter_upwards [G.scales_analytic] with w hw
  exact ((AnalyticAt.pi fun i : Fin (D.n+1) => (Complex.ofRealCLM.analyticAt _).comp (hw i.rev)).prod
    (((incline B.Y).analyticAt _).comp analyticAt_snd)).eventually_analyticAt
variable {G} (P : G.Approximates H bg)
include P
lemma Approximates.point_shift : Tendsto (G.pointAt (incline B.Y) Prod.snd - H.pointAt (incline B.Y) Prod.snd)
    B.nearby (𝓝 0) := by
  let v := fun w (i : Fin (D.n+1)) => ((G.W.Z i.rev w - H.W.Z i.rev w : ℝ):ℂ)
  have ht : Tendsto v B.nearby (𝓝 0) := tendsto_pi_nhds.mpr fun i =>
    Complex.continuous_ofReal.continuousAt.tendsto.comp (P.small i.rev)
  refine (ht.prodMk_nhds (tendsto_const_nhds (x := (0:ComplexSpace B.Y)))).congr' (.of_forall fun w => ?_)
  exact Prod.ext (funext fun _ => Complex.ofReal_sub _ _) (sub_self _).symm
lemma Approximates.action_analytic {F : Point D.n (ComplexSpace B.Y) → ℂ} {u : ComplexSpace B.Y → ℂ}
    (h : D.M.UniformAction (incline B.Y B.b) F u) :
    ∀ᶠ w in B.nearby, AnalyticAt ℂ F (G.pointAt (incline B.Y) Prod.snd w) := by
  have ha := (P.linked.probe.interior.prodMk P.point_shift).eventually (h.displaced P.linked.analytic).analytic_near
  filter_upwards [ha] with w hw
  simpa only [Pi.sub_apply,add_sub_cancel] using hw
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.MotionHol
section -- module Hilbert16.Flags.TestSigned
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] (bg : Fin (n+1) → Y → ℂ) (y : Y)
theorem interior_balanced : ∀ᶠ w in L.interiorFilter bg y,L.Balanced bg w := by
  refine ⟨univ,univ_mem,0,.of_forall fun _ β m _ B U p T ord K hi => ?_⟩
  have he := hi.background.filter_mono ((T.core_zone (Fin.last n) 0 ⟨one_pos,le_rfl⟩).trans (T.zone_le (Fin.zero_le _) 0))
  filter_upwards [he] with x hx
  have ht : T.point ord x = L.jointPoint bg (T.a x.1) (x.2,ord x) :=
    Prod.ext (funext fun i => congrArg Complex.exp (L.jointPath_at hx i).symm) rfl
  rw [ht];exact L.joint_balanced _ _ _
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
public structure TestSigned (F : Point n Y → ℂ) : Prop where
  analytic : ∀ᶠ w in L.interiorFilter bg y,AnalyticAt ℂ F w
  tree : ∃ D,L.LocalSigned bg y D ∧ D.root =ᶠ[L.interiorFilter bg y] F
variable {L bg y} {F G : Point n Y → ℂ} {g : Y → ℂ}
omit [IsScalarTower ℝ ℂ Y] in
lemma Displaced.signed_core [ProperSpace Y] (h : L.Displaced bg y F g) : L.TestSigned bg y F := by
  obtain ⟨D,hd,hf,_⟩ := h.germ
  refine ⟨?_,D,hd.signed,hf⟩
  have ht := (tendsto_id.prodMk (tendsto_const_nhds (x := (0:Point n Y)))).eventually h.analytic_near
  simpa only [id_eq,add_zero] using ht
namespace TestSigned
omit [IsScalarTower ℝ ℂ Y] in
lemma transfer (h : L.TestSigned bg y F) (ha : ∀ᶠ w in L.interiorFilter bg y,AnalyticAt ℂ G w)
    (he : F =ᶠ[L.interiorFilter bg y] G) : L.TestSigned bg y G := by
  obtain ⟨D,hd,hf⟩ := h.tree
  exact ⟨ha,D,hd,hf.trans he⟩
lemma atom (e : Exponent (n+1)) (hg : AnalyticAt ℂ g y) : L.TestSigned bg y (powerFn e * (g ∘ Prod.snd)) := by
  let D := Tree.atom (le_rfl : n+1 ≤ n+1) e g
  have ha := hg.eventually_analyticAt
  have hc : AnalyticOnNhd ℂ g {z | AnalyticAt ℂ g z} := fun _ h => h
  refine ⟨((L.interiorFilter_snd bg y).eventually ha).mono (fun w h => (analytic_powerFn w e).mul (h.comp analyticAt_snd)),
    D,⟨_,ha,Development.atom e hc⟩,?_⟩
  rw [show D = _ from rfl,Tree.atom_root]
  exact .rfl
lemma ordinary (hg : AnalyticAt ℂ g y) : L.TestSigned bg y (g ∘ Prod.snd) := by
  have he : (powerFn (0:Exponent (n+1)) : Point n Y → ℂ) = 1 := by simp [powerFn]
  have h := atom (L := L) (bg := bg) 0 hg
  rwa [he,one_mul] at h
lemma const (a : ℂ) : L.TestSigned bg y (fun _ => a) :=
  ordinary (g := fun _ => a) analyticAt_const
omit [IsScalarTower ℝ ℂ Y] in
lemma add (h : L.TestSigned bg y F) (k : L.TestSigned bg y G) : L.TestSigned bg y (F+G) := by
  obtain ⟨U,⟨J,hj,hU⟩,hu⟩ := h.tree
  obtain ⟨V,⟨K,hk,hV⟩,hv⟩ := k.tree
  refine ⟨(h.analytic.and k.analytic).mono (fun _ hx => hx.1.add hx.2),
    U.plus V,⟨_,inter_mem hj hk,(hU.restrict inter_subset_left).plus (hV.restrict inter_subset_right)⟩,?_⟩
  rw [Tree.plus_root]; exact hu.add hv
omit [IsScalarTower ℝ ℂ Y] in
lemma mul (h : L.TestSigned bg y F) (k : L.TestSigned bg y G) : L.TestSigned bg y (F*G) := by
  obtain ⟨U,⟨J,hj,hU⟩,hu⟩ := h.tree
  obtain ⟨V,⟨K,hk,hV⟩,hv⟩ := k.tree
  refine ⟨(h.analytic.and k.analytic).mono (fun _ hx => hx.1.mul hx.2),
    U.product V,⟨_,inter_mem hj hk,(hU.restrict inter_subset_left).product (hV.restrict inter_subset_right)⟩,?_⟩
  rw [Tree.product_root]; exact hu.mul hv
lemma sum {ι : Type} {F : ι → Point n Y → ℂ} (s : Finset ι) (h : ∀ i ∈ s,L.TestSigned bg y (F i)) :
    L.TestSigned bg y (∑ i ∈ s,F i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty];exact const 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))
lemma scale {i : Fin (n+1)} (hi : L.dep i) (hb : AnalyticAt ℂ (bg i) y) :
    L.TestSigned bg y (fun w => w.1 i) := by
  let e : Exponent (n+1) := toLex (fun j => -L.coeff i j.rev)
  let p := (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.fst ℂ _ Y)
  refine (atom (L := L) (bg := bg) e hb.cexp).transfer (.of_forall fun w => p.analyticAt w) ?_
  filter_upwards [L.interior_balanced bg y] with w hw
  change Complex.exp (-∑ j : Fin (n+1),((-L.coeff i j.rev : ℝ):ℂ)*w.1 j.rev) * Complex.exp (bg i w.2) = w.1 i
  rw [hw i hi,Complex.exp_add]
  simp only [Complex.ofReal_neg,neg_mul,Finset.sum_neg_distrib,neg_neg]
  congr 2
  simpa using (Equiv.sum_comp Fin.revPerm (fun j : Fin (n+1) => (L.coeff i j:ℂ) * w.1 j))
end TestSigned
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.TestSigned
section -- module Hilbert16.Flags.BackgroundTerm
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)
public inductive TestTerm : (Point n Y → ℂ) → Prop
  | input {F g} (h : L.Displaced bg y F g) : TestTerm F
  | ordinary {g} (h : AnalyticAt ℂ g y) : TestTerm (g ∘ Prod.snd)
  | power (e : Exponent (n+1)) : TestTerm (powerFn e)
  | scale {i : Fin (n+1)} (h : L.dep i) (hb : AnalyticAt ℂ (bg i) y) : TestTerm (fun w => w.1 i)
  | add {F G} (h : TestTerm F) (k : TestTerm G) : TestTerm (F+G)
  | mul {F G} (h : TestTerm F) (k : TestTerm G) : TestTerm (F*G)
  | congr {F G} (h : TestTerm F) (he : ∀ᶠ w in L.interiorFilter bg y,F =ᶠ[𝓝 w] G) : TestTerm G
namespace TestTerm
variable {L bg y} {F : Point n Y → ℂ}
lemma const (a : ℂ) : L.TestTerm bg y (fun _ => a) := ordinary (g := fun _ => a) analyticAt_const
lemma sum {ι : Type} {F : ι → Point n Y → ℂ} (s : Finset ι) (h : ∀ i ∈ s,L.TestTerm bg y (F i)) :
    L.TestTerm bg y (∑ i ∈ s,F i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty];exact const 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))
variable [IsScalarTower ℝ ℂ Y] [ProperSpace Y]
theorem signed (h : L.TestTerm bg y F) : L.TestSigned bg y F := by
  induction h with
  | input h => exact h.signed_core
  | ordinary h => exact TestSigned.ordinary h
  | power e =>
    have hh := TestSigned.atom (L := L) (bg := bg) (y := y) (g := fun _ => 1) e analyticAt_const
    change L.TestSigned bg y (powerFn e * 1) at hh
    rwa [mul_one] at hh
  | scale h hb => exact TestSigned.scale h hb
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | congr _ he ih =>
    exact ih.transfer ((ih.analytic.and he).mono fun _ hx => hx.1.congr hx.2)
      (he.mono fun _ h => h.self_of_nhds)
theorem gradient (h : L.TestTerm bg y F) (v : Point n Y) : L.TestTerm bg y (fun w => fderiv ℂ F w v) := by
  induction h with
  | input h =>
    refine (input (h.line v)).congr ?_
    filter_upwards [h.signed_core.analytic] with x hx
    exact hx.eventually_analyticAt.mono fun _ hw => hw.differentiableAt.lineDeriv_eq_fderiv
  | @ordinary g h =>
    let e := ContinuousLinearMap.apply ℂ ℂ v.2
    refine (ordinary ((e.analyticAt _).comp h.fderiv)).congr ?_
    filter_upwards [(L.interiorFilter_snd bg y).eventually h.eventually_analyticAt] with x hx
    filter_upwards [(continuous_snd.tendsto x).eventually hx.eventually_analyticAt] with w hw
    exact (DFunLike.congr_fun (hw.differentiableAt.hasFDerivAt.comp w hasFDerivAt_snd).fderiv v).symm
  | power e =>
    let p := -(∑ i, (ofLex e i : ℂ) • ((ContinuousLinearMap.proj (down le_rfl i)).comp
      (ContinuousLinearMap.fst ℂ (Fin (n+1) → ℂ) Y)))
    have he : powerFn e = fun w => Complex.exp (p w) := by
      funext w
      change Complex.exp (-∑ i, (ofLex e i:ℂ) * w.1 (down le_rfl i)) = _
      simp [p]
    refine ((power e).mul (const (p v))).congr (.of_forall fun _ => .of_forall fun w => ?_)
    rw [he]
    exact (DFunLike.congr_fun (p.hasFDerivAt.cexp).fderiv v).symm
  | @scale i _ _ =>
    let p := (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.fst ℂ _ Y)
    exact (const (p v)).congr (.of_forall fun _ => .of_forall fun w => (DFunLike.congr_fun (p.fderiv (x := w)) v).symm)
  | add hf hg ih ik =>
    refine (ih.add ik).congr ?_
    filter_upwards [hf.signed.analytic,hg.signed.analytic] with w hw hx
    filter_upwards [hw.eventually_analyticAt,hx.eventually_analyticAt] with u hw hx
    simp only [Pi.add_apply,fderiv_add hw.differentiableAt hx.differentiableAt,add_apply]
  | mul hf hg ih ik =>
    refine ((hf.mul ik).add (hg.mul ih)).congr ?_
    filter_upwards [hf.signed.analytic,hg.signed.analytic] with w hw hx
    filter_upwards [hw.eventually_analyticAt,hx.eventually_analyticAt] with u hw hx
    simp only [Pi.add_apply,Pi.mul_apply,fderiv_mul hw.differentiableAt hx.differentiableAt,add_apply,smul_apply,smul_eq_mul]
  | congr h he ih =>
    exact ih.congr (he.mono fun _ h => (h.fderiv (𝕜 := ℂ)).mono fun _ hx => DFunLike.congr_fun hx v)
end TestTerm
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.BackgroundTerm
section -- module Hilbert16.Flags.ForcedSigned
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {F : Point n Y → ℂ}
theorem TestTerm.flow (hb : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y) (v : Point n Y) (i : Fin (n+1)) :
    L.TestTerm bg y (L.flow bg v i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : L.dep i
    · let Q := fun j => (fun _ => (L.coeff i j:ℂ)) * L.flow bg v j
      have hq (j) : L.TestTerm bg y (Q j) := by
        by_cases hj : L.coeff i j = 0
        · have he : Q j = 0 := by funext x; simp [Q,hj]
          rw [he]; exact const 0
        exact (const (L.coeff i j)).mul (ih _ ((L.coeff_le_child hj).trans_lt (L.child_lt hi)))
      have hr := sum Finset.univ fun j _ => hq j
      let p := ContinuousLinearMap.apply ℂ ℂ v.2
      have hs : L.TestTerm bg y (fun w => fderiv ℂ (bg i) w.2 v.2) :=
        ordinary ((p.analyticAt _).comp (hb _ hi).fderiv)
      refine ((scale hi (hb _ hi)).mul (hr.add hs)).congr (.of_forall fun _ => .of_forall fun w => ?_)
      simp only [Q,Pi.mul_apply,Pi.add_apply,Finset.sum_apply,L.flow_dep bg v hi]
    rw [funext (L.flow_free bg v hi)]
    exact const _
variable [IsScalarTower ℝ ℂ Y] [ProperSpace Y]
theorem TestTerm.forced (h : L.TestTerm bg y F) (hb : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y) (v : Point n Y) :
    L.TestTerm bg y (L.forced bg v F) := by
  let u : Fin (n+1) → Point n Y := fun i => (Pi.single i 1,0)
  have ht (w : Point n Y) : L.lifted bg v w = (∑ i,L.flow bg v i w • u i) + (0,v.2) := by
    ext j <;> simp [lifted,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,u,Pi.single_apply,mul_ite]
  have he := sum Finset.univ (fun i _ => (TestTerm.flow hb v i).mul (h.gradient (u i)))
  refine (he.add (h.gradient (0,v.2))).congr (.of_forall fun _ => .of_forall fun w => ?_)
  simp only [Layout.forced,ht,map_add,map_sum,map_smul,smul_eq_mul,Finset.sum_apply,Pi.mul_apply,Pi.add_apply]
public def derivatives (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (F : Point n Y → ℂ) : List (Point n Y) → Point n Y → ℂ
  | [] => F
  | v::vs => L.forced bg v (derivatives L bg F vs)
theorem TestTerm.derivatives (h : L.TestTerm bg y F) (hb : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y) (w : List (Point n Y)) :
    L.TestTerm bg y (L.derivatives bg F w) := by
  induction w with
  | nil => exact h
  | cons v _ ih => exact ih.forced hb v
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ForcedSigned
section -- module Hilbert16.Flags.ReadTangent
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
public def inputsCLM : B.X × B.Y →L[ℝ] Point D.n (ComplexSpace B.Y) :=
  (ContinuousLinearMap.pi (fun i => if h : D.M.dep i then 0 else Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj (D.index h)).comp (G.free.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ B.X B.Y))))).prod
  ((incline B.Y).comp (ContinuousLinearMap.snd ℝ B.X B.Y))
lemma inputsCLM_free {i : Fin (D.n+1)} (hi : ¬D.M.dep i) (w : B.X × B.Y) :
    (G.inputsCLM w).1 i = (G.pointAt (incline B.Y) Prod.snd w).1 i := by
  simp only [inputsCLM,ContinuousLinearMap.prod_apply,ContinuousLinearMap.pi_apply,dif_neg hi,ContinuousLinearMap.comp_apply,
    pointAt,System.sensed,System.W,observe,comp_apply,Fin.rev_rev,D.free_node hi]
  rfl
lemma inputsCLM_ord (v : B.Y) : G.inputsCLM (0,v) = (0,incline B.Y v) := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : D.M.dep i <;> simp [inputsCLM,hi]
public abbrev testAt := G.pointAt (incline B.Y) Prod.snd
variable {G} (h : G.Linked bg)
include h
lemma Linked.test_rebuild : D.M.rebuild bg ∘ G.inputsCLM =ᶠ[B.nearby] G.testAt := by
  filter_upwards [h.probe.interior.eventually (D.M.interior_balanced _ _)] with x hx
  refine (D.M.rebuild_balanced _ _).unique hx rfl (fun i hi => ?_)
  exact (D.M.regenerated_free bg hi _).trans (G.inputsCLM_free hi x)
variable {F : Point D.n (ComplexSpace B.Y) → ℂ} {f : B.Scalar}
  (hs : D.M.TestSigned bg (incline B.Y B.b) F) (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f)
include hs he
lemma Linked.signed_member : f ∈ (G.presented bg).ring := by
  obtain ⟨U,⟨J,hj,hU⟩,hu⟩ := hs.tree
  exact ⟨U,J,hj,hU,(hu.comp_tendsto h.probe.interior).trans he⟩
lemma Linked.signed_analytic : ∀ᶠ w in B.nearby,AnalyticAt ℝ f w := by
  have hv := h.probe.interior.eventually hs.analytic
  apply eventually_bind.mpr
  filter_upwards [hv.filter_mono B.ranges_le_nearby,G.point_analytic.filter_mono B.ranges_le_nearby,
    eventually_bind.mp he] with w hv hw he
  have ho := (Complex.reCLM.analyticAt _).comp ((hv.restrictScalars (𝕜 := ℝ)).comp hw)
  exact (ho.congr (he.mono fun _ h => congrArg Complex.re h)).eventually_analyticAt
theorem Linked.signed_derivative (v : B.X × B.Y) :
    D.M.forced bg (G.inputsCLM v) F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ Scales.diff f v := by
  have ha : ∀ᶠ w in B.nearby,∀ i,D.M.dep i → AnalyticAt ℂ (bg i) (G.inputsCLM w).2 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : D.M.dep i
    · exact (((D.M.interiorFilter_snd _ _).comp h.probe.interior).eventually (h.analytic i hi).eventually_analyticAt).mono fun _ h _ => h
    exact .of_forall fun _ hj => (hi hj).elim
  have hp := (h.test_rebuild.fun_comp F).trans he
  have hd : fderiv ℝ ((F ∘ D.M.rebuild bg) ∘ G.inputsCLM) =ᶠ[B.nearby] fderiv ℝ (Complex.ofReal ∘ f) :=
    eventually_bind.mpr ((eventually_bind.mp hp).mono fun _ he => Filter.EventuallyEq.fderiv (𝕜 := ℝ) he)
  filter_upwards [ha,hd,h.test_rebuild,h.probe.interior.eventually hs.analytic,h.signed_analytic hs he] with w ha hd ht hu hv
  change D.M.rebuild bg (G.inputsCLM w) = G.testAt w at ht
  change AnalyticAt ℂ F (G.testAt w) at hu
  rw [← ht] at hu
  have hh := (hu.comp (D.M.rebuild_analytic bg ha)).differentiableAt.hasFDerivAt
  have hk := ((hh.restrictScalars ℝ).comp w G.inputsCLM.hasFDerivAt).fderiv
  have hr := (Complex.ofRealCLM.hasFDerivAt.comp w hv.differentiableAt.hasFDerivAt).fderiv
  have he := DFunLike.congr_fun (hk.symm.trans (hd.trans hr)) v
  change fderiv ℂ (F ∘ D.M.rebuild bg) (G.inputsCLM w) (G.inputsCLM v) = _ at he
  rw [D.M.forced_eq bg _ ha hu.differentiableAt,ht] at he
  exact he
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.ReadTangent
section -- module Hilbert16.Flags.TestTangentLimit
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {F : Point D.n (ComplexSpace B.Y) → ℂ} {f : B.Scalar} {c : ℝ}
include h
theorem Linked.signed_limit (hs : D.M.TestSigned bg (incline B.Y B.b) F)
    (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) (ht : Tendsto f B.ranges (𝓝 c)) :
    Tendsto F (D.M.interiorFilter bg (incline B.Y B.b)) (𝓝 (c:ℂ)) := by
  obtain ⟨U,⟨J,hj,hU⟩,hu⟩ := hs.tree
  obtain ⟨r,hr,hj⟩ := Metric.mem_nhds_iff.mp hj
  have hk := Metric.ball_mem_nhds (incline B.Y B.b) hr
  have hz := hU.restrict hj
  have hv := h.probe.negative_development hk (convex_ball _ _).isPreconnected hz
    ((hu.comp_tendsto h.probe.interior).trans he) (Box.bounded_of_limit ht)
  have hd := hz.tree.interior_limit hv hk
  have ha : (powerFn (0:Exponent (D.n+1)) : Point D.n (ComplexSpace B.Y) → ℂ) = 1 := by simp [powerFn]
  rw [ha,div_one] at hd
  have hp := hd.congr' hu
  have hf := ((hp.comp h.probe.interior).congr' he).mono_left B.ranges_le_nearby
  have : B.ranges.NeBot := B.hits.neBot
  have he := tendsto_nhds_unique hf (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)
  rwa [he] at hp
theorem Linked.term_full (hs : D.M.TestTerm bg (incline B.Y B.b) F)
    (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) : f ∈ (G.presented bg).full := by
  let P := fun s : B.Scalar => ∃ H,D.M.TestTerm bg (incline B.Y B.b) H ∧ H ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ s
  refine closed (P := P) ?_ ?_ ?_ ⟨F,hs,he⟩
  · rintro _ ⟨H,ht,he⟩
    exact h.signed_member ht.signed he
  · rintro _ ⟨H,ht,he⟩
    exact h.signed_analytic ht.signed he
  rintro _ ⟨H,ht,he⟩ v
  exact ⟨_,ht.forced h.analytic (G.inputsCLM v),h.signed_derivative ht.signed he v⟩
theorem Linked.word_limit (hs : D.M.TestTerm bg (incline B.Y B.b) F)
    (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) (hb : B.BoundedValues f)
    (w : List (B.X × B.Y)) :
    ∃ c : ℝ,Tendsto (D.M.derivatives bg F (w.map G.inputsCLM))
      (D.M.interiorFilter bg (incline B.Y B.b)) (𝓝 (c:ℂ)) := by
  have hp : ∃ g : B.Scalar,B.BoundedValues g ∧
      D.M.derivatives bg F (w.map G.inputsCLM) ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ g := by
    induction w with
    | nil => exact ⟨f,hb,he⟩
    | cons v w ih =>
      obtain ⟨g,hb,hg⟩ := ih
      have hu := hs.derivatives h.analytic (w.map G.inputsCLM)
      obtain ⟨c,ht⟩ := h.partial_limit (h.term_full hu hg) hb v
      exact ⟨_,Box.bounded_of_limit ht,h.signed_derivative hu.signed hg v⟩
  obtain ⟨g,hb,hg⟩ := hp
  have ht := (hs.derivatives h.analytic (w.map G.inputsCLM)).signed
  obtain ⟨c,hc⟩ := h.probe.bounded_limit (h.signed_member ht hg) hb
  exact ⟨c,h.signed_limit ht hg (hc.mono_left B.ranges_le_nearby)⟩
theorem Linked.pivot_limit (hs : D.M.TestTerm bg (incline B.Y B.b) F)
    (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) {A : B.Axis} {u : A.rest.Scalar}
    (hr : A.RootGraph f u) :
    Tendsto F (D.M.interiorFilter bg (incline B.Y B.b)) (𝓝 0) ∧
      ∃ c : ℝ,c ≠ 0 ∧ Tendsto (D.M.forced bg (0,incline B.Y A.dir) F)
        (D.M.interiorFilter bg (incline B.Y B.b)) (𝓝 (c:ℂ)) := by
  obtain ⟨c,hc,ht⟩ := hr.derivative_limit ((h.signed_analytic hs.signed he).filter_mono B.ranges_le_nearby)
  have hv := h.signed_limit (hs.forced h.analytic _).signed (h.signed_derivative hs.signed he (0,A.dir))
    (ht.mono_left B.ranges_le_nearby)
  rw [G.inputsCLM_ord] at hv
  exact ⟨h.signed_limit hs.signed he hr.base,c,hc,hv⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.TestTangentLimit
section -- module Hilbert16.Flags.TrialDiscs
noncomputable section
open Function Filter Set Topology Metric
open scoped NNReal
namespace Hilbert16.Flags
variable {β : Type} {m : Filter β} {r : β → ℝ}
public def discs (m : Filter β) (r : β → ℝ) : Filter (β × ℂ) :=
  comap Prod.fst m ⊓ 𝓟 {p | ‖p.2‖ ≤ r p.1}
namespace discs
theorem every {P : β × ℂ → Prop} :
    (∀ᶠ p in discs m r,P p) ↔ ∀ᶠ x in m,∀ t : ℂ,‖t‖ ≤ r x → P (x,t) := by
  rw [discs,eventually_inf_principal,eventually_comap]
  constructor
  · exact fun h => h.mono (fun x hx t ht => hx (x,t) rfl ht)
  · intro h
    filter_upwards [h] with x hx
    rintro ⟨x',t⟩ rfl ht
    exact hx t ht
theorem base : Tendsto Prod.fst (discs m r) m :=
  map_le_iff_le_comap.mpr inf_le_left
theorem width : ∀ᶠ p in discs m r,‖p.2‖ ≤ r p.1 :=
  every.mpr (.of_forall fun _ _ h => h)
theorem select {s : β → ℂ} (hs : ∀ᶠ x in m,‖s x‖ ≤ r x) :
    Tendsto (fun x => (x,s x)) m (discs m r) :=
  fun _ ht => ((every.mp ht).and hs).mono fun _ h => h.1 _ h.2
public def correction (c : ℂ) : ℂ →L[ℂ] ℂ := c⁻¹ • ContinuousLinearMap.id ℂ ℂ
lemma error {H : ℂ → ℂ} {t c d : ℂ} (ht : HasDerivAt H d t) (hd : ‖1-c⁻¹*d‖ ≤ 1/2) :
    ‖ContinuousLinearMap.id ℂ ℂ - (correction c).comp (fderiv ℂ H t)‖ ≤ (1/2:ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  rw [ht.hasFDerivAt.fderiv]
  change ‖x - c⁻¹*(x*d)‖ ≤ _
  rw [show x-c⁻¹*(x*d) = (1-c⁻¹*d)*x by ring,norm_mul]
  exact mul_le_mul_of_nonneg_right hd (norm_nonneg x)
variable {H : β → ℂ → ℂ} {d : β × ℂ → ℂ} {c : ℂ}
theorem trial (hc : c ≠ 0) (hd : ∀ᶠ p in discs m r,HasDerivAt (H p.1) (d p) p.2)
    (ht : Tendsto d (discs m r) (𝓝 c)) :
    ∀ᶠ x in m,Implicit.Trial (H x) (correction c) (1/2) (closedBall 0 (r x)) := by
  have hu := ((ht.const_mul c⁻¹).const_sub 1).norm
  rw [inv_mul_cancel₀ hc,sub_self,norm_zero] at hu
  have he := hu.eventually_le_const (by norm_num : (0:ℝ) < 1/2)
  have hi : Injective (correction c) := fun _ _ h => mul_left_cancel₀ (inv_ne_zero hc) h
  filter_upwards [every.mp (hd.and he)] with x hx
  refine ⟨by norm_num,hi,convex_closedBall _ _,?_,?_⟩
  · exact fun t ht => (hx t (by simpa using ht)).1.differentiableAt
  intro t ht
  obtain ⟨h₁,h₂⟩ := hx t (by simpa using ht)
  exact error h₁ h₂
theorem solve (ht : ∀ᶠ x in m,Implicit.Trial (H x) (correction c) (1/2) (closedBall 0 (r x)))
    (hr : ∀ᶠ x in m,2*‖c⁻¹*H x 0‖ ≤ r x) :
    ∃ s : β → ℂ,∀ᶠ x in m,‖s x‖ ≤ 2*‖c⁻¹*H x 0‖ ∧ ‖s x‖ ≤ r x ∧ H x (s x) = 0 ∧
      ∀ t,‖t‖ ≤ r x → H x t = 0 → t = s x := by
  classical
  let P := fun x t => ‖t‖ ≤ 2*‖c⁻¹*H x 0‖ ∧ ‖t‖ ≤ r x ∧ H x t = 0 ∧
    ∀ z,‖z‖ ≤ r x → H x z = 0 → z = t
  have he : ∀ᶠ x in m,∃ t,P x t := by
    filter_upwards [ht,hr] with x ht hr
    have hc : ‖correction c (H x 0)‖ ≤ (1-((1/2:ℝ≥0):ℝ))*(2*‖c⁻¹*H x 0‖) := by
      change ‖c⁻¹*H x 0‖ ≤ (1-1/2)*(2*‖c⁻¹*H x 0‖)
      linarith
    obtain ⟨t,h,h₀,hu⟩ := ht.solve (by positivity) (closedBall_subset_closedBall hr) hc
    have hv : ‖t‖ ≤ 2*‖c⁻¹*H x 0‖ := by simpa using h
    exact ⟨t,hv,hv.trans hr,h₀,fun z hz => hu z (by simpa using hz)⟩
  exact ⟨fun x => Classical.epsilon (P x),he.mono fun _ hx => Classical.epsilon_spec hx⟩
end discs
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.TrialDiscs
section -- module Hilbert16.Flags.TrialField
noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) (v : Y)
public def trialPoint (w : Point n Y) (t : ℂ) := L.rebuild bg (w + t • (0,v))
public def trialField (F : Point n Y → ℂ) (w : Point n Y) (t : ℂ) := F (L.trialPoint bg v w t)
lemma joint_trial (a : α) (z : ℂ) (y : Y) (t : ℂ) :
    L.trialPoint bg v (L.jointPoint bg a (z,y)) t = L.jointPoint bg a (z,y+t • v) := by
  have he : L.jointPoint bg a (z,y)+t • (0,v) = ((L.jointPoint bg a (z,y)).1,y+t • v) :=
    Prod.ext (by simp) rfl
  rw [trialPoint,he,L.joint_rebuild]
lemma trial_deriv {F : Point n Y → ℂ} {w : Point n Y} {t : ℂ}
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (L.trialPoint bg v w t).2)
    (hF : AnalyticAt ℂ F (L.trialPoint bg v w t)) :
    HasDerivAt (L.trialField bg v F w) (L.forced bg (0,v) F (L.trialPoint bg v w t)) t := by
  let p : Point n Y := w+t • (0,v)
  change ∀ j,L.dep j → AnalyticAt ℂ (bg j) p.2 at hg
  change AnalyticAt ℂ F (L.rebuild bg p) at hF
  have ha := hF.comp (L.rebuild_analytic bg hg)
  have hh := ((hasDerivAt_id' t).smul_const ((0,v) : Point n Y)).const_add w
  rw [one_smul] at hh
  exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hh).congr_deriv (L.forced_eq bg _ hg hF.differentiableAt)
variable {β : Type} {m : Filter β} {r : β → ℝ} {q : β → Point n Y} {y : Y} {c : ℂ} {F : Point n Y → ℂ}
public def trialSweep (q : β → Point n Y) (p : β × ℂ) := L.trialPoint bg v (q p.1) p.2
theorem trial_stable (hq : Tendsto (L.trialSweep bg v q) (discs m r) (L.interiorFilter bg y))
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) y)
    (ha : ∀ᶠ w in L.interiorFilter bg y,AnalyticAt ℂ F w)
    (hc : c ≠ 0) (hd : Tendsto (L.forced bg (0,v) F) (L.interiorFilter bg y) (𝓝 c)) :
    ∀ᶠ x in m,Implicit.Trial (L.trialField bg v F (q x)) (discs.correction c) (1/2) (closedBall 0 (r x)) := by
  have ht : ∀ᶠ w in 𝓝 y,∀ j,L.dep j → AnalyticAt ℂ (bg j) w := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : L.dep j
    · exact (hg j hj).eventually_analyticAt.mono fun _ h _ => h
    exact .of_forall fun _ h => (hj h).elim
  refine discs.trial hc ?_ (hd.comp hq)
  filter_upwards [hq.eventually ha,((L.interiorFilter_snd bg y).comp hq).eventually ht] with p ha ht
  exact L.trial_deriv bg v ht ha
end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {F : Point D.n (ComplexSpace B.Y) → ℂ} {f : B.Scalar} {A : B.Axis} {u : A.rest.Scalar}
include h
theorem Linked.pivot_trial (hs : D.M.TestTerm bg (incline B.Y B.b) F)
    (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) (hr : A.RootGraph f u) :
    ∃ c : ℝ,c ≠ 0 ∧ ∀ {β : Type} {m : Filter β} {r : β → ℝ} {q : β → Point D.n (ComplexSpace B.Y)},
    Tendsto (D.M.trialSweep bg (incline B.Y A.dir) q) (discs m r) (D.M.interiorFilter bg (incline B.Y B.b)) →
    ∀ᶠ x in m,Implicit.Trial (D.M.trialField bg (incline B.Y A.dir) F (q x))
      (discs.correction c) (1/2) (closedBall 0 (r x)) := by
  obtain ⟨_,c,hc,hd⟩ := h.pivot_limit hs he hr
  exact ⟨c,hc,fun hq => D.M.trial_stable _ _ hq h.analytic hs.signed.analytic (Complex.ofReal_ne_zero.mpr hc) hd⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.TrialField
section -- module Hilbert16.Flags.TrialTargets
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Gaussian.Request
variable {ι β : Type} [Fintype ι] {d : ℕ} {m : Filter β} {y : ι → ℝ} {C R : ℝ} {r : β → ℝ}
public def sweep (Q : β → Gaussian.Request ι d) (v : ι → ℂ) (p : β × ℂ) : Request ι d :=
  {Q p.1 with target := (Q p.1).target + p.2 • v}
theorem Receding.sweep {Q : β → Gaussian.Request ι d} (h : Receding Q y C m) (v : ι → ℂ)
    (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3)) :
    Receding (sweep Q v) y (C+R*‖v‖) (discs m r) := by
  refine ⟨h.value.comp discs.base,h.jets.comp discs.base,h.height.comp discs.base,discs.every.mpr ?_⟩
  filter_upwards [h.accurate,hr] with x hx hr t ht
  change ‖(Q x).target+t • v-(Q x).taylor‖ ≤ (C+R*‖v‖)*|(Q x).place.im|^(d+3)
  rw [add_sub_right_comm,add_mul,mul_right_comm R]
  refine (norm_add_le _ _).trans (add_le_add hx ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (ht.trans hr) (norm_nonneg _)
end Hilbert16.Flags.Gaussian.Request
namespace Hilbert16.Flags.Layout.TargetFamily
open Gaussian Complexify
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (P : L.TargetFamily m B (Y := Y)) (bg : Fin (n+1) → Y → ℂ) (v : Y) (r : β → ℝ)
public def sweep : L.TargetFamily (discs m r) B (Y := Y) where
  anchor := P.anchor ∘ Prod.fst
  far := P.far.comp discs.base
  place := P.place ∘ Prod.fst
  lower := discs.base.eventually P.lower
  background p i z := if z.im = 0 then P.background p.1 i z else bg i (P.ord p.1 + p.2 • v)
  ord p := P.ord p.1 + p.2 • v
lemma sweep_real (p : β × ℂ) (i : Fin (n+1)) (t : ℝ) :
    (P.sweep bg v r).background p i t = P.background p.1 i t := by simp [sweep]
lemma sweep_rate (p : β × ℂ) (i : Fin (n+1)) :
    L.rate (P.anchor p.1) ((P.sweep bg v r).background p) i = L.rate (P.anchor p.1) (P.background p.1) i := by
  have he : L.realPath (P.anchor p.1) ((P.sweep bg v r).background p) i = L.realPath (P.anchor p.1) (P.background p.1) i :=
    funext fun t => congrArg Complex.re (L.path_eq_at (fun j _ => P.sweep_real bg v r p j t) i)
  unfold Layout.rate
  rw [he]
variable {P bg}
lemma Reaches.sweep {x : β} {t : ℂ} {y u : Y} (h : P.Reaches bg x y u)
    (hz : (P.place x).im = 0 → t = 0) : (P.sweep bg v r).Reaches bg (x,t) y u := by
  refine ⟨?_,fun i hi => (h.center i hi).trans (P.sweep_real bg v r (x,t) i _).symm,?_⟩
  · intro i hi
    change bg i (P.ord x+t • v) = if (P.place x).im = 0 then P.background x i (P.place x) else _
    split
    · rename_i he
      rw [hz he,zero_smul,add_zero]
      exact h.target _ hi
    rfl
  intro i hi
  rw [funext (P.sweep_real bg v r (x,t) i)]
  exact h.speed _ hi
variable {ι : Type} [Fintype ι] {d : ℕ} {R : ℝ}
  {g : Fin (n+1) → (ι → ℂ) → ℂ} {S : L.TargetFamily m B (Y := ι → ℂ)}
  {Q : β → Gaussian.Request ι d} (w : ι → ℂ) {r} (h : S.TargetJets g Q)
  (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3))
include h hr
theorem TargetJets.sweep : (S.sweep g w r).TargetJets g (Gaussian.Request.sweep Q w) := by
  refine ⟨h.pos,discs.base.eventually h.place,?_,discs.every.mpr ?_⟩
  · filter_upwards [discs.base.eventually h.target] with p hp
    exact congrArg (fun t => t+p.2 • w) hp
  filter_upwards [h.reach,h.place,hr] with x hx hp hr t ht
  refine hx.sweep w r fun hz => ?_
  rw [hp,hz,abs_zero,zero_pow (by omega),mul_zero] at hr
  exact norm_le_zero_iff.mp (ht.trans hr)
theorem TargetJets.sweep_point : (S.sweep g w r).point =ᶠ[discs m r] L.trialSweep g w S.point := by
  filter_upwards [(h.sweep w hr).reach,discs.base.eventually h.reach] with p hx hp
  rw [hx.point,trialSweep,hp.point,L.joint_trial]
  rfl
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.TrialTargets
section -- module Hilbert16.Flags.TrialCore
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Gaussian Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C R : ℝ} {r : β → ℝ}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d} {y : ι → ℝ}
  (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
  [l.NeBot]
include h ht hg hs
theorem TargetJets.narrow {i : Fin (n+1)}
    (hw : ∀ᶠ x in m,|(P.place x).im| * L.rate (P.anchor x) (P.background x) i (P.place x).re < 1/4) :
    ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i 1 := by
  rcases m.eq_or_neBot with hm|hm
  · simp [hm]
  obtain ⟨S⟩ := h.attains ht hg hs (Metric.closedBall_mem_nhds (lift y) one_pos)
  obtain ⟨_,⟨T⟩⟩ := (S.tested (isCompact_closedBall _ _) Subset.rfl 0 (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩).exists
  filter_upwards [T.same,T.stage,hw,P.lower] with x hx ht hw hl
  let D := T.family.D x
  have hu := (T.family.back 0 x).le.trans ht
  have hc : D.breadth i (P.place x) < 1/4 := by
    rw [TestPath.breadth,hx.2.1.rates D hu,hx.1]
    exact hw
  have hv := (hx.2.1.core D hu i ⟨one_pos,le_rfl⟩).mp (D.small_core hu hc)
  rw [hx.1] at hv
  exact ⟨⟨hl,hv.1.2⟩,hv.2⟩
variable (w : ι → ℂ) (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3))
include hr
theorem TargetJets.trial_core
    (hc : ∀ᶠ p in discs m r,P.place p.1 ∈ L.targetCore (P.anchor p.1) ((P.sweep bg w r).background p) B (Fin.last n) 1) :
    Tendsto (L.trialSweep bg w P.point) (discs m r) (L.interiorFilter bg (lift y)) := by
  rcases (discs m r).eq_or_neBot with hd|hd
  · simp [hd]
  exact ((h.sweep w hr).interior (ht.sweep w hr) hg hs hc).congr' (h.sweep_point w hr)
theorem TargetJets.trial_narrow
    (hw : ∀ᶠ x in m,|(P.place x).im| * L.rate (P.anchor x) (P.background x) (Fin.last n) (P.place x).re < 1/4) :
    Tendsto (L.trialSweep bg w P.point) (discs m r) (L.interiorFilter bg (lift y)) := by
  refine h.trial_core ht hg hs w hr ((h.sweep w hr).narrow (ht.sweep w hr) hg hs ?_)
  filter_upwards [discs.base.eventually hw] with p hp
  change |(P.place p.1).im| * L.rate (P.anchor p.1) ((P.sweep bg w r).background p) (Fin.last n) (P.place p.1).re < 1/4
  rw [P.sweep_rate]
  exact hp
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.TrialCore
section -- module Hilbert16.Flags.TrialRates
noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B M : ℝ} {i j k : Fin (n+1)}
theorem Ray.Smooth.chain_bound [l.NeBot] {R : L.Ray m} (h : R.Smooth)
    (hi : L.dep i) (hj : L.coeff i j ≠ 0) : R.W j =O[m] R.D i := by
  have hv := (controls_of_remainder (L.coeff_pos hi) (h.rates _).W_grows
    (h.dep_remainder hi (fun j _ => h.rates j))).2
  rcases (L.coeff_le_child hj).eq_or_lt with rfl|hj
  · exact hv
  exact ((h.rates _).W_small (h.rates _) hj).isBigO.trans hv
namespace TargetFamily
variable (P : L.TargetFamily m B (Y := Y))
public def speed (i : Fin (n+1)) (x : β) := L.rate (P.anchor x) (P.background x) i (P.place x).re
public def weight (i : Fin (n+1)) (x : β) := Real.exp (L.realPath (P.anchor x) (P.background x) i (P.place x).re)
public def path (i : Fin (n+1)) (x : β) := L.path (P.anchor x) (P.background x) i (P.place x)
public structure ForwardBounds (i : Fin (n+1)) : Prop where
  grows : ∀ j,Tendsto (P.speed j) m atTop
  sorted : ∀ j ≤ i,P.speed j ≤ᶠ[m] P.speed i
  chain : ∀ j k,L.dep j → L.coeff j k ≠ 0 → (P.weight k * P.speed k) =O[m] P.speed j
  size : ∀ j ≤ i,(Complex.exp ∘ P.path j) =O[m] P.weight j
variable {P} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {K : Set Y} (h : P.Attains bg K)
include h
lemma Attains.rates : ∀ᶠ x in m,∀ j,L.rate (P.anchor x) (h.test x) j (P.place x).re = P.speed j x := by
  obtain ⟨M,hm⟩ := h.control B
  filter_upwards [hm,h.matchAt,P.lower,P.front_strip M 0 (Fin.last n)] with x hx he hu hs j
  refine he.1.rate j (fun k _ _ => ?_)
  simpa only [point_zero] using (hs _ hx hu 0 (by simp)).2.2 k (Fin.le_last k)
theorem Attains.forward_bounds (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2) : P.ForwardBounds i := by
  obtain ⟨M,hm⟩ := h.control B
  let R := P.front.forward M
  have hs := P.front.forward_smooth M
  have hg (j) : Tendsto (P.speed j) m atTop := by
    refine tendsto_atTop.mpr fun t => ?_
    have ha := P.front_packets ((hs.D_grows j).eventually_ge_atTop t)
    filter_upwards [ha,hm,P.lower,h.rates] with x ha hb hu hd
    rw [← hd]
    exact ha _ hb hu
  have ho (j) (hj : j ≤ i) : P.speed j ≤ᶠ[m] P.speed i := by
    have ha := P.front_packets (hs.rate_order hj)
    filter_upwards [ha,hm,P.lower,h.rates] with x ha hb hu hd
    rw [← hd,← hd]
    exact ha _ hb hu
  refine ⟨hg,ho,?_,?_⟩
  · intro j k hj hk
    obtain ⟨C,hc⟩ := (hs.chain_bound hj hk).bound
    have ha := P.front_packets hc
    refine IsBigO.of_bound C ?_
    filter_upwards [ha,hm,P.lower,h.rates,h.matchAt] with x ha hb hu hd he
    simp only [Pi.mul_apply,weight,← hd,← he.1.ray]
    exact ha _ hb hu
  intro j hj
  have hf := hs.width 2 j
  have ha := P.front_packets (slab_iff.mp (hs.amplitude hf (P.front.forward_controlled hf)))
  refine IsBigO.of_bound 2 ?_
  filter_upwards [ha,hm,P.lower,h.rates,h.matchAt,hw,ho j hj,(hg j).eventually_gt_atTop 0] with x ha hb hu hd he hw ho hp
  have hv : |(P.place x).im| ≤ 2/L.rate (P.anchor x) (h.test x) j (P.place x).re := by
    rw [hd,le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left ho (abs_nonneg _)).trans hw
  have hh := (ha _ hb hu _ hv).2
  change ‖Complex.exp (L.path (P.anchor x) (h.test x) j (Flags.point (P.place x).re (P.place x).im))‖ ≤
    2*Real.exp (L.realPath (P.anchor x) (h.test x) j (P.place x).re) at hh
  rw [point_re_im,he.1.path,he.1.ray] at hh
  rw [weight,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hh
end TargetFamily
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.TrialRates
section -- module Hilbert16.Flags.TrialDifference
noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {q : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {i j : Fin (n+1)} (P : L.TargetFamily m B (Y := Y))
public def reindex {π : γ → β} (hπ : Tendsto π q m) : L.TargetFamily q B (Y := Y) :=
  ⟨P.anchor ∘ π,P.place ∘ π,P.far.comp hπ,hπ.eventually P.lower,P.background ∘ π,P.ord ∘ π⟩
variable {P} (h : P.ForwardBounds i)
include h
lemma ForwardBounds.reindex {π : γ → β} (hπ : Tendsto π q m) : (P.reindex hπ).ForwardBounds i :=
  ⟨fun j => (h.grows j).comp hπ,fun j hj => hπ.eventually (h.sorted j hj),
    fun j k hj hk => (h.chain j k hj hk).comp_tendsto hπ,fun j hj => (h.size j hj).comp_tendsto hπ⟩
variable {δ : β → ℝ}
lemma ForwardBounds.smaller (hj : j ≤ i) : (P.speed j * δ) =O[m] (P.speed i * δ) := by
  refine (IsBigO.of_bound' ?_).mul (isBigO_refl δ m)
  filter_upwards [h.sorted j hj,(h.grows j).eventually_ge_atTop 0] with x hu hp
  rwa [Real.norm_of_nonneg hp,Real.norm_of_nonneg (hp.trans hu)]
lemma ForwardBounds.constant (j : Fin (n+1)) : δ =O[m] (P.speed j * δ) := by
  have hu := (isLittleO_const_id_atTop (1:ℝ)).comp_tendsto (h.grows j)
  exact (hu.isBigO.mul (isBigO_refl δ m)).congr_left fun _ => one_mul _
omit h in
private lemma exp_difference {f g : β → ℂ} (ht : Tendsto (g-f) m (𝓝 0)) :
    ((Complex.exp ∘ g) - (Complex.exp ∘ f)) =O[m] ((Complex.exp ∘ f) * (g-f)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [ht.norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)] with x hx
  rw [Pi.sub_apply] at hx
  have he : Complex.exp (g x) - Complex.exp (f x) = (Complex.exp (g x-f x)-1)*Complex.exp (f x) := by
    rw [sub_mul,one_mul,← Complex.exp_add,sub_add_cancel]
  simp only [Pi.mul_apply,Pi.sub_apply,comp_apply,he,norm_mul]
  exact (mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_one_le hx) (norm_nonneg _)).trans_eq (by ring)
variable {U : L.TargetFamily m B (Y := Y)}
theorem ForwardBounds.difference
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (hb : ∀ j,L.dep j → (fun x => U.background x j (U.place x) - P.background x j (P.place x)) =O[m] δ)
    (hd : Tendsto (P.speed i * δ) m (𝓝 0)) (hj : j ≤ i) :
    (U.path j - P.path j) =O[m] (P.speed j * δ) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hh : L.dep j
    · have ht (k) : (fun x => (L.coeff j k:ℂ)*(Complex.exp (U.path k x)-Complex.exp (P.path k x))) =O[m] (P.speed j * δ) := by
        by_cases hk : L.coeff j k = 0
        · simp only [hk,Complex.ofReal_zero,zero_mul];exact isBigO_zero _ _
        have hl := (L.coeff_le_child hk).trans_lt (L.child_lt hh)
        have he := hl.le.trans hj
        have hf := ih k hl he
        have hu := (hf.trans (h.smaller he)).trans_tendsto hd
        have hv := (exp_difference hu).trans ((h.size k he).mul hf)
        have hw : (P.weight k*(P.speed k*δ)) =O[m] (P.speed j * δ) := by
          rw [← mul_assoc]
          exact (h.chain j k hh hk).mul (isBigO_refl δ m)
        exact (hv.trans hw).const_mul_left _
      have he := (IsBigO.sum (s := Finset.univ) fun k _ => ht k).add ((hb j hh).trans (h.constant j))
      refine he.congr_left fun x => ?_
      simp only [Pi.sub_apply,Finset.sum_apply,path]
      rw [L.path_rule (P.anchor x) (P.background x) j,L.path_rule (U.anchor x) (U.background x) j]
      simp only [rule,hh,ite_true,mul_sub,Finset.sum_sub_distrib]
      abel
    refine (isBigO_zero (P.speed j * δ) m).congr_left fun x => ?_
    simp only [Pi.sub_apply,path,ha,hp,L.free_path_independent _ _ (P.background x) _ hh,sub_self]
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.TrialDifference
section -- module Hilbert16.Flags.TrialRobust
noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {i : Fin (n+1)} {P U : L.TargetFamily m B (Y := Y)} {δ : β → ℝ}
lemma phase_survives {x y : ℂ} {s t ε : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hx : |x.im| ≤ Real.pi/2) (hm : t+ε ≤ s*Real.cos x.im) (he : s*‖y-x‖ ≤ ε) :
    |y.im| ≤ Real.pi/2 ∧ t ≤ s*Real.cos y.im := by
  have hf := (cos_right_angle (abs_nonneg _) hx).2
  rw [Real.cos_abs] at hf
  have hw : |y.im-x.im| ≤ ‖y-x‖ := Complex.abs_im_le_norm (y-x)
  have hd : ‖y-x‖ ≤ Real.cos x.im := by
    apply le_of_mul_le_mul_left _ hs
    linarith
  have hp := (Real.abs_cos_sub_cos_le y.im x.im).trans hw
  have hq := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 hs.le
  exact ⟨by linarith [abs_sub_abs_le_abs_sub y.im x.im],by linarith⟩
theorem ForwardBounds.robust (h : P.ForwardBounds i)
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (hs : U.speed i =ᶠ[m] P.speed i)
    (hb : ∀ j,L.dep j → (fun x => U.background x j (U.place x) - P.background x j (P.place x)) =O[m] δ)
    (hd : Tendsto (P.speed i * (P.speed i * δ)) m (𝓝 0)) {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i (t+ε)) :
    ∀ᶠ x in m,U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i t := by
  have hu := (h.constant (δ := P.speed i * δ) i).trans_tendsto hd
  have hf := h.difference ha hp hb hu le_rfl
  have hn : (fun x => ‖U.path i x - P.path i x‖) =O[m] (P.speed i * δ) := hf.norm_left
  have hh := ((isBigO_refl (P.speed i) m).mul hn).trans_tendsto hd
  filter_upwards [hs,hc,hh.eventually_le_const he,(h.grows i).eventually_gt_atTop 0] with x hs hc he hv
  obtain ⟨hy,hm⟩ := phase_survives hv ht hc.1.2.2 hc.2 he
  refine ⟨⟨?_,?_,hy⟩,?_⟩
  · rw [hp];exact hc.1.1
  · change |(U.place x).im| * U.speed i x ≤ 2
    rw [hs,hp]
    exact hc.1.2.1
  change t ≤ U.speed i x*Real.cos (U.path i x).im
  rw [hs]
  exact hm
theorem ForwardBounds.height_loss (h : P.ForwardBounds i)
    (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
    (ht : Tendsto (fun x => (P.place x).im) m (𝓝 0)) (d : ℕ) :
    Tendsto (P.speed i * (P.speed i * (fun x => |(P.place x).im|^(d+3)))) m (𝓝 0) := by
  have hv : (fun x => (|(P.place x).im| * P.speed i x)^2) =O[m] (fun _ => (1:ℝ)) := by
    refine IsBigO.of_bound 4 ?_
    filter_upwards [hw,(h.grows i).eventually_ge_atTop 0] with x hw hs
    rw [norm_one,mul_one,Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hs) hw 2).trans_eq (by norm_num)
  let f := fun x => |(P.place x).im|^(d+1)
  have he : Tendsto f m (𝓝 0) := by simpa [f] using ht.abs.pow (d+1)
  refine ((hv.mul (isBigO_refl f m)).congr ?_ (fun _ => one_mul _)).trans_tendsto he
  intro x
  change (|(P.place x).im| * P.speed i x)^2 * |(P.place x).im|^(d+1) =
    P.speed i x * (P.speed i x * |(P.place x).im|^(d+3))
  rw [show d+3 = (d+1)+2 by omega,pow_add _ (d+1)]
  ring
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.TrialRobust
section -- module Hilbert16.Flags.SweptCore
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags
open Complexify
theorem Gaussian.Request.Receding.target_limit {β ι : Type} [Fintype ι] {m : Filter β} {d : ℕ}
    {Q : β → Gaussian.Request ι d} {C : ℝ} {y : ι → ℝ} (ht : Gaussian.Request.Receding Q y C m) :
    Tendsto (fun x => (Q x).target) m (𝓝 (lift y)) := by
  intro s hs
  change ∀ᶠ x in m,(Q x).target ∈ s
  filter_upwards [ht.in_strip hs,ht.accurate,ht.height.abs.eventually_le_const (by simp : |(0:ℝ)| < 1)] with x huv hx hh
  rw [← (Q x).hits y 1 one_ne_zero hx]
  exact huv _ hh
namespace Layout.TargetFamily
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C R : ℝ} {r : β → ℝ} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d} {y : ι → ℝ}
  (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
  (w : ι → ℂ) (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3))
include h ht hg hr
lemma TargetJets.sweep_cost (hi : L.dep i) :
    (fun p => (P.sweep bg w r).background p i (P.place p.1) - P.background p.1 i (P.place p.1))
      =O[discs m r] (fun p => |(P.place p.1).im|^(d+3)) := by
  obtain ⟨K,J,hj,hK⟩ := ((hg _ hi).contDiffAt (n := 1)).exists_lipschitzOnWith
  have hu := h.sweep w hr
  have hp := ht.target_limit.congr' h.target
  have hv := (ht.sweep w hr).target_limit.congr' hu.target
  refine IsBigO.of_bound (K*(R*‖w‖)) ?_
  filter_upwards [discs.base.eventually (hp.eventually hj),hv.eventually hj,
    discs.base.eventually h.reach,hu.reach,discs.base.eventually hr,discs.base.eventually h.place,discs.width]
    with p hp hv ha hb hr he hw
  have hq := hK.dist_le_mul _ hv _ hp
  simp only [dist_eq_norm] at hq
  rw [ha.target _ hi,hb.target _ hi] at hq
  change ‖(P.sweep bg w r).background p i (P.place p.1)-P.background p.1 i (P.place p.1)‖ ≤
    K*‖P.ord p.1+p.2 • w-P.ord p.1‖ at hq
  rw [add_sub_cancel_left,norm_smul] at hq
  rw [he] at hr
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  refine hq.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw.trans hr) (norm_nonneg _)) K.coe_nonneg).trans_eq ?_)
  ring
variable [l.NeBot]
include hs
theorem TargetJets.sweep_preserves {t ε : ℝ} (hp : 0 ≤ t) (he : 0 < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i (t+ε)) :
    ∀ᶠ p in discs m r,P.place p.1 ∈ L.targetCore (P.anchor p.1) ((P.sweep bg w r).background p) B i t := by
  obtain ⟨S⟩ := h.attains ht hg hs univ_mem
  have hw := hc.mono fun _ hh => hh.1.2.1
  have hf := S.forward_bounds hw
  have hz := ht.height.congr' (h.place.mono fun _ he => congrArg Complex.im he)
  have hd := (hf.height_loss hw hz d).comp (discs.base (r := r))
  refine (hf.reindex (discs.base (r := r))).robust (U := P.sweep bg w r)
    (δ := fun p => |(P.place p.1).im|^(d+3)) rfl rfl ?_ ?_ hd hp he (discs.base.eventually hc)
  · exact .of_forall fun p => congrFun (P.sweep_rate bg w r p i) _
  exact fun j hj => h.sweep_cost ht hg w hr hj
theorem TargetJets.trial_buffer {ε : ℝ} (he : 0 < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B (Fin.last n) (1+ε)) :
    Tendsto (L.trialSweep bg w P.point) (discs m r) (L.interiorFilter bg (lift y)) :=
  h.trial_core ht hg hs w hr (h.sweep_preserves ht hg hs w hr zero_le_one he hc)
end Layout.TargetFamily
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.SweptCore
section -- module Hilbert16.Flags.HeightDefect
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion CauchyGreen
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {i : Fin (n+1)} {k d : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε : ℝ}
public def ThinDefect (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) :=
  ∀ N : ℕ,∀ᶠ x in T.points k O,‖delta G x‖ ≤ |x.2.im|^N
lemma patch_germ {x : β × ℂ} (he : ε ∈ Ioc (0:ℝ) (1/4)) (hu : -B < x.2.re)
    (hz : x.2 ∈ T.core i 1 x.1) :
    sectionAt x.1 (T.patch i ε G F) =ᶠ[𝓝 x.2] sectionAt x.1 G := by
  filter_upwards [(T.D x.1).blend_unit he hu hz] with w hw
  exact T.patch_inner (x := (x.1,w)) hw
variable {T}
lemma ThinDefect.restrict (h : T.ThinDefect k O G) (hs : T.points d P ≤ T.points k O) :
    T.ThinDefect d P G := fun N => (h N).filter_mono hs
variable [m.NeBot]
lemma Costs.thin_defect (hc : T.Costs i k (T.zone i) (delta G)) : T.ThinDefect k (T.annulus i) G := by
  obtain ⟨ε,he,r,hr,h⟩ := hc
  intro N
  filter_upwards [h.filter_mono (T.annulus_zone i k),T.height_cost i k N he hr] with x hx hw
  rcases hx with hz|⟨W,hW,hz⟩
  · rw [hz,norm_zero];positivity
  refine hz.trans ?_
  rw [neg_mul,Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  exact hw W hW
theorem ThinDefect.patch (h : T.ThinDefect k (T.zone i) G) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hc : T.Costs (prev i) d (T.zone (prev i)) (delta (T.patch i ε G F))) (hd : k ≤ d) :
    T.ThinDefect d (T.zone (prev i)) (T.patch i ε G F) := by
  intro N
  have hu := h.restrict ((T.core_zone i d ⟨one_pos,le_rfl⟩).trans (T.later hd))
  filter_upwards [T.here _ _,T.points_on (hu N) _,T.points_on (hc.thin_defect N) _] with x hx hg hc
  by_cases hz : x.2 ∈ T.core i 1 x.1
  · have he := T.patch_germ (G := G) (F := F) he ((T.back _ _).trans_le hx.2) hz
    change ‖dbar _ _‖ ≤ _
    rw [Gluing.dbar_congr he]
    exact hg hz
  exact hc ((T.D x.1).rim_annulus i ⟨hx.1,hz⟩)
theorem ThinDefect.damped (h : T.ThinDefect k (T.zone i) G) (hc : T.Costs i k (T.zone i) (delta G))
    (N : ℕ) {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ x in T.points k (T.zone i),‖delta G x‖ ≤ Real.exp (-K*T.re i x)*|x.2.im|^N := by
  obtain ⟨ε,he,r,hr,hc⟩ := hc
  filter_upwards [h (N*2),hc,T.cost i k _ he hr (show 0 ≤ 2*K by positivity),
    (T.val_large i k _).eventually_ge_atTop 0] with x hu hc ht hv
  rcases hc with hz|⟨W,hW,hz⟩
  · rw [hz,norm_zero];positivity
  have hl := (ht W hW).2.2.2
  have hp : ‖delta G x‖ ≤ Real.exp (-K*T.re i x)^2 := by
    rw [pow_two,← Real.exp_add]
    refine hz.trans (Real.exp_le_exp.mpr ?_)
    unfold re
    linarith [mul_nonneg hk hv]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,pow_two,← pow_mul]
  exact mul_le_mul hp hu (norm_nonneg _) (sq_nonneg _)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.HeightDefect
section -- module Hilbert16.Flags.CenterExtension
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion CauchyGreen
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {i : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ}
public structure CenterExtension (i : Fin (n+1)) (k : ℕ) (v : ℝ) (c : ℂ) (G F : β × ℂ → ℂ) : Prop where
  smooth : T.Regular 0 k (T.zone 0) F
  defect : T.ThinDefect k (T.zone 0) F
  limit : Tendsto (weight (T.Z 0) v * F) (T.points k (T.core 0 1)) (𝓝 c)
  germ : ∀ᶠ x in T.points k (T.core i 1),sectionAt x.1 F =ᶠ[𝓝 x.2] sectionAt x.1 G
variable {T} [m.NeBot] {μ : Fin (n+1) → ℝ} {c c' : ℂ} {Y : Type} [Zero Y]
  {R : β → TestPath.Bands Y} {w : List ℝ}
theorem Leaf.extend_center {T : L.Moving m A B U p} (hl : T.Leaf R μ c c' i w d) (hh : ∀ j,j ≠ 0 → μ j = 0)
    (h : T.Expands R) (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G) :
    ∃ F,T.CenterExtension i (k+d) (μ 0) c G F := by
  induction hl generalizing k G with
  | terminal w I hb hc hc' =>
    have he := (Leaf.terminal w I hb hc hc').normalized h hg
    rw [T.factors_zero] at he
    exact ⟨G,(hg.later (Nat.le_add_right _ _)).regular,hd.restrict (T.later (Nat.le_add_right _ _)),he.2,
      .of_forall fun _ => .rfl⟩
  | step i w I hi hb d ht ih =>
    obtain ⟨ε,he,hP⟩ := ((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and
      (hg.advance_eventually hi hb h)).exists
    have hz : weight (T.Z i) (μ i) = 1 := by ext x;simp [weight,hh i hi]
    rw [hz,one_mul] at hP
    have hd := hd.patch he hP.regular.costs (by omega)
    obtain ⟨F,hF⟩ := ih hP hd
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega]
    refine ⟨F,hF.smooth,hF.defect,hF.limit,?_⟩
    filter_upwards [hF.germ.filter_mono (T.inner hi _),T.here _ _] with x hf hx
    exact hf.trans (T.patch_germ he ((T.back _ _).trans_le hx.2) hx.1)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.CenterExtension
section -- module Hilbert16.Flags.SlowestGap
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Exponent
public def slowest : (n : ℕ) → ℝ → Exponent (n+1)
  | 0,v => cons v 0
  | n+1,v => cons 0 (slowest n v)
theorem slowest_apply (n : ℕ) (v : ℝ) (i : Fin (n+1)) :
    ofLex (slowest n v) i = if i = Fin.last n then v else 0 := by
  induction n with
  | zero => rw [Fin.eq_zero i];rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [slowest,cons]
    rw [slowest,cons]
    change ofLex (slowest n v) j = _
    rw [ih,← Fin.succ_last n]
    simp only [Fin.succ_inj]
theorem slowest_axis (n : ℕ) (v : ℝ) (i : Fin (n+1)) :
    Layout.Moving.coefficients (slowest n v) i = if i = 0 then v else 0 := by
  rw [Layout.Moving.coefficients,slowest_apply,← Fin.rev_zero]
  simp only [Fin.rev_inj]
end Hilbert16.Flags.Exponent
namespace Hilbert16.Transfer.Tree
open Flags Exponent
variable {Y : Type} {n q : ℕ} {J : Set Y} {D : Tree n Y (q+1)}
lemma Cleared.zero_terminal {D : Tree n Y 0} (hc : D.Cleared J 0) (hv : EqOn D.centerValue 0 J) : D.Null J := by
  cases D with
  | pair F =>
    intro w y hy σ
    cases w with
    | nil =>
      cases σ
      · exact (hc.agrees hy).trans (hv hy)
      exact hv hy
    | cons _ _ => rfl
theorem Legal.slowest_gap [NormedAddCommGroup Y] [NormedSpace ℂ Y] (h : D.Legal J) (hc : D.Cleared J 0)
    (hv : EqOn D.centerValue 0 J) :
    ∃ v > 0,∃ d,First J D (slowest q v) 0 d := by
  induction q with
  | zero =>
    cases D with
    | step F S H =>
      obtain ⟨δ,hd,hg⟩ := S.finite.gap
      let v := δ/2
      have hp : 0 < v := half_pos hd
      have hh {t} (ht : 0 < t) (he : t ≤ v) : H t = 0 :=
        h.1 _ fun hx => (he.trans_lt (half_lt_self hd)).not_ge (hg _ hx ht)
      refine ⟨v,hp,3*(budget S v).card+1+0,.step ?_ ?_⟩
      · intro t ht
        rcases lt_trichotomy t 0 with hs|rfl|hs
        · exact hc.below hs
        · exact hc.next.zero_terminal hv
        rw [hh hs ht.le];exact null_zero _
      rw [hh hp le_rfl]
      exact First.tip 0
  | succ q ih =>
    cases D with
    | step F S H =>
      obtain ⟨v,hp,d,hd⟩ := ih (h.2 0) hc.next hv
      exact ⟨v,hp,3*(budget S 0).card+1+d,.step (fun _ ht => hc.below ht) hd⟩
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.SlowestGap
section -- module Hilbert16.Flags.ExtendGap
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {ord : β × ℂ → Y}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y (n+1)} {v : ℝ} {k d : ℕ}
theorem NearAll.extend_gap [m.NeBot] (hf : L.NearAll k A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) (he : Tree.First J D (Exponent.slowest n v) 0 d) :
    ∃ F,(T.delay k).CenterExtension (Fin.last n) d v 0 (T.eval ord D.root) F := by
  let V := T.delay k
  have hv := hi.delay k
  let R := V.bands ord J D
  have hr : V.Passable R (Fin.last n) 0 [] (Moving.raw R []) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,?_,Eventually.of_forall fun _ _ _ _ => rfl⟩
    rw [(V.match_bands D J ord).root]
    exact Moving.NearRow.whole (hf T hi).1
  have hh : ∀ σ, V.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
    fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
  have hd := hr.regular.costs.thin_defect
  rw [V.annulus_last] at hd
  have ht := ((hf T hi).leaf hl hv.subset hv.band hh he).extend_center
    (fun j hj => by rw [Exponent.slowest_axis,if_neg hj]) (hf.expands hl hv) hr hd
  rw [zero_add,(V.match_bands D J ord).root,Exponent.slowest_axis,if_pos rfl] at ht
  exact ht
theorem NearTree.extend_center (h : L.NearTree bg J D le_rfl) (hc : D.Cleared J 0) :
    ∃ v > 0,∃ k d,∀ᶠ A in atTop,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord →
      ∃ F,(T.delay k).CenterExtension (Fin.last n) d v 0 (T.eval ord D.root - D.centerValue ∘ ord) F := by
  have he := h.eraseAt 0
  have hh : EqOn (D.eraseAt le_rfl 0).centerValue 0 J := by
    rw [Tree.center_array,Tree.eraseAt_coeff]
    exact fun _ _ => rfl
  obtain ⟨v,hv,d,hd⟩ := he.legal.slowest_gap (hc.erase le_rfl) hh
  obtain ⟨k,hk⟩ := he.fits
  refine ⟨v,hv,k,d,?_⟩
  filter_upwards [hk] with A hf β m _ B U p T ord K hi
  have ht := hf.extend_gap he.legal hi hd
  have ha : (powerFn (0 : Exponent (n+1)) : Point n Y → ℂ) = 1 := by simp [powerFn]
  have hh : (D.eraseAt le_rfl 0).root = D.root - D.centerValue ∘ Prod.snd := by
    funext x
    have ht := residual_eq D 0 x
    simp only [residualValue,ha,Pi.one_apply,div_one,inv_one,one_mul,← Tree.center_array] at ht
    exact ht.symm
  rw [hh] at ht
  exact ht
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ExtendGap
section -- module Hilbert16.Flags.CorrectedDisc
noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen Maximum
variable {g : ℂ → ℂ} {a r B M : ℝ}
public def penalty := 6 * correctionConstant * Real.exp 2
lemma penalty_nonneg : 0 ≤ penalty := by
  have := correctionConstant_nonneg
  unfold penalty; positivity
theorem corrected (hr : 0 < r) (hu : r ≤ 1)
    (hg : ∀ z ∈ closedBall (a:ℂ) r,ContDiffAt ℝ 1 g z)
    (hM : 0 ≤ M) (hd : ∀ z ∈ ball (a:ℂ) r,‖dbar g z‖ ≤ M)
    (hb : ∀ z ∈ sphere (a:ℂ) r,‖g z‖ ≤ B) {z : ℂ} (hz : z ∈ closedBall (a:ℂ) r) :
    ‖g z‖ ≤ B + penalty*M := by
  let Ω := ball (a:ℂ) r
  have ho : IsOpen Ω := isOpen_ball
  have he : closure Ω = closedBall (a:ℂ) r := closure_ball _ hr.ne'
  have hs : ∀ w ∈ Ω,a-1 < w.re ∧ w.re < a+1 ∧ |w.im| < 1 := by
    intro w hw
    have hh : ‖w-(a:ℂ)‖ < 1 := by simpa [dist_eq_norm] using (mem_ball.mp hw).trans_le hu
    have ht := (abs_re_le_norm _).trans_lt hh
    have hv := (abs_im_le_norm _).trans_lt hh
    simp only [sub_re,ofReal_re,sub_im,ofReal_im,sub_zero] at ht hv
    exact ⟨by linarith [(abs_lt.mp ht).1],by linarith [(abs_lt.mp ht).2],hv⟩
  have hW : DiffContOnCl ℂ (fun _ : ℂ => (0:ℂ)) Ω := ⟨differentiableOn_const _,continuousOn_const⟩
  have hG : ContDiffOn ℝ 1 g Ω := fun w hw => (hg w (ball_subset_closedBall hw)).contDiffWithinAt
  have hc : ContinuousOn g (closure Ω) := fun w hw => (hg w (he ▸ hw)).continuousAt.continuousWithinAt
  have ha := bounded_corrected (b := a-1) (w := 2) (C := B) (M := M*Real.exp (a+1)) isBounded_ball ho two_pos.le
    (fun w hw => ⟨(hs w hw).1,by simpa using (hs w hw).2.2⟩) hW hG hc (mul_nonneg hM (Real.exp_pos _).le)
    (fun w hw => by
      simp only [zero_re,Real.exp_zero,one_mul,mul_assoc,← Real.exp_add]
      exact (hd w hw).trans (le_mul_of_one_le_right hM (Real.one_le_exp_iff.mpr (by linarith [(hs w hw).2.1]))))
    (fun w hw => by simpa using hb w (frontier_ball_subset_sphere hw)) (he.symm ▸ hz)
  have h₁ : Real.exp (a+1)*Real.exp (-(a-1)) = Real.exp 2 := by rw [← Real.exp_add];congr 1;ring
  simp only [zero_re,neg_zero,Real.exp_zero,mul_one] at ha
  refine ha.trans_eq ?_
  rw [penalty,← h₁]
  ring
end Hilbert16.Flags.DiscEstimate
end
end -- module Hilbert16.Flags.CorrectedDisc
section -- module Hilbert16.Flags.DiscTaylor
noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen
variable {g : ℂ → ℂ} {a r B : ℝ} {n : ℕ}
lemma analytic_dslope {u : ℂ} (ha : AnalyticAt ℂ g u) : AnalyticAt ℂ (dslope g u) u := by
  obtain ⟨p,hp⟩ := ha
  exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
lemma smooth_dslope {u z : ℂ} (ha : AnalyticAt ℂ g u) (hg : ContDiffAt ℝ 1 g z) :
    ContDiffAt ℝ 1 (dslope g u) z := by
  rcases eq_or_ne z u with rfl|h
  · exact (analytic_dslope ha).restrictScalars.contDiffAt
  have hh : AnalyticAt ℂ (fun x : ℂ => (x-u)⁻¹) z :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr h)
  refine ((hh.restrictScalars.contDiffAt).mul (hg.sub (contDiffAt_const (c := g u)))).congr_of_eventuallyEq ?_
  exact dslope_eventuallyEq_slope_of_ne g h
lemma dbar_dslope {u z : ℂ} (ha : AnalyticAt ℂ g u) (hg : ContDiffAt ℝ 1 g z) :
    (z-u)*dbar (dslope g u) z = dbar g z := by
  have ht : DifferentiableAt ℂ (fun x : ℂ => x-u) z := differentiableAt_id.sub_const _
  have he : (fun x => (x-u)*dslope g u x) = (fun x => g x-g u) :=
    funext fun x => sub_smul_dslope g u x
  have hh := dbar_mul (ht.restrictScalars ℝ) ((smooth_dslope ha hg).differentiableAt one_ne_zero)
  rw [dbar_eq_zero ht,mul_zero,add_zero,he] at hh
  rw [← hh]
  unfold dbar
  rw [((hg.differentiableAt one_ne_zero).hasFDerivAt.sub_const _).fderiv]
public structure Bounds (g : ℂ → ℂ) (a r : ℝ) (n : ℕ) (B : ℝ) : Prop where
  pos : 0 < r
  one : r ≤ 1
  analytic : AnalyticAt ℂ g (a:ℂ)
  smooth : ∀ z ∈ closedBall (a:ℂ) r,ContDiffAt ℝ 1 g z
  value : ∀ z ∈ closedBall (a:ℂ) r,‖g z‖ ≤ B
  defect : ∀ z ∈ closedBall (a:ℂ) r,‖dbar g z‖ ≤ B*‖z-(a:ℂ)‖^n
public def cost (r : ℝ) := 2/r + penalty
namespace Bounds
lemma nonneg (h : Bounds g a r n B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.value _ (mem_closedBall_self h.pos.le))
theorem divided (h : Bounds g a r (n+1) B) : Bounds (dslope g (a:ℂ)) a r n (cost r*B) := by
  have hs : ∀ z ∈ closedBall (a:ℂ) r,ContDiffAt ℝ 1 (dslope g (a:ℂ)) z :=
    fun z hz => smooth_dslope h.analytic (h.smooth _ hz)
  have hd : ∀ z ∈ closedBall (a:ℂ) r,‖dbar (dslope g (a:ℂ)) z‖ ≤ B*‖z-(a:ℂ)‖^n := by
    intro z hz
    rcases eq_or_ne z (a:ℂ) with rfl|hn
    · rw [dbar_eq_zero (analytic_dslope h.analytic).differentiableAt,norm_zero]
      exact mul_nonneg h.nonneg (pow_nonneg (norm_nonneg _) _)
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    rw [← norm_mul,dbar_dslope h.analytic (h.smooth _ hz)]
    exact (h.defect _ hz).trans_eq (by rw [pow_succ];ring)
  have hb : B ≤ cost r*B := by
    refine le_mul_of_one_le_left h.nonneg ?_
    unfold cost
    exact ((le_div_iff₀ h.pos).mpr (by linarith [h.one])).trans (le_add_of_nonneg_right penalty_nonneg)
  refine ⟨h.pos,h.one,analytic_dslope h.analytic,hs,?_,fun z hz =>
    (hd _ hz).trans (mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg _) _))⟩
  intro z hz
  rw [cost,add_mul]
  refine corrected h.pos h.one hs h.nonneg ?_ ?_ hz
  · intro w hw
    have he : ‖w-(a:ℂ)‖ ≤ 1 := by rw [← dist_eq_norm];exact (mem_ball.mp hw).le.trans h.one
    exact (hd _ (ball_subset_closedBall hw)).trans (mul_le_of_le_one_right h.nonneg (pow_le_one₀ (norm_nonneg _) he))
  intro w hw
  have he : ‖w-(a:ℂ)‖ = r := by rwa [← dist_eq_norm]
  rw [div_mul_eq_mul_div,le_div_iff₀ h.pos,← he,mul_comm,← norm_mul,← smul_eq_mul,sub_smul_dslope]
  linarith [norm_sub_le (g w) (g (a:ℂ)),h.value _ (sphere_subset_closedBall hw),h.value _ (mem_closedBall_self h.pos.le)]
end Bounds
end Hilbert16.Flags.DiscEstimate
end
end -- module Hilbert16.Flags.DiscTaylor
section -- module Hilbert16.Flags.DiscRemainder
noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen
variable {g : ℂ → ℂ} {a r B : ℝ} {n : ℕ}
public def rest (g : ℂ → ℂ) (a : ℂ) (k : ℕ) := (swap dslope a)^[k] g
public def poly (g : ℂ → ℂ) (a : ℂ) (k : ℕ) (z : ℂ) :=
  ∑ j ∈ Finset.range k,(z-a)^j*(iteratedDeriv j g a/(j.factorial:ℂ))
theorem rest_coeff {u : ℂ} (ha : AnalyticAt ℂ g u) (k : ℕ) :
    rest g u k u = iteratedDeriv k g u/(k.factorial:ℂ) := by
  have hh := (ha.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope k).coeff_zero 1
  rw [← FormalMultilinearSeries.coeff,FormalMultilinearSeries.coeff_iterate_fslope,zero_add,
    FormalMultilinearSeries.coeff_ofScalars] at hh
  exact hh.symm
theorem remainder {u : ℂ} (ha : AnalyticAt ℂ g u) (k : ℕ) (z : ℂ) :
    g z-poly g u k z = (z-u)^k*rest g u k z := by
  induction k with
  | zero => simp [poly,rest]
  | succ k ih =>
    have hd : (z-u)*rest g u (k+1) z = rest g u k z-rest g u k u := by
      rw [rest,iterate_succ_apply']
      exact sub_smul_dslope (rest g u k) u z
    rw [poly,Finset.sum_range_succ,← poly,← rest_coeff ha,pow_succ,mul_assoc,hd,sub_add_eq_sub_sub,ih,mul_sub]
theorem Bounds.iterate {k : ℕ} (h : Bounds g a r (n+k) B) :
    Bounds (rest g (a:ℂ) k) a r n ((cost r)^k*B) := by
  induction k generalizing g B with
  | zero => simpa [rest] using h
  | succ k ih =>
    have ht := ih h.divided
    rw [rest,iterate_succ_apply,pow_succ,mul_assoc]
    exact ht
theorem Bounds.remainder (h : Bounds g a r n B) {z : ℂ} (hz : z ∈ closedBall (a:ℂ) r) :
    ‖g z-poly g a n z‖ ≤ ‖z-(a:ℂ)‖^n*((cost r)^n*B) := by
  have hv := (show Bounds g a r (0+n) B from by simpa using h).iterate.value z hz
  rw [DiscEstimate.remainder h.analytic,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left hv (by positivity)
theorem Bounds.coefficient (h : Bounds g a r n B) {k : ℕ} (hk : k ≤ n) :
    ‖iteratedDeriv k g a/(k.factorial:ℂ)‖ ≤ (cost r)^k*B := by
  have hv := (show Bounds g a r (n-k+k) B from by rwa [Nat.sub_add_cancel hk]).iterate.value _ (mem_closedBall_self h.pos.le)
  rwa [rest_coeff h.analytic] at hv
end Hilbert16.Flags.DiscEstimate
end
end -- module Hilbert16.Flags.DiscRemainder
section -- module Hilbert16.Flags.ExteriorTaylor
noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen
variable {g : ℂ → ℂ} {a r B : ℝ} {n : ℕ} {z : ℂ}
lemma cost_one (hr : 0 < r) (h : r ≤ 1) : 1 ≤ cost r :=
  ((le_div_iff₀ hr).mpr (by linarith)).trans (le_add_of_nonneg_right penalty_nonneg)
lemma Bounds.point (h : Bounds g a r (n+1) B) (hb : ‖g z‖ ≤ B) :
    ‖dslope g (a:ℂ) z‖ ≤ cost r*B := by
  by_cases hz : z ∈ closedBall (a:ℂ) r
  · exact h.divided.value _ hz
  have ht := h.value _ (mem_closedBall_self h.pos.le)
  rw [mem_closedBall,dist_eq_norm,not_le] at hz
  have he := mul_le_mul_of_nonneg_right hz.le (norm_nonneg (dslope g (a:ℂ) z))
  rw [← norm_mul,← smul_eq_mul (z-a),sub_smul_dslope] at he
  have hf : ‖dslope g (a:ℂ) z‖ ≤ 2/r*B := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h.pos]
    linarith [norm_sub_le (g z) (g a)]
  exact hf.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right penalty_nonneg) h.nonneg)
theorem Bounds.external (h : Bounds g a r n B) (hb : ‖g z‖ ≤ B) : ‖rest g a n z‖ ≤ (cost r)^n*B := by
  induction n generalizing g B with
  | zero => simpa [rest] using hb
  | succ n ih =>
    have ht := ih h.divided (h.point hb)
    rw [rest,iterate_succ_apply,pow_succ,mul_assoc]
    exact ht
theorem Bounds.all_points (h : Bounds g a r n B) (hb : ‖g z‖ ≤ B) :
    ‖g z-poly g a n z‖ ≤ ‖z-(a:ℂ)‖^n*((cost r)^n*B) := by
  rw [DiscEstimate.remainder h.analytic,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (h.external hb) (by positivity)
lemma vertical_norm (z : ℂ) : ‖z-(z.re:ℂ)‖ = |z.im| := by
  rw [show z-(z.re:ℂ) = z.im*I from sub_eq_iff_eq_add'.mpr (re_add_im z).symm]
  simp
end Hilbert16.Flags.DiscEstimate
namespace Hilbert16.Defects.Rate
open Flags DiscEstimate
variable {a u v : ℝ} (g : Rate (Ici a))
lemma radius_reverse (hu : a ≤ u) (hv : a ≤ v) (hr : u-v ≤ g.radius u) :
    g.val u ≤ 2*g.val v := by
  rcases le_total u v with h|h
  · linarith [g.mono (convex_Ici _) hu hv h,g.pos hv]
  have hh := g.mono (convex_Ici _) hv hu h
  have he : g.radius u ≤ g.radius v := by
    unfold radius
    have := g.pos hv
    gcongr
  linarith [g.radius_local hv hu (hr.trans he),g.large _ hv]
lemma disc_cost (hu : a ≤ u) (hv : a ≤ v) (hr : u-v ≤ g.radius u) :
    DiscEstimate.cost (g.radius u) ≤ (512+penalty)*(g.val v)^2 := by
  have hh := pow_le_pow_left₀ (g.pos hu).le (g.radius_reverse hu hv hr) 2
  have he := le_mul_of_one_le_right penalty_nonneg (one_le_pow₀ (show 1 ≤ g.val v by linarith [g.large _ hv]) (n := 2))
  simp only [DiscEstimate.cost,radius,one_div,div_inv_eq_mul]
  linarith
end Hilbert16.Defects.Rate
end
end -- module Hilbert16.Flags.ExteriorTaylor
section -- module Hilbert16.Flags.DampedDisc
noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags.Layout.TestPath
open DiscEstimate
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {drift : Option ℝ} (D : L.TestPath a b A B U p drift) {i : Fin (n+1)} {z : ℂ} {u c : ℝ}
lemma divided_disc (hc : -B ≤ c) (hu : c+1 ≤ u) (hz : z ∈ closedBall (u:ℂ) ((D.logRate i).radius u)) :
    c ≤ z.re ∧ z ∈ D.core i 1 ∧
      DiscEstimate.cost ((D.logRate i).radius u) ≤ (512+penalty)*((D.logRate i).val z.re)^2 := by
  let g := D.logRate i
  have hp : -B ≤ u := by linarith
  have hv : ‖z-(u:ℂ)‖ ≤ g.radius u := by simpa [dist_eq_norm] using hz
  have hr := (Complex.abs_re_le_norm _).trans hv
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at hr
  have hh : c ≤ z.re := by linarith [g.radius_one hp,hr.1]
  have hx := hc.trans hh
  have ht : |z.im| ≤ g.radius u := by simpa using (Complex.abs_im_le_norm _).trans hv
  have he := (mul_le_mul_of_nonneg_right ht (g.speed_pos hx).le).trans (g.local_speed hp hx hr.2)
  exact ⟨hh,D.small_core hx (he.trans_lt (by norm_num)),g.disc_cost hp hx (by linarith [hr.1])⟩
end Hilbert16.Flags.Layout.TestPath
namespace Hilbert16.Flags.Layout.Moving
open DiscEstimate Expansion
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {i : Fin (n+1)} {k : ℕ} {v ε : ℝ} {F G : β × ℂ → ℂ}
public def divisionCost (i : Fin (n+1)) (x : β × ℂ) := (512+penalty)*(T.val i x)^2
lemma division_nonneg (i x) : 0 ≤ T.divisionCost i x := by
  unfold divisionCost
  have := penalty_nonneg
  positivity
lemma division_absorbed (i k N) (hv : 0 < v) (he : 0 < ε) :
    ∀ᶠ x in T.points k (T.zone i), (T.divisionCost i x)^N * Real.exp (-v*T.re i x) ≤ ε := by
  have hw := (T.re_large i k).eventually (Defects.poly_exp (((512+penalty)*4)^N/ε) (2*N) hv)
  filter_upwards [hw,T.re_exp i k,(T.val_large i k _).eventually_ge_atTop 0] with x hw hr hval
  have ht : T.val i x ≤ 2*T.re i x := by linarith [Real.add_one_le_exp (T.val i x/2)]
  have hpow := pow_le_pow_left₀ hval ht 2
  have ha : T.divisionCost i x ≤ ((512+penalty)*4)*(T.re i x)^2 := by
    unfold divisionCost
    exact (mul_le_mul_of_nonneg_left hpow (by linarith [penalty_nonneg])).trans_eq (by ring)
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  refine (pow_le_pow_left₀ (T.division_nonneg _ _) ha N).trans ?_
  rw [mul_pow,← pow_mul,mul_comm ε]
  rwa [div_mul_eq_mul_div,div_le_iff₀ he] at hw
variable {T} [m.NeBot]
lemma CenterExtension.damping (h : T.CenterExtension i k v 0 G F) (hv : 0 < v) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points k (T.core 0 1),ContDiffAt ℝ 1 (sectionAt x.1 F) x.2 ∧
      (T.divisionCost 0 x)^N * ‖F x‖ ≤ ε ∧
      (T.divisionCost 0 x)^N * ‖delta F x‖ ≤ ε*|x.2.im|^N := by
  have hp := T.core_zone 0 k ⟨one_pos,le_rfl⟩
  have hu := (h.defect.damped h.smooth.costs N hv.le).filter_mono hp
  have ht := h.limit.norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)
  filter_upwards [ht,hu,(T.division_absorbed 0 k N hv he).filter_mono hp,h.smooth.smooth.filter_mono hp]
    with x ht hu he hs
  have hb := pow_nonneg (T.division_nonneg 0 x) N
  have hf : ‖F x‖ ≤ Real.exp (-v*T.re 0 x) := by
    rw [neg_mul,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
    simpa only [Pi.mul_apply,norm_mul,norm_weight,re] using ht
  refine ⟨hs,(mul_le_mul_of_nonneg_left hf hb).trans he,(mul_le_mul_of_nonneg_left hu hb).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (by positivity)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.DampedDisc
section -- module Hilbert16.Flags.TinyJet
noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags.DiscEstimate
variable {g f : ℂ → ℂ} {z : ℂ} {N : ℕ} {r ε : ℝ}
public structure TinyJet (g : ℂ → ℂ) (N : ℕ) (ε : ℝ) (z : ℂ) : Prop where
  analytic : AnalyticAt ℂ g (z.re:ℂ)
  coeff : ∀ j ≤ N,‖iteratedDeriv j g (z.re:ℂ)/(j.factorial:ℂ)‖ ≤ ε
  taylor : ‖g z-poly g z.re N z‖ ≤ ε*|z.im|^N
lemma TinyJet.congr (h : TinyJet g N ε z) (ha : g =ᶠ[𝓝 (z.re:ℂ)] f) (hz : g z = f z) :
    TinyJet f N ε z := by
  refine ⟨h.analytic.congr ha,fun j hj => ?_,?_⟩
  · rw [← ha.iteratedDeriv_eq]
    exact h.coeff j hj
  simp only [← hz,poly,← ha.iteratedDeriv_eq]
  exact h.taylor
lemma tiny_disc (hr : 0 < r) (hu : r ≤ 1) (he : 0 ≤ ε) (ha : AnalyticAt ℂ g (z.re:ℂ))
    (h : ∀ w ∈ closedBall (z.re:ℂ) r,ContDiffAt ℝ 1 g w ∧ (cost r)^N * ‖g w‖ ≤ ε ∧
      (cost r)^N * ‖CauchyGreen.dbar g w‖ ≤ ε*|w.im|^N)
    (hv : (cost r)^N * ‖g z‖ ≤ ε) : TinyJet g N ε z := by
  have hp := cost_one hr hu
  have hc := pow_pos (zero_lt_one.trans_le hp) N
  let M := ε/(cost r)^N
  have hm : (cost r)^N*M = ε := mul_div_cancel₀ _ hc.ne'
  have hh : Bounds g z.re r N M := by
    refine ⟨hr,hu,ha,fun w hw => (h w hw).1,fun w hw => (le_div_iff₀' hc).mpr (h w hw).2.1,?_⟩
    intro w hw
    have ht : |w.im| ≤ ‖w-(z.re:ℂ)‖ := by simpa using Complex.abs_im_le_norm (w-(z.re:ℂ))
    apply le_of_mul_le_mul_left _ hc
    rw [← mul_assoc,hm]
    exact (h w hw).2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) he)
  refine ⟨ha,fun j hj => ?_,?_⟩
  · rw [← hm]
    exact (hh.coefficient hj).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp hj) hh.nonneg)
  have ht := hh.all_points ((le_div_iff₀' hc).mpr hv)
  rwa [hm,vertical_norm,mul_comm] at ht
end Hilbert16.Flags.DiscEstimate
namespace Hilbert16.Flags.Layout.Moving
open DiscEstimate
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {i : Fin (n+1)} {k : ℕ} {v ε : ℝ} {F G : β × ℂ → ℂ} [m.NeBot]
theorem CenterExtension.tiny (h : T.CenterExtension i k v 0 G F) (hv : 0 < v)
    (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points (k+1) (T.core i 1),AnalyticAt ℂ (sectionAt x.1 G) (x.2.re:ℂ) →
      TinyJet (sectionAt x.1 G) N ε x.2 := by
  refine T.every.mpr ?_
  filter_upwards [T.every.mp (h.damping hv N he),T.every.mp h.germ] with x hd hg z hz hu ha
  let D := T.D x
  let g := D.logRate 0
  let r := g.radius z.re
  have hh : T.stage k x+1 ≤ z.re := by rw [T.shift] at hu;linarith
  have h₀ : T.stage k x ≤ z.re := by linarith
  have hp : -B ≤ z.re := (T.back k x).le.trans h₀
  have hc : (z.re:ℂ) ∈ D.core i 1 :=
    (D.core_iff ⟨one_pos,le_rfl⟩).mpr ⟨D.ray_sector i hp,D.ray_margin i hp⟩
  have hs := hg _ hc h₀
  have hf := ha.congr hs.symm
  have hcost := zero_le_one.trans (cost_one (g.radius_pos hp) (g.radius_one hp))
  refine TinyJet.congr (g := sectionAt x F) ?_ hs (hg _ hz h₀).eq_of_nhds
  refine tiny_disc (g.radius_pos hp) (g.radius_one hp) he.le hf ?_ ?_
  · intro w hw
    obtain ⟨hw',hw,hb⟩ := D.divided_disc (T.back k x).le hh hw
    obtain ⟨hF,hG,hΔ⟩ := hd w hw hw'
    have hc := pow_le_pow_left₀ hcost hb N
    exact ⟨hF,(mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans hG,
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans hΔ⟩
  have hz' : z ∈ D.core 0 1 := by
    rcases (Fin.zero_le i).eq_or_lt with h|h
    · rwa [h]
    exact D.core_nested h (D.core_sector _ ⟨one_pos,le_rfl⟩ hz)
  have hb := g.disc_cost hp hp (by simpa using (g.radius_pos hp).le)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcost hb N) (norm_nonneg _)).trans (hd z hz' h₀).2.1
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TinyJet
section -- module Hilbert16.Flags.ProfileJets
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer DiscEstimate
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
namespace Moving
variable {i : Fin (n+1)} {k s : ℕ} {G F : β × ℂ → ℂ}
lemma at_center {P : β × ℂ → Prop} (h : ∀ᶠ x in T.points k (T.core i 1),P x) (hk : k < s) :
    ∀ᶠ x in T.points s (T.core i 1),∀ᶠ w in 𝓝 (x.2.re:ℂ),P (x.1,w) := by
  refine T.every.mpr ?_
  filter_upwards [T.every.mp h] with x hx z hz hs
  have hv := (T.stage_mono (show k+1 ≤ s by omega) _).trans hs
  rw [T.shift] at hv
  have hp : -B ≤ z.re := (T.back _ _).le.trans hs
  filter_upwards [closedBall_mem_nhds (z.re:ℂ) (((T.D x).logRate i).radius_pos hp)] with w hw
  obtain ⟨hw,hh,_⟩ := (T.D x).divided_disc (T.back k x).le (by linarith) hw
  exact hx w hh hw
lemma transfer_jet {N : ℕ} {ε : ℝ}
    (he : G =ᶠ[T.points k (T.core i 1)] F) (hk : k < s)
    (h : ∀ᶠ x in T.points s (T.core i 1),TinyJet (sectionAt x.1 G) N ε x.2) :
    ∀ᶠ x in T.points s (T.core i 1),TinyJet (sectionAt x.1 F) N ε x.2 := by
  filter_upwards [h,at_center he hk,he.filter_mono (T.later hk.le)] with x h hh he
  exact h.congr hh he
end Moving
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y (n+1)}
  {y : Y} {F : Point n Y → ℂ} {g : Y → ℂ}
public def ProfileJets (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : Y)
    (F : Point n Y → ℂ) (g : Y → ℂ) : Prop :=
  ∃ J ∈ 𝓝 y,∃ s,∀ᶠ A in atTop,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
    (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord →
      ∀ N : ℕ,∀ ε > 0,∀ᶠ x in T.points s (T.core (Fin.last n) 1),
        TinyJet (Moving.sectionAt x.1 (T.eval ord F - g ∘ ord)) N ε x.2
theorem Development.profile_jets (h : L.Development bg J D) (hc : D.Cleared J 0)
    (hj : J ∈ 𝓝 y) (hv : D.root =ᶠ[L.interiorFilter bg y] F) :
    L.ProfileJets bg y F D.centerValue := by
  obtain ⟨v,hv',k,d,hd⟩ := h.tree.extend_center hc
  obtain ⟨e,he⟩ := h.tests
  obtain ⟨O,ho,t,ht⟩ := hv
  let s := k+d+e+t+1
  refine ⟨J ∩ O,inter_mem hj ho,s,?_⟩
  filter_upwards [hd,he,ht] with A hd he ht β m _ B U p T ord K hi N ε hε
  have hj := hi.mono inter_subset_left
  obtain ⟨G,hG⟩ := hd T hj
  have hF := hG.tiny hv' N hε
  rw [T.delay_points] at hF
  have hg := (he T hj).hol
  rw [T.delay_points,add_zero] at hg
  have hr : ∀ᶠ x in T.points e (T.core (Fin.last n) 1),
      AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord D.root - D.centerValue ∘ ord)) x.2 := by
    have hu := T.core_zone (Fin.last n) e ⟨one_pos,le_rfl⟩
    have hw := hu.trans (T.later (Nat.zero_le e))
    have hZ := eventually_all.mpr fun j => (T.Z_hol (Fin.le_last j) 0).filter_mono (T.sectors 0 _)
    have hb := hi.band.higher (Fin.zero_le (Fin.last n))
    have hA : AnalyticOnNhd ℂ D.centerValue J := Tree.center_array D ▸ h.legal.analytic_array _
    filter_upwards [hg.filter_mono hu,hZ.filter_mono hw,hb.hol.filter_mono hw,hb.mem.filter_mono hw] with x ha hz ho hm
    exact (ha.comp_of_eq ((AnalyticAt.pi hz).prod ho) rfl).sub ((hA _ (hj.subset hm)).comp_of_eq ho rfl)
  have hh : T.eval ord D.root =ᶠ[T.points t (T.core (Fin.last n) 1)] T.eval ord F := ht T (hi.mono inter_subset_right)
  refine Moving.transfer_jet (hh.sub .rfl) (by unfold s;omega) ?_
  filter_upwards [hF.filter_mono (T.later (show k+(d+1) ≤ s by unfold s;omega)),
    Moving.at_center hr (show e < s by unfold s;omega)] with x hF hr
  exact hF hr.self_of_nhds
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileJets
end
namespace H16_SM
open scoped Classical Topology
public def m10 : Prop := type_of% @Hilbert16.Flags.Layout.Development.profile_jets
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m10
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → H16_SM.m8 → H16_SM.m9 → H16_SM.m10 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 a7 a8 a9 => h2 hc a1 a2 a5 a6 a7 a8 a9 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
