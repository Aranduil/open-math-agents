import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[8] wrapped on R_A. -/
section
variable [_ca : H16CutA]
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Continuation
private theorem zero_on_interval : ∀ {B : Type} [inst : NormedAddCommGroup B] [inst_1 : NormedSpace Real B] {I : Set Real} {g : Real → B},IsPreconnected I → Membership.mem Filter.atTop I → AnalyticOnNhd Real g I → Filter.Eventually (fun (t : Real) => Eq (g t) (0 : B)) Filter.atTop → EqOn g (fun (x : Real) => (0 : B)) I := @H16CutA.t8 _ca
end Hilbert16.Continuation
namespace Hilbert16.Elimination
private theorem axial_analytic : ∀ {E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : E → Real} {b : E},AnalyticAt Real f b → ∀ (k : Nat) (v : E),AnalyticAt Real (axial f k v) b := @H16CutA.t139 _ca
private theorem axial_deriv : ∀ {E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : E → Real} {b : E},AnalyticAt Real f b → ∀ (k : Nat) (v : E),HasDerivAt (fun (t : Real) => axial f k v (HAdd.hAdd b (HSMul.hSMul t v))) (axial f (HAdd.hAdd k (1 : Nat)) v b) (0 : Real) := @H16CutA.t140 _ca
@[simp] private theorem axial_zero : ∀ {E : Type} [inst : AddCommGroup E] [inst_1 : Module Real E] (f : E → Real) (v b : E),Eq (axial f (0 : Nat) v b) (f b) := @H16CutA.t141 _ca
@[simp] private theorem vertical_zero : ∀ {P : Type} (f : Prod P Real → Real),Eq (vertical f (0 : Nat)) f := @H16CutA.t150 _ca
end Hilbert16.Elimination
namespace Hilbert16.Elimination.Box
private theorem ordinary_near : ∀ {B : Elimination.Box} {p : Prod (X B) (Y B) → Prop},Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (ranges B) → Filter.Eventually (fun (y : Y B) => Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (SProd.sprod (free B) (nhds y))) (nhds (b B)) := @H16CutA.t49 _ca
private theorem ranges_le_nearby : ∀ (B : Elimination.Box),LE.le (ranges B) (nearby B) := @H16CutA.t50 _ca
end Hilbert16.Elimination.Box
namespace Hilbert16.Elimination.Box.Axis
private theorem axial_vertical : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B) (f : Elimination.Box.Y B → Real) (p : E A) (t : Real) (k : Nat),Eq (Elimination.axial f k (DFunLike.coe (e A) (Prod.mk ((0 : E A)) ((1 : Real)))) (read A (Prod.mk (p) (t)))) (Elimination.jet (fun (z : Real) => f (read A (Prod.mk (p) (z)))) t k) := @H16CutA.t31 _ca
private theorem dim : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B),Eq (HAdd.hAdd (Elimination.Box.dim (rest A)) (1 : Nat)) (Elimination.Box.dim B) := @H16CutA.t32 _ca
private theorem put_limit : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B),Filter.Tendsto (put A) (SProd.sprod (Elimination.Box.ranges (rest A)) (nhds (t A))) (Elimination.Box.ranges B) := @H16CutA.t33 _ca
private theorem vertical_limit : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B) {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real},Elimination.Box.Limits B F g → ∀ (k : Nat),Filter.Tendsto (Elimination.vertical (field A F) k) (SProd.sprod (Elimination.Box.ranges (rest A)) (nhds (t A))) (nhds (Elimination.jet (profile A g) (t A) k)) := @H16CutA.t34 _ca
end Hilbert16.Elimination.Box.Axis
namespace Hilbert16.Elimination.Box.Change
private theorem large : ∀ {B D : Elimination.Box} (R : Elimination.Box.Change B D),Filter.Tendsto (comp (map R) (Elimination.Box.slice D)) (Elimination.Box.slices D) (Elimination.Box.ranges B) := @H16CutA.t35 _ca
end Hilbert16.Elimination.Box.Change
namespace Hilbert16.Elimination.Floor
private theorem moderate_const : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] (c : E),Moderate D fun (x : ι) => c := @H16CutA.t103 _ca
private theorem moderate_of_limit : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {v : E},Filter.Tendsto f l (nhds v) → Moderate D f := @H16CutA.t105 _ca
private theorem negligible_iff : ∀ {ι : Type} {l : Filter ι} {E : Type} [inst : NormedAddCommGroup E] {D : Elimination.Floor l} {f : ι → E},Iff (Negligible D f) (∀ (N : Real),LT.lt (0 : Real) N → Asymptotics.IsLittleO l f fun (i : ι) => HPow.hPow (r D i) N) := @H16CutA.t106 _ca
end Hilbert16.Elimination.Floor
namespace Hilbert16.Elimination.Floor.Moderate
private theorem add : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D g → Elimination.Floor.Moderate D fun (i : ι) => HAdd.hAdd (f i) (g i) := @H16CutA.t76 _ca
private theorem congr : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Moderate D f → Filter.EventuallyEq l f g → Elimination.Floor.Moderate D g := @H16CutA.t78 _ca
private theorem of_le : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {g : ι → F},Elimination.Floor.Moderate D f → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (g i)) (Norm.norm (f i))) l → Elimination.Floor.Moderate D g := @H16CutA.t80 _ca
private theorem product : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {H : Type} [inst_2 : NormedAddCommGroup H] {g : ι → F} {z : ι → H},Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D g → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (z i)) (HMul.hMul (Norm.norm (f i)) (Norm.norm (g i)))) l → Elimination.Floor.Moderate D z := @H16CutA.t82 _ca
end Hilbert16.Elimination.Floor.Moderate
namespace Hilbert16.Elimination.Floor.Negligible
private theorem congr : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Negligible D f → Filter.EventuallyEq l f g → Elimination.Floor.Negligible D g := @H16CutA.t84 _ca
private theorem littleO : ∀ {ι : Type} {l : Filter ι} {E : Type} [inst : NormedAddCommGroup E] {D : Elimination.Floor l} {f : ι → E},Elimination.Floor.Negligible D f → ∀ (N : Real),Asymptotics.IsLittleO l f fun (i : ι) => HPow.hPow (Elimination.Floor.r D i) N := @H16CutA.t87 _ca
private theorem product : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {H : Type} [inst_2 : NormedAddCommGroup H] {g : ι → F} {z : ι → H},Elimination.Floor.Negligible D f → Elimination.Floor.Moderate D g → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (z i)) (HMul.hMul (Norm.norm (f i)) (Norm.norm (g i)))) l → Elimination.Floor.Negligible D z := @H16CutA.t88 _ca
private theorem zero : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Negligible D f → Filter.Tendsto f l (nhds (0 : Real)) := @H16CutA.t90 _ca
end Hilbert16.Elimination.Floor.Negligible
namespace Hilbert16.Elimination.Floor.Visible
private theorem inverse : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Visible D f → Elimination.Floor.Moderate D fun (i : ι) => Inv.inv (f i) := @H16CutA.t93 _ca
private theorem not_negligible : ∀ {ι : Type} {l : Filter ι} {E : Type} [inst : NormedAddCommGroup E] {D : Elimination.Floor l} {f : ι → E} [Filter.NeBot l],Elimination.Floor.Visible D f → Not (Elimination.Floor.Negligible D f) := @H16CutA.t96 _ca
private theorem of_ratio : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v : ι → Real},Elimination.Floor.Visible D v → ∀ {c : Real},Filter.Tendsto (fun (i : ι) => HDiv.hDiv (u i) (v i)) l (nhds c) → Ne c (0 : Real) → Elimination.Floor.Visible D u := @H16CutA.t99 _ca
end Hilbert16.Elimination.Floor.Visible
namespace Hilbert16.Elimination.Scales
private theorem equal : ∀ {B : Elimination.Box} {n : Nat} {D E : Elimination.Scales B n},Eq (Z D) (Z E) → Eq (seeds D) (seeds E) → Eq D E := @H16CutA.t128 _ca
private theorem regular_const : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) (c : Real),Regular D fun (x : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => c := @H16CutA.t133 _ca
private theorem regular_monomial : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) (d : Flags.Exponent n),Regular D (monomial D d) := @H16CutA.t134 _ca
private theorem regular_ordinary : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) {f : Elimination.Box.Y B → Real},AnalyticAt Real f (Elimination.Box.b B) → Regular D fun (q : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => f (Prod.snd q) := @H16CutA.t135 _ca
end Hilbert16.Elimination.Scales
namespace Hilbert16.Elimination.Scales.Differentiated
private theorem limits : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B},Elimination.Scales.Differentiated W F → ∀ {g : Elimination.Box.Y B → Real},AnalyticAt Real g (Elimination.Box.b B) → Elimination.Box.Converges B F g → Elimination.Box.Limits B F g := @H16CutA.t116 _ca
end Hilbert16.Elimination.Scales.Differentiated
namespace Hilbert16.Elimination.Scales.Regular
private theorem add : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f g : Elimination.Box.Scalar B},Elimination.Scales.Regular D f → Elimination.Scales.Regular D g → Elimination.Scales.Regular D (HAdd.hAdd f g) := @H16CutA.t119 _ca
private theorem congr : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f g : Elimination.Box.Scalar B},Elimination.Scales.Regular D f → Filter.EventuallyEq (Elimination.Box.nearby B) f g → Elimination.Scales.Regular D g := @H16CutA.t120 _ca
private theorem mul : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f g : Elimination.Box.Scalar B},Elimination.Scales.Regular D f → Elimination.Scales.Regular D g → Elimination.Scales.Regular D (HMul.hMul f g) := @H16CutA.t121 _ca
private theorem neg : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f : Elimination.Box.Scalar B},Elimination.Scales.Regular D f → Elimination.Scales.Regular D (Neg.neg f) := @H16CutA.t122 _ca
private theorem normalize : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f : Elimination.Box.Scalar B},Elimination.Scales.Regular D f → ∀ (a : Flags.Exponent n),Elimination.Scales.Regular D (Elimination.Scales.normalize D a f) := @H16CutA.t123 _ca
private theorem sum : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {J : Type} {F : J → Elimination.Box.Scalar B} (s : Finset J),(∀ (i : J),Membership.mem s i → Elimination.Scales.Regular D (F i)) → Elimination.Scales.Regular D (Finset.sum s fun (i : J) => F i) := @H16CutA.t126 _ca
end Hilbert16.Elimination.Scales.Regular
namespace Hilbert16.Expansion.Chart
private theorem root_zero : ∀ {ι : Type} {A : Type} [inst : Zero A] (C : Expansion.Chart ι A),AllOrders C → ∀ {i : ι},ZeroAt C i → ∀ (S : Maximum.Setting),DifferentiableOn Complex (Maximum.Setting.G S) (Maximum.Setting.Ω S) → Eq (Maximum.Setting.q S) (0 : Nat) → IsPreconnected (Maximum.Setting.Ω S) → Filter.Eventually (fun (u : Real) => And (Eq (Maximum.Setting.G S (Complex.ofReal u)) (Expansion.Level.G (level C i) (Complex.ofReal u))) (LE.le (Complex.re (Maximum.Setting.L S (Complex.ofReal u))) (HAdd.hAdd (Expansion.Level.scale (level C i) u) (1 : Real)))) Filter.atTop → ∀ {a : Real},LE.le (0 : Real) a → (∀ (w : Complex),Membership.mem (frontier (Maximum.Setting.Ω S)) w → LE.le (Complex.re (Maximum.Setting.L S w)) a) → (Exists fun (z : Complex) => And (Membership.mem (Maximum.Setting.Ω S) z) (LT.lt a (Complex.re (Maximum.Setting.L S z)))) → EqOn (Maximum.Setting.G S) (fun (x : Complex) => (0 : Complex)) (Maximum.Setting.Ω S) := @H16CutA.t153 _ca
end Hilbert16.Expansion.Chart
namespace Hilbert16.Flags
private theorem controls_of_remainder : ∀ {β : Type} {g : Filter β} {x y : β → Real} {c : Real},LT.lt (0 : Real) c → Filter.Tendsto y g Filter.atTop → Asymptotics.IsLittleO g (HSub.hSub x (HSMul.hSMul c y)) y → And (Filter.Eventually (fun (a : β) => And (LE.le (HMul.hMul (HDiv.hDiv c (2 : Real)) (y a)) (x a)) (LE.le (x a) (HMul.hMul (HMul.hMul (2 : Real) c) (y a)))) g) (Asymptotics.IsBigO g y x) := @H16CutA.t402 _ca
end Hilbert16.Flags
namespace Hilbert16.Flags.Layout
private theorem exists_fixed : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n),Exists fun (M : Real) => Fixed L M := @H16CutA.t336 _ca
end Hilbert16.Flags.Layout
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
section -- module Hilbert16.Insertion.Placement
noncomputable section
open Function Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Reexpansion Reexpansion.External
variable {B : Box} {L : HitFloor} {F : B.Scalar} {D : Chart} {k : ℕ}
namespace Insert
variable (U : Insert B L D)
public def map (z) := pair B (U.old z) (U.width z)
theorem map_hit : ∀ᶠ i in atTop, U.map (D.box.atHit i) = (external B L).atHit (U.σ i) :=
  U.hit.mono fun _ hi => congrArg₂ (pair B) hi.1 hi.2
theorem map_cont : ∀ᶠ i in atTop, ContinuousAt U.map (D.box.atHit i) :=
  U.cont.mono fun _ hi => (hi.1.fst.prodMk hi.2).prodMk hi.1.snd
theorem map_unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 (D.box.atHit i), U.map z = U.map (D.box.atHit i) → z = D.box.atHit i :=
  U.unique.mono fun _ h => h.mono fun _ hu he => hu (congrArg (input B) he) (congrArg (External.width B) he)
theorem small : Tendsto (U.width ∘ D.box.slice) D.box.slices (𝓝 0) :=
  slice_small U.mono ((L.zero.comp U.inc.tendsto_atTop).congr' (U.hit.mono fun _ h => h.2.symm))
theorem large : Tendsto (U.old ∘ D.box.slice) D.box.slices B.ranges := by
  have he := ((B.hx.comp U.inc.tendsto_atTop).comp
    (show Tendsto Prod.fst D.box.slices atTop from tendsto_fst)).congr' (U.fixed.mono fun _ h => h.symm)
  exact he.prodMk U.ordinary
end Insert
variable (T : Pending B F L k) (R : Insert T.D T.H D)
  (ht : T.test = 0 ∨ D.Monomial (T.test ∘ R.old))
public def place : Placement T D :=
  ⟨R.σ,R.inc,R.map,R.map_hit,R.fixed,R.ordinary,R.mono,ht,R.pos⟩
public def complete : Insert B L D where
  σ := T.R.σ ∘ R.σ
  inc := T.R.inc.comp R.inc
  dim := by
    have h : T.D.dim ≤ B.dim := T.R.dim
    exact R.dim.trans (Nat.add_le_add_right h 1)
  old := (place T R ht).restore
  width := R.width
  hit := by
    filter_upwards [R.inc.tendsto_atTop.eventually T.R.hit,R.map_hit] with i hi he
    have h := (congrArg T.R.map he).trans hi
    refine ⟨congrArg (input B) h,?_⟩
    exact (T.retain _).symm.trans (congrArg (External.width B) h)
  cont := by
    filter_upwards [R.inc.tendsto_atTop.eventually T.R.cont,R.map_hit,R.map_cont,R.cont] with i hi he hc hw
    rw [← he] at hi
    exact ⟨(input_cont B).continuousAt.comp (hi.comp hc),hw.2⟩
  unique := by
    filter_upwards [R.inc.tendsto_atTop.eventually T.R.unique,R.map_hit,R.map_cont,R.map_unique] with i hi he hc hu
    rw [← he] at hi
    filter_upwards [hc.eventually hi,hu] with z hi hu hx hw
    have hs : External.width B (T.R.map (R.map z)) = External.width B (T.R.map (R.map (D.box.atHit i))) :=
      (T.retain (R.map z)).trans (hw.trans (T.retain (R.map (D.box.atHit i))).symm)
    exact hu (hi ((both _ _).symm.trans ((congrArg₂ (pair B) hx hs).trans (both _ _))))
  fixed := (place T R ht).old_free
  ordinary := tendsto_snd.comp (place T R ht).arrives
  mono := R.mono
  pos := R.pos
public def Estimate (R : Insert B L D) (F : B.Scalar) (k : ℕ) : Prop :=
  Tendsto (fun t => F (R.old (D.box.slice t)) / R.width (D.box.slice t)^k) D.box.slices (𝓝 0)
theorem estimate : Estimate (complete T R ht) F k := (place T R ht).estimate
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Placement
section -- module Hilbert16.Insertion.Tree
noncomputable section
open Function Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Reexpansion Reexpansion.External
public def Admits (B : Chart) : Prop := ∀ L : HitFloor, ∃ D : Chart, ∃ T : Insert B.box L D,
  ∀ a, D.Monomial (B.W.monomial a ∘ T.old)
theorem System.admits {α : Type} (B : System α) : Admits B.chart := by
  intro L
  obtain ⟨T⟩ := extension B (clock L)
  exact ⟨T.E.chart,T.insert,T.old_monomial⟩
theorem flagged_admits {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a) :
    Admits ⟨C.box,_,C.weights⟩ := by
  have hz : (System.start C).W.Z = C.weights.Z := funext fun i => System.start_node C i.rev
  have he : (System.start C).W = C.weights := by
    exact Scales.equal hz rfl
  have h := (System.start C).admits
  change Admits ⟨C.box,_,(System.start C).W⟩ at h
  rwa [he] at h
variable {P : Language}
theorem terminals (h : ∀ B F, P.normal B F → Admits B) : Terminals P Placeable where
  zero := placeable_zero
  small := by
    intro B F H L hd _
    obtain ⟨D,T,ht⟩ := h B _ hd L
    exact ⟨D,T,.inr (ht _)⟩
  raised := by
    intro B A L T K C j h t ht
    let V := T.step C j h
    let S : Residual ℝ := ⟨V.residual,0,V.lim⟩
    exact S.placeable ht
variable {B : Chart} {F : B.Scalar} {L : HitFloor}
theorem from_tree (ht : Terminals P Placeable) (h : P.Skeleton B F L) (ha : Spreads B.box F) (k : ℕ) :
    ∃ D : Chart, ∃ T : Insert B.box L D, Estimate T F k := by
  obtain ⟨T,D,U,hu⟩ := pending_with ht h ha k
  exact ⟨D,complete T U hu,estimate T U hu⟩
theorem from_centre {A : B.box.Axis} {m : ℕ} {S : Site B F A m} {hw : L.Visible S.w}
    (ht : Terminals P Placeable) (h : P.Skeleton S.lower S.C.H (S.floor hw)) :
    ∃ D : Chart, ∃ T : Insert A.rest (S.floor hw) D, Estimate T S.C.H (2*m.factorial) :=
  from_tree ht h (spreads (analytic_mass S.C)) (2*m.factorial)
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Tree
section -- module Hilbert16.Insertion.StateGraph
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination
variable {α : Type} {D : System α} {B : Box}
public structure StateGraph (D : System α) (B : Box) where
  free : B.X ≃L[ℝ] X D.f
  state : B.X × B.Y → Y D.f
  c : Y D.f
  total : D.Total
  inputs : Tendsto free B.free D.box.free
  target : Tendsto state B.ranges (𝓝 c)
  analytic : ∀ᶠ q in B.ranges, AnalyticAt ℝ state q
  bounded : ∀ y, ∃ K : Set (Y D.f), IsCompact K ∧ ∀ᶠ q in B.free ×ˢ 𝓝 y, state q ∈ K
  /-- Analytic fields inherited along the previous graph restriction. -/
  seeds : Set B.Scalar := ∅
namespace StateGraph
variable (G : StateGraph D B)
public def push (p : B.X × B.Y) := (G.free p.1,G.state p)
theorem smooth : ∀ᶠ p in B.ranges, AnalyticAt ℝ G.push p :=
  G.analytic.mono fun _ hp => ((G.free.analyticAt _).comp analyticAt_fst).prod hp
theorem goes : Tendsto G.push B.ranges (D.box.free ×ˢ 𝓝 G.c) :=
  (G.inputs.comp tendsto_fst).prodMk G.target
theorem keep (y : B.Y) {s : Set (Space D.f)} (h : ∀ v, s ∈ D.box.free ×ˢ 𝓝 v) :
    G.push ⁻¹' s ∈ B.free ×ˢ 𝓝 y := by
  obtain ⟨K,hK,hb⟩ := G.bounded y
  have hs : Tendsto G.state (B.free ×ˢ 𝓝 y) (𝓝ˢ K) :=
    (tendsto_principal.mpr hb).mono_right principal_le_nhdsSet
  exact ((G.inputs.comp tendsto_fst).prodMk hs) (hK.mem_prod_nhdsSet_of_forall (fun v _ => h v))
public def W : Scales B (D.n+1) where
  seeds := G.seeds
  Z i := D.W.Z i ∘ G.push
  grows y i := by
    intro s hs
    exact G.keep y (fun v => D.W.grows v i hs)
  separated y i j h := IsLittleO.of_bound fun _ hr => G.keep y (fun v => (D.W.separated v i j h).bound hr)
public abbrev chart : Chart := ⟨B,_,G.W⟩
theorem mono (a : Exponent (D.n+1)) : G.W.monomial a = D.W.monomial a ∘ G.push := by
  funext p
  simp only [Scales.monomial,Scales.charge,Finset.sum_apply,Pi.smul_apply,comp_apply,W]
theorem reanchor : Nonempty (Reanchor D (G.push ∘ B.atHit)) :=
  D.reanchor G.total (G.goes.comp B.hits)
public def initial (D : System α) (h : D.Total) : StateGraph D D.box where
  free := ContinuousLinearEquiv.refl ℝ _
  state := Prod.snd
  c := D.box.b
  total := h
  inputs := tendsto_id
  target := tendsto_snd
  analytic := Eventually.of_forall fun _ => analyticAt_snd
  bounded y := ⟨Metric.closedBall y 1,isCompact_closedBall _ _,tendsto_snd (Metric.closedBall_mem_nhds y one_pos)⟩
end StateGraph
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.StateGraph
section -- module Hilbert16.Insertion.GraphLift
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination
variable {α : Type} {D : System α} {B : Box}
public structure GraphLift (G : StateGraph D B) (w : ℕ → ℝ) where
  R : Reanchor D (G.push ∘ B.atHit)
  T : Extension R.shifted (w ∘ R.σ)
theorem StateGraph.exists_lift (G : StateGraph D B) (w : ℕ → ℝ) : Nonempty (GraphLift G w) := by
  obtain ⟨R⟩ := G.reanchor
  obtain ⟨T⟩ := extension R.shifted (w ∘ R.σ)
  exact ⟨R,T⟩
namespace GraphLift
variable {G : StateGraph D B} {w : ℕ → ℝ} (P : GraphLift G w)
public abbrev E := P.T.E
public def σ := P.R.σ ∘ P.T.σ
theorem inc : StrictMono P.σ := P.R.inc.comp P.T.inc
public abbrev box : Box :=
  { X := P.E.box.X, freeX := P.E.box.freeX, Y := B.Y × P.T.add.Extra,
    free := P.E.box.free, x := P.E.box.x, hx := P.E.box.hx,
    b := (B.b,P.T.add.take P.E.box.b),
    y := fun i => (B.y (P.σ i),P.T.add.take (P.E.box.y i)),
    hy := (B.hy.comp P.inc.tendsto_atTop).prodMk_nhds ((P.T.add.take.continuous.tendsto _).comp P.E.box.hy) }
theorem dim : P.box.dim ≤ B.dim + 1 := by
  change Module.finrank ℝ (B.Y × P.T.add.Extra) ≤ _
  rw [Module.finrank_prod]
  exact Nat.add_le_add_left P.T.dim_extra _
public def fst : P.box.X →L[ℝ] B.X := G.free.symm.toContinuousLinearMap.comp P.T.add.first
public def old : P.box.X × P.box.Y →L[ℝ] B.X × B.Y :=
  (P.fst.comp (ContinuousLinearMap.fst _ _ _)).prod
    ((ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _))
public def state (z : P.box.X × P.box.Y) := P.T.add.fill (G.state (P.old z),z.2.2)
public def push (z : P.box.X × P.box.Y) := (z.1,P.state z)
theorem square (z) : P.T.old (P.push z) = G.push (P.old z) :=
  Prod.ext (G.free.apply_symm_apply _).symm (P.T.add.project_fill _ _)
theorem anchor (i) : P.T.old (P.E.box.atHit i) = G.push (B.atHit (P.σ i)) :=
  (P.T.hit i).trans (P.R.hit _)
theorem fixed (i) : P.fst (P.box.x i) = B.x (P.σ i) :=
  (congrArg G.free.symm (congrArg Prod.fst (P.anchor i))).trans (G.free.symm_apply_apply _)
theorem hit (i) : P.old (P.box.atHit i) = B.atHit (P.σ i) := Prod.ext (P.fixed i) rfl
theorem at_state (i) : P.push (P.box.atHit i) = P.E.box.atHit i := by
  have hh : P.T.add.second (P.E.box.y i) = G.state (B.atHit (P.σ i)) := congrArg Prod.snd (P.anchor i)
  refine Prod.ext rfl ?_
  change P.T.add.fill (G.state (P.old (P.box.atHit i)),P.T.add.take (P.E.box.y i)) = _
  rw [P.hit,← hh]
  exact P.T.add.fill_take _
theorem inputs : Tendsto P.fst P.box.free B.free := by
  rw [show P.box.free = map P.box.x atTop from rfl,tendsto_map'_iff]
  exact (B.hx.comp P.inc.tendsto_atTop).congr' (Eventually.of_forall fun i => (P.fixed i).symm)
theorem approach (y : P.box.Y) : Tendsto P.old (P.box.free ×ˢ 𝓝 y) (B.free ×ˢ 𝓝 y.1) :=
  (P.inputs.comp tendsto_fst).prodMk ((continuous_fst.tendsto _).comp tendsto_snd)
theorem goes : Tendsto P.old P.box.ranges B.ranges := P.approach P.box.b
end GraphLift
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.GraphLift
section -- module Hilbert16.Insertion.GraphField
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.GraphLift
open Flags Elimination
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {w : ℕ → ℝ} (P : GraphLift G w)
theorem target : Tendsto P.state P.box.ranges (𝓝 P.E.box.b) := by
  have ht : Tendsto P.state P.box.ranges (𝓝 (P.T.add.fill (G.c,P.box.b.2))) :=
    (P.T.add.fill.continuous.tendsto _).comp
      ((G.target.comp P.goes).prodMk_nhds ((continuous_snd.tendsto _).comp tendsto_snd))
  have he : P.state ∘ P.box.atHit = P.E.box.y := funext fun i => congrArg Prod.snd (P.at_state i)
  have hu := ht.comp P.box.hits
  rw [he] at hu
  rwa [tendsto_nhds_unique hu P.E.box.hy] at ht
public def graph : StateGraph P.E P.box where
  seeds := (fun f => f ∘ P.old) '' G.seeds
  total := P.T.total P.R.total
  free := ContinuousLinearEquiv.refl ℝ _
  state := P.state
  c := P.E.box.b
  inputs := tendsto_id
  target := P.target
  analytic := by
    filter_upwards [P.goes.eventually G.analytic] with q h
    exact (P.T.add.fill.analyticAt _).comp ((h.comp (P.old.analyticAt q)).prod (analyticAt_snd.comp analyticAt_snd))
  bounded y := by
    obtain ⟨K,hK,hb⟩ := G.bounded y.1
    let U := Metric.closedBall y.2 1
    have hu : ∀ᶠ z in P.box.free ×ˢ 𝓝 y, z.2.2 ∈ U :=
      ((continuous_snd.tendsto _).comp tendsto_snd) (Metric.closedBall_mem_nhds _ one_pos)
    refine ⟨P.T.add.fill '' (K ×ˢ U),(hK.prod (isCompact_closedBall _ _)).image P.T.add.fill.continuous,?_⟩
    filter_upwards [(P.approach y).eventually hb,hu] with p hp hq
    exact ⟨_,⟨hp,hq⟩,rfl⟩
theorem pull_mono {F : P.E.chart.Scalar} (h : P.E.chart.Monomial F) :
    P.graph.chart.Monomial (F ∘ P.push) := by
  obtain ⟨a,c,hc,ht⟩ := h
  let u := fun q : ℕ × P.box.Y => (q.1,P.state (P.box.slice q))
  have hv : Tendsto u P.box.slices P.E.box.slices :=
    tendsto_fst.prodMk (P.target.comp (P.box.slice_limit P.box.b))
  refine ⟨a,c,hc,(ht.comp hv).congr' (Eventually.of_forall fun q => ?_)⟩
  let z := P.box.slice q
  exact congrArg (F (P.push z) / ·) (congrFun (P.graph.mono a).symm z)
theorem pull_old (a : Exponent (D.n+1)) : P.graph.chart.Monomial (G.W.monomial a ∘ P.old) := by
  have h := P.pull_mono (P.T.old_monomial a)
  have he : (P.R.shifted.W.monomial a ∘ P.T.old) ∘ P.push = G.W.monomial a ∘ P.old := by
    funext z
    rw [P.R.mono,G.mono]
    exact congrArg (D.W.monomial a) (P.square z)
  rwa [he] at h
end Hilbert16.Insertion.GraphLift
end
end -- module Hilbert16.Insertion.GraphField
section -- module Hilbert16.Insertion.GraphInsert
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination Reexpansion
variable {α : Type} {D : System α} {B : Box}
namespace GraphLift
variable {G : StateGraph D B} {L : HitFloor} (P : GraphLift G (clock L))
public abbrev liftWidth := P.T.width ∘ P.push
theorem unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 (P.box.atHit i), P.old z = P.old (P.box.atHit i) →
    P.liftWidth z = P.liftWidth (P.box.atHit i) → z = P.box.atHit i := by
  filter_upwards [P.T.unique (L := L.pull P.R.inc.tendsto_atTop),P.box.hits.eventually P.graph.smooth] with i hi ha
  let a := P.box.atHit i
  rw [← P.at_state i] at hi
  have h : ContinuousAt P.push a := ha.continuousAt
  filter_upwards [h.eventually hi] with z hz he hw
  have hp : P.push z = P.push a := hz ((P.square z).trans ((congrArg G.push he).trans (P.square a).symm)) hw
  have hx := congrArg Prod.fst hp
  have hy := congrArg Prod.snd he
  have hu := congrArg (fun q => P.T.add.take q.2) hp
  change P.T.add.take (P.T.add.fill (_,_)) = P.T.add.take (P.T.add.fill (_,_)) at hu
  rw [P.T.add.take_fill,P.T.add.take_fill] at hu
  exact Prod.ext hx (Prod.ext hy hu)
public def insert : Insert B L P.graph.chart where
  σ := P.σ
  inc := P.inc
  dim := P.dim
  old := P.old
  width := P.liftWidth
  hit := by
    filter_upwards [P.T.at_width (L := L.pull P.R.inc.tendsto_atTop)] with i hi
    exact ⟨P.hit i,(congrArg P.T.width (P.at_state i)).trans hi⟩
  cont := by
    filter_upwards [P.box.hits.eventually P.graph.smooth] with i hi
    exact ⟨P.old.continuous.continuousAt,(((P.T.add.log_spec P.E.M.valid).1 _).neg.rexp.comp hi).continuousAt⟩
  unique := P.unique
  fixed := Eventually.of_forall fun q => P.fixed _
  ordinary := tendsto_snd.comp (P.goes.comp (P.box.slice_limit P.box.b))
  mono := P.pull_mono P.T.mono
  pos := Eventually.of_forall fun _ => Real.exp_pos _
end GraphLift
theorem StateGraph.admits (G : StateGraph D B) : Admits G.chart := by
  intro L
  obtain ⟨P⟩ := G.exists_lift (clock L)
  exact ⟨P.graph.chart,P.insert,P.pull_old⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.GraphInsert
section -- module Hilbert16.Insertion.Restriction
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion.StateGraph
open Flags Elimination
variable {α : Type} {D : System α} {B J : Box} (G : StateGraph D B)
public def sub (σ : ℕ → ℕ) (h : StrictMono σ) : StateGraph D (B.sub σ h) :=
  ⟨G.free,G.state,G.c,G.total,G.inputs,G.target,G.analytic,G.bounded,G.seeds⟩
theorem chart_sub (σ : ℕ → ℕ) (h : StrictMono σ) : (G.sub σ h).chart = G.chart.sub σ h := rfl
theorem exists_state (e : J.X ≃L[ℝ] X D.f) (he : Tendsto e J.free D.box.free)
    (h : D.Total) (u : J.X × J.Y → Y D.f) (c : Y D.f) (ht : Tendsto u J.ranges (𝓝 c))
    (ha : ∀ᶠ z in J.ranges, AnalyticAt ℝ u z) :
    ∃ H : StateGraph D J, H.free = e ∧ H.c = c ∧ ∀ᶠ z in J.ranges, H.state =ᶠ[𝓝 z] u := by
  let v := fun z => if u z ∈ Metric.ball c 1 then u z else c
  have hv : ∀ᶠ z in J.ranges, v =ᶠ[𝓝 z] u := by
    filter_upwards [ha,ht.eventually (Metric.ball_mem_nhds c one_pos)] with z hz hb
    filter_upwards [hz.continuousAt (Metric.isOpen_ball.mem_nhds hb)] with q hq
    exact if_pos hq
  have hv' : ∀ z, v z ∈ Metric.closedBall c 1 := by
    intro z
    dsimp only [v]
    split
    · exact Metric.ball_subset_closedBall ‹_›
    exact Metric.mem_closedBall_self zero_le_one
  let H : StateGraph D J := ⟨e,v,c,h,he,ht.congr' (hv.mono fun _ hx => hx.self_of_nhds.symm),
    (ha.and hv).mono (fun _ hx => hx.1.congr hx.2.symm),
    fun _ => ⟨Metric.closedBall c 1,isCompact_closedBall _ _,Eventually.of_forall hv'⟩,∅⟩
  exact ⟨H,rfl,rfl,hv⟩
variable {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
public def embed := A.put ∘ C.chart.centre
theorem embed_goes : Tendsto (embed C) A.rest.ranges B.ranges :=
  A.put_limit.comp (tendsto_id.prodMk (C.chart.limit.comp (tendsto_id.prodMk tendsto_const_nhds)))
theorem embed_smooth : ∀ᶠ p in A.rest.ranges, AnalyticAt ℝ (embed C) p := by
  have hu : ∀ᶠ p in A.rest.ranges, (p,0) ∈ C.chart.U := (tendsto_id.prodMk tendsto_const_nhds) C.chart.large
  filter_upwards [hu] with p hp
  exact (A.analytic _).comp ((C.chart.analytic _ hp).comp (f := fun p => (p,0)) (analyticAt_id.prod analyticAt_const))
theorem lower : ∃ H : StateGraph D A.rest, H.c = G.c ∧
    ∀ᶠ p in A.rest.ranges, H.push =ᶠ[𝓝 p] G.push ∘ embed C := by
  have ha : ∀ᶠ z in A.rest.ranges, AnalyticAt ℝ (G.state ∘ embed C) z := by
    filter_upwards [embed_smooth C,(embed_goes C).eventually G.analytic] with z h k
    exact k.comp h
  obtain ⟨H,he,hc,hh⟩ := exists_state (J := A.rest) G.free G.inputs G.total _ G.c (G.target.comp (embed_goes C)) ha
  refine ⟨H,hc,hh.mono fun _ hx => hx.mono fun z hz => Prod.ext ?_ hz⟩
  exact DFunLike.congr_fun he z.1
theorem exists_site : ∃ S : Site G.chart F A m, S.C = C ∧ Admits S.lower ∧
    ∀ᶠ z in A.rest.ranges, ∀ a, ∃ b, S.W.monomial b =ᶠ[𝓝 z] G.W.monomial a ∘ embed C := by
  obtain ⟨H,_,hh⟩ := G.lower C
  let S : Site G.chart F A m := ⟨C,_,H.W⟩
  refine ⟨S,rfl,H.admits,hh.mono fun z hz a => ⟨a,?_⟩⟩
  change H.W.monomial a =ᶠ[𝓝 z] G.W.monomial a ∘ embed C
  rw [H.mono,G.mono]
  exact hz.mono fun q he => congrArg (D.W.monomial a) he
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Insertion.Restriction
section -- module Hilbert16.Flags.GraphRules
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Elimination
public structure GraphRules where
  algebra : (B : Chart) → Subring B.Scalar
  good : ∀ {α D B}, StateGraph (α := α) D B → Prop
  subseq : ∀ {α D B} (G : StateGraph (α := α) D B), good G →
    ∀ σ hs, good (G.sub σ hs) ∧ algebra (G.sub σ hs).chart = algebra G.chart
  ordinary : ∀ {α D B} (G : StateGraph (α := α) D B), good G →
    ∀ {g : B.Y → ℝ}, AnalyticAt ℝ g B.b → g ∘ Prod.snd ∈ algebra G.chart
  analytic : ∀ {α D B} (G : StateGraph (α := α) D B), good G →
    ∀ {F}, F ∈ algebra G.chart → ∀ᶠ x in B.ranges, AnalyticAt ℝ F x
  jet : ∀ {α D B} (G : StateGraph (α := α) D B), good G →
    ∀ {F}, F ∈ algebra G.chart → ∀ k v, Scales.jet F k v ∈ algebra G.chart
  normalize : ∀ {α D B} (G : StateGraph (α := α) D B), good G →
    ∀ {F}, F ∈ algebra G.chart → ∀ a, G.W.normalize a F ∈ algebra G.chart
  order : ∀ {α D B} (G : StateGraph (α := α) D B), good G →
    ∀ {F}, F ∈ algebra G.chart → F =ᶠ[B.nearby] 0 ∨ Nonempty (G.W.First F)
  lower : ∀ {α D B} (G : StateGraph (α := α) D B), good G →
    ∀ {F}, F ∈ algebra G.chart → ∀ {A : B.Axis} {m} (C : A.Contacts F m),
      ∃ H : StateGraph D A.rest, good H ∧ H.c = G.c ∧
        H.push =ᶠ[A.rest.nearby] G.push ∘ StateGraph.embed C ∧
        ∀ f ∈ algebra G.chart, f ∘ StateGraph.embed C ∈ algebra H.chart
namespace GraphRules
variable (K : GraphRules)
public inductive Signed : (B : Chart) → B.Scalar → Prop
  | intro {α D B} (G : StateGraph (α := α) D B) (h : K.good G) {F : B.Scalar}
      (hf : F ∈ K.algebra G.chart) : Signed G.chart F
public inductive Placed : ∀ {B F A m}, Site B F A m → Prop
  | intro {α D B} (G : StateGraph (α := α) D B) (hg : K.good G) {F : B.Scalar}
      (hf : F ∈ K.algebra G.chart) {A : B.Axis} {m} (C : A.Contacts F m)
      (H : StateGraph D A.rest) (hh : K.good H) (hc : H.c = G.c)
      (he : H.push =ᶠ[A.rest.nearby] G.push ∘ StateGraph.embed C)
      (pull : ∀ f ∈ K.algebra G.chart, f ∘ StateGraph.embed C ∈ K.algebra H.chart) :
      Placed (⟨C,_,H.W⟩ : Site G.chart F A m)
variable {K} {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
lemma Signed.mem (h : K.Signed B F) : F ∈ K.algebra B := by cases h; assumption
lemma Signed.admits (h : K.Signed B F) : Admits B := by
  cases h with
  | intro G _ _ => exact G.admits
lemma Signed.sub (h : K.Signed B F) (σ : ℕ → ℕ) (hs : StrictMono σ) : K.Signed (B.sub σ hs) F := by
  cases h with
  | intro G hg hf =>
    obtain ⟨hh,he⟩ := K.subseq G hg σ hs
    exact Signed.intro (G.sub σ hs) hh (by rw [he]; exact hf)
lemma Placed.sub (h : K.Placed S) (σ : ℕ → ℕ) (hs : StrictMono σ) : K.Placed (S.sub σ hs) := by
  cases h with
  | @intro α D B G hg F hf A m C H hh hc he pull =>
    obtain ⟨hg',hG⟩ := K.subseq G hg σ hs
    obtain ⟨hh',hH⟩ := K.subseq H hh σ hs
    refine Placed.intro (G.sub σ hs) hg' (by rw [hG]; exact hf) (A := A.sub σ hs) C
      (H.sub σ hs) hh' hc he ?_
    change ∀ (f : B.Scalar), f ∈ K.algebra (G.sub σ hs).chart → f ∘ StateGraph.embed (A := A) C ∈ K.algebra (H.sub σ hs).chart
    rw [hG,hH]
    exact pull
lemma Signed.normalize (h : K.Signed B F) (a : Exponent B.n) : K.Signed B (B.W.normalize a F) := by
  cases h with
  | intro G hg hf => exact Signed.intro G hg (K.normalize G hg hf a)
lemma Signed.order (h : K.Signed B F) : F =ᶠ[B.box.nearby] 0 ∨ Nonempty (B.W.First F) := by
  cases h with
  | intro G hg hf => exact K.order G hg hf
lemma Signed.asymptotic (h : K.Signed B F) : B.W.Asymptotic F := by
  rcases h.order with hz|he
  · left
    filter_upwards [Box.ordinary_near (hz.filter_mono B.box.ranges_le_nearby)] with y hy
    exact tendsto_const_nhds.congr' (hy.mono fun _ hx => hx.symm)
  exact Or.inr he
lemma Signed.differentiated (h : K.Signed B F) : B.W.Differentiated F := by
  cases h with
  | intro G hg hf =>
    refine ⟨K.analytic G hg hf,fun g ha k v => ?_⟩
    have hh := (K.algebra G.chart).sub_mem (K.jet G hg hf k v) (K.ordinary G hg (axial_analytic ha k v))
    exact (Signed.intro G hg hh).asymptotic
end GraphRules
end Hilbert16.Insertion
end
end -- module Hilbert16.Flags.GraphRules
section -- module Hilbert16.Flags.GraphLanguage
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination
variable (K : GraphRules) (R : Elimination.Records)
public def Pull (B D : Chart) (r : B.box.Change D.box) := ∀ {F}, K.Signed B F → K.Signed D (F ∘ r.map)
public def records : Elimination.Records where
  holds B D r L := R.holds B D r L ∧ K.Pull B D r
  sub B σ hs L := ⟨R.sub B σ hs L,fun h => h.sub σ hs⟩
  compose B D E r s L h g := ⟨R.compose B D E r s L h.1 g.1,fun f => g.2 (h.2 f)⟩
public def language : Language where
  records := K.records R
  eligible B F := K.Signed B F ∧ B.box.BoundedValues F
  normal := K.Signed
  site := K.Placed
theorem first (B : Chart) (F : B.Scalar) (hf : (K.language R).eligible B F) :
    B.box.Identical F ∨ ∃ H : B.W.First F, 0 ≤ H.order ∧
      (K.language R).normal B (B.W.normalize H.order F) ∧ B.W.Differentiated (B.W.normalize H.order F) := by
  rcases hf.1.order with hz|⟨⟨H⟩⟩
  · exact Or.inl (Box.identical_of_nearby hz)
  have hn := hf.1.normalize H.order
  exact Or.inr ⟨H,H.nonneg hf.2,hn,hn.differentiated⟩
theorem site (B : Chart) (F : B.Scalar) (hf : (K.language R).normal B F)
    (A : B.box.Axis) (m : ℕ) (hc : Nonempty (A.Contacts F m)) : ∃ S : Site B F A m, (K.language R).site S := by
  cases hf with
  | intro G hg hf =>
    obtain ⟨C⟩ := hc
    obtain ⟨H,hh,he,ht,hk⟩ := K.lower G hg hf C
    exact ⟨_,Placed.intro G hg hf C H hh he ht hk⟩
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)
theorem mass (hs : (K.language R).site S) : (K.language R).eligible S.lower S.C.H := by
  cases hs with
  | @intro α D B G hg F hf A m C H hh hc he pull =>
    refine ⟨Signed.intro H hh ?_,Box.bounded_of_limit C.mass_limit⟩
    have hm (j) : (fun p => C.coeff p j) ∈ K.algebra H.chart := by
      have ht : Scales.jet F j (A.e (0,1)) ∘ StateGraph.embed C = fun p => C.coeff p j := by
        funext p; exact A.axial_vertical (fun y => F (p.1,y)) p.2 (C.base p) j
      rw [← ht]
      exact pull _ (K.jet G hg hf _ _)
    have he : C.H = ∑ j ∈ Finset.range (m-1), (fun p => C.coeff p j)^power m j := by
      funext p; simp only [Contact.H,Elimination.mass,Finset.sum_apply,Pi.pow_apply]
    change C.H ∈ K.algebra H.chart
    rw [he]
    exact (K.algebra H.chart).sum_mem fun j _ => (K.algebra H.chart).pow_mem (hm j) _
theorem restrict (hs : (K.language R).site S) :
    (K.language R).eligible S.lower (Box.Axis.restrict S.C) := by
  cases hs with
  | @intro α D B G hg F hf A m C H hh hc he pull =>
    refine ⟨Signed.intro H hh (pull _ hf),?_⟩
    have ht := C.coeff_limit (j := 0) (by have := C.order; omega)
    apply Box.bounded_of_limit (c := 0)
    refine ht.congr' (Eventually.of_forall fun p => ?_)
    simp only [Contact.coeff,vertical,Elimination.jet,iteratedDeriv_zero]
    rfl
theorem expanded (hs : (K.language R).site S) (hl : ∃ L : HitFloor, L.Visible S.mass)
    (D : Chart) (r : A.rest.Change D.box) (hr : (K.records R).Valid S.lower D r S.C.H)
    (a : Flags.Exponent D.n) : D.W.Asymptotic (D.W.normalize a (S.C.H ∘ r.map)) := by
  obtain ⟨L,hL⟩ := hl
  exact (((hr.2 L hL).2 (K.mass R S hs).1).normalize a).asymptotic
end Hilbert16.Insertion.GraphRules
end
end -- module Hilbert16.Flags.GraphLanguage
section -- module Hilbert16.Flags.ReadImplicit
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Elimination.Scales
variable {B : Box} {n : ℕ} {D : Scales B n}
  {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace AnalyticRead
variable {f : B.X × B.Y → E}
theorem nearby_limit (hf : D.AnalyticRead f) (hD : D.Analytic) {c : E}
    (ht : Tendsto (f ∘ B.atHit) atTop (𝓝 c)) : Tendsto f B.nearby (𝓝 c) := by
  obtain ⟨v,hv⟩ := hf.limit hD
  exact tendsto_nhds_unique ((hv.mono_left B.ranges_le_nearby).comp B.hits) ht ▸ hv
theorem pi {I : Type} [Fintype I] {f : I → B.X × B.Y → E}
    (h : ∀ i, D.AnalyticRead (f i)) : D.AnalyticRead (fun q i => f i q) := by
  let L := fun i => ContinuousLinearMap.single ℝ (fun _ : I => E) i
  refine (sum Finset.univ (fun i _ => (h i).map (L i).analyticAt)).congr (.of_forall fun q => ?_)
  rw [Finset.sum_apply]
  exact Finset.univ_sum_single (fun i => f i q)
theorem solve [CompleteSpace E] [CompleteSpace X] (hf : D.AnalyticRead f) (hD : D.Analytic)
    {p : E} {x : X} (ht : Tendsto (f ∘ B.atHit) atTop (𝓝 p))
    {F : E × X → X} (ha : AnalyticAt ℝ F (p,x)) (hz : F (p,x) = 0)
    (hi : (fderiv ℝ (fun u => F (p,u)) x).IsInvertible) :
    ∃ u : B.X × B.Y → X, D.AnalyticRead u ∧ Tendsto u B.nearby (𝓝 x) ∧
      (∀ᶠ q in B.nearby, F (f q,u q) = 0) ∧
      (∀ᶠ q in B.nearby ×ˢ 𝓝 x, F (f q.1,q.2) = 0 ↔ u q.1 = q.2) := by
  have hd : (fderiv ℝ F (p,x) ∘L ContinuousLinearMap.inr ℝ E X).IsInvertible := by
    rw [← (ha.differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p _)).fderiv]
    exact hi
  have hc : ContDiffAt ℝ ⊤ F (p,x) := ha.contDiffAt
  let g := hc.implicitFunction top_ne_bot hd
  have hg : AnalyticAt ℝ g p := (hc.contDiffAt_implicitFunction top_ne_bot hd).analyticAt
  have he : g p = x := hc.implicitFunction_apply_self top_ne_bot hd
  have hv := hf.nearby_limit hD ht
  refine ⟨g ∘ f,hf.comp hD (hv.mono_left B.ranges_le_nearby) hg,he ▸ hg.continuousAt.tendsto.comp hv,?_,?_⟩
  · have hh := hc.eventually_apply_implicitFunction top_ne_bot hd
    rw [hz] at hh
    exact hv.eventually hh
  have hh := hc.eventually_apply_eq_iff_implicitFunction top_ne_bot hd
  rw [hz] at hh
  exact ((hv.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually hh
end AnalyticRead
theorem Regular.substitute {I : Type} [Fintype I] (hD : D.Analytic)
    {f : I → B.Scalar} (hf : ∀ i, D.Regular (f i)) (hb : ∀ i, B.BoundedValues (f i))
    {c : I → ℝ} (ht : ∀ i, Tendsto (f i ∘ B.atHit) atTop (𝓝 (c i)))
    {H : (I → ℝ) → E} (ha : AnalyticAt ℝ H c) :
    D.AnalyticRead (fun q => H (fun i => f i q)) := by
  have hr := AnalyticRead.pi fun i => (hf i).read hD (hb i)
  exact hr.comp hD ((hr.nearby_limit hD (tendsto_pi_nhds.mpr ht)).mono_left B.ranges_le_nearby) ha
theorem Regular.stable {f : B.Scalar} (hf : D.Regular f) (hD : D.Analytic) (hb : B.Stable f) :
    D.AnalyticRead f ∧ ∃ c : ℝ, c ≠ 0 ∧ Tendsto f B.nearby (𝓝 c) := by
  obtain ⟨c,hc,ht⟩ := hb
  have hv := Box.bounded_slice (G := f) (ht.abs.eventually (eventually_le_nhds (lt_add_one _)))
  have hr := hf.read hD hv
  exact ⟨hr,c,hc,hr.nearby_limit hD (ht.comp (tendsto_id.prodMk B.hy))⟩
theorem Regular.inv {f : B.Scalar} (hf : D.Regular f) (hD : D.Analytic)
    {a : Flags.Exponent n} (h : B.Stable (D.normalize a f)) : D.Regular f⁻¹ := by
  obtain ⟨hr,c,hc,ht⟩ := (hf.normalize a).stable hD h
  have hs := hr.comp hD (ht.mono_left B.ranges_le_nearby) (analyticAt_id.inv hc)
  refine (hs.regular.normalize a).congr (.of_forall fun q => ?_)
  change (f q / D.monomial a q)⁻¹ / D.monomial a q = (f q)⁻¹
  rw [inv_div,div_eq_mul_inv,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (D.pos a q).ne',one_mul]
end Hilbert16.Elimination.Scales
end
end -- module Hilbert16.Flags.ReadImplicit
section -- module Hilbert16.Flags.RegularPull
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace Hilbert16.Elimination
variable {B D : Box}
theorem Box.nearby_map {f : D.X × D.Y → B.X × B.Y} (ht : Tendsto f D.ranges B.ranges)
    (hc : ∀ᶠ q in D.ranges, ContinuousAt f q) : Tendsto f D.nearby B.nearby := by
  refine tendsto_def.mpr fun s hs => eventually_bind.mpr ?_
  filter_upwards [ht.eventually (eventually_bind.mp hs),hc] with q hq ha
  exact ha.eventually hq
theorem Box.Change.approaches (R : B.Change D) (he : D.free = Filter.map D.x atTop)
    (hc : ∀ᶠ q in D.ranges, ContinuousAt R.map q) : Tendsto R.map D.nearby B.nearby := by
  refine nearby_map ?_ hc
  rw [ranges,he,prod_map_left,tendsto_map'_iff]
  exact R.large
namespace Scales
open Flags Flags.Generated
variable {m n : ℕ} {V : Scales D m} {W : Scales B n} {R : D.X × D.Y → B.X × B.Y}
public def corrected (V : Scales D m) : Submodule ℝ D.Scalar where
  carrier := {f | ∃ a : Exponent m, V.AnalyticRead (f + V.charge a)}
  zero_mem' := by
    refine ⟨0,?_⟩
    rw [charge_zero,zero_add]
    exact V.read_const 0
  add_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    rw [charge_add,add_add_add_comm]
    exact ha.add hb
  smul_mem' := by
    rintro c f ⟨a,ha⟩
    refine ⟨toLex (c • ofLex a),?_⟩
    have he : V.charge (toLex (c • ofLex a)) = c • V.charge a := by
      change (∑ i, (c * ofLex a i) • V.Z i) = c • ∑ i, ofLex a i • V.Z i
      rw [Finset.smul_sum]
      simp only [smul_smul]
    rw [he,← smul_add]
    exact (V.read_const c).mul ha
theorem forms_le_corrected : V.forms ≤ V.corrected := by
  rintro f ⟨a,L,c,he⟩
  refine ⟨a,(V.read_ordinary ((L.analyticAt _).add (analyticAt_const (v := c)))).congr ?_⟩
  exact .of_forall fun q => by simp only [Pi.add_apply,he]; ring
theorem AnalyticRead.corrected {f : D.Scalar} (hf : V.AnalyticRead f) : f ∈ V.corrected := by
  refine ⟨0,?_⟩
  simpa using hf
theorem corrected_exp {f : D.Scalar} (hf : f ∈ V.corrected) :
    ∃ a, V.AnalyticRead (V.normalize a (Real.exp ∘ f)) ∧ V.Regular (Real.exp ∘ f) := by
  obtain ⟨a,ha⟩ := hf
  have ht : V.AnalyticRead (V.normalize a (Real.exp ∘ f)) := by
    refine (ha.map (p := Real.exp) (fun _ => analyticAt_id.rexp)).congr (.of_forall fun q => ?_)
    simp [normalize,monomial,Real.exp_add,Real.exp_neg]
  exact ⟨a,ht,((V.regular_monomial a).mul ht.regular).congr
    (.of_forall fun q => mul_div_cancel₀ _ (V.pos _ q).ne')⟩
public structure Pull (W : Scales B n) (V : Scales D m) (R : D.X × D.Y → B.X × B.Y) : Prop where
  ambient : Tendsto R D.nearby B.nearby
  ordinary : V.AnalyticRead (Prod.snd ∘ R)
  scales : ∀ i, W.Z i ∘ R ∈ V.corrected
namespace Pull
variable (H : Pull W V R) (hW : W.Analytic) (hV : V.Analytic)
include H
theorem charge (a : Exponent n) : W.charge a ∘ R ∈ V.corrected := by
  have he : W.charge a ∘ R = ∑ i, ofLex a i • (W.Z i ∘ R) := by
    ext q
    simp only [Scales.charge,comp_apply,Finset.sum_apply,Pi.smul_apply]
  rw [he]
  exact V.corrected.sum_mem fun i _ => V.corrected.smul_mem _ (H.scales i)
theorem monomial (a : Exponent n) : V.Regular (W.monomial a ∘ R) :=
  (corrected_exp (V.corrected.neg_mem (H.charge a))).choose_spec.2
include hW hV
theorem args {I : Type} [Fintype I] {s : I → Exponent n} (hs : ∀ i, 0 < s i) :
    V.AnalyticRead (W.args s ∘ R) := by
  have ht := ((W.args_limit hW hs).comp H.ambient).mono_left D.ranges_le_nearby
  have h (i) : V.AnalyticRead (W.monomial (s i) ∘ R) := by
    refine (H.monomial _).read hV (Box.bounded_of_limit (c := 0) ?_)
    exact tendsto_pi_nhds.mp ht.snd_nhds i
  exact H.ordinary.prod (AnalyticRead.pi h)
theorem read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : B.X × B.Y → E} (hf : W.AnalyticRead f) : V.AnalyticRead (f ∘ R) := by
  obtain ⟨I,hI,s,F,hs,hf,he⟩ := hf
  have ht := ((W.args_limit hW hs).comp H.ambient).mono_left D.ranges_le_nearby
  exact ((H.args hW hV hs).comp hV ht hf).congr (H.ambient.eventually he)
theorem regular {f : B.Scalar} (hf : W.Regular f) : V.Regular (f ∘ R) := by
  obtain ⟨P,I,hP,hI,A,F,hF,he⟩ := hf
  have ht (p) := (H.monomial (A.shift p)).mul (H.read hW hV (W.read_args A.pos (hF p))).regular
  refine (Regular.sum Finset.univ (fun p _ => ht p)).congr ?_
  filter_upwards [H.ambient.eventually he] with q hq
  simpa only [Finset.sum_apply,comp_apply,Pi.mul_apply,generated_eq_sum] using hq
theorem corrected {f : B.Scalar} (hf : f ∈ W.corrected) : f ∘ R ∈ V.corrected := by
  obtain ⟨a,ha⟩ := hf
  have hh := V.corrected.sub_mem (H.read hW hV ha).corrected (H.charge a)
  change f ∘ R + W.charge a ∘ R - W.charge a ∘ R ∈ V.corrected at hh
  rwa [add_sub_cancel_right] at hh
theorem compose {C : Box} {k : ℕ} {U : Scales C k} {S : B.X × B.Y → C.X × C.Y}
    (hs : Pull U W S) : Pull U V (S ∘ R) :=
  ⟨hs.ambient.comp H.ambient,H.read hW hV hs.ordinary,fun i => H.corrected hW hV (hs.scales i)⟩
end Pull
end Scales
end Hilbert16.Elimination
end
end -- module Hilbert16.Flags.RegularPull
section -- module Hilbert16.Flags.GraphCenter
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis
open Scales
variable {B : Box} (A : B.Axis) {F : B.Scalar} {m : ℕ}
public def dir := A.e (0,1)
public def unpack (p : B.X × B.Y) := ((p.1,(A.coords p.2).1),(A.coords p.2).2)
public def plan (u : A.rest.Scalar) (p : A.rest.X × A.rest.Y) := A.put (p,u p)
public def flat (v : A.rest.X × A.rest.Y) := (v.1,A.e (v.2,0))
lemma unpack_limit : Tendsto A.unpack B.ranges (A.rest.ranges ×ˢ 𝓝 A.t) := by
  have he : Continuous A.coords := A.e.symm.continuous.comp (continuous_id.sub continuous_const)
  have ha := (he.continuousAt (x := B.b)).tendsto.comp (tendsto_snd : Tendsto Prod.snd B.ranges (𝓝 B.b))
  exact (tendsto_fst.prodMk ha.fst_nhds).prodMk ha.snd_nhds
@[simp] lemma put_unpack (p) : A.put (A.unpack p) = p := Prod.ext rfl (A.read_coords _)
lemma jets (k : ℕ) : Scales.jet F k A.dir ∘ A.put = vertical (A.field F) k := by
  funext p; exact A.axial_vertical (fun y => F (p.1.1,y)) p.1.2 p.2 k
lemma jets_limit {k : ℕ} {c : ℝ} (h : Tendsto (vertical (A.field F) k) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c)) :
    Tendsto (Scales.jet F k A.dir) B.ranges (𝓝 c) := by
  rw [← A.jets] at h
  exact (h.comp A.unpack_limit).congr' (Eventually.of_forall fun p => by simp)
lemma plan_diff {u : A.rest.Scalar} {p} (ha : DifferentiableAt ℝ u p) (v : A.rest.X × A.rest.Y) :
    fderiv ℝ (A.plan u) p v = A.flat v + diff u v p • (0,A.dir) := by
  have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    ((A.e.hasFDerivAt.comp p (hasFDerivAt_snd.prodMk ha.hasFDerivAt)).const_add A.origin)
  change HasFDerivAt (A.plan u) _ p at hh
  rw [hh.fderiv]
  change (v.1,A.e (v.2,diff u v p)) = (v.1,A.e (v.2,0)) + diff u v p • (0,A.e (0,1))
  apply Prod.ext
  · simp
  change A.e _ = A.e _ + diff u v p • A.e _
  rw [← map_smul,← map_add]
  simp
public structure RootGraph (K : B.Scalar) (u : A.rest.Scalar) : Prop where
  limit : Tendsto u A.rest.ranges (𝓝 A.t)
  analytic : ∀ᶠ p in A.rest.ranges, AnalyticAt ℝ u p
  zero : K ∘ A.plan u =ᶠ[A.rest.nearby] 0
  base : Tendsto K B.ranges (𝓝 0)
  simple : ∃ c : ℝ, c ≠ 0 ∧ Tendsto (Scales.jet K 1 A.dir) B.ranges (𝓝 c)
lemma root_contact (C : A.Contacts F m) : A.RootGraph (Scales.jet F (m-1) A.dir) C.base := by
  have hm := C.order
  have hu : ∀ᶠ p in A.rest.ranges, (p,0) ∈ C.chart.U :=
    (tendsto_id.prodMk tendsto_const_nhds).eventually C.chart.large
  refine ⟨C.base_limit,?_,?_,A.jets_limit (C.low _ (by omega)),C.g,C.nonzero,?_⟩
  · filter_upwards [hu] with p hp
    exact (C.chart.box.analytic_root _ hp).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  · apply eventually_bind.mpr
    filter_upwards [hu] with p hp
    have he : ∀ᶠ q in 𝓝 p, (q,0) ∈ C.chart.U :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (C.chart.box.openSet.mem_nhds hp)
    filter_upwards [he] with q hq
    exact (congrFun (A.jets (m-1)) (q,C.base q)).trans (C.chart.apply_restore hq)
  apply A.jets_limit
  have he : A.field (Scales.jet F (m-1) A.dir) = vertical (A.field F) (m-1) := A.jets _
  rw [he]
  have ht : vertical (vertical (A.field F) (m-1)) 1 = vertical (A.field F) m := by
    funext p
    change iteratedDeriv 1 (iteratedDeriv (m-1) (fun t => A.field F (p.1,t))) p.2 = _
    rw [iteratedDeriv_one,← iteratedDeriv_succ,show m-1+1=m by omega]; rfl
  rw [ht]
  exact C.top
namespace RootGraph
variable {A} {K : B.Scalar} {u : A.rest.Scalar} (h : A.RootGraph K u)
include h
lemma plan_analytic : ∀ᶠ p in A.rest.ranges, AnalyticAt ℝ (A.plan u) p :=
  h.analytic.mono fun _ hp => (A.analytic _).comp (analyticAt_id.prod hp)
lemma plan_goes : Tendsto (A.plan u) A.rest.ranges B.ranges := A.put_limit.comp (tendsto_id.prodMk h.limit)
lemma nearby : Tendsto (A.plan u) A.rest.nearby B.nearby :=
  Box.nearby_map h.plan_goes (h.plan_analytic.mono fun _ hp => hp.continuousAt)
lemma near_limit : Tendsto u A.rest.nearby (𝓝 A.t) :=
  Box.tendsto_nearby h.limit (h.analytic.mono fun _ hp => hp.continuousAt)
end RootGraph
end Hilbert16.Elimination.Box.Axis
end
end -- module Hilbert16.Flags.GraphCenter
section -- module Hilbert16.Flags.GraphSubstitution
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis
open Scales Flags
variable {B : Box} {A : B.Axis} {K : B.Scalar} {u : A.rest.Scalar} {n : ℕ}
  {W : Scales B n} {V : Scales A.rest n} (h : A.RootGraph K u)
public def Aligned (W : Scales B n) (V : Scales A.rest n) (u : A.rest.Scalar) :=
  ∀ i, W.Z i ∘ A.plan u =ᶠ[A.rest.nearby] V.Z i
lemma Aligned.monomial (ha : Aligned W V u) (e : Exponent n) :
    W.monomial e ∘ A.plan u =ᶠ[A.rest.nearby] V.monomial e := by
  filter_upwards [eventually_all.mpr ha] with x hx
  simp only [comp_apply,Scales.monomial,charge,Finset.sum_apply,Pi.smul_apply]
  exact congrArg (fun s : ℝ => Real.exp (-s)) (Finset.sum_congr rfl (fun i _ => congrArg (ofLex e i • ·) (hx i)))
include h
lemma RootGraph.analytic_scales (ha : Aligned W V u) (hw : W.Analytic) : V.Analytic := by
  filter_upwards [h.plan_analytic,h.plan_goes.eventually hw,eventually_all.mpr (fun i => eventually_bind.mp (ha i))]
    with x hu hw he i
  exact ((hw i).comp hu).congr (he i)
lemma RootGraph.profile {g : B.Y → ℝ} (hg : B.Limits K g) :
    A.profile g A.t = 0 ∧ deriv (A.profile g) A.t ≠ 0 := by
  obtain ⟨c,hc,ht⟩ := h.simple
  have : B.ranges.NeBot := B.hits.neBot
  have : A.rest.ranges.NeBot := A.rest.hits.neBot
  have hv := h.base.comp A.put_limit
  have hh := ht.comp A.put_limit
  rw [A.jets 1] at hh
  have h₀ := A.vertical_limit hg 0
  rw [vertical_zero] at h₀
  have h₁ := A.vertical_limit hg 1
  have he := tendsto_nhds_unique h₀ hv
  have hj := tendsto_nhds_unique h₁ hh
  simp only [Elimination.jet,iteratedDeriv_zero] at he
  simp only [Elimination.jet,iteratedDeriv_one] at hj
  exact ⟨he,hj.symm ▸ hc⟩
theorem RootGraph.read (ha : Aligned W V u) (hw : W.Differential) (hk : W.Regular K) :
    V.AnalyticRead u := by
  obtain ⟨I,hI,s,F,hs,hf,he⟩ := hk.read hw.analytic (Box.bounded_of_limit h.base)
  let g := fun y => F (y,0)
  have hg : AnalyticAt ℝ g B.b := hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hf' : ∀ᶠ y in 𝓝 B.b, AnalyticAt ℝ F (y,0) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hf.eventually_analyticAt
  have ht : B.Converges K g := by
    filter_upwards [hf',Box.ordinary_near (he.filter_mono B.ranges_le_nearby)] with y hf he
    have hu : Tendsto (W.args s) (B.free ×ˢ 𝓝 y) (𝓝 (y,0)) :=
      tendsto_snd.prodMk_nhds (tendsto_pi_nhds.mpr fun j => W.small (hs j) y)
    exact (hf.continuousAt.tendsto.comp hu).congr' he
  obtain ⟨hz,hd⟩ := h.profile ((hk.differentiated hw).limits hg ht)
  let E := Generated.Space A.E I ℝ
  let p : E := (A.b,0)
  let U := fun w : E × ℝ => F (A.read (w.1.1,w.2),w.1.2)
  have hu : AnalyticAt ℝ U (p,A.t) := by
    have hh : AnalyticAt ℝ (fun w : E × ℝ => A.read (w.1.1,w.2)) (p,A.t) :=
      analyticAt_const.add ((A.e.analyticAt _).comp ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd))
    exact hf.comp_of_eq (hh.prod (analyticAt_snd.comp analyticAt_fst)) (Prod.ext (A.read_coords _) rfl)
  have hi : (fderiv ℝ (fun z => U (p,z)) A.t).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd),by
      ext; change (1:ℝ)*deriv (A.profile g) A.t = _; rw [one_mul]; rfl⟩
  have hv := h.analytic_scales ha hw.analytic
  have hr : V.AnalyticRead (V.args s) := V.read_args hs analyticAt_id
  have hp := ((V.args_limit hv hs).mono_left A.rest.ranges_le_nearby).comp A.rest.hits
  obtain ⟨v,hv,_,_,heq⟩ := hr.solve hv hp hu hz hi
  refine hv.congr ?_
  filter_upwards [(tendsto_id.prodMk h.near_limit).eventually heq,h.nearby.eventually he,h.zero,
    eventually_all.mpr (fun i => ha.monomial (s i))] with q heq he hz hm
  apply heq.mp
  have hh : W.args s (A.plan u q) = (A.read (q.2,u q),fun i => V.monomial (s i) q) :=
    Prod.ext rfl (funext hm)
  change F (W.args s (A.plan u q)) = _ at he
  rw [hh] at he
  exact he.trans hz
theorem RootGraph.pull (ha : Aligned W V u) (hw : W.Differential) (hk : W.Regular K) :
    W.Pull V (A.plan u) := by
  have ho := (V.read_ordinary analyticAt_id).prod (h.read ha hw hk)
  refine ⟨h.nearby,ho.map (p := A.read) (fun _ => analyticAt_const.add (A.e.analyticAt _)),fun i => ?_⟩
  obtain ⟨a,hf⟩ := V.forms_le_corrected (V.scale_mem i)
  exact ⟨a,hf.congr ((ha i).symm.add (EventuallyEq.rfl))⟩
end Hilbert16.Elimination.Box.Axis
end
end -- module Hilbert16.Flags.GraphSubstitution
section -- module Hilbert16.Flags.GraphDerivative
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
open Scales
variable {B : Box} {K : B.Scalar} {p : B.X × B.Y}
lemma Scales.jet_one_eq_diff (hk : DifferentiableAt ℝ K p) (v : B.Y) :
    Scales.jet K 1 v p = diff K (0,v) p := by
  have h : HasDerivAt (fun t : ℝ => (p.1,p.2 + t • v)) (0,v) 0 := by
    have he : (fun t : ℝ => (p.1,p.2 + t • v)) = fun t => p + t • (0,v) := by ext <;> simp
    rw [he]
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const ((0,v) : B.X × B.Y)).const_add p)
  unfold Scales.jet axial
  rw [iteratedDeriv_one]
  exact (hk.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)).deriv
namespace Box.Axis
variable {A : B.Axis} {u : A.rest.Scalar} {n : ℕ} {W : Scales B n} {V : Scales A.rest n}
  (h : A.RootGraph K u)
lemma diff_plan {p : A.rest.X × A.rest.Y} {F : B.Scalar} (hu : DifferentiableAt ℝ u p)
    (hf : DifferentiableAt ℝ F (A.plan u p)) (v : A.rest.X × A.rest.Y) :
    diff (F ∘ A.plan u) v p = diff F (A.flat v) (A.plan u p) + diff u v p * diff F (0,A.dir) (A.plan u p) := by
  have ha : DifferentiableAt ℝ (A.plan u) p := (A.analytic _).differentiableAt.comp p (differentiableAt_id.prodMk hu)
  unfold diff
  rw [fderiv_comp p hf ha,ContinuousLinearMap.comp_apply,A.plan_diff hu,map_add,map_smul]
  rfl
namespace RootGraph
include h
lemma near_analytic : ∀ᶠ p in A.rest.nearby, AnalyticAt ℝ u p :=
  eventually_bind.mpr (h.analytic.mono fun _ h => h.eventually_analyticAt)
lemma derivative_limit (hk : ∀ᶠ z in B.ranges, AnalyticAt ℝ K z) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (diff K (0,A.dir)) B.nearby (𝓝 c) := by
  obtain ⟨c,hc,ht⟩ := h.simple
  refine ⟨c,hc,Box.tendsto_nearby (ht.congr' ?_) (hk.mono fun _ h => (analytic_diff h _).continuousAt)⟩
  exact hk.mono fun _ h => jet_one_eq_diff h.differentiableAt _
lemma derivative (hk : ∀ᶠ z in B.ranges, AnalyticAt ℝ K z) (v : A.rest.X × A.rest.Y) :
    diff u v =ᶠ[A.rest.nearby] ((-diff K (A.flat v) * (diff K (0,A.dir))⁻¹) ∘ A.plan u) := by
  obtain ⟨c,hc,ht⟩ := h.derivative_limit hk
  have hf : ∀ᶠ p in A.rest.nearby, fderiv ℝ (K ∘ A.plan u) p = 0 := by
    refine eventually_bind.mpr ((eventually_bind.mp h.zero).mono fun w he => ?_)
    change K ∘ A.plan u =ᶠ[𝓝 w] 0 at he
    change fderiv ℝ (K ∘ A.plan u) =ᶠ[𝓝 w] 0
    simpa using he.fderiv (𝕜 := ℝ)
  have ha := eventually_bind.mpr (hk.mono fun _ h => h.eventually_analyticAt)
  filter_upwards [h.near_analytic,h.nearby.eventually ha,hf,(ht.comp h.nearby).eventually_ne hc] with p hu hk hf hn
  have hh := diff_plan hu.differentiableAt hk.differentiableAt v
  rw [show diff (K ∘ A.plan u) v p = 0 from DFunLike.congr_fun hf v] at hh
  change diff u v p = -(diff K (A.flat v) (A.plan u p)) * (diff K (0,A.dir) (A.plan u p))⁻¹
  change diff K (0,A.dir) (A.plan u p) ≠ 0 at hn
  rw [← div_eq_mul_inv,eq_div_iff hn]
  linarith
theorem differential (ha : Aligned W V u) (hw : W.Differential) (hk : W.Regular K) : V.Differential := by
  have hK := hk.derivatives hw
  have hv := h.analytic_scales ha hw.analytic
  have hp := h.pull ha hw hk
  have ht := hK.analytic.filter_mono B.ranges_le_nearby
  obtain ⟨c,hc,hr⟩ := h.derivative_limit ht
  have hi : W.Regular (diff K (0,A.dir))⁻¹ := by
    apply (hK.regular _).inv hw.analytic (a := 0)
    rw [normalize_zero]
    exact ⟨c,hc,(hr.mono_left B.ranges_le_nearby).comp (B.slice_limit B.b)⟩
  have hu (v) : V.Regular (diff u v) :=
    (hp.regular hw.analytic hv ((hK.regular (A.flat v)).neg.mul hi)).congr (h.derivative ht v).symm
  intro i
  let F := W.Z i
  have hF := hw i
  have hb := h.nearby.eventually hF.analytic
  refine Derivatives.congr ?_ (ha i)
  refine ⟨?_,fun v => ?_⟩
  · filter_upwards [h.near_analytic,hb] with x hu hf
    exact hf.comp ((A.analytic _).comp (analyticAt_id.prod hu))
  have hh (w) := hp.regular hw.analytic hv (hF.regular w)
  refine ((hh (A.flat v)).add ((hu v).mul (hh (0,A.dir)))).congr ?_
  filter_upwards [h.near_analytic,hb] with x hu hf
  exact (diff_plan hu.differentiableAt hf.differentiableAt v).symm
end RootGraph
end Box.Axis
end Hilbert16.Elimination
end
end -- module Hilbert16.Flags.GraphDerivative
section -- module Hilbert16.Flags.JetRing
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box
open Scales
public structure GermRing (B : Box) where
  ring : Subring B.Scalar
  germ : ∀ {f g}, f ∈ ring → f =ᶠ[B.nearby] g → g ∈ ring
  constants : ∀ c : ℝ, (fun _ => c) ∈ ring
namespace GermRing
variable {B : Box} (R : B.GermRing) {f g : B.Scalar}
public def Layer : ℕ → B.Scalar → Prop
  | 0,f => f ∈ R.ring ∧ ∀ᶠ x in B.nearby, AnalyticAt ℝ f x
  | k+1,f => Layer k f ∧ ∀ v, Layer k (diff f v)
variable {R} {k : ℕ}
namespace Layer
lemma base (h : R.Layer k f) : R.Layer 0 f := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.1
lemma congr (h : R.Layer k f) (he : f =ᶠ[B.nearby] g) : R.Layer k g := by
  induction k generalizing f g with
  | zero =>
    refine ⟨R.germ h.1 he,eventually_bind.mpr ?_⟩
    filter_upwards [h.2.filter_mono B.ranges_le_nearby,eventually_bind.mp he] with q hq ha
    exact (hq.congr ha).eventually_analyticAt
  | succ k ih =>
    refine ⟨ih h.1 he,fun v => ih (h.2 v) (eventually_bind.mpr ?_)⟩
    filter_upwards [eventually_bind.mp he] with q hq
    exact (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hq).mono fun _ ht => congrArg (fun d => d v) ht
lemma constants (R : B.GermRing) (k : ℕ) (c : ℝ) : R.Layer k (fun _ => c) := by
  induction k generalizing c with
  | zero => exact ⟨R.constants c,.of_forall fun _ => analyticAt_const⟩
  | succ _ ih => exact ⟨ih c,fun v => (ih 0).congr (.of_forall fun _ => by simp [diff])⟩
lemma neg (hf : R.Layer k f) : R.Layer k (-f) := by
  induction k generalizing f with
  | zero => exact ⟨R.ring.neg_mem hf.1,hf.2.mono fun _ h => h.neg⟩
  | succ k ih =>
    refine ⟨ih hf.1,fun v => (ih (hf.2 v)).congr ?_⟩
    filter_upwards [hf.base.2] with x hx
    simp only [diff,Pi.neg_apply,fderiv_neg,neg_apply]
lemma add (hf : R.Layer k f) (hg : R.Layer k g) : R.Layer k (f+g) := by
  induction k generalizing f g with
  | zero => exact ⟨R.ring.add_mem hf.1 hg.1,(hf.2.and hg.2).mono fun _ h => h.1.add h.2⟩
  | succ k ih =>
    refine ⟨ih hf.1 hg.1,fun v => (ih (hf.2 v) (hg.2 v)).congr ?_⟩
    filter_upwards [hf.base.2,hg.base.2] with x hx hy
    simp only [diff,Pi.add_apply,fderiv_add hx.differentiableAt hy.differentiableAt,add_apply]
lemma mul (hf : R.Layer k f) (hg : R.Layer k g) : R.Layer k (f*g) := by
  induction k generalizing f g with
  | zero => exact ⟨R.ring.mul_mem hf.1 hg.1,(hf.2.and hg.2).mono fun _ h => h.1.mul h.2⟩
  | succ k ih =>
    refine ⟨ih hf.1 hg.1,fun v => ((ih hf.1 (hg.2 v)).add (ih hg.1 (hf.2 v))).congr ?_⟩
    filter_upwards [hf.base.2,hg.base.2] with x hx hy
    simp only [Pi.add_apply,Pi.mul_apply,diff,fderiv_mul hx.differentiableAt hy.differentiableAt,
      add_apply,smul_apply,smul_eq_mul]
lemma sum {I : Type} (s : Finset I) {F : I → B.Scalar} (h : ∀ i ∈ s, R.Layer k (F i)) :
    R.Layer k (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => exact constants _ _ 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Layer
public def full (R : B.GermRing) : Subring B.Scalar where
  carrier := {f | ∀ k, R.Layer k f}
  zero_mem' k := Layer.constants _ k 0
  one_mem' k := Layer.constants _ k 1
  add_mem' h g k := (h k).add (g k)
  neg_mem' h k := (h k).neg
  mul_mem' h g k := (h k).mul (g k)
lemma mem (h : f ∈ R.full) : f ∈ R.ring := (h 0).1
lemma analytic (h : f ∈ R.full) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x := (h 0).2
lemma congr (h : f ∈ R.full) (he : f =ᶠ[B.nearby] g) : g ∈ R.full := fun k => (h k).congr he
lemma partials (h : f ∈ R.full) (v) : diff f v ∈ R.full := fun k => (h (k+1)).2 v
theorem closed {P : B.Scalar → Prop} (hm : ∀ f, P f → f ∈ R.ring)
    (ha : ∀ f, P f → ∀ᶠ x in B.nearby, AnalyticAt ℝ f x)
    (hd : ∀ f, P f → ∀ v, P (diff f v)) (hf : P f) : f ∈ R.full := by
  intro k
  induction k generalizing f with
  | zero => exact ⟨hm f hf,ha f hf⟩
  | succ k ih => exact ⟨ih hf,fun v => ih (hd f hf v)⟩
end GermRing
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Flags.JetRing
section -- module Hilbert16.Flags.JetOperation
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.GermRing
open Scales
variable {B : Box} (R : B.GermRing)
public def Operates := ∀ {I : Type} [Fintype I] {F : B.X × B.Y → I → ℝ} {b : I → ℝ} {s : (I → ℝ) → ℝ},
    (∀ i, (fun w => F w i) ∈ R.ring) → Tendsto F B.nearby (𝓝 b) → AnalyticAt ℝ s b → s ∘ F ∈ R.ring
variable {R} {I : Type} [Fintype I] {F : B.X × B.Y → I → ℝ} {b : I → ℝ} {s : (I → ℝ) → ℝ}
theorem Layer.operation (ho : R.Operates) {k : ℕ} (h : ∀ i, R.Layer k (fun w => F w i))
    (ht : Tendsto F B.nearby (𝓝 b)) (hs : AnalyticAt ℝ s b) : R.Layer k (s ∘ F) := by
  classical
  induction k generalizing s with
  | zero =>
    refine ⟨ho (fun i => (h i).1) ht hs,?_⟩
    filter_upwards [ht.eventually hs.eventually_analyticAt,eventually_all.mpr (fun i => (h i).2)] with w hs ha
    exact hs.comp (AnalyticAt.pi ha)
  | succ k ih =>
    have h₀ := fun i => (h i).1
    refine ⟨ih h₀ hs,fun v => ?_⟩
    let u := fun i => diff (fun w => F w i) v
    let e := fun i => (Pi.single i 1 : I → ℝ)
    let g := fun i => diff s (e i) ∘ F
    have hh : R.Layer k (∑ i,u i * g i) :=
      Layer.sum Finset.univ (fun i _ => ((h i).2 v).mul (ih h₀ (analytic_diff hs _)))
    refine hh.congr ?_
    filter_upwards [ht.eventually hs.eventually_analyticAt,eventually_all.mpr (fun i => (h i).base.2)] with w hs ha
    have hd := hasFDerivAt_pi.mpr (fun i => (ha i).differentiableAt.hasFDerivAt)
    have hc := hs.differentiableAt.hasFDerivAt.comp w hd
    have he : (fun i => u i w) = ∑ i,u i w • e i := by
      ext j
      simp [e,Pi.single_apply]
    rw [diff,hc.fderiv,ContinuousLinearMap.comp_apply]
    change _ = fderiv ℝ s (F w) (fun i => u i w)
    rw [he,map_sum]
    simp only [Pi.mul_apply,Finset.sum_apply,map_smul,smul_eq_mul,g,comp_apply,diff]
theorem operation (ho : R.Operates) (h : ∀ i, (fun w => F w i) ∈ R.full)
    (ht : Tendsto F B.nearby (𝓝 b)) (hs : AnalyticAt ℝ s b) : s ∘ F ∈ R.full :=
  fun k => Layer.operation ho (fun i => h i k) ht hs
lemma inverse (ho : R.Operates) {f : B.Scalar} {c : ℝ} (h : f ∈ R.full)
    (ht : Tendsto f B.nearby (𝓝 c)) (hc : c ≠ 0) : f⁻¹ ∈ R.full := by
  let p : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  exact operation ho (F := fun w _ => f w) (b := fun _ => c) (s := fun u => (p u)⁻¹)
    (fun _ => h) (tendsto_pi_nhds.mpr fun _ => ht) ((p.analyticAt _).inv hc)
theorem jet {F : B.Scalar} (hf : F ∈ R.full) (k : ℕ) (v : B.Y) :
    Scales.jet F k v ∈ R.full := by
  induction k with
  | zero => exact congr hf (.of_forall fun _ => by simp [Scales.jet])
  | succ k ih =>
    refine congr (partials ih (0,v)) ?_
    filter_upwards [analytic hf,analytic ih] with q hq ha
    have hx : AnalyticAt ℝ (fun y => F (q.1,y)) q.2 := hq.comp (analyticAt_const.prod analyticAt_id)
    have hu : HasDerivAt (fun t : ℝ => (q.1,q.2 + t • v)) (0,v) 0 := by
      have he : (fun t : ℝ => (q.1,q.2 + t • v)) = fun t => q + t • (0,v) := by
        ext <;> simp
      rw [he]
      simpa using (((hasDerivAt_id (0:ℝ)).smul_const ((0,v) : B.X × B.Y)).const_add q)
    exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)).unique
      (axial_deriv hx k v)
theorem pull {A : B.Axis} {S : A.rest.GermRing} {u : A.rest.Scalar} {K : B.Scalar}
    (ho : R.Operates) (hK : K ∈ R.full) (h : A.RootGraph K u)
    (hp : ∀ f ∈ R.full, f ∘ A.plan u ∈ S.ring) {f : B.Scalar} (hf : f ∈ R.full) :
    f ∘ A.plan u ∈ S.full := by
  have ha := (analytic hK).filter_mono B.ranges_le_nearby
  obtain ⟨c,hc,ht⟩ := h.derivative_limit ha
  have hi := inverse ho (partials hK _) ht hc
  intro k
  induction k generalizing f with
  | zero =>
    refine ⟨hp f hf,?_⟩
    filter_upwards [h.near_analytic,h.nearby.eventually (analytic hf)] with w hu hf
    exact hf.comp ((A.analytic _).comp (analyticAt_id.prod hu))
  | succ k ih =>
    refine ⟨ih hf,fun v => ?_⟩
    have hv := (ih (R.full.mul_mem (R.full.neg_mem (partials hK (A.flat v))) hi)).congr (h.derivative ha v).symm
    refine ((ih (partials hf (A.flat v))).add (hv.mul (ih (partials hf (0,A.dir))))).congr ?_
    filter_upwards [h.near_analytic,h.nearby.eventually (analytic hf)] with w hu hf
    exact (Axis.diff_plan hu.differentiableAt hf.differentiableAt v).symm
end Hilbert16.Elimination.Box.GermRing
end
end -- module Hilbert16.Flags.JetOperation
section -- module Hilbert16.Flags.GraphProbe
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
variable {α β γ : Type} {l : Filter α} {m : Filter β} {k : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p) {r : γ → β}
public def reindex (hr : Tendsto r k m) : L.Moving k A B U p where
  a := T.a ∘ r
  b := T.b ∘ r
  D v := T.D (r v)
  M := T.M
  N := T.N
  common v := T.common (r v)
  d := T.d ∘ r
  start v := T.start (r v)
  large i := (T.large i).comp hr
  gaps i j h := (T.gaps i j h).comp hr
end Hilbert16.Flags.Layout.Moving
namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α X Y : Type} (C : System α) {ξ : X → Y} {bg : Fin (C.n+1) → Y → ℂ}
  [TopologicalSpace X] {z : C.box.Y} {y : X} {J : Set X}
public def linked (ξ : X → Y) (bg : Fin (C.n+1) → Y → ℂ) (x : Space C.f × X) :=
  ∀ j, C.M.dep j → bg j (ξ x.2) = C.bg j x.1.2
public def pinned (ξ : X → Y) (bg : Fin (C.n+1) → Y → ℂ) (z : C.box.Y) (y : X) :=
  ((C.box.free ×ˢ 𝓝 z).bind 𝓝 ×ˢ 𝓝 y) ⊓ 𝓟 {x | C.linked ξ bg x}
public def pinSites (ξ : X → Y) (bg : Fin (C.n+1) → Y → ℂ) (z : C.box.Y) (y : X) :=
  (C.around z ×ˢ 𝓝 y) ⊓ 𝓟 ((Prod.map Prod.snd id) ⁻¹' {x | C.linked ξ bg x})
lemma pinned_eq : C.pinned ξ bg z y = map (Prod.map Prod.snd id) (C.pinSites ξ bg z y) := by
  rw [pinned,pinSites,map_inf_principal_preimage,← prod_map_left,C.map_site]
public def sensed (ξ : X → Y) (x : Space C.f × X) : Point C.n Y := (fun i => (C.W.Z i.rev x.1:ℂ),ξ x.2)
public def pinOrd (ξ : X → Y) (w : (C.Site × X) × ℂ) := ξ w.1.2
variable [LocallyCompactSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
theorem pin_probe (hj : J ∈ 𝓝 y) (hc : ContinuousOn ξ J)
    (m : Ultrafilter (C.Site × X)) (hm : (m : Filter (C.Site × X)) ≤ C.pinSites ξ bg z y)
    (d : ℕ) :
    ∀ᶠ A in atTop, ∃ (B : ℝ) (T : C.M.Moving (m : Filter (C.Site × X)) A B 2 2) (K : Set Y),
      T.Inputs bg (ξ '' J) K (C.pinOrd ξ) ∧ Tendsto (C.pinOrd ξ) (T.points 0 (T.zone 0)) (𝓝 (ξ y)) ∧
      (∀ᶠ w in (m : Filter (C.Site × X)), T.point (C.pinOrd ξ) (w,0) = C.sensed ξ (w.1.2,w.2)) ∧
      (∀ w, T.stage d w ≤ 0) ∧
      ∀ᶠ w in (m : Filter (C.Site × X)), ∀ i, (T.D w).scale i 0 = C.W.Z i.rev w.1.2 := by
  have hu : Tendsto Prod.fst (m : Filter (C.Site × X)) (C.around z) := tendsto_fst.mono_left (hm.trans inf_le_left)
  have hv : Tendsto Prod.snd (m : Filter (C.Site × X)) (𝓝 y) := tendsto_snd.mono_left (hm.trans inf_le_left)
  have hl : ∀ᶠ w in (m : Filter (C.Site × X)), C.linked ξ bg (w.1.2,w.2) := le_principal_iff.mp (hm.trans inf_le_right)
  obtain ⟨M,hM⟩ := C.M.exists_fixed
  filter_upwards [eventually_ge_atTop M] with A hA
  let B := 10*(d:ℝ)+1
  let u := m.map Prod.fst
  have hproj : Tendsto Prod.fst (m : Filter (C.Site × X)) (u : Filter C.Site) := tendsto_map
  obtain ⟨T',hs,he,hd⟩ := C.near_tests (m := u) hu hM hA (B := B) (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩ d le_rfl
  let T := T'.reindex hproj
  obtain ⟨W,hW,hW',hw⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hj)
  have hw' := hw.trans interior_subset
  obtain ⟨P,hP⟩ := C.ordinary_holo z B
  have ho := ((C.ordinaryAround z).comp hu).eventually hP
  have ht := hv.comp (T.anchor 0 (T.zone 0))
  have hz := ht.eventually (mem_interior_iff_mem_nhds.mp hW')
  refine ⟨B,T,ξ '' W,?_,(hc.continuousAt hj).tendsto.comp ht,?_,fun w => hs w.1,hproj.eventually hd⟩
  · refine ⟨image_mono hw',⟨hW.image_of_continuousOn (hc.mono hw'),
      hz.mono (fun _ hw => mem_image_of_mem _ hw),Eventually.of_forall fun w =>
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ξ w.1.2) w.2)⟩,?_,P,?_⟩
    · filter_upwards [(T.anchor _ _).eventually hl,(T.anchor _ _).eventually (hproj.eventually he)] with w hl he i hi
      change _ = T'.b w.1.1 i w.2
      rw [he]
      exact hl _ hi
    filter_upwards [hproj.eventually he,ho] with w he ho
    change C.M.Holo B P (T'.b w.1)
    rw [he]
    exact ho.on_smaller (by linarith)
  filter_upwards [hproj.eventually hd] with w hd
  refine Prod.ext (funext fun i => ?_) rfl
  exact ((T'.D w.1).scale_ray _ ((T'.back d w.1).le.trans (hs w.1))).trans (congrArg Complex.ofReal (hd i))
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Flags.GraphProbe
section -- module Hilbert16.Flags.PinnedTest
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α X Y : Type} (C : System α) [TopologicalSpace X] [LocallyCompactSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {ξ : X → Y} {bg : Fin (C.n+1) → Y → ℂ}
  {z : C.box.Y} {y : X} {J : Set X} (hj : J ∈ 𝓝 y) (hc : ContinuousOn ξ J)
include hj hc
theorem pinned_ambient : Tendsto (C.sensed ξ) (C.pinned ξ bg z y) (C.M.ambient bg (ξ y)) := by
  rintro s ⟨K,hK,hA⟩
  let W := J ∩ ξ ⁻¹' K
  have hw : W ∈ 𝓝 y := inter_mem hj ((hc.continuousAt hj).tendsto hK)
  have he : ξ '' W ⊆ K := image_subset_iff.mpr inter_subset_right
  change ∀ᶠ w in C.pinned ξ bg z y, C.sensed ξ w ∈ s
  rw [pinned_eq,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨A,hA,B,T,K,hi,_,heq,hs,_⟩ := (hA.and (C.pin_probe hw (hc.mono inter_subset_left) m hm 0)).exists
  apply le_principal_iff.mpr
  filter_upwards [heq,T.every.mp (hA T (hi.mono he))] with w heq ha
  change C.sensed ξ (w.1.2,w.2) ∈ s
  rw [← heq]
  exact ha 0 ((T.D w).ray_zone _ ((T.back 0 w).le.trans (hs w))) (hs w)
variable {D : Tree C.n Y (C.n+1)} (hd : C.M.Certified bg (ξ '' J) D le_rfl)
include hd
theorem pinned_null (hh : ∀ᶠ A in atTop, C.M.HoloAll A bg (ξ '' J) D.root) (hn : D.Null (ξ '' J)) :
    ∀ᶠ w in C.pinned ξ bg z y, D.root (C.sensed ξ w) = 0 := by
  rw [pinned_eq,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨A,hf,hh,B,T,K,hi,_,heq,hs,_⟩ := (hd.fits.and (hh.and (C.pin_probe hj hc m hm 0))).exists
  apply le_principal_iff.mpr
  filter_upwards [heq,hf.null_origin hd.legal hi hh hn (Eventually.of_forall hs)] with w heq ha
  exact (congrArg D.root heq).symm.trans ha
theorem pinned_diagonal {e : Exponent (C.n+1)} {f : Bool → Y → ℂ} {d : ℕ}
    (hf : Tree.Lead (ξ '' J) D e f d) (ha : ∀ σ,ContinuousAt (f σ) (ξ y)) :
    ∀ᶠ _ in C.pinned ξ bg z y, f false (ξ y) = f true (ξ y) := by
  rw [pinned_eq,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨A,hf',B,T,K,hi,ht,heq,hs,hc⟩ := (hd.fits.and (C.pin_probe hj hc m hm d)).exists
  have hR := (T.match_bands D (ξ '' J) (C.pinOrd ξ)).root
  have hl := (hf' T hi).lateral_leaf hd.legal hi.subset hi.band ht ha hf
  have hr := (hf' T hi).regular
  rw [← hR] at hr
  obtain ⟨he,_⟩ := hl.limit (hf'.expands hd.legal hi) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) (Eventually.of_forall hs)
  exact le_principal_iff.mpr (Eventually.of_forall fun _ => he.symm)
theorem pinned_first {e : Exponent (C.n+1)} {f : Y → ℂ} {d : ℕ}
    (hf : Tree.First (ξ '' J) D e f d) (ha : ContinuousAt f (ξ y)) :
    Tendsto (fun w => D.root (C.sensed ξ w) / C.W.monomial e w.1)
      (C.pinned ξ bg z y) (𝓝 (f (ξ y))) := by
  rw [pinned_eq,tendsto_map'_iff,Tendsto,map_le_iff_le_comap,le_iff_ultrafilter]
  intro m hm
  rw [← map_le_iff_le_comap]
  obtain ⟨A,hf',B,T,K,hi,ht,heq,hs,hc⟩ := (hd.fits.and (C.pin_probe hj hc m hm d)).exists
  let R := T.bands (C.pinOrd ξ) (ξ '' J) D
  have hR := (T.match_bands D (ξ '' J) (C.pinOrd ξ)).root
  have hl := (hf' T hi).leaf hd.legal hi.subset hi.band ht ha hf
  have hr := (hf' T hi).regular
  rw [← hR] at hr
  obtain ⟨_,hu⟩ := hl.limit (hf'.expands hd.legal hi) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) (Eventually.of_forall hs)
  refine hu.congr' ?_
  filter_upwards [heq,hc] with w heq hc
  have hv : (R w).band [] 0 = D.root (C.sensed ξ (w.1.2,w.2)) :=
    (congrFun hR (w,0)).trans (congrArg D.root heq)
  change T.factors (Moving.coefficients e) _ (w,((0:ℝ):ℂ)) * (R w).band [] _ = _
  rw [T.factors_match _ _ ((T.back _ _).le.trans (hs w)) hc,Complex.ofReal_zero,hv]
  exact (div_eq_inv_mul _ _).symm
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Flags.PinnedTest
section -- module Hilbert16.Flags.GraphReading
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
variable {n q : ℕ} {Y : Type} {T : Tree n Y q} {v : Flags.Exponent q} {F : Bool → Y → ℂ}
  {d : ℕ} {O K : Set Y}
lemma Lead.restrict (h : Lead O T v F d) (hk : K ⊆ O) : Lead K T v F d := by
  induction h with
  | pair => exact .pair _
  | step h _ ih => exact .step (fun t ht w y hy => h t ht w y (hk hy)) ih
end Hilbert16.Transfer.Tree
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α X Y : Type} {B : Box} {D : System α} (G : StateGraph D B)
  {ξ : X → Y} {bg : Fin (D.n+1) → Y → ℂ} {τ : B.X × B.Y → X}
public def observe (τ : B.X × B.Y → X) (p : B.X × B.Y) := (G.push p,τ p)
public def pointAt (ξ : X → Y) (τ : B.X × B.Y → X) := D.sensed ξ ∘ G.observe τ
theorem pin_transfer [TopologicalSpace X] {y : B.Y} {x : X} {P : Space D.f × X → Prop}
    (ht : Tendsto τ ((B.free ×ˢ 𝓝 y).bind 𝓝) (𝓝 x))
    (hc : ∀ᶠ w in B.free ×ˢ 𝓝 y, ContinuousAt G.push w)
    (he : ∀ᶠ w in (B.free ×ˢ 𝓝 y).bind 𝓝, D.linked ξ bg (G.observe τ w))
    (hp : ∀ z, ∀ᶠ w in D.pinned ξ bg z x, P w) :
    ∀ᶠ w in (B.free ×ˢ 𝓝 y).bind 𝓝, P (G.observe τ w) := by
  rw [eventually_bind,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro u hu
  obtain ⟨K,hK,hk⟩ := G.bounded y
  obtain ⟨z,_,hz⟩ := hK.ultrafilter_le_nhds' (u.map G.state) (hk.filter_mono hu)
  let l := (u : Filter (B.X × B.Y)).bind 𝓝
  have hl : l ≤ (B.free ×ˢ 𝓝 y).bind 𝓝 := fun _ h => eventually_bind.mpr ((eventually_bind.mp h).filter_mono hu)
  have hv : Tendsto G.push (u : Filter (B.X × B.Y)) (D.box.free ×ˢ 𝓝 z) :=
    (G.inputs.comp (tendsto_fst.mono_left hu)).prodMk hz
  have hv' : Tendsto G.push l ((D.box.free ×ˢ 𝓝 z).bind 𝓝) := by
    intro s hs
    change ∀ᶠ p in (u : Filter (B.X × B.Y)).bind 𝓝, G.push p ∈ s
    refine eventually_bind.mpr ?_
    filter_upwards [hv.eventually (eventually_bind.mp hs),hc.filter_mono hu] with p hp hc
    exact hc.eventually hp
  have hm : Tendsto (G.observe τ) l (D.pinned ξ bg z x) :=
    le_inf (hv'.prodMk (ht.mono_left hl)) (le_principal_iff.mpr (he.filter_mono hl))
  exact le_principal_iff.mpr (eventually_bind.mp (hm.eventually (hp z)))
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {ξ : B.Y → Y} {τ : B.X × B.Y → B.Y}
public structure Probe (ξ : B.Y → Y) (bg : Fin (D.n+1) → Y → ℂ) (τ : B.X × B.Y → B.Y) : Prop where
  analytic : AnalyticAt ℝ ξ B.b
  limit : ∀ᶠ y in 𝓝 B.b, Tendsto τ ((B.free ×ˢ 𝓝 y).bind 𝓝) (𝓝 y)
  linked : ∀ᶠ w in B.nearby, D.linked ξ bg (G.observe τ w)
variable {G} (h : G.Probe ξ bg τ)
include h
omit [NormedSpace ℂ Y] in
lemma Probe.local_pin : ∀ᶠ y in 𝓝 B.b, ∀ {P : Space D.f × B.Y → Prop},
    (∀ z, ∀ᶠ w in D.pinned ξ bg z y, P w) → ∀ᶠ w in (B.free ×ˢ 𝓝 y).bind 𝓝, P (G.observe τ w) := by
  filter_upwards [h.limit,Box.ordinary_near G.smooth,Box.ordinary_near (eventually_bind.mp h.linked)] with y ht hc he
  exact fun hp => G.pin_transfer ht (hc.mono fun _ h => h.continuousAt) (eventually_bind.mpr he) hp
theorem Probe.ambient [CompleteSpace Y] :
    Tendsto (G.pointAt ξ τ) B.nearby (D.M.ambient bg (ξ B.b)) := by
  intro s hs
  have hj := h.analytic.eventually_analyticAt
  have hh (z) := D.pinned_ambient (bg := bg) (z := z) hj
    (show ContinuousOn ξ {y | AnalyticAt ℝ ξ y} from fun _ h => h.continuousAt.continuousWithinAt)
  exact h.local_pin.self_of_nhds (fun z => (hh z).eventually hs)
variable {J : Set B.Y} {U : Tree D.n Y (D.n+1)} {f : B.Scalar}
  (hj : J ∈ 𝓝 B.b) (hc : ContinuousOn ξ J) (hd : D.M.Certified bg (ξ '' J) U le_rfl)
  (hv : ∀ᶠ w in B.nearby, U.root (G.pointAt ξ τ w) = f w)
include hj hc hd hv
omit hv in
theorem Probe.diagonal_near
    {v : Exponent (D.n+1)} {g : Bool → Y → ℂ} {d : ℕ}
    (hf : Tree.Lead (ξ '' J) U v g d) (ha : ∀ σ,AnalyticOnNhd ℂ (g σ) (ξ '' J)) :
    g false ∘ ξ =ᶠ[𝓝 B.b] g true ∘ ξ := by
  filter_upwards [eventually_eventually_nhds.mpr hj,h.local_pin] with y hj hp
  let k := (B.free ×ˢ 𝓝 y).bind 𝓝
  have hl : B.free ×ˢ 𝓝 y ≤ k := fun _ h => (eventually_bind.mp h).mono fun _ hx => hx.self_of_nhds
  have : k.NeBot := ((B.hx.prodMk (tendsto_const_nhds (x := y))).mono_right hl).neBot
  have he : ∀ᶠ _ in k, g false (ξ y) = g true (ξ y) :=
    hp (fun z => D.pinned_diagonal (z := z) hj hc hd hf
      (fun σ => (ha σ _ (mem_image_of_mem _ (mem_of_mem_nhds hj))).continuousAt))
  exact he.exists.choose_spec
theorem Probe.null_local (hh : ∀ᶠ A in atTop, D.M.HoloAll A bg (ξ '' J) U.root) (hn : U.Null (ξ '' J)) :
    f =ᶠ[B.nearby] 0 := by
  have he := h.local_pin.self_of_nhds (fun z => D.pinned_null (z := z) hj hc hd hh hn)
  filter_upwards [hv,he] with p hp he
  exact Complex.ofReal_eq_zero.mp (hp.symm.trans he)
theorem Probe.normalized {v : Exponent (D.n+1)} {g : Y → ℂ} {d : ℕ}
    (hf : Tree.First (ξ '' J) U v g d) (ha : AnalyticOnNhd ℂ g (ξ '' J)) :
    ∀ᶠ y in 𝓝 B.b, (g (ξ y)).im = 0 ∧
      Tendsto (G.W.normalize v f) ((B.free ×ˢ 𝓝 y).bind 𝓝) (𝓝 (g (ξ y)).re) := by
  filter_upwards [eventually_eventually_nhds.mpr hj,h.local_pin,Box.ordinary_near (eventually_bind.mp hv)] with y hj hp he
  let k := (B.free ×ˢ 𝓝 y).bind 𝓝
  have ht : Tendsto (fun w => U.root (G.pointAt ξ τ w) / G.W.monomial v w) k (𝓝 (g (ξ y))) := by
    rw [G.mono]
    intro s hs
    exact hp (fun z => (D.pinned_first (z := z) hj hc hd hf
      (ha _ (mem_image_of_mem _ (mem_of_mem_nhds hj))).continuousAt).eventually hs)
  have hu : Tendsto (fun w => (G.W.normalize v f w : ℂ)) k (𝓝 (g (ξ y))) := by
    refine ht.congr' ?_
    filter_upwards [eventually_bind.mpr he] with w hw
    rw [hw,Scales.normalize,Pi.div_apply,Complex.ofReal_div]
  have hl : B.free ×ˢ 𝓝 y ≤ k := fun _ h => (eventually_bind.mp h).mono fun _ hx => hx.self_of_nhds
  have : k.NeBot := ((B.hx.prodMk (tendsto_const_nhds (x := y))).mono_right hl).neBot
  exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hu) tendsto_const_nhds,
    Complex.continuous_re.continuousAt.tendsto.comp hu⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.GraphReading
section -- module Hilbert16.Flags.GraphExpression
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y : Type} {B : Box} {D : System α} (G : StateGraph D B)
  (ξ : B.Y → Y) (bg : Fin (D.n+1) → Y → ℂ) (τ : B.X × B.Y → B.Y)
lemma point_character (e : Exponent (D.n+1)) (w : B.X × B.Y) :
    Generated.character (fun j (t : Point D.n Y) => t.1 (down le_rfl j)) (.ofAdd e)
      (G.pointAt ξ τ w) = G.W.monomial e w := by
  change Complex.exp (-∑ j, ofLex e j • (G.W.Z j.rev.rev w : ℂ)) = _
  simp [Scales.monomial,Scales.charge,Finset.sum_apply,Complex.real_smul]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f g : B.Scalar}
public def Expresses (f : B.Scalar) := ∃ (U : Tree D.n Y (D.n+1)) (J : Set Y), J ∈ 𝓝 (ξ B.b) ∧
  D.M.Certified bg J U le_rfl ∧ (∀ᶠ A in atTop, D.M.HoloAll A bg J U.root) ∧
    ∀ᶠ w in B.nearby, U.root (G.pointAt ξ τ w) = f w
lemma expresses_atom (e : Exponent (D.n+1)) {a : Y → ℂ} (ha : AnalyticAt ℂ a (ξ B.b))
    (he : ∀ᶠ w in B.nearby, a (ξ (τ w)) = f w) : G.Expresses ξ bg τ (G.W.monomial e * f) := by
  have hu : AnalyticOnNhd ℂ a {y | AnalyticAt ℂ a y} := fun _ h => h
  refine ⟨Tree.atom le_rfl e a,_,ha.eventually_analyticAt,certified_atom _ _ hu,Eventually.of_forall fun _ => holo_atom e hu,?_⟩
  filter_upwards [he] with w he
  rw [Tree.atom_root,Tree.atomFn,point_character,Pi.mul_apply,Complex.ofReal_mul]
  exact congrArg (_ * ·) he
lemma expresses_const (c : ℝ) : G.Expresses ξ bg τ (fun _ => c) := by
  have hh := G.expresses_atom ξ bg τ 0 (a := fun _ => (c:ℂ)) (f := fun _ => c) analyticAt_const
    (Eventually.of_forall fun _ => rfl)
  rwa [Scales.one,one_mul] at hh
lemma expresses_monomial (e : Exponent (D.n+1)) : G.Expresses ξ bg τ (G.W.monomial e) := by
  have hh := G.expresses_atom ξ bg τ e (a := fun _ => 1) (f := 1) analyticAt_const (Eventually.of_forall fun _ => rfl)
  rwa [mul_one] at hh
variable {G ξ bg τ}
namespace Expresses
variable (hf : G.Expresses ξ bg τ f)
include hf
lemma congr (he : f =ᶠ[B.nearby] g) : G.Expresses ξ bg τ g := by
  obtain ⟨D,J,hj,hd,hh,hf⟩ := hf
  exact ⟨D,J,hj,hd,hh,(hf.and he).mono fun _ h => h.1.trans (congrArg Complex.ofReal h.2)⟩
lemma add (hg : G.Expresses ξ bg τ g) : G.Expresses ξ bg τ (f+g) := by
  obtain ⟨U,J,hj,hd,hh,hf⟩ := hf
  obtain ⟨V,K,hk,he,hi,hg⟩ := hg
  refine ⟨U.plus V,J∩K,inter_mem hj hk,(hd.restrict inter_subset_left).plus (he.restrict inter_subset_right),?_,?_⟩
  · rw [Tree.plus_root]
    filter_upwards [hh,hi] with A hh hi using HoloAll.add (hh.restrict inter_subset_left) (hi.restrict inter_subset_right)
  filter_upwards [hf,hg] with w hf hg
  simp [hf,hg]
lemma mul (hg : G.Expresses ξ bg τ g) : G.Expresses ξ bg τ (f*g) := by
  obtain ⟨U,J,hj,hd,hh,hf⟩ := hf
  obtain ⟨V,K,hk,he,hi,hg⟩ := hg
  refine ⟨U.product V,J∩K,inter_mem hj hk,(hd.restrict inter_subset_left).product (he.restrict inter_subset_right),?_,?_⟩
  · rw [Tree.product_root]
    filter_upwards [hh,hi] with A hh hi using HoloAll.mul (hh.restrict inter_subset_left) (hi.restrict inter_subset_right)
  filter_upwards [hf,hg] with w hf hg
  simp [hf,hg]
lemma neg : G.Expresses ξ bg τ (-f) :=
  ((G.expresses_const ξ bg τ (-1)).mul hf).congr (.of_forall fun _ => neg_one_mul _)
lemma normalize (e : Exponent (D.n+1)) : G.Expresses ξ bg τ (G.W.normalize e f) := by
  refine (hf.mul (G.expresses_monomial ξ bg τ (-e))).congr (.of_forall fun w => ?_)
  change f w * G.W.monomial (-e) w = f w / G.W.monomial e w
  rw [eq_div_iff (G.W.pos _ _).ne',mul_assoc,← Pi.mul_apply,← Scales.add,neg_add_cancel,Scales.one,Pi.one_apply,mul_one]
end Expresses
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] (h : G.Probe ξ bg τ)
include h
omit [IsScalarTower ℝ ℂ Y] in
theorem Probe.expresses {F : Point D.n Y → ℂ} {g : Y → ℂ} (hf : D.M.GermValue bg (ξ B.b) F g)
    (he : ∀ᶠ w in B.nearby, F (G.pointAt ξ τ w) = f w) : G.Expresses ξ bg τ f := by
  obtain ⟨U,⟨J,hj,hu⟩,hv,_⟩ := hf
  exact ⟨U,J,hj,hu.tree,hu.holo,((h.ambient.eventually hv).and he).mono fun _ h => h.1.trans h.2⟩
theorem Probe.order (hf : G.Expresses ξ bg τ f) : f =ᶠ[B.nearby] 0 ∨ Nonempty (G.W.First f) := by
  obtain ⟨U,J,hj,hd,hh,hv⟩ := hf
  have ht := h.analytic.eventually_analyticAt.and (h.analytic.continuousAt.tendsto.eventually hj)
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp ht
  let K := Metric.ball B.b r
  have he : ξ '' K ⊆ J := image_subset_iff.mpr fun _ hx => (hu hx).2
  have ha : AnalyticOnNhd ℝ ξ K := fun _ hx => (hu hx).1
  have hk : K ∈ 𝓝 B.b := Metric.ball_mem_nhds _ hr
  have hl := hd.restrict he
  by_cases hn : U.Null (ξ '' K)
  · exact .inl (h.null_local hk ha.continuousOn hl hv (hh.mono fun _ hh => hh.restrict he) hn)
  have he' (v) (g : Bool → Y → ℂ) (d) (hg : Tree.Lead (ξ '' K) U v g d)
      (hj : ∀ σ,AnalyticOnNhd ℂ (g σ) (ξ '' K)) : EqOn (g false) (g true) (ξ '' K) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Read.analytic_slice ha (hj false)).eqOn_of_preconnected_of_eventuallyEq
      (Read.analytic_slice ha (hj true)) (convex_ball _ _).isPreconnected (mem_of_mem_nhds hk)
      (h.diagonal_near hk ha.continuousOn hl hg hj) hx
  obtain ⟨v,g,d,hf,hg,_,⟨a,hk',rfl⟩,hne⟩ := hl.legal.first hn he'
  have ht := h.normalized hk ha.continuousOn hl hv hf hg
  have hj := Read.analytic_slice ha hg
  let c := fun y => (g (ξ y)).re
  have hne' : ¬ c =ᶠ[𝓝 B.b] 0 := by
    intro hz
    have he : g ∘ ξ =ᶠ[𝓝 B.b] 0 := (hz.and ht).mono fun _ h => Complex.ext h.1 h.2.1
    exact hne (hj.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected (mem_of_mem_nhds hk) he hk')
  refine .inr ⟨⟨v,c,(Complex.reCLM.analyticAt _).comp (hj _ (mem_of_mem_nhds hk)),hne',?_⟩⟩
  filter_upwards [ht] with y ht
  exact ht.2.mono_left (fun _ hj => (eventually_bind.mp hj).mono fun _ hx => hx.self_of_nhds)
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.GraphExpression
section -- module Hilbert16.Flags.Physical
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {A : ℝ} {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {F G : Point n Y → ℂ}
lemma OuterAll.restrict (h : L.OuterAll A bg J F) (hk : K ⊆ J) : L.OuterAll A bg K F := by
  intro β m _ B U p T ord W hi
  exact h T (hi.mono hk)
lemma OuterAll.add (h : L.OuterAll A bg J F) (k : L.OuterAll A bg J G) : L.OuterAll A bg J (F+G) := by
  intro β m _ B U p T ord W hi
  exact ((h T hi).and (k T hi)).mono fun _ h => h.1.add h.2
lemma OuterAll.mul (h : L.OuterAll A bg J F) (k : L.OuterAll A bg J G) : L.OuterAll A bg J (F*G) := by
  intro β m _ B U p T ord W hi
  exact ((h T hi).and (k T hi)).mono fun _ h => h.1.mul h.2
end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y : Type} {B : Box} {D : System α} (G : StateGraph D B)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (ξ : B.Y → Y) (bg : Fin (D.n+1) → Y → ℂ) (τ : B.X × B.Y → B.Y)
public inductive Physical : (B.X × B.Y → ℂ) → Prop
  | input {F g} (h : D.M.StrongValue bg (ξ B.b) F g) : Physical (F ∘ G.pointAt ξ τ)
  | power (e : Exponent (D.n+1)) : Physical (Complex.ofReal ∘ G.W.monomial e)
  | add {f g} (h : Physical f) (k : Physical g) : Physical (f+g)
  | mul {f g} (h : Physical f) (k : Physical g) : Physical (f*g)
  | congr {f g} (h : Physical f) (he : f =ᶠ[B.nearby] g) : Physical g
variable [IsScalarTower ℝ ℂ Y]
lemma Physical.const (c : ℂ) : G.Physical ξ bg τ (fun _ => c) :=
  .input (StrongValue.ordinary (g := fun _ => c) analyticAt_const)
variable {G ξ bg τ} {f g : B.X × B.Y → ℂ}
lemma Physical.neg (hf : G.Physical ξ bg τ f) : G.Physical ξ bg τ (-f) :=
  ((Physical.const G ξ bg τ (-1)).mul hf).congr (.of_forall fun _ => neg_one_mul _)
lemma Physical.sum {I : Type} (s : Finset I) {F : I → B.X × B.Y → ℂ}
    (h : ∀ i ∈ s, G.Physical ξ bg τ (F i)) : G.Physical ξ bg τ (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Physical.const _ _ _ _ 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))
variable (G ξ bg τ)
public def physical : Subring B.Scalar where
  carrier := {F | G.Physical ξ bg τ (Complex.ofReal ∘ F)}
  zero_mem' := Physical.const _ _ _ _ 0
  one_mem' := Physical.const _ _ _ _ 1
  neg_mem' h := h.neg.congr (.of_forall fun _ => (Complex.ofReal_neg _).symm)
  add_mem' h k := (h.add k).congr (.of_forall fun _ => (Complex.ofReal_add _ _).symm)
  mul_mem' h k := (h.mul k).congr (.of_forall fun _ => (Complex.ofReal_mul _ _).symm)
lemma physical_power (e : Exponent (D.n+1)) : G.W.monomial e ∈ G.physical ξ bg τ := Physical.power _
variable {G ξ bg τ} {u v : B.Scalar}
lemma physical_congr (hu : u ∈ G.physical ξ bg τ) (he : u =ᶠ[B.nearby] v) : v ∈ G.physical ξ bg τ :=
  Physical.congr hu (he.fun_comp Complex.ofReal)
lemma physical_normalize (hu : u ∈ G.physical ξ bg τ) (e : Exponent (D.n+1)) :
    G.W.normalize e u ∈ G.physical ξ bg τ := by
  refine physical_congr ((G.physical ξ bg τ).mul_mem hu (G.physical_power ξ bg τ (-e))) (.of_forall fun w => ?_)
  change u w * G.W.monomial (-e) w = u w / G.W.monomial e w
  rw [eq_div_iff (G.W.pos _ _).ne',mul_assoc,← Pi.mul_apply,← Scales.add,neg_add_cancel,Scales.one,Pi.one_apply,mul_one]
variable [CompleteSpace Y] (h : G.Probe ξ bg τ)
include h
theorem Probe.realizes_outer (hf : G.Physical ξ bg τ f) :
    ∃ (U : Tree D.n Y (D.n+1)) (J : Set Y), J ∈ 𝓝 (ξ B.b) ∧
      D.M.Certified bg J U le_rfl ∧ (∀ᶠ A in atTop, D.M.OuterAll A bg J U.root) ∧
        U.root ∘ G.pointAt ξ τ =ᶠ[B.nearby] f := by
  induction hf with
  | input hf =>
    obtain ⟨U,⟨J,hj,hu⟩,hv,_⟩ := hf.germ
    exact ⟨U,J,hj,hu.tree,hu.outer,hv.comp_tendsto h.ambient⟩
  | power e =>
    let V : Tree D.n Y (D.n+1) := Tree.atom le_rfl e (fun _ => 1)
    refine ⟨V,univ,univ_mem,certified_atom _ _ (fun _ _ => analyticAt_const),?_,?_⟩
    · filter_upwards [] with A β m _ B U p T ord W hi
      exact Eventually.of_forall fun _ => analytic_atom _ _ analyticAt_const
    refine .of_forall fun w => ?_
    simp only [comp_apply,V,Tree.atom_root,Tree.atomFn,mul_one,G.point_character ξ τ]
  | congr _ he ih =>
    obtain ⟨U,J,hj,hd,hh,hf⟩ := ih
    exact ⟨U,J,hj,hd,hh,hf.trans he⟩
  | add _ _ ih ik =>
    obtain ⟨U,J,hj,hd,hh,hf⟩ := ih
    obtain ⟨V,K,hk,he,hi,hg⟩ := ik
    refine ⟨U.plus V,J∩K,inter_mem hj hk,(hd.restrict inter_subset_left).plus (he.restrict inter_subset_right),?_,?_⟩
    · rw [Tree.plus_root]
      filter_upwards [hh,hi] with A hh hi using OuterAll.add (hh.restrict inter_subset_left) (hi.restrict inter_subset_right)
    rw [Tree.plus_root]
    exact hf.add hg
  | mul _ _ ih ik =>
    obtain ⟨U,J,hj,hd,hh,hf⟩ := ih
    obtain ⟨V,K,hk,he,hi,hg⟩ := ik
    refine ⟨U.product V,J∩K,inter_mem hj hk,(hd.restrict inter_subset_left).product (he.restrict inter_subset_right),?_,?_⟩
    · rw [Tree.product_root]
      filter_upwards [hh,hi] with A hh hi using OuterAll.mul (hh.restrict inter_subset_left) (hi.restrict inter_subset_right)
    rw [Tree.product_root]
    exact hf.mul hg
theorem Probe.realizes (hf : G.Physical ξ bg τ f) :
    ∃ (U : Tree D.n Y (D.n+1)) (J : Set Y), J ∈ 𝓝 (ξ B.b) ∧
      D.M.Certified bg J U le_rfl ∧ (∀ᶠ A in atTop, D.M.HoloAll A bg J U.root) ∧
        U.root ∘ G.pointAt ξ τ =ᶠ[B.nearby] f := by
  obtain ⟨U,J,hj,hu,ha,he⟩ := h.realizes_outer hf
  exact ⟨U,J,hj,hu,ha.mono (fun _ h => h.holo),he⟩
theorem Probe.physical_order (hf : u ∈ G.physical ξ bg τ) :
    u =ᶠ[B.nearby] 0 ∨ Nonempty (G.W.First u) := h.order (h.realizes hf)
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Physical
section -- module Hilbert16.Flags.PhysicalVelocity
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y : Type} {B : Box} {D : System α} (G : StateGraph D B)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (ξ : B.Y → Y) (bg : Fin (D.n+1) → Y → ℂ) (τ : B.X × B.Y → B.Y)
public structure Velocity : Prop where
  analytic : ∀ᶠ x in B.nearby, AnalyticAt ℝ (G.pointAt ξ τ) x
  mem : ∀ (v : B.X × B.Y) (p : Point D.n Y →L[ℂ] ℂ),
    G.Physical ξ bg τ (fun x => p (fderiv ℝ (G.pointAt ξ τ) x v))
public def slope (f : B.X × B.Y → ℂ) (v : B.X × B.Y) (x : B.X × B.Y) := fderiv ℝ f x v
variable {G ξ bg τ} [IsScalarTower ℝ ℂ Y] [FiniteDimensional ℂ Y]
  (h : G.Probe ξ bg τ) (a : G.Velocity ξ bg τ)
  {F : Point D.n Y → ℂ} {g : Y → ℂ} {f : B.X × B.Y → ℂ}
include h a
theorem Velocity.analytic_input (hf : D.M.StrongValue bg (ξ B.b) F g) :
    ∀ᶠ x in B.nearby, AnalyticAt ℝ (F ∘ G.pointAt ξ τ) x := by
  have : ProperSpace Y := FiniteDimensional.proper ℂ Y
  filter_upwards [a.analytic,h.ambient.eventually hf.analytic] with x hx hu
  exact hu.restrictScalars.comp hx
theorem Velocity.diff_input (hf : D.M.StrongValue bg (ξ B.b) F g) (v : B.X × B.Y) :
    G.Physical ξ bg τ (slope (F ∘ G.pointAt ξ τ) v) := by
  have : ProperSpace Y := FiniteDimensional.proper ℂ Y
  let t := G.pointAt ξ τ
  let b := Module.finBasis ℂ (Point D.n Y)
  let Q (i) := fun x => b.repr (fderiv ℝ t x v) i * lineDeriv ℂ F (t x) (b i)
  have hQ (i) : G.Physical ξ bg τ (Q i) :=
    (a.mem v (b.coord i).toContinuousLinearMap).mul (.input (hf.line (b i)))
  refine (Physical.sum Finset.univ (fun i _ => hQ i)).congr ?_
  filter_upwards [a.analytic,h.ambient.eventually hf.analytic] with x hx hu
  have hd := ((hu.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x hx.differentiableAt.hasFDerivAt).fderiv
  simp only [slope,hd,Finset.sum_apply,Q,t,hu.differentiableAt.lineDeriv_eq_fderiv]
  change (∑ i, b.repr (fderiv ℝ t x v) i • fderiv ℂ F (t x) (b i)) = fderiv ℂ F (t x) (fderiv ℝ t x v)
  simp only [← map_smul,← map_sum,b.sum_repr]
omit h [FiniteDimensional ℂ Y] in
lemma Velocity.analytic_power (e : Exponent (D.n+1)) :
    ∀ᶠ x in B.nearby, AnalyticAt ℝ (Complex.ofReal ∘ G.W.monomial e) x := by
  have he : Complex.ofReal ∘ G.W.monomial e = powerFn e ∘ G.pointAt ξ τ :=
    funext fun w => (G.point_character ξ τ e w).symm
  rw [he]
  exact a.analytic.mono fun _ hx => (analytic_powerFn _ e).restrictScalars.comp hx
omit h [FiniteDimensional ℂ Y] in
lemma Velocity.diff_power (e : Exponent (D.n+1)) (v : B.X × B.Y) :
    G.Physical ξ bg τ (slope (Complex.ofReal ∘ G.W.monomial e) v) := by
  let Q := -(∑ i, (ofLex e i : ℂ) • ((ContinuousLinearMap.proj (down le_rfl i)).comp
    (ContinuousLinearMap.fst ℂ (Fin (D.n+1) → ℂ) Y)))
  have he : Complex.ofReal ∘ G.W.monomial e = (fun x => Complex.exp (Q (G.pointAt ξ τ x))) := by
    funext x
    rw [comp_apply,← G.point_character ξ τ]
    change Complex.exp (-∑ i, (ofLex e i : ℂ) * (G.pointAt ξ τ x).1 (down le_rfl i)) = _
    simp [Q]
  refine ((Physical.power e).mul (a.mem v Q)).congr ?_
  filter_upwards [a.analytic] with x hx
  have hd := (((Q.restrictScalars ℝ).hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).cexp).fderiv
  rw [he,Pi.mul_apply,slope]
  exact congrArg (fun d : B.X × B.Y →L[ℝ] ℂ => d v) hd.symm
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.PhysicalVelocity
section -- module Hilbert16.Flags.PhysicalJets
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y : Type} {B : Box} {D : System α} {G : StateGraph D B}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [FiniteDimensional ℂ Y]
  {ξ : B.Y → Y} {bg : Fin (D.n+1) → Y → ℂ} {τ : B.X × B.Y → B.Y}
  (h : G.Probe ξ bg τ) (a : G.Velocity ξ bg τ)
  {f : B.X × B.Y → ℂ} {F : B.Scalar}
include h a
theorem Velocity.hol (hf : G.Physical ξ bg τ f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x := by
  induction hf with
  | input hf => exact a.analytic_input h hf
  | power e => exact a.analytic_power e
  | add _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.add hx.2
  | mul _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.mul hx.2
  | congr _ he ih =>
    apply eventually_bind.mpr
    filter_upwards [ih.filter_mono B.ranges_le_nearby,eventually_bind.mp he] with x hx he
    exact (hx.congr he).eventually_analyticAt
theorem Velocity.slope_mem (hf : G.Physical ξ bg τ f) (v : B.X × B.Y) :
    G.Physical ξ bg τ (slope f v) := by
  induction hf with
  | input hf => exact a.diff_input h hf v
  | power e => exact a.diff_power e v
  | add hf hg ih ik =>
    refine (ih.add ik).congr ?_
    filter_upwards [a.hol h hf,a.hol h hg] with x hx hy
    simp only [Pi.add_apply,slope,fderiv_add hx.differentiableAt hy.differentiableAt,add_apply]
  | mul hf hg ih ik =>
    refine ((hf.mul ik).add (hg.mul ih)).congr ?_
    filter_upwards [a.hol h hf,a.hol h hg] with x hx hy
    simp only [Pi.add_apply,Pi.mul_apply,slope,fderiv_mul hx.differentiableAt hy.differentiableAt,add_apply,smul_apply,smul_eq_mul]
  | congr _ he ih =>
    refine ih.congr (eventually_bind.mpr ?_)
    filter_upwards [eventually_bind.mp he] with x hx
    exact (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hx).mono fun _ ht => congrArg (fun d => d v) ht
theorem Velocity.hol_real (hf : F ∈ G.physical ξ bg τ) : ∀ᶠ x in B.nearby, AnalyticAt ℝ F x :=
  (a.hol h hf).mono fun _ hx => (Complex.reCLM.analyticAt _).comp hx
theorem Velocity.diff_mem (hf : F ∈ G.physical ξ bg τ) (v : B.X × B.Y) :
    Scales.diff F v ∈ G.physical ξ bg τ := by
  refine (a.slope_mem h hf v).congr ?_
  filter_upwards [a.hol_real h hf] with x hx
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv
  exact congrArg (fun d : B.X × B.Y →L[ℝ] ℂ => d v) hd
theorem Velocity.jet (hf : F ∈ G.physical ξ bg τ) (k : ℕ) (v : B.Y) :
    Scales.jet F k v ∈ G.physical ξ bg τ := by
  induction k with
  | zero => exact physical_congr hf (.of_forall fun _ => by simp [Scales.jet])
  | succ k ih =>
    refine physical_congr (a.diff_mem h ih (0,v)) ?_
    filter_upwards [a.hol_real h hf,a.hol_real h ih] with q hq ha
    have hx : AnalyticAt ℝ (fun y => F (q.1,y)) q.2 := hq.comp (analyticAt_const.prod analyticAt_id)
    have hu : HasDerivAt (fun t : ℝ => (q.1,q.2 + t • v)) (0,v) 0 := by
      have he : (fun t : ℝ => (q.1,q.2 + t • v)) = fun t => q + t • (0,v) := by
        ext <;> simp
      rw [he]
      simpa using (((hasDerivAt_id (0:ℝ)).smul_const ((0,v) : B.X × B.Y)).const_add q)
    exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)).unique
      (axial_deriv hx k v)
omit a in
lemma Probe.physical_asymptotic (hf : F ∈ G.physical ξ bg τ) : G.W.Asymptotic F := by
  have : CompleteSpace Y := FiniteDimensional.complete ℂ Y
  rcases h.physical_order hf with hz|he
  · left
    filter_upwards [Box.ordinary_near (hz.filter_mono B.ranges_le_nearby)] with y hy
    exact tendsto_const_nhds.congr' (hy.mono fun _ hx => hx.symm)
  exact Or.inr he
theorem Velocity.differentiated (hf : F ∈ G.physical ξ bg τ)
    (ho : ∀ g : B.Y → ℝ, AnalyticAt ℝ g B.b → g ∘ Prod.snd ∈ G.physical ξ bg τ) :
    G.W.Differentiated F where
  analytic := (a.hol_real h hf).filter_mono B.ranges_le_nearby
  derivative _ hg k v := h.physical_asymptotic ((G.physical ξ bg τ).sub_mem (a.jet h hf k v)
    (ho _ (axial_analytic hg k v)))
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.PhysicalJets
section -- module Hilbert16.Flags.PhysicalRead
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y E I : Type} {B : Box} {D : System α} (G : StateGraph D B)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (ξ : B.Y → Y) (bg : Fin (D.n+1) → Y → ℂ) (τ : B.X × B.Y → B.Y)
public def Prepared (f : B.Scalar) (c : ℝ) := ∃ F g, D.M.StrongValue bg (ξ B.b) F g ∧
  F ∘ G.pointAt ξ τ =ᶠ[B.nearby] Complex.ofReal ∘ f ∧ g (ξ B.b) = c
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
public def PreparedMap (f : B.X × B.Y → E) (c : E) :=
  ∀ p : E →L[ℝ] ℝ, G.Prepared ξ bg τ (p ∘ f) (p c)
variable {G ξ bg τ} {f g : B.Scalar} {c : ℝ}
lemma Prepared.congr (hf : G.Prepared ξ bg τ f c) (he : f =ᶠ[B.nearby] g) : G.Prepared ξ bg τ g c := by
  obtain ⟨F,t,ht,he',hc⟩ := hf
  exact ⟨_,_,ht,he'.trans (he.fun_comp Complex.ofReal),hc⟩
variable [IsScalarTower ℝ ℂ Y]
lemma Prepared.mem (hf : G.Prepared ξ bg τ f c) : f ∈ G.physical ξ bg τ := by
  obtain ⟨_,_,ht,he,_⟩ := hf
  exact (Physical.input ht).congr he
lemma prepared_power {e : Exponent (D.n+1)} (he : 0 < e) : G.Prepared ξ bg τ (G.W.monomial e) 0 :=
  ⟨_,_,StrongValue.power he,Eventually.of_forall (G.point_character ξ τ e),rfl⟩
variable [CompleteSpace Y] (h : G.Probe ξ bg τ)
include h
lemma Prepared.limit (hf : G.Prepared ξ bg τ f c) : Tendsto f B.nearby (𝓝 c) := by
  obtain ⟨_,_,ht,he,hc⟩ := hf
  have hh := (ht.germ.limit.comp h.ambient).congr' he
  rw [hc] at hh
  exact Complex.continuous_re.continuousAt.tendsto.comp hh
theorem Prepared.operation [Fintype I] {F : B.X × B.Y → I → ℝ} {b : I → ℝ} {s : (I → ℝ) → ℝ}
    (hf : ∀ i, G.Prepared ξ bg τ (fun w => F w i) (b i)) (hs : AnalyticAt ℝ s b) :
    G.Prepared ξ bg τ (s ∘ F) (s b) := by
  classical
  have hl : Tendsto F B.nearby (𝓝 b) := tendsto_pi_nhds.mpr fun i => (hf i).limit h
  choose U u hu he hc using hf
  obtain ⟨V,hv,he'⟩ := Complexify.exists_local hs
  let T := fun x i => U i x
  let t := fun x i => u i x
  have hm : t (ξ B.b) = Complexify.lift b := funext hc
  refine ⟨V ∘ T,V ∘ t,StrongValue.operation hu (hm.symm ▸ hv),?_,?_⟩
  · filter_upwards [eventually_all.mpr he,hl.eventually he'] with w hw hh
    exact (congrArg V (funext hw)).trans hh
  rw [comp_apply,hm]; exact he'.self_of_nhds
theorem PreparedMap.pi [Fintype I] {F : B.X × B.Y → I → ℝ} {b : I → ℝ}
    (hf : ∀ i, G.Prepared ξ bg τ (fun w => F w i) (b i)) : G.PreparedMap ξ bg τ F b :=
  fun p => Prepared.operation h hf (p.analyticAt b)
variable {F : B.X × B.Y → E} {b : E}
theorem PreparedMap.apply [FiniteDimensional ℝ E] (hf : G.PreparedMap ξ bg τ F b)
    {s : E → ℝ} (hs : AnalyticAt ℝ s b) : G.Prepared ξ bg τ (s ∘ F) (s b) := by
  let P : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (LinearEquiv.ofFinrankEq E _ (by simp)).toContinuousLinearEquiv
  have ht := Prepared.operation h (F := P ∘ F) (b := P b)
    (fun i => hf ((ContinuousLinearMap.proj i).comp P.toContinuousLinearMap))
    (hs.comp_of_eq (P.symm.analyticAt _) (P.symm_apply_apply _))
  simpa only [comp_def,ContinuousLinearEquiv.symm_apply_apply] using ht
theorem PreparedMap.prod {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hf : G.PreparedMap ξ bg τ F b) {K : B.X × B.Y → Z} {k : Z} (hk : G.PreparedMap ξ bg τ K k) :
    G.PreparedMap ξ bg τ (fun w => (F w,K w)) (b,k) := by
  intro p
  let s := fun t : Bool → ℝ => t false + t true
  let V := fun w (i : Bool) => if i then p (0,K w) else p (F w,0)
  let u := fun (i : Bool) => if i then p (0,k) else p (b,0)
  have ht : ∀ i, G.Prepared ξ bg τ (fun w => V w i) (u i) := by
    rintro (_|_)
    · exact hf (p.comp (ContinuousLinearMap.inl ℝ E Z))
    exact hk (p.comp (ContinuousLinearMap.inr ℝ E Z))
  have hs : AnalyticAt ℝ s u := ((ContinuousLinearMap.proj false : (Bool → ℝ) →L[ℝ] ℝ).analyticAt _).add
    ((ContinuousLinearMap.proj true : (Bool → ℝ) →L[ℝ] ℝ).analyticAt _)
  have he (a : E) (b : Z) : p (a,0) + p (0,b) = p (a,b) := by rw [← map_add]; simp
  simpa only [s,u,V,comp_def,Bool.false_eq_true,ite_true,ite_false,he] using (Prepared.operation h ht hs)
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.PhysicalRead
section -- module Hilbert16.Flags.PhysicalRegular
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y E I : Type} {B : Box} {D : System α} {G : StateGraph D B}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {ξ : B.Y → Y} {bg : Fin (D.n+1) → Y → ℂ} {τ : B.X × B.Y → B.Y}
section
variable [CompleteSpace Y]
  (h : G.Probe ξ bg τ) (a : G.PreparedMap ξ bg τ Prod.snd B.b)
include h a
theorem PreparedMap.args [Fintype I] {s : I → Exponent (D.n+1)} (hs : ∀ i, 0 < s i) :
    G.PreparedMap ξ bg τ (G.W.args s) (B.b,0) :=
  a.prod h (PreparedMap.pi h (fun i => prepared_power (hs i)))
theorem PreparedMap.read {F : B.Scalar} (hf : G.W.AnalyticRead F) : ∃ c, G.Prepared ξ bg τ F c := by
  obtain ⟨I,hI,s,t,hs,ht,he⟩ := hf
  exact ⟨_,((a.args h hs).apply h ht).congr he⟩
theorem PreparedMap.regular {F : B.Scalar} (hf : G.W.Regular F) : F ∈ G.physical ξ bg τ := by
  obtain ⟨P,I,hP,hI,A,t,ht,he⟩ := hf
  refine physical_congr ?_ he
  rw [Scales.generated_eq_sum]
  exact (G.physical ξ bg τ).sum_mem (fun i _ => (G.physical ξ bg τ).mul_mem
    (G.physical_power ξ bg τ _) ((a.args h A.pos).apply h (ht i)).mem)
end
variable (G ξ bg τ)
public structure Calculus : Prop where
  probe : G.Probe ξ bg τ
  velocity : G.Velocity ξ bg τ
  ordinary : G.PreparedMap ξ bg τ Prod.snd B.b
variable {G ξ bg τ} [FiniteDimensional ℂ Y] (h : G.Calculus ξ bg τ) {F : B.Scalar}
include h
theorem Calculus.differentiated (hf : F ∈ G.physical ξ bg τ) : G.W.Differentiated F := by
  have : CompleteSpace Y := FiniteDimensional.complete ℂ Y
  exact h.velocity.differentiated h.probe hf (fun _ hu => (h.ordinary.apply h.probe hu).mem)
theorem Calculus.normalized (hf : F ∈ G.physical ξ bg τ) :
    B.Identical F ∨ ∃ H : G.W.First F, G.W.normalize H.order F ∈ G.physical ξ bg τ ∧
      B.Limits (G.W.normalize H.order F) H.coeff := by
  have : CompleteSpace Y := FiniteDimensional.complete ℂ Y
  rcases h.probe.physical_order hf with he | ⟨⟨H⟩⟩
  · exact Or.inl (Box.identical_of_nearby he)
  have hr := physical_normalize hf H.order
  exact Or.inr ⟨H,hr,(h.differentiated hr).limits H.analytic H.limit⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.PhysicalRegular
section -- module Hilbert16.Flags.PhysicalInputs
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y : Type} {B : Box} {D : System α} {G : StateGraph D B}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {ξ : B.Y → Y} {bg : Fin (D.n+1) → Y → ℂ} {τ : B.X × B.Y → B.Y}
omit [IsScalarTower ℝ ℂ Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y] in
lemma pointAt_eq : G.pointAt ξ τ = fun w => (fun j => (G.W.Z j.rev w : ℂ), ξ (τ w)) := rfl
lemma velocity_of_components
    (hz : ∀ᶠ x in B.nearby, ∀ i, AnalyticAt ℝ (G.W.Z i) x)
    (hd : ∀ i v, Scales.diff (G.W.Z i) v ∈ G.physical ξ bg τ)
    (ha : ∀ᶠ x in B.nearby, AnalyticAt ℝ (ξ ∘ τ) x)
    (hm : ∀ v (p : Y →L[ℂ] ℂ), G.Physical ξ bg τ (fun x => p (fderiv ℝ (ξ ∘ τ) x v))) :
    G.Velocity ξ bg τ := by
  constructor
  · rw [pointAt_eq]
    filter_upwards [hz,ha] with x hz ha
    exact (AnalyticAt.pi fun j : Fin (D.n+1) => (Complex.ofRealCLM.analyticAt _).comp (hz j.rev)).prod ha
  intro v p
  let u := fun j : Fin (D.n+1) => ((Pi.single j (1:ℂ),0) : Point D.n Y)
  let f := fun j x => (Scales.diff (G.W.Z j.rev) v x : ℂ) * p (u j)
  have hf (j : Fin (D.n+1)) : G.Physical ξ bg τ (f j) :=
    Physical.mul (hd j.rev v) (Physical.const _ _ _ _ _)
  let P := p.comp (ContinuousLinearMap.inr ℂ _ _)
  refine ((Physical.sum Finset.univ fun i _ => hf i).add (hm v P)).congr ?_
  filter_upwards [hz,ha] with x hz ha
  have hx := (hasFDerivAt_pi.mpr (fun j : Fin (D.n+1) =>
    Complex.ofRealCLM.hasFDerivAt.comp x (hz j.rev).differentiableAt.hasFDerivAt)).prodMk ha.differentiableAt.hasFDerivAt
  have he : fderiv ℝ (G.pointAt ξ τ) x v =
      (fun j => (Scales.diff (G.W.Z j.rev) v x:ℂ),fderiv ℝ (ξ ∘ τ) x v) :=
    congrArg (fun d : B.X × B.Y →L[ℝ] Point D.n Y => d v) hx.fderiv
  let t := fun j : Fin (D.n+1) => (Scales.diff (G.W.Z j.rev) v x:ℂ)
  have hu : (∑ j, t j • u j) = (t,0) := by
    ext j <;> simp [u,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [he,show (t,fderiv ℝ (ξ ∘ τ) x v) = (∑ j, t j • u j) + (0,fderiv ℝ (ξ ∘ τ) x v) by rw [hu]; simp,
    map_add,map_sum]
  simp only [map_smul,Pi.add_apply,Finset.sum_apply]
  rfl
variable [CompleteSpace Y]
theorem calculus_of_linear (q : B.Y →L[ℝ] Y) (h : G.Probe q bg Prod.snd)
    (a : G.PreparedMap q bg Prod.snd Prod.snd B.b) (hd : G.W.Differential) :
    G.Calculus q bg Prod.snd := by
  refine ⟨h,velocity_of_components (eventually_all.mpr fun i => (hd i).analytic)
    (fun i v => a.regular h ((hd i).regular v)) ?_ ?_,a⟩
  · exact .of_forall fun _ => (q.analyticAt _).comp analyticAt_snd
  intro v p
  let L := q.comp (ContinuousLinearMap.snd ℝ B.X B.Y)
  change G.Physical q bg Prod.snd (fun x => p (fderiv ℝ L x v))
  simp only [ContinuousLinearMap.fderiv]
  exact Physical.const _ _ _ _ _
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.PhysicalInputs
section -- module Hilbert16.Flags.RegularRules
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Elimination
variable {α : Type} {B : Box} {D : System α}
namespace StateGraph
variable (G : StateGraph D B) {A : B.Axis} {F : B.Scalar} {m : ℕ}
public def Regular := G.W.Differential ∧ G.W.AnalyticRead G.state
theorem regular_lower (hg : G.Regular) (hf : G.W.Regular F) (C : A.Contacts F m) :
    ∃ H : StateGraph D A.rest, H.Regular ∧ H.c = G.c ∧ H.push =ᶠ[A.rest.nearby] G.push ∘ embed C ∧
      G.W.Pull H.W (embed C) := by
  obtain ⟨H,hc,h⟩ := G.lower C
  have he : H.push =ᶠ[A.rest.nearby] G.push ∘ embed C := eventually_bind.mpr h
  have ha : Box.Axis.Aligned (A := A) G.W H.W C.base := by
    intro i
    exact he.symm.fun_comp (D.W.Z i)
  have hk := hf.jet hg.1 (m-1) A.dir
  have ht := A.root_contact C
  have hp := ht.pull ha hg.1 hk
  have hv := ht.differential ha hg.1 hk
  refine ⟨H,⟨hv,?_⟩,hc,he,hp⟩
  exact (hp.read hg.1.analytic hv.analytic hg.2).congr (he.symm.fun_comp Prod.snd)
end StateGraph
public def regularAlgebra (B : Chart) : Subring B.Scalar where
  carrier := B.W.Regular
  zero_mem' := B.W.regular_const 0
  one_mem' := B.W.regular_const 1
  neg_mem' := Scales.Regular.neg
  add_mem' := Scales.Regular.add
  mul_mem' := Scales.Regular.mul
public def regularRules : GraphRules where
  algebra := regularAlgebra
  good := StateGraph.Regular
  subseq _ hg _ _ := ⟨⟨(fun i => ⟨(hg.1 i).analytic,(hg.1 i).regular⟩),hg.2⟩,rfl⟩
  ordinary G _ _ h := G.W.regular_ordinary h
  analytic _ hg _ h := (Scales.Regular.analytic h hg.1.analytic).filter_mono (Box.ranges_le_nearby _)
  jet _ hg _ h k v := Scales.Regular.jet h hg.1 k v
  normalize _ _ _ h a := Scales.Regular.normalize h a
  order _ hg _ h := Scales.Regular.order h hg.1.analytic
  lower G hg _ hf _ _ C := by
    obtain ⟨H,hh,hc,he,hp⟩ := G.regular_lower hg hf C
    exact ⟨H,hh,hc,he,fun _ hu => hp.regular hg.1.analytic hh.1.analytic hu⟩
theorem StateGraph.Regular.pulls {G : StateGraph D B} (h : G.Regular)
    {β : Type} {E : System β} {C : Box} {H : StateGraph E C} (h' : H.Regular)
    {r : B.Change C} (hr : G.W.Pull H.W r.map) : regularRules.Pull G.chart H.chart r :=
  fun hf => GraphRules.Signed.intro H h' (hr.regular h.1.analytic h'.1.analytic hf.mem)
end Hilbert16.Insertion
end
end -- module Hilbert16.Flags.RegularRules
section -- module Hilbert16.Flags.RegularInitial
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.System
open Flags Elimination Scales
variable {α : Type} (D : System α) {i : Fin (D.n+1)}
public def logForm (i : Fin (D.n+1)) : D.box.Scalar :=
  (∑ j, D.M.coeff i j • D.node j) + fun w => D.bg i w.2
lemma exp_form (h : D.M.dep i) : D.node i = Real.exp ∘ D.logForm i := by
  funext p; simpa [logForm,Finset.sum_apply] using D.dependent h p
lemma log_form_mem (i) : D.logForm i ∈ D.W.forms := by
  apply D.W.forms.add_mem (D.W.forms.sum_mem (fun j _ => D.W.forms.smul_mem _ ?_))
  · exact ⟨0,(D.affine_bg i).choose,(D.affine_bg i).choose_spec.choose,by simp [bg]⟩
  simpa only [W,Fin.rev_rev] using D.W.scale_mem j.rev
lemma regular_node (hi : D.M.dep i) : D.W.Regular (D.node i) := by
  rw [D.exp_form hi]
  exact D.W.regular_exp (D.log_form_mem i)
theorem node_derivatives (i : Fin (D.n+1)) : D.W.Derivatives (D.node i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : D.M.dep i
    · have hh (j) : D.W.Derivatives (D.M.coeff i j • D.node j) := by
        by_cases hc : D.M.coeff i j = 0
        · rw [hc,zero_smul]
          simpa only [zero_apply,add_zero,Pi.zero_def] using Derivatives.affine D.W 0 0
        exact (ih j ((D.M.coeff_le_child hc).trans_lt (D.M.child_lt hi))).smul _
      have ha : D.W.Derivatives (D.logForm i) := (Derivatives.sum _ fun j _ => hh j).add
        (Derivatives.affine D.W ((D.affine_bg i).choose.comp (ContinuousLinearMap.snd ℝ _ _))
          (D.affine_bg i).choose_spec.choose)
      rw [D.exp_form hi]
      exact ha.exp (D.W.regular_exp (D.log_form_mem i))
    rw [D.free_node hi]
    exact (Derivatives.affine D.W (freeCoord D.f (D.index hi)) 0).congr (.of_forall fun _ => add_zero _)
theorem differential : D.W.Differential := fun i => D.node_derivatives i.rev
theorem regular_initial (ht : D.Total) : (StateGraph.initial D ht).Regular :=
  ⟨D.differential,D.W.read_ordinary analyticAt_id⟩
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Flags.RegularInitial
section -- module Hilbert16.Flags.PhysicalInitial
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Complexify
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
public abbrev ComplexSpace := Fin (Module.finrank ℝ E) → ℂ
public def realCoords : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  (LinearEquiv.ofFinrankEq E _ (by simp)).toContinuousLinearEquiv
public def incline : E →L[ℝ] ComplexSpace E := ContinuousLinearMap.pi fun j =>
  Complex.ofRealCLM.comp ((ContinuousLinearMap.proj j).comp (realCoords E).toContinuousLinearMap)
public def extendMap (p : E →L[ℝ] ℝ) : ComplexSpace E →L[ℂ] ℂ :=
  ∑ i, (p ((realCoords E).symm (Pi.single i 1)) : ℂ) • ContinuousLinearMap.proj i
lemma extendMap_eq (p : E →L[ℝ] ℝ) (u : E) : extendMap E p (incline E u) = p u := by
  let L := p.comp (realCoords E).symm.toContinuousLinearMap
  have he : L (realCoords E u) = ∑ i, L (Pi.single i 1) * (realCoords E u i) := by
    nth_rw 1 [← sum_basis (realCoords E u)]
    rw [map_sum]
    simp only [map_smul,smul_eq_mul,mul_comm]
    congr!
  have ht : L (realCoords E u) = p u := by simp [L]
  rw [← ht,he]
  simp [L,extendMap,incline]
variable {E}
lemma extend_local {F : E → ℝ} {y : E} (hf : AnalyticAt ℝ F y) :
    ∃ g : ComplexSpace E → ℂ, AnalyticAt ℂ g (incline E y) ∧ ∀ᶠ u in 𝓝 y, g (incline E u) = F u := by
  let P := realCoords E
  obtain ⟨g,hg,he⟩ := exists_local (hf.comp_of_eq (P.symm.analyticAt _) (P.symm_apply_apply y))
  refine ⟨g,hg,?_⟩
  filter_upwards [P.continuous.continuousAt.tendsto.eventually he] with u hu
  rw [comp_apply,P.symm_apply_apply] at hu
  exact hu
end Hilbert16.Flags.Complexify
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
lemma prepared_ordinary : G.PreparedMap (incline B.Y) bg Prod.snd Prod.snd B.b := by
  intro p
  refine ⟨_,_,StrongValue.ordinary ((extendMap B.Y p).analyticAt _),Eventually.of_forall ?_,extendMap_eq B.Y p B.b⟩
  exact fun w => extendMap_eq B.Y p w.2
theorem standard_calculus (hd : G.W.Differential)
    (hb : ∀ᶠ w in B.nearby, ∀ i, D.M.dep i → bg i (incline B.Y w.2) = D.bg i (G.state w)) :
    G.Calculus (incline B.Y) bg Prod.snd := by
  refine calculus_of_linear _ ⟨(incline B.Y).analyticAt _,?_,hb⟩ G.prepared_ordinary hd
  refine .of_forall fun y => tendsto_def.mpr fun s hs => eventually_bind.mpr ?_
  filter_upwards [tendsto_snd.eventually (eventually_eventually_nhds.mpr hs)] with w hw
  exact continuousAt_snd.eventually hw
end Hilbert16.Insertion.StateGraph
namespace Hilbert16.Insertion.System
open Flags Complexify Elimination
variable {α : Type} (D : System α)
public def complexBG (i : Fin (D.n+1)) (t : ComplexSpace D.box.Y) :=
  extendMap D.box.Y (D.affine_bg i).choose t + ((D.affine_bg i).choose_spec.choose : ℂ)
lemma analytic_complexBG (i) (u) : AnalyticAt ℂ (D.complexBG i) u :=
  ((extendMap D.box.Y _).analyticAt _).add analyticAt_const
lemma complexBG_eq (i) (y : D.box.Y) : D.complexBG i (incline D.box.Y y) = D.bg i y := by
  rw [complexBG,extendMap_eq,bg,Complex.ofReal_add]
theorem physical_initial (ht : D.Total) :
    (StateGraph.initial D ht).Calculus (incline D.box.Y) D.complexBG Prod.snd :=
  (StateGraph.initial D ht).standard_calculus D.differential (Eventually.of_forall fun w i _ => D.complexBG_eq i w.2)
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Flags.PhysicalInitial
section -- module Hilbert16.Flags.AxisComplex
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Complexify
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
public def extendArrow (p : E →L[ℝ] F) : ComplexSpace E →L[ℂ] ComplexSpace F :=
  ContinuousLinearMap.pi fun i => extendMap E ((ContinuousLinearMap.proj i).comp ((realCoords F).toContinuousLinearMap.comp p))
@[simp] lemma extendArrow_eq (p : E →L[ℝ] F) (x : E) : extendArrow p (incline E x) = incline F (p x) :=
  funext fun i => extendMap_eq E ((ContinuousLinearMap.proj i).comp ((realCoords F).toContinuousLinearMap.comp p)) x
end Hilbert16.Flags.Complexify
namespace Hilbert16.Elimination.Box.Axis
open Flags.Complexify
variable {B : Box} (A : B.Axis)
public def tangent := A.e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ A.E ℝ)
public def complexRead (w : ComplexSpace A.E × ℂ) : ComplexSpace B.Y :=
  incline B.Y A.origin + extendArrow A.tangent w.1 + w.2 • incline B.Y A.dir
theorem analytic_complexRead (w : ComplexSpace A.E × ℂ) : AnalyticAt ℂ A.complexRead w :=
  (analyticAt_const.add ((extendArrow A.tangent).analyticAt _ |>.comp analyticAt_fst)).add
    (analyticAt_snd.smul analyticAt_const)
lemma complexRead_eq (u : A.E) (t : ℝ) : A.complexRead (incline A.E u,t) = incline B.Y (A.read (u,t)) := by
  have he : A.read (u,t) = A.origin + A.tangent u + t • A.dir := by
    change A.origin + A.e (u,t) = A.origin + A.e (u,0) + t • A.e (0,1)
    rw [add_assoc,← map_smul,← map_add]
    simp
  rw [he,map_add,map_add,map_smul,complexRead,extendArrow_eq]
  rfl
public def complexBase (w : ComplexSpace A.E) := A.complexRead (w,A.t)
theorem analytic_complexBase (w : ComplexSpace A.E) : AnalyticAt ℂ A.complexBase w :=
  (A.analytic_complexRead _).comp (analyticAt_id.prod analyticAt_const)
lemma complexBase_at : A.complexBase (incline A.E A.b) = incline B.Y B.b :=
  (A.complexRead_eq _ _).trans (congrArg _ (A.read_coords _))
end Hilbert16.Elimination.Box.Axis
end
end -- module Hilbert16.Flags.AxisComplex
section -- module Hilbert16.Flags.StrongAssign
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y}
lemma StrongValue.sub {F G : Point n Y → ℂ} {g u : Y → ℂ}
    (hf : L.StrongValue bg y F g) (hg : L.StrongValue bg y G u) :
    L.StrongValue bg y (F-G) (g-u) := by
  let T := fun x (i : Bool) => if i then G x else F x
  let t := fun x (i : Bool) => if i then u x else g x
  have ht : ∀ i, L.StrongValue bg y (fun w => T w i) (fun w => t w i) := by
    rintro (_|_)
    · exact hf
    exact hg
  let P := (ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ) - ContinuousLinearMap.proj true
  exact StrongValue.operation ht (P.analyticAt _)
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Point n Y → E} {u v : Y → E}
lemma StrongMap.sub (hf : L.StrongMap bg y U u) (hg : L.StrongMap bg y V v) :
    L.StrongMap bg y (U-V) (u-v) := by
  intro p
  have h := StrongValue.sub (F := p ∘ U) (g := p ∘ u) (G := p ∘ V) (u := p ∘ v) (hf p) (hg p)
  exact GermValue.congr h (Eventually.of_forall fun _ => (map_sub p _ _).symm)
    (Eventually.of_forall fun _ => (map_sub p _ _).symm)
variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {b : E}
theorem StrongMap.assign (hf : L.StrongMap bg y U u) (hb : u y = b)
    {F : Point n (Y × E) → ℂ} {g : Y × E → ℂ} (hg : L.StrongValue (liftBG bg E) (y,b) F g) :
    L.StrongValue bg y (F ∘ insertArg U) (g ∘ graphArg u) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  let H := fun x : Point n (Y × E) => x.2.2 - U (below x)
  let h := fun x : Y × E => x.2 - u x.1
  have ha : L.StrongMap (liftBG bg E) (y,b) (fun x => x.2.2) Prod.snd :=
    fun p => StrongValue.ordinary ((p.analyticAt _).comp analyticAt_snd)
  have hh : L.StrongMap (liftBG bg E) (y,b) H h :=
    ha.sub (hf.rebase (x := (y,b)) analyticAt_fst analyticAt_fst rfl rfl)
  have hd : (fderiv ℂ (fun t => h (y,t)) b).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℂ E,?_⟩
    exact ((hasFDerivAt_id (𝕜 := ℂ) b).sub_const (u y)).fderiv.symm
  obtain ⟨s,hs,he⟩ := hh.solve_shifted (by simp [h,hb]) hd
  have hc := (analytic_shiftOrd (y,(0 : Point n Y))).continuousAt.tendsto
  simp only [shiftOrd,Prod.snd_zero,add_zero] at hc
  refine GermValue.congr (hs hg) ?_ ?_
  · filter_upwards [he] with x hx
    exact congrArg (fun z => F (append (shiftPoint x,z))) (sub_eq_zero.mp hx)
  filter_upwards [hc.eventually s.solves_center] with x hx
  exact congrArg (fun z => g (shiftOrd x,z)) (sub_eq_zero.mp hx)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.StrongAssign
section -- module Hilbert16.Flags.PhysicalProfile
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y E : Type} {B : Box} {D : System α} {G : StateGraph D B}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {ξ : B.Y → Y} {bg : Fin (D.n+1) → Y → ℂ} {τ : B.X × B.Y → B.Y}
  (hp : G.Probe ξ bg τ) {F : Point D.n Y → ℂ} {g : Y → ℂ} {K : B.Scalar}
include hp
lemma Probe.germ_limit [CompleteSpace Y] (h : D.M.GermValue bg (ξ B.b) F g)
    (he : F ∘ G.pointAt ξ τ =ᶠ[B.nearby] Complex.ofReal ∘ K) :
    B.Converges K (Complex.re ∘ g ∘ ξ) := by
  obtain ⟨U,⟨J,hj,hu⟩,he',hc⟩ := h
  have hv := (he'.comp_tendsto hp.ambient).trans he
  filter_upwards [hp.local_pin,hp.analytic.eventually_analyticAt,
    hp.analytic.continuousAt.tendsto.eventually (eventually_eventually_nhds.mpr hj),
    hp.analytic.continuousAt.tendsto.eventually hc,Box.ordinary_near (hv.filter_mono B.ranges_le_nearby)]
    with y hy ha hj hc he
  have ht : Tendsto (G.pointAt ξ τ) ((B.free ×ˢ 𝓝 y).bind 𝓝) (D.M.ambient bg (ξ y)) := by
    intro s hs
    refine hy (P := fun w => D.sensed ξ w ∈ s) ?_
    exact fun z => (D.pinned_ambient (bg := bg) (z := z) ha.eventually_analyticAt
      (fun _ hx => hx.continuousAt.continuousWithinAt)).eventually hs
  have hl : B.free ×ˢ 𝓝 y ≤ (B.free ×ˢ 𝓝 y).bind 𝓝 :=
    fun _ h => (eventually_bind.mp h).mono fun _ hx => hx.self_of_nhds
  have hh := (((hu.ambient_limit hj).comp ht).mono_left hl).congr' he
  rw [hc] at hh
  exact Complex.continuous_re.continuousAt.tendsto.comp hh
omit hp in
theorem Calculus.profile [IsScalarTower ℝ ℂ Y] [FiniteDimensional ℂ Y] (h : G.Calculus ξ bg τ)
    (hf : D.M.StrongValue bg (ξ B.b) F g)
    (he : F ∘ G.pointAt ξ τ =ᶠ[B.nearby] Complex.ofReal ∘ K) : B.Limits K (Complex.re ∘ g ∘ ξ) := by
  have : CompleteSpace Y := FiniteDimensional.complete ℂ Y
  have ha := (Complex.reCLM.analyticAt _).comp ((hf.germ.analytic.restrictScalars (𝕜 := ℝ)).comp h.probe.analytic)
  exact (h.differentiated ((Physical.input hf).congr he)).limits ha (h.probe.germ_limit hf.germ he)
variable [CompleteSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [LocallyCompactSpace E] {b : E} {V : Point D.n (Y × E) → E} {v : Y × E → E}
  {u : B.X × B.Y → E}
theorem Probe.select (s : D.M.Solution bg (ξ B.b) b V v)
    (hu : Tendsto u B.nearby (𝓝 b))
    (hz : ∀ᶠ w in B.nearby, V (append (G.pointAt ξ τ w,u w)) = 0) :
    s.value ∘ G.pointAt ξ τ =ᶠ[B.nearby] u := by
  have ht := (D.M.ambient_append bg (ξ B.b) b).comp (hp.ambient.prodMk hu)
  filter_upwards [ht.eventually s.unique,hz] with x hx hz
  exact hx.mp hz
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.PhysicalProfile
section -- module Hilbert16.Flags.PhysicalTransport
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α X Y : Type} {B C : Box} {D : System α} (G : StateGraph D B) (H : StateGraph D C)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  (ξ : B.Y → Y) (bg : Fin (D.n+1) → Y → ℂ) (τ : B.X × B.Y → B.Y)
  (η : C.Y → X) (bh : Fin (D.n+1) → X → ℂ) (σ : C.X × C.Y → C.Y)
  (q : C.X × C.Y → B.X × B.Y)
public structure Transport : Prop where
  goes : Tendsto q C.nearby B.nearby
  scales : ∀ e, G.W.monomial e ∘ q =ᶠ[C.nearby] H.W.monomial e
  input : ∀ {F g}, D.M.StrongValue bg (ξ B.b) F g →
    ∃ V v, D.M.StrongValue bh (η C.b) V v ∧
      V ∘ H.pointAt η σ =ᶠ[C.nearby] F ∘ G.pointAt ξ τ ∘ q ∧ v (η C.b) = g (ξ B.b)
variable {G H ξ bg τ η bh σ q} (h : G.Transport H ξ bg τ η bh σ q)
include h
theorem Transport.pull {f : B.X × B.Y → ℂ} (hf : G.Physical ξ bg τ f) : H.Physical η bh σ (f ∘ q) := by
  induction hf with
  | input hf =>
    obtain ⟨V,v,hv,he,_⟩ := h.input hf
    exact (Physical.input hv).congr he
  | power e => exact (Physical.power e).congr ((h.scales e).symm.fun_comp Complex.ofReal)
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | congr _ he ih => exact ih.congr (he.comp_tendsto h.goes)
theorem Transport.prepared {f : B.Scalar} {c : ℝ} (hf : G.Prepared ξ bg τ f c) :
    H.Prepared η bh σ (f ∘ q) c := by
  obtain ⟨F,g,hf,he,hc⟩ := hf
  obtain ⟨V,v,hv,he',hc'⟩ := h.input hf
  exact ⟨V,v,hv,he'.trans (he.comp_tendsto h.goes),hc'.trans hc⟩
variable [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ X]
theorem Transport.physical {f : B.Scalar} (hf : f ∈ G.physical ξ bg τ) :
    f ∘ q ∈ H.physical η bh σ := h.pull hf
omit h
variable [CompleteSpace Y] [CompleteSpace X]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] {k : X → Y} {r : X × E → Y} {U : Point D.n X → E} {u : X → E}
theorem transport_of_rebase (hq : Tendsto q C.nearby B.nearby) (hk : AnalyticAt ℂ k (η C.b))
    (hk' : k (η C.b) = ξ B.b) (hu : D.M.StrongMap (fun i => bg i ∘ k) (η C.b) U u)
    (hr : AnalyticAt ℂ r (η C.b,u (η C.b))) (hr' : r (η C.b,u (η C.b)) = ξ B.b)
    (he : ∀ᶠ w in C.nearby,
      G.pointAt ξ τ (q w) = Prod.map id r (insertArg U (H.pointAt η σ w))) :
    G.Transport H ξ bg τ η (fun i => bg i ∘ k) σ q := by
  refine ⟨hq,?_,?_⟩
  · intro e
    filter_upwards [he] with w hw
    apply Complex.ofReal_injective
    rw [comp_apply,← G.point_character ξ τ,← H.point_character η σ,hw]
    rfl
  intro F g hf
  have hK : AnalyticAt ℂ (k ∘ Prod.fst) (η C.b,u (η C.b)) := hk.comp_of_eq analyticAt_fst rfl
  have ha := hf.rebase hK hr hk' hr'
  have hv := hu.assign rfl ha
  exact ⟨_,_,hv,he.mono fun _ hw => (congrArg F hw).symm,congrArg g hr'⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.PhysicalTransport
section -- module Hilbert16.Flags.PhysicalSolve
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α X Y : Type} {B : Box} {D : System α} {A : B.Axis}
  {G : StateGraph D B} {H : StateGraph D A.rest}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [FiniteDimensional ℂ Y]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]
  {ξ : B.Y → Y} {bg : Fin (D.n+1) → Y → ℂ} {η : A.rest.Y → X}
  {k : X → Y} {r : X × ℂ → Y} {u : A.rest.Scalar} {K : B.Scalar} {c : ℝ}
theorem Calculus.center_solve (h : G.Calculus ξ bg Prod.snd) (hp : G.Prepared ξ bg Prod.snd K c)
    (hc : A.RootGraph K u) (hw : A.Aligned G.W H.W u)
    (hk : AnalyticAt ℂ k (η A.b)) (hk' : k (η A.b) = ξ B.b)
    (hr : AnalyticAt ℂ r (η A.b,A.t))
    (he : ∀ y (t : ℝ), ξ (A.read (y,t)) = r (η y,t))
    (hv : H.Probe η (fun i => bg i ∘ k) Prod.snd) :
    H.Prepared η (fun i => bg i ∘ k) Prod.snd u A.t ∧
      G.Transport H ξ bg Prod.snd η (fun i => bg i ∘ k) Prod.snd (A.plan u) := by
  have : CompleteSpace Y := FiniteDimensional.complete ℂ Y
  have : B.ranges.NeBot := B.hits.neBot
  have hc' : c = 0 := tendsto_nhds_unique ((hp.limit h.probe).mono_left B.ranges_le_nearby) hc.base
  obtain ⟨F,g,hf,hF,hg⟩ := hp
  have hr' : r (η A.b,A.t) = ξ B.b := (he _ _).symm.trans (congrArg ξ (A.read_coords _))
  let k' := k ∘ (Prod.fst : X × ℂ → X)
  have ha : AnalyticAt ℂ k' (η A.b,(A.t:ℂ)) := hk.comp_of_eq analyticAt_fst rfl
  have hu := hf.rebase ha hr hk' hr'
  change D.M.StrongValue (liftBG (fun i => bg i ∘ k) ℂ) (η A.b,A.t) _ _ at hu
  obtain ⟨_,hd⟩ := hc.profile (h.profile hf hF)
  let P := fun z : ℂ => g (r (η A.b,z))
  have hP : AnalyticAt ℂ P A.t := hu.germ.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have heP : A.profile (Complex.re ∘ g ∘ ξ) = fun t : ℝ => (P t).re := by
    funext t; exact congrArg (Complex.re ∘ g) (he _ _)
  rw [heP,hP.differentiableAt.hasDerivAt.real_of_complex.deriv] at hd
  have hn : deriv P A.t ≠ 0 := fun hz => hd (congrArg Complex.re hz)
  have hi : (fderiv ℂ P A.t).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hn),by
      ext; change (1:ℂ)*deriv P A.t = _; rw [one_mul]; rfl⟩
  have hz : (g ∘ r) (η A.b,A.t) = 0 := by rw [comp_apply,hr',hg,hc']; rfl
  obtain ⟨s,hs⟩ := hu.toMap.solve hz hi
  have hrp : ∀ᶠ w in A.rest.nearby, G.pointAt ξ Prod.snd (A.plan u w) =
      Prod.map id r (append (H.pointAt η Prod.snd w,(u w:ℂ))) := by
    filter_upwards [eventually_all.mpr hw] with w hw
    exact Prod.ext (funext fun j => congrArg Complex.ofReal (hw j.rev)) (he w.2 (u w))
  have hs' : s.value ∘ H.pointAt η Prod.snd =ᶠ[A.rest.nearby] Complex.ofReal ∘ u := by
    refine hv.select s (Complex.continuous_ofReal.continuousAt.tendsto.comp hc.near_limit) ?_
    filter_upwards [hrp,hc.nearby.eventually hF,hc.zero] with w hw hF hz
    change F (Prod.map id r (append (H.pointAt η Prod.snd w,(u w:ℂ)))) = 0
    rw [← hw]
    exact hF.trans (congrArg Complex.ofReal hz)
  refine ⟨⟨_,_,hs.presented.scalar,hs',s.base⟩,?_⟩
  have he' : s.center (η A.rest.b) = (A.t:ℂ) := s.base
  refine transport_of_rebase hc.nearby hk hk' hs.presented (r := r) (he'.symm ▸ hr) (he'.symm ▸ hr') ?_
  filter_upwards [hs',hrp] with w hs hr
  rw [insertArg,show s.value (H.pointAt η Prod.snd w) = (u w:ℂ) from hs]
  exact hr
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.PhysicalSolve
section -- module Hilbert16.Flags.LinkedScales
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Scales
variable {B : Box} {n : ℕ} (W : Scales B n)
lemma Derivatives.ordinary {g : B.Y → ℝ} (hg : AnalyticAt ℝ g B.b) : W.Derivatives (g ∘ Prod.snd) := by
  have hs : Tendsto Prod.snd B.nearby (𝓝 B.b) :=
    Box.tendsto_nearby tendsto_snd (Eventually.of_forall fun _ => continuousAt_snd)
  have hh := hs.eventually hg.eventually_analyticAt
  refine ⟨hh.mono fun _ h => h.comp analyticAt_snd,fun v => (W.regular_ordinary (analytic_diff hg v.2)).congr ?_⟩
  filter_upwards [hh] with w hw
  exact congrArg (fun d : B.X × B.Y →L[ℝ] ℝ => d v)
    (hw.differentiableAt.hasFDerivAt.comp w hasFDerivAt_snd).fderiv.symm
end Hilbert16.Elimination.Scales
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Elimination.Scales
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
public def IndependentBG := ∀ i, D.M.dep i → ∃ g : B.Y → ℝ, AnalyticAt ℝ g B.b ∧
  D.bg i ∘ G.state =ᶠ[B.nearby] g ∘ Prod.snd
variable {G}
lemma Probe.independent {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {ξ : B.Y → Y} {bg : Fin (D.n+1) → Y → ℂ}
    (p : G.Probe ξ bg Prod.snd) (h : ∀ i, D.M.dep i → AnalyticAt ℂ (bg i) (ξ B.b)) :
    G.IndependentBG := by
  intro i hi
  refine ⟨Complex.re ∘ bg i ∘ ξ,(Complex.reCLM.analyticAt _).comp
    (((h i hi).restrictScalars (𝕜 := ℝ)).comp p.analytic),?_⟩
  exact p.linked.mono fun _ hx => (congrArg Complex.re (hx i hi)).symm
private lemma dependent_eq {i} (hi : D.M.dep i) (w : B.X × B.Y) :
    G.W.Z i.rev w = Real.exp ((∑ j, D.M.coeff i j • G.W.Z j.rev) w + D.bg i (G.state w)) := by
  simpa only [W,System.W,push,comp_apply,Fin.rev_rev,Pi.smul_apply,smul_eq_mul,Finset.sum_apply] using D.dependent hi (G.push w)
theorem differential_of_state
    (hb : ∀ i, D.M.dep i → G.W.AnalyticRead (D.bg i ∘ G.state))
    (ha : ∀ i, D.M.dep i → G.W.Derivatives (D.bg i ∘ G.state)) : G.W.Differential := by
  suffices ∀ i : Fin (D.n+1), G.W.Derivatives (G.W.Z i.rev) by
    intro i; simpa only [Fin.rev_rev] using this i.rev
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : D.M.dep i
    · let v := ∑ j, D.M.coeff i j • G.W.Z j.rev
      have hr : v ∈ G.W.forms :=
        G.W.forms.sum_mem (fun j _ => G.W.forms.smul_mem _ (G.W.scale_mem j.rev))
      have hh (j) : G.W.Derivatives (D.M.coeff i j • G.W.Z j.rev) := by
        by_cases hc : D.M.coeff i j = 0
        · rw [hc,zero_smul]
          exact Derivatives.ordinary G.W (g := fun _ => 0) analyticAt_const
        exact (ih j ((D.M.coeff_le_child hc).trans_lt (D.M.child_lt hi))).smul _
      have ht := (Derivatives.sum Finset.univ fun j _ => hh j).add (ha _ hi)
      have hd : G.W.Regular (Real.exp ∘ (v + D.bg i ∘ G.state)) :=
        (Scales.corrected_exp (G.W.corrected.add_mem (Scales.forms_le_corrected hr) (hb _ hi).corrected)).choose_spec.2
      exact (ht.exp hd).congr (.of_forall fun w => (dependent_eq hi w).symm)
    let L := (ContinuousLinearMap.proj (D.index hi)).comp (G.free.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ B.X B.Y))
    refine (Derivatives.affine G.W L 0).congr (.of_forall fun w => ?_)
    simp only [W,System.W,Fin.rev_rev,comp_apply,D.free_node hi,add_zero]
    rfl
theorem IndependentBG.differential (h : G.IndependentBG) : G.W.Differential := by
  refine differential_of_state ?_ ?_
  · intro i hi
    obtain ⟨g,hg,he⟩ := h i hi
    exact (G.W.read_ordinary hg).congr he.symm
  intro i hi
  obtain ⟨g,hg,he⟩ := h i hi
  exact (Derivatives.ordinary G.W hg).congr he.symm
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.LinkedScales
section -- module Hilbert16.Flags.PhysicalLower
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {A : B.Axis} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
lemma standard_linked (ha : ∀ i, D.M.dep i → AnalyticAt ℂ (bg i) (incline B.Y B.b))
    (hb : ∀ᶠ w in B.nearby, ∀ i, D.M.dep i → bg i (incline B.Y w.2) = D.bg i (G.state w)) :
    G.Calculus (incline B.Y) bg Prod.snd := by
  have hi : G.IndependentBG := by
    intro i hi
    exact ⟨Complex.re ∘ bg i ∘ incline B.Y,(Complex.reCLM.analyticAt _).comp
      (((ha i hi).restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _)),
      hb.mono fun _ hx => (congrArg Complex.re (hx i hi)).symm⟩
  exact G.standard_calculus hi.differential hb
variable {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
  {k : ComplexSpace A.E → ComplexSpace B.Y}
theorem Calculus.physical_lower (h : G.Calculus (incline B.Y) bg Prod.snd)
    (ha : ∀ i, D.M.dep i → AnalyticAt ℂ (bg i) (incline B.Y B.b))
    (hp : ∃ c, G.Prepared (incline B.Y) bg Prod.snd (Scales.jet F (m-1) A.dir) c)
    (hk : AnalyticAt ℂ k (incline A.E A.b)) (hk' : k (incline A.E A.b) = incline B.Y B.b)
    (he : ∀ᶠ w in A.rest.nearby, ∀ i, D.M.dep i →
      bg i (k (incline A.E w.2)) = bg i (incline B.Y (embed C w).2)) :
    ∃ H : StateGraph D A.rest, H.c = G.c ∧ H.push =ᶠ[A.rest.nearby] G.push ∘ embed C ∧
      H.Calculus (incline A.E) (fun i => bg i ∘ k) Prod.snd ∧
      H.Prepared (incline A.E) (fun i => bg i ∘ k) Prod.snd C.base A.t ∧
      G.Transport H (incline B.Y) bg Prod.snd (incline A.E) (fun i => bg i ∘ k) Prod.snd (embed C) := by
  obtain ⟨H,hc,hh⟩ := G.lower C
  have hu : H.push =ᶠ[A.rest.nearby] G.push ∘ embed C := eventually_bind.mpr hh
  have hw : A.Aligned G.W H.W C.base := fun i => hu.symm.fun_comp (D.W.Z i)
  have hv := A.root_contact C
  have hg : H.Calculus (incline A.E) (fun i => bg i ∘ k) Prod.snd := by
    apply standard_linked (fun i hi => (ha i hi).comp_of_eq hk hk')
    filter_upwards [hu,hv.nearby.eventually h.probe.linked,he] with w hu hl he i hi
    exact ((he i hi).trans (hl i hi)).trans (congrArg (Complex.ofReal ∘ D.bg i ∘ Prod.snd) hu.symm)
  obtain ⟨c,hp⟩ := hp
  exact ⟨H,hc,hu,hg,h.center_solve hp hv hw hk hk' (A.analytic_complexRead _)
    (fun y t => (A.complexRead_eq y t).symm) hg.probe⟩
theorem projected_background
    (h : ∀ i, D.M.dep i → ∀ y t,
      bg i (incline B.Y (A.read (y,A.t))) = bg i (incline B.Y (A.read (y,t)))) :
    ∀ᶠ w in A.rest.nearby, ∀ i, D.M.dep i →
      bg i (A.complexBase (incline A.E w.2)) = bg i (incline B.Y (embed C w).2) :=
  .of_forall fun w i hi => (congrArg (bg i) (A.complexRead_eq _ _)).trans (h i hi w.2 (C.base w))
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.PhysicalLower
section -- module Hilbert16.Flags.CoreProbe
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α X Y : Type} (C : System α) [TopologicalSpace X] [LocallyCompactSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {ξ : X → Y} {bg : Fin (C.n+1) → Y → ℂ}
  {z : C.box.Y} {y : X} {J : Set X} (hj : J ∈ 𝓝 y) (hc : ContinuousOn ξ J)
include hj hc
theorem pinned_interior : Tendsto (C.sensed ξ) (C.pinned ξ bg z y) (C.M.interiorFilter bg (ξ y)) := by
  rintro s ⟨K,hK,d,hA⟩
  let W := J ∩ ξ ⁻¹' K
  have hw : W ∈ 𝓝 y := inter_mem hj ((hc.continuousAt hj).tendsto hK)
  have he : ξ '' W ⊆ K := image_subset_iff.mpr inter_subset_right
  change ∀ᶠ w in C.pinned ξ bg z y, C.sensed ξ w ∈ s
  rw [pinned_eq,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨A,hA,B,T,K,hi,_,heq,hs,_⟩ := (hA.and (C.pin_probe hw (hc.mono inter_subset_left) m hm d)).exists
  apply le_principal_iff.mpr
  filter_upwards [heq,T.every.mp (hA T (hi.mono he))] with w heq ha
  change C.sensed ξ (w.1.2,w.2) ∈ s
  rw [← heq]
  have hb := (T.back d w).le.trans (hs w)
  exact ha 0 (((T.D w).core_iff ⟨one_pos,le_rfl⟩).mpr ⟨(T.D w).ray_sector _ hb,(T.D w).ray_margin _ hb⟩) (hs w)
end Hilbert16.Insertion.System
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y : Type} {B : Box} {D : System α} {G : StateGraph D B}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {ξ : B.Y → Y} {bg : Fin (D.n+1) → Y → ℂ} {τ : B.X × B.Y → B.Y} (h : G.Probe ξ bg τ)
include h
theorem Probe.interior_local : ∀ᶠ y in 𝓝 B.b,
    Tendsto (G.pointAt ξ τ) ((B.free ×ˢ 𝓝 y).bind 𝓝) (D.M.interiorFilter bg (ξ y)) := by
  filter_upwards [h.local_pin,h.analytic.eventually_analyticAt] with y hp ha
  intro s hs
  exact hp fun z => (D.pinned_interior (z := z) (bg := bg) ha.eventually_analyticAt
    (fun _ hx => hx.continuousAt.continuousWithinAt)).eventually hs
theorem Probe.interior : Tendsto (G.pointAt ξ τ) B.nearby (D.M.interiorFilter bg (ξ B.b)) :=
  h.interior_local.self_of_nhds
lemma Probe.core_limit {F : Point D.n Y → ℂ} {g : Y → ℂ} {K : B.Scalar} (hf : D.M.CoreValue bg (ξ B.b) F g)
    (he : F ∘ G.pointAt ξ τ =ᶠ[B.nearby] Complex.ofReal ∘ K) :
    B.Converges K (Complex.re ∘ g ∘ ξ) := by
  filter_upwards [h.interior_local,h.analytic.continuousAt.tendsto.eventually hf,
    Box.ordinary_near (he.filter_mono B.ranges_le_nearby)] with y hy ha he
  have hl : B.free ×ˢ 𝓝 y ≤ (B.free ×ˢ 𝓝 y).bind 𝓝 :=
    fun _ h => (eventually_bind.mp h).mono fun _ hx => hx.self_of_nhds
  exact Complex.continuous_re.continuousAt.tendsto.comp (((ha.2.2.comp hy).mono_left hl).congr' he)
theorem Probe.core_select {F : Point D.n (Y × ℂ) → ℂ} {g : Y × ℂ → ℂ} {u : B.X × B.Y → ℂ} {b : ℂ}
    (s : D.M.CoreSolution bg (ξ B.b) b F g) (hu : Tendsto u B.nearby (𝓝 b))
    (hz : ∀ᶠ w in B.nearby, F (append (G.pointAt ξ τ w,u w)) = 0) :
    s.value ∘ G.pointAt ξ τ =ᶠ[B.nearby] u := by
  filter_upwards [(h.interior.prodMk hu).eventually s.unique,hz] with x hx hz
  exact hx.mp hz
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.CoreProbe
section -- module Hilbert16.Flags.TotallyReal
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Complexify
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
public def project (p : ℂ →L[ℝ] ℝ) : ComplexSpace E →L[ℝ] E :=
  (realCoords E).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i => p.comp (ContinuousLinearMap.proj i))
@[simp] lemma project_re (y : E) : project E Complex.reCLM (incline E y) = y :=
  (realCoords E).symm_apply_apply y
@[simp] lemma project_im (y : E) : project E Complex.imCLM (incline E y) = 0 :=
  map_zero (realCoords E).symm
public def line (w : ComplexSpace E) (t : ℂ) :=
  incline E (project E Complex.reCLM w) + t • incline E (project E Complex.imCLM w)
lemma line_real (w : ComplexSpace E) (t : ℝ) :
    line E w t = incline E (project E Complex.reCLM w + t • project E Complex.imCLM w) := by
  rw [map_add,map_smul]; rfl
@[simp] lemma line_I (w : ComplexSpace E) : line E w Complex.I = w := by
  ext i
  simp [line,project,incline]
  rw [mul_comm,Complex.re_add_im]
variable {E}
theorem uniqueness {y : E} {F : ComplexSpace E → ℂ}
    (hf : AnalyticAt ℂ F (incline E y)) (he : F ∘ incline E =ᶠ[𝓝 y] 0) :
    F =ᶠ[𝓝 (incline E y)] 0 := by
  have hc : Continuous (uncurry (line E)) := by unfold uncurry line; fun_prop
  have hr : ∀ᶠ w in 𝓝 (incline E y), ∀ t ∈ closedBall (0:ℂ) 2, AnalyticAt ℂ F (line E w t) := by
    refine Transfer.CompactJet.uniform (closedBall (0:ℂ) 2) (fun t _ => ?_)
    have ht := (hc.tendsto (incline E y,t))
    simp only [uncurry,line,project_re,project_im,map_zero,smul_zero,add_zero] at ht
    exact ht.eventually hf.eventually_analyticAt
  have ht := (project E Complex.reCLM).continuous.tendsto (incline E y)
  rw [project_re] at ht
  filter_upwards [hr,ht.eventually (eventually_eventually_nhds.mpr he)] with w hw ht
  let g := F ∘ line E w
  have ha : AnalyticOnNhd ℂ g (closedBall 0 2) := fun _ hu =>
    (hw _ hu).comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  let P := fun t : ℝ => project E Complex.reCLM w + t • project E Complex.imCLM w
  have hh : Tendsto P (𝓝 0) (𝓝 (project E Complex.reCLM w)) := by
    have hp : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
    simpa [P] using hp.tendsto 0
  have hz : ∀ᶠ t : ℝ in 𝓝 0, g t = 0 := by
    filter_upwards [hh.eventually ht] with t ht
    rw [show g t = F (line E w t) from rfl,line_real]
    exact ht
  have hi : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.Eventually.mono self_mem_nhdsWithin (fun _ ht => Complex.ofReal_ne_zero.mpr ht)⟩
  have hv : ∃ᶠ t in 𝓝[≠] (0:ℂ), g t = 0 := hi.frequently ((hz.filter_mono nhdsWithin_le_nhds).frequently)
  have he := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_closedBall _ _).isPreconnected
    (mem_closedBall_self (by norm_num)) hv (show Complex.I ∈ closedBall 0 2 by simp)
  simpa [g] using he
end Hilbert16.Flags.Complexify
end
end -- module Hilbert16.Flags.TotallyReal
section -- module Hilbert16.Flags.BoundedRecovery
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {τ : B.X × B.Y → B.Y} {f : B.Scalar}
  {U : Tree D.n (ComplexSpace B.Y) (D.n+1)} {J : Set (ComplexSpace B.Y)}
  (p : G.Probe (incline B.Y) bg τ)
include p
theorem Probe.negative_vanish (hj : J ∈ 𝓝 (incline B.Y B.b)) (hc : IsPreconnected J)
    (hu : D.M.Certified bg J U le_rfl)
    (he : U.root ∘ G.pointAt (incline B.Y) τ =ᶠ[B.nearby] Complex.ofReal ∘ f)
    (hb : B.BoundedValues f) : U.Cleared J 0 := by
  by_cases hz : U.Null J
  · exact hz.cleared 0
  let K := incline B.Y ⁻¹' J
  have hk : K ∈ 𝓝 B.b := (incline B.Y).continuous.continuousAt.tendsto hj
  have hl : incline B.Y '' K ⊆ J := image_preimage_subset _ _
  have he' (v) (g : Bool → ComplexSpace B.Y → ℂ) (d) (hg : Tree.Lead J U v g d)
      (ha : ∀ σ,AnalyticOnNhd ℂ (g σ) J) : EqOn (g false) (g true) J := by
    have ht := p.diagonal_near hk (incline B.Y).continuous.continuousOn (hu.restrict hl)
      (hg.restrict hl) (fun σ => (ha σ).mono hl)
    have h₀ : (g false - g true) ∘ incline B.Y =ᶠ[𝓝 B.b] 0 :=
      ht.mono fun _ h => sub_eq_zero.mpr h
    have hd : AnalyticOnNhd ℂ (g false - g true) J := (ha false).sub (ha true)
    have hy := mem_of_mem_nhds hj
    exact fun _ hx => sub_eq_zero.mp
      (hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hy (uniqueness (hd _ hy) h₀) hx)
  obtain ⟨v,g,d,hg,ha,u,hu',hn⟩ := hu.legal.first hz he'
  have hc' := hg.cleared.mono hl
  obtain ⟨d',hd'⟩ := hc'.first
  rw [hg.at_order] at hd'
  have ht := p.normalized hk (incline B.Y).continuous.continuousOn (hu.restrict hl) he hd' (ha.mono hl)
  let c := fun y => (g (incline B.Y y)).re
  have h₀ := ha _ (mem_of_mem_nhds hj)
  have hne : ¬ c =ᶠ[𝓝 B.b] 0 := by
    intro he
    have h : g ∘ incline B.Y =ᶠ[𝓝 B.b] 0 := (he.and ht).mono fun _ h => Complex.ext h.1 h.2.1
    exact hn (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc (mem_of_mem_nhds hj) (uniqueness h₀ h) hu')
  have hac : AnalyticAt ℝ c B.b := (Complex.reCLM.analyticAt _).comp
    ((h₀.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _))
  have hv : B.Converges (G.W.normalize v f) c := by
    filter_upwards [ht] with y ht
    exact ht.2.mono_left (fun _ hj => (eventually_bind.mp hj).mono fun _ hx => hx.self_of_nhds)
  let H : G.W.First f := ⟨v,c,hac,hne,hv⟩
  exact hg.cleared.lower (H.nonneg hb)
theorem Probe.bounded_core (hf : f ∈ G.physical (incline B.Y) bg τ) (hb : B.BoundedValues f) :
    ∃ U : Tree D.n (ComplexSpace B.Y) (D.n+1), ∃ J ∈ 𝓝 (incline B.Y B.b),
      D.M.Certified bg J U le_rfl ∧ (∀ᶠ A in atTop, D.M.OuterAll A bg J U.root) ∧ U.Cleared J 0 ∧
      D.M.CoreValue bg (incline B.Y B.b) U.root U.centerValue ∧
      U.root ∘ G.pointAt (incline B.Y) τ =ᶠ[B.nearby] Complex.ofReal ∘ f := by
  obtain ⟨U,J,hj,hu,ha,he⟩ := p.realizes_outer hf
  obtain ⟨r,hr,hj⟩ := Metric.mem_nhds_iff.mp hj
  have hk := Metric.ball_mem_nhds (incline B.Y B.b) hr
  have ht := hu.restrict hj
  have ho : ∀ᶠ A in atTop,D.M.OuterAll A bg (Metric.ball (incline B.Y B.b) r) U.root := ha.mono fun _ h => h.restrict hj
  have hv := p.negative_vanish hk (convex_ball _ _).isPreconnected ht he hb
  refine ⟨U,_,hk,ht,ho,hv,?_,he⟩
  have h₀ : powerFn (Y := ComplexSpace B.Y) (0 : Exponent (D.n+1)) = 1 := map_one _
  simpa only [h₀,div_one,Tree.center_array] using ht.coreValue hv hk ho
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.BoundedRecovery
section -- module Hilbert16.Flags.CoreContact
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bh bg : Fin (n+1) → Y → ℂ} {y : Y}
lemma interiorFilter_change (he : ∀ᶠ u in 𝓝 y,∀ i,L.dep i → bh i u = bg i u) :
    L.interiorFilter bg y ≤ L.interiorFilter bh y := by
  rintro s ⟨J,hj,d,h⟩
  refine ⟨_,inter_mem hj he,d,?_⟩
  filter_upwards [h] with A h β m _ B U p T ord K hi
  refine h T ⟨hi.subset.trans inter_subset_left,hi.band,?_,hi.control⟩
  filter_upwards [hi.background,hi.band.mem] with w hw hm i ht
  exact ((hi.subset hm).2 i ht).trans (hw i ht)
lemma CoreValue.change {F : Point n Y → ℂ} {g : Y → ℂ} (h : L.CoreValue bh y F g)
    (he : ∀ᶠ u in 𝓝 y,∀ i,L.dep i → bh i u = bg i u) : L.CoreValue bg y F g := by
  filter_upwards [h,eventually_eventually_nhds.mpr he] with u h he
  have ht := interiorFilter_change he
  exact ⟨h.1,h.2.1.filter_mono ht,h.2.2.mono_left ht⟩
end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {A : B.Axis}
  {G : StateGraph D B} {H : StateGraph D A.rest}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {bh : Fin (D.n+1) → ComplexSpace A.E → ℂ}
  {u : A.rest.Scalar} {K : B.Scalar}
theorem Calculus.core_center (h : G.Calculus (incline B.Y) bg Prod.snd)
    (hK : K ∈ G.physical (incline B.Y) bg Prod.snd) (hc : A.RootGraph K u) (hw : A.Aligned G.W H.W u)
    (hv : H.Probe (incline A.E) bh Prod.snd)
    (hp : ∀ᶠ z in 𝓝 (incline A.E A.b,(A.t:ℂ)), ∀ i, D.M.dep i → bg i (A.complexRead z) = bh i z.1) :
    ∃ (U : Tree D.n (ComplexSpace B.Y) (D.n+1)) (J : Set (ComplexSpace B.Y)), J ∈ 𝓝 (incline B.Y B.b) ∧
      D.M.Certified bg J U le_rfl ∧ (∀ᶠ r in atTop, D.M.OuterAll r bg J U.root) ∧ U.Cleared J 0 ∧
      U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ K ∧
      ∃ s : D.M.CoreSolution bh (incline A.E A.b) (A.t:ℂ)
        (U.root ∘ Prod.map id A.complexRead) (U.centerValue ∘ A.complexRead),
        s.value ∘ H.pointAt (incline A.E) Prod.snd =ᶠ[A.rest.nearby] Complex.ofReal ∘ u := by
  let x := incline A.E A.b
  let y := incline B.Y B.b
  obtain ⟨U,J,hj,hU,ha,he,hf,hF⟩ := h.probe.bounded_core hK (Box.bounded_of_limit hc.base)
  have hr : A.complexRead (x,A.t) = y := A.complexBase_at
  have hz : U.centerValue y = 0 := by
    have : B.ranges.NeBot := B.hits.neBot
    have ht := ((hf.at_base.2.2.comp h.probe.interior).congr' hF).mono_left B.ranges_le_nearby
    exact tendsto_nhds_unique ht (Complex.continuous_ofReal.continuousAt.tendsto.comp hc.base)
  have hg := (Complex.reCLM.analyticAt _).comp
    ((hf.at_base.1.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _))
  obtain ⟨_,hd⟩ := hc.profile ((h.differentiated hK).limits hg (h.probe.core_limit hf hF))
  have hu : D.M.CoreValue (liftBG bh ℂ) (x,(A.t:ℂ))
      (U.root ∘ Prod.map id A.complexRead) (U.centerValue ∘ A.complexRead) := by
    change D.M.CoreValue bg y _ _ at hf
    rw [← hr] at hf
    exact (hf.map (A.analytic_complexRead _)).change hp
  let P := fun t : ℂ => U.centerValue (A.complexRead (x,t))
  have hP : AnalyticAt ℂ P A.t := hu.at_base.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have heP : A.profile (Complex.re ∘ U.centerValue ∘ incline B.Y) = fun t : ℝ => (P t).re := by
    funext t; exact congrArg (Complex.re ∘ U.centerValue) (A.complexRead_eq _ _).symm
  change deriv (A.profile (Complex.re ∘ U.centerValue ∘ incline B.Y)) A.t ≠ 0 at hd
  rw [heP,hP.differentiableAt.hasDerivAt.real_of_complex.deriv] at hd
  have hn : deriv P A.t ≠ 0 := fun h => hd (congrArg Complex.re h)
  obtain ⟨s⟩ := hu.solve (by rw [comp_apply,hr,hz]) hn
  refine ⟨U,J,hj,hU,ha,he,hF,s,hv.core_select s (Complex.continuous_ofReal.continuousAt.tendsto.comp hc.near_limit) ?_⟩
  filter_upwards [eventually_all.mpr hw,hc.nearby.eventually hF,hc.zero] with w hw hF hz
  have he : G.pointAt (incline B.Y) Prod.snd (A.plan u w) =
      Prod.map id A.complexRead (append (H.pointAt (incline A.E) Prod.snd w,(u w:ℂ))) :=
    Prod.ext (funext fun j => congrArg Complex.ofReal (hw j.rev)) (A.complexRead_eq w.2 (u w)).symm
  exact (congrArg U.root he).symm.trans (hF.trans (congrArg Complex.ofReal hz))
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.CoreContact
section -- module Hilbert16.Flags.DevelopProbe
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Gluing
variable {α : Type} {β Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y (n+1)} {ord : β × ℂ → Y}
theorem Moving.Developed.null_origin [NormedSpace ℝ Y] (hd : T.Developed ord D)
    (hf : T.Expands (T.bands ord J D))
    (hi : T.Inputs bg J K ord) (hn : D.Null J)
    (hs : ∀ᶠ x in m, T.stage 0 x ≤ 0) :
    ∀ᶠ x in m, T.eval ord D.root (x,0) = 0 := by
  let R := T.bands ord J D
  have he := (T.match_bands D J ord).root
  have hr := Moving.NearRow.whole hd.fits.1
  have ha : ∀ᶠ x in T.points 0 (T.zone (Fin.last n)), AnalyticAt ℂ (fun z => T.eval ord D.root (x.1,z)) x.2 := by
    have hh := eventually_all.mpr fun j => (T.Z_hol (Fin.le_last j) 0).filter_mono (T.sectors 0 _)
    filter_upwards [hd.hol,hh,(hi.band.higher (Fin.zero_le (Fin.last n))).hol] with x hx hz ho
    exact hx.comp_of_eq ((AnalyticAt.pi hz).prod ho) rfl
  rw [← he] at hr ha ⊢
  filter_upwards [hf,hr.fixed,T.fixed ha,T.every.mp ha,hs] with x he hr ha ha' hs
  have hz : AnalyticOnNhd ℝ (fun t : ℝ => (R x).band [] t) (Ici 0) := by
    intro u hu
    have ht := hs.trans hu
    have h := ha' (u:ℂ) ((T.D x).ray_zone _ ((T.back 0 _).le.trans ht)) ht
    exact (h.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt u)
  let P := T.D x
  obtain ⟨S,X,hS,hhol,hq,hp,hu,hX,hfront,hin⟩ := P.root_setting ha hr.growth
  let H := P.root (R x) trivial (TestPath.Regular.of_hol ha hr.growth)
  have h₀ : (P.chart (R x)).ZeroAt H := Tree.null_bands hn (fun z => T.point ord (x,z))
  have h₁ := (P.chart (R x)).root_zero he.allOrders h₀ S hhol hq hp
    (hu.mono fun _ hu => ⟨congrFun hS _,hu.2.trans (le_add_of_nonneg_right zero_le_one)⟩) hX hfront hin
  have h₂ : ∀ᶠ u : ℝ in atTop, (R x).band [] u = 0 :=
    hu.mono fun _ hu => (congrFun hS _).symm.trans (h₁ hu.1)
  exact Continuation.zero_on_interval isPreconnected_Ici (eventually_ge_atTop 0) hz h₂ (mem_Ici.mpr le_rfl)
end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α X Y : Type} (C : System α) [TopologicalSpace X] [LocallyCompactSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {ξ : X → Y} {bg : Fin (C.n+1) → Y → ℂ}
  {z : C.box.Y} {y : X} {J : Set X} (hj : J ∈ 𝓝 y) (hc : ContinuousOn ξ J)
include hj hc
variable {D : Tree C.n Y (C.n+1)} (hd : C.M.Development bg (ξ '' J) D)
include hd
theorem pinned_developed_null (hn : D.Null (ξ '' J)) :
    ∀ᶠ w in C.pinned ξ bg z y, D.root (C.sensed ξ w) = 0 := by
  rw [pinned_eq,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨k,hk⟩ := hd.tests
  obtain ⟨A,hf,B,T,K,hi,_,heq,hs,_⟩ := (hk.and (C.pin_probe hj hc m hm k)).exists
  have hs' : ∀ w, (T.delay k).stage 0 w ≤ 0 := by simpa only [T.delay_stage,add_zero] using hs
  apply le_principal_iff.mpr
  filter_upwards [heq,(hf T hi).null_origin (NearAll.expands hf.near hd.legal (hi.delay k)) (hi.delay k) hn (Eventually.of_forall hs')] with w heq ha
  exact (congrArg D.root heq).symm.trans ha
theorem pinned_developed_diagonal {e : Exponent (C.n+1)} {f : Bool → Y → ℂ} {d : ℕ}
    (hf : Tree.Lead (ξ '' J) D e f d) (ha : ∀ σ,ContinuousAt (f σ) (ξ y)) :
    ∀ᶠ _ in C.pinned ξ bg z y, f false (ξ y) = f true (ξ y) := by
  rw [pinned_eq,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨k,hk⟩ := hd.tests
  obtain ⟨A,hf',B,V,K,hi,ht,heq,hs,hc⟩ := (hk.and (C.pin_probe hj hc m hm (k+d))).exists
  let T := V.delay k
  have hs' : ∀ w, T.stage d w ≤ 0 := by simpa only [T,V.delay_stage] using hs
  have hR := (T.match_bands D (ξ '' J) (C.pinOrd ξ)).root
  have hl := (hf' V hi).fits.lateral_leaf hd.legal hi.subset (hi.delay k).band
    (ht.mono_left (V.delay_le _ _ _)) ha hf
  have hr := Moving.NearRow.whole (hf' V hi).fits.1
  rw [← hR] at hr
  obtain ⟨he,_⟩ := hl.limit (NearAll.expands hf'.near hd.legal (hi.delay k)) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) (Eventually.of_forall hs')
  exact le_principal_iff.mpr (Eventually.of_forall fun _ => he.symm)
theorem pinned_developed_first {e : Exponent (C.n+1)} {f : Y → ℂ} {d : ℕ}
    (hf : Tree.First (ξ '' J) D e f d) (ha : ContinuousAt f (ξ y)) :
    Tendsto (fun w => D.root (C.sensed ξ w) / C.W.monomial e w.1)
      (C.pinned ξ bg z y) (𝓝 (f (ξ y))) := by
  rw [pinned_eq,tendsto_map'_iff,Tendsto,map_le_iff_le_comap,le_iff_ultrafilter]
  intro m hm
  rw [← map_le_iff_le_comap]
  obtain ⟨k,hk⟩ := hd.tests
  obtain ⟨A,hf',B,V,K,hi,ht,heq,hs,hc⟩ := (hk.and (C.pin_probe hj hc m hm (k+d))).exists
  let T := V.delay k
  have hs' : ∀ w, T.stage d w ≤ 0 := by simpa only [T,V.delay_stage] using hs
  let R := T.bands (C.pinOrd ξ) (ξ '' J) D
  have hR := (T.match_bands D (ξ '' J) (C.pinOrd ξ)).root
  have hv : ∀ σ, T.Lateral (f ∘ C.pinOrd ξ) σ (f (ξ y)) := by
    intro σ
    filter_upwards [Moving.tiny] with ε hε
    exact (ha.tendsto.comp ht).mono_left ((inf_le_left.trans (T.collar_zone 0 0 hε)).trans (V.delay_le _ _ _))
  have hl := (hf' V hi).fits.leaf hd.legal hi.subset (hi.delay k).band hv hf
  have hr := Moving.NearRow.whole (hf' V hi).fits.1
  rw [← hR] at hr
  obtain ⟨_,hu⟩ := hl.limit (NearAll.expands hf'.near hd.legal (hi.delay k)) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) (Eventually.of_forall hs')
  refine hu.congr' ?_
  filter_upwards [heq,hc] with w heq hc
  have hv : (R w).band [] 0 = D.root (C.sensed ξ (w.1.2,w.2)) :=
    (congrFun hR (w,0)).trans (congrArg D.root heq)
  change T.factors (Moving.coefficients e) _ (w,((0:ℝ):ℂ)) * (R w).band [] _ = _
  rw [T.factors_match _ _ ((T.back _ _).le.trans (hs' w)) hc,Complex.ofReal_zero,hv]
  exact (div_eq_inv_mul _ _).symm
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Flags.DevelopProbe
section -- module Hilbert16.Flags.Presented
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y : Type} {B : Box} {D : System α} (G : StateGraph D B)
  (ξ : B.Y → Y) (bg : Fin (D.n+1) → Y → ℂ) (τ : B.X × B.Y → B.Y)
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {f g : B.Scalar}
public def Presented (f : B.Scalar) := ∃ (U : Tree D.n Y (D.n+1)) (J : Set Y), J ∈ 𝓝 (ξ B.b) ∧
  D.M.Development bg J U ∧
    ∀ᶠ w in B.nearby, U.root (G.pointAt ξ τ w) = f w
lemma presented_atom (e : Exponent (D.n+1)) {a : Y → ℂ} (ha : AnalyticAt ℂ a (ξ B.b))
    (he : ∀ᶠ w in B.nearby, a (ξ (τ w)) = f w) : G.Presented ξ bg τ (G.W.monomial e * f) := by
  have hu : AnalyticOnNhd ℂ a {y | AnalyticAt ℂ a y} := fun _ h => h
  refine ⟨Tree.atom le_rfl e a,_,ha.eventually_analyticAt,Development.atom _ hu,?_⟩
  filter_upwards [he] with w he
  rw [Tree.atom_root,Tree.atomFn,point_character,Pi.mul_apply,Complex.ofReal_mul]
  exact congrArg (_ * ·) he
lemma presented_const (c : ℝ) : G.Presented ξ bg τ (fun _ => c) := by
  have hh := G.presented_atom ξ bg τ 0 (a := fun _ => (c:ℂ)) (f := fun _ => c) analyticAt_const
    (Eventually.of_forall fun _ => rfl)
  rwa [Scales.one,one_mul] at hh
lemma presented_monomial (e : Exponent (D.n+1)) : G.Presented ξ bg τ (G.W.monomial e) := by
  have hh := G.presented_atom ξ bg τ e (a := fun _ => 1) (f := 1) analyticAt_const (Eventually.of_forall fun _ => rfl)
  rwa [mul_one] at hh
variable {G ξ bg τ}
namespace Presented
variable (hf : G.Presented ξ bg τ f)
include hf
omit [IsScalarTower ℝ ℂ Y] in
lemma congr (he : f =ᶠ[B.nearby] g) : G.Presented ξ bg τ g := by
  obtain ⟨D,J,hj,hd,hf⟩ := hf
  exact ⟨D,J,hj,hd,(hf.and he).mono fun _ h => h.1.trans (congrArg Complex.ofReal h.2)⟩
omit [IsScalarTower ℝ ℂ Y] in
lemma add (hg : G.Presented ξ bg τ g) : G.Presented ξ bg τ (f+g) := by
  obtain ⟨U,J,hj,hd,hf⟩ := hf
  obtain ⟨V,K,hk,he,hg⟩ := hg
  refine ⟨U.plus V,J∩K,inter_mem hj hk,(hd.restrict inter_subset_left).plus (he.restrict inter_subset_right),?_⟩
  filter_upwards [hf,hg] with w hf hg
  simp [hf,hg]
omit [IsScalarTower ℝ ℂ Y] in
lemma mul (hg : G.Presented ξ bg τ g) : G.Presented ξ bg τ (f*g) := by
  obtain ⟨U,J,hj,hd,hf⟩ := hf
  obtain ⟨V,K,hk,he,hg⟩ := hg
  refine ⟨U.product V,J∩K,inter_mem hj hk,(hd.restrict inter_subset_left).product (he.restrict inter_subset_right),?_⟩
  filter_upwards [hf,hg] with w hf hg
  simp [hf,hg]
lemma neg : G.Presented ξ bg τ (-f) :=
  ((G.presented_const ξ bg τ (-1)).mul hf).congr (.of_forall fun _ => neg_one_mul _)
lemma normalize (e : Exponent (D.n+1)) : G.Presented ξ bg τ (G.W.normalize e f) := by
  refine (hf.mul (G.presented_monomial ξ bg τ (-e))).congr (.of_forall fun w => ?_)
  change f w * G.W.monomial (-e) w = f w / G.W.monomial e w
  rw [eq_div_iff (G.W.pos _ _).ne',mul_assoc,← Pi.mul_apply,← Scales.add,neg_add_cancel,Scales.one,Pi.one_apply,mul_one]
end Presented
variable [CompleteSpace Y] (h : G.Probe ξ bg τ)
include h
section
variable {J : Set B.Y} {U : Tree D.n Y (D.n+1)} {f : B.Scalar}
  (hj : J ∈ 𝓝 B.b) (hc : ContinuousOn ξ J) (hd : D.M.Development bg (ξ '' J) U)
  (hv : ∀ᶠ w in B.nearby, U.root (G.pointAt ξ τ w) = f w)
include hj hc hd hv
omit hv [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
theorem Probe.developed_diagonal_near
    {v : Exponent (D.n+1)} {g : Bool → Y → ℂ} {d : ℕ}
    (hf : Tree.Lead (ξ '' J) U v g d) (ha : ∀ σ,AnalyticOnNhd ℂ (g σ) (ξ '' J)) :
    g false ∘ ξ =ᶠ[𝓝 B.b] g true ∘ ξ := by
  filter_upwards [eventually_eventually_nhds.mpr hj,h.local_pin] with y hj hp
  let k := (B.free ×ˢ 𝓝 y).bind 𝓝
  have hl : B.free ×ˢ 𝓝 y ≤ k := fun _ h => (eventually_bind.mp h).mono fun _ hx => hx.self_of_nhds
  have : k.NeBot := ((B.hx.prodMk (tendsto_const_nhds (x := y))).mono_right hl).neBot
  have he : ∀ᶠ _ in k, g false (ξ y) = g true (ξ y) :=
    hp (fun z => D.pinned_developed_diagonal (z := z) hj hc hd hf
      (fun σ => (ha σ _ (mem_image_of_mem _ (mem_of_mem_nhds hj))).continuousAt))
  exact he.exists.choose_spec
omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
theorem Probe.developed_null_local (hn : U.Null (ξ '' J)) :
    f =ᶠ[B.nearby] 0 := by
  have he := h.local_pin.self_of_nhds (fun z => D.pinned_developed_null (z := z) hj hc hd hn)
  filter_upwards [hv,he] with p hp he
  exact Complex.ofReal_eq_zero.mp (hp.symm.trans he)
omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
theorem Probe.developed_normalized {v : Exponent (D.n+1)} {g : Y → ℂ} {d : ℕ}
    (hf : Tree.First (ξ '' J) U v g d) (ha : AnalyticOnNhd ℂ g (ξ '' J)) :
    ∀ᶠ y in 𝓝 B.b, (g (ξ y)).im = 0 ∧
      Tendsto (G.W.normalize v f) ((B.free ×ˢ 𝓝 y).bind 𝓝) (𝓝 (g (ξ y)).re) := by
  filter_upwards [eventually_eventually_nhds.mpr hj,h.local_pin,Box.ordinary_near (eventually_bind.mp hv)] with y hj hp he
  let k := (B.free ×ˢ 𝓝 y).bind 𝓝
  have ht : Tendsto (fun w => U.root (G.pointAt ξ τ w) / G.W.monomial v w) k (𝓝 (g (ξ y))) := by
    rw [G.mono]
    intro s hs
    exact hp (fun z => (D.pinned_developed_first (z := z) hj hc hd hf
      (ha _ (mem_image_of_mem _ (mem_of_mem_nhds hj))).continuousAt).eventually hs)
  have hu : Tendsto (fun w => (G.W.normalize v f w : ℂ)) k (𝓝 (g (ξ y))) := by
    refine ht.congr' ?_
    filter_upwards [eventually_bind.mpr he] with w hw
    rw [hw,Scales.normalize,Pi.div_apply,Complex.ofReal_div]
  have hl : B.free ×ˢ 𝓝 y ≤ k := fun _ h => (eventually_bind.mp h).mono fun _ hx => hx.self_of_nhds
  have : k.NeBot := ((B.hx.prodMk (tendsto_const_nhds (x := y))).mono_right hl).neBot
  exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hu) tendsto_const_nhds,
    Complex.continuous_re.continuousAt.tendsto.comp hu⟩
end
theorem Probe.presented_order (hf : G.Presented ξ bg τ f) : f =ᶠ[B.nearby] 0 ∨ Nonempty (G.W.First f) := by
  obtain ⟨U,J,hj,hd,hv⟩ := hf
  have ht := h.analytic.eventually_analyticAt.and (h.analytic.continuousAt.tendsto.eventually hj)
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp ht
  let K := Metric.ball B.b r
  have he : ξ '' K ⊆ J := image_subset_iff.mpr fun _ hx => (hu hx).2
  have ha : AnalyticOnNhd ℝ ξ K := fun _ hx => (hu hx).1
  have hk : K ∈ 𝓝 B.b := Metric.ball_mem_nhds _ hr
  have hl := hd.restrict he
  by_cases hn : U.Null (ξ '' K)
  · exact .inl (h.developed_null_local hk ha.continuousOn hl hv hn)
  have he' (v) (g : Bool → Y → ℂ) (d) (hg : Tree.Lead (ξ '' K) U v g d)
      (hj : ∀ σ,AnalyticOnNhd ℂ (g σ) (ξ '' K)) : EqOn (g false) (g true) (ξ '' K) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Read.analytic_slice ha (hj false)).eqOn_of_preconnected_of_eventuallyEq
      (Read.analytic_slice ha (hj true)) (convex_ball _ _).isPreconnected (mem_of_mem_nhds hk)
      (h.developed_diagonal_near hk ha.continuousOn hl hg hj) hx
  obtain ⟨v,g,d,hf,hg,_,⟨a,hk',rfl⟩,hne⟩ := hl.legal.first hn he'
  have ht := h.developed_normalized hk ha.continuousOn hl hv hf hg
  have hj := Read.analytic_slice ha hg
  let c := fun y => (g (ξ y)).re
  have hne' : ¬ c =ᶠ[𝓝 B.b] 0 := by
    intro hz
    have he : g ∘ ξ =ᶠ[𝓝 B.b] 0 := (hz.and ht).mono fun _ h => Complex.ext h.1 h.2.1
    exact hne (hj.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected (mem_of_mem_nhds hk) he hk')
  refine .inr ⟨⟨v,c,(Complex.reCLM.analyticAt _).comp (hj _ (mem_of_mem_nhds hk)),hne',?_⟩⟩
  filter_upwards [ht] with y ht
  exact ht.2.mono_left (fun _ hj => (eventually_bind.mp hj).mono fun _ hx => hx.self_of_nhds)
end Hilbert16.Insertion.StateGraph
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {τ : B.X × B.Y → B.Y} {f : B.Scalar}
  {U : Tree D.n (ComplexSpace B.Y) (D.n+1)} {J : Set (ComplexSpace B.Y)}
  (p : G.Probe (incline B.Y) bg τ)
include p
theorem Probe.negative_development (hj : J ∈ 𝓝 (incline B.Y B.b)) (hc : IsPreconnected J)
    (hu : D.M.Development bg J U)
    (he : U.root ∘ G.pointAt (incline B.Y) τ =ᶠ[B.nearby] Complex.ofReal ∘ f)
    (hb : B.BoundedValues f) : U.Cleared J 0 := by
  by_cases hz : U.Null J
  · exact hz.cleared 0
  let K := incline B.Y ⁻¹' J
  have hk : K ∈ 𝓝 B.b := (incline B.Y).continuous.continuousAt.tendsto hj
  have hl : incline B.Y '' K ⊆ J := image_preimage_subset _ _
  have he' (v) (g : Bool → ComplexSpace B.Y → ℂ) (d) (hg : Tree.Lead J U v g d)
      (ha : ∀ σ,AnalyticOnNhd ℂ (g σ) J) : EqOn (g false) (g true) J := by
    have ht := p.developed_diagonal_near hk (incline B.Y).continuous.continuousOn (hu.restrict hl)
      (hg.restrict hl) (fun σ => (ha σ).mono hl)
    have h₀ : (g false - g true) ∘ incline B.Y =ᶠ[𝓝 B.b] 0 :=
      ht.mono fun _ h => sub_eq_zero.mpr h
    have hd : AnalyticOnNhd ℂ (g false - g true) J := (ha false).sub (ha true)
    have hy := mem_of_mem_nhds hj
    exact fun _ hx => sub_eq_zero.mp
      (hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hy (uniqueness (hd _ hy) h₀) hx)
  obtain ⟨v,g,d,hg,ha,u,hu',hn⟩ := hu.legal.first hz he'
  have hc' := hg.cleared.mono hl
  obtain ⟨d',hd'⟩ := hc'.first
  rw [hg.at_order] at hd'
  have ht := p.developed_normalized hk (incline B.Y).continuous.continuousOn (hu.restrict hl) he hd' (ha.mono hl)
  let c := fun y => (g (incline B.Y y)).re
  have h₀ := ha _ (mem_of_mem_nhds hj)
  have hne : ¬ c =ᶠ[𝓝 B.b] 0 := by
    intro he
    have h : g ∘ incline B.Y =ᶠ[𝓝 B.b] 0 := (he.and ht).mono fun _ h => Complex.ext h.1 h.2.1
    exact hn (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc (mem_of_mem_nhds hj) (uniqueness h₀ h) hu')
  have hac : AnalyticAt ℝ c B.b := (Complex.reCLM.analyticAt _).comp
    ((h₀.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _))
  have hv : B.Converges (G.W.normalize v f) c := by
    filter_upwards [ht] with y ht
    exact ht.2.mono_left (fun _ hj => (eventually_bind.mp hj).mono fun _ hx => hx.self_of_nhds)
  let H : G.W.First f := ⟨v,c,hac,hne,hv⟩
  exact hg.cleared.lower (H.nonneg hb)
theorem Probe.bounded_trim (hf : G.Presented (incline B.Y) bg τ f) (hb : B.BoundedValues f) :
    ∃ U, D.M.LocalResolved bg (incline B.Y B.b) U ∧
      U.root ∘ G.pointAt (incline B.Y) τ =ᶠ[B.nearby] Complex.ofReal ∘ f := by
  obtain ⟨U,J,hj,hu,he⟩ := hf
  obtain ⟨r,hr,hj⟩ := Metric.mem_nhds_iff.mp hj
  have hk := Metric.ball_mem_nhds (incline B.Y B.b) hr
  have ht := hu.restrict hj
  have hv := p.negative_development hk (convex_ball _ _).isPreconnected ht he hb
  classical
  let a := incline B.Y B.b
  let K := Metric.ball a r
  let g := fun y : ComplexSpace B.Y => if y ∈ K then y else a
  have hK (y) (hy : y ∈ K) : g y = y := if_pos hy
  have hg (y) : g y ∈ K := by
    by_cases hy : y ∈ K
    · rwa [hK y hy]
    rw [show g y = a from if_neg hy]; exact Metric.mem_ball_self hr
  have ha : AnalyticOnNhd ℂ g K := fun y hy =>
    analyticAt_id.congr ((Metric.isOpen_ball.eventually_mem hy).mono fun x hx => (hK x hx).symm)
  have hu := (ht.trim hv).mapOrd ha (fun x _ => hg x)
  have hu' : D.M.Development bg K (U.trim.mapOrd g) :=
    hu.change (fun x hx i _ => congrArg (bg i) (hK x hx))
  refine ⟨U.trim.mapOrd g,⟨_,hk,hu',hv.trim_clean hg⟩,?_⟩
  rw [Tree.mapOrd_root,Tree.trim_root]
  have hp := ((incline B.Y).continuous.continuousAt.tendsto.comp p.limit.self_of_nhds).eventually hk
  filter_upwards [hp,he] with w hw he
  have hh : Prod.map id g (G.pointAt (incline B.Y) τ w) = G.pointAt (incline B.Y) τ w :=
    Prod.ext rfl (hK _ hw)
  exact (congrArg U.root hh).trans he
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Presented
section -- module Hilbert16.Flags.SignedChange
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg bh : Fin (n+1) → Y → ℂ} {J K : Set Y} {y : Y}
variable [NormedSpace ℝ Y] {D : Tree n Y (n+1)}
public def LocalSigned (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : Y) (D : Tree n Y (n+1)) :=
  ∃ J ∈ 𝓝 y, L.Development bg J D
lemma LocalResolved.signed (h : L.LocalResolved bg y D) : L.LocalSigned bg y D :=
  ⟨_,h.choose_spec.1,h.choose_spec.2.signed⟩
lemma LocalSigned.change (hd : L.LocalSigned bg y D) (he : ∀ᶠ u in 𝓝 y, ∀ i, L.dep i → bg i u = bh i u) :
    L.LocalSigned bh y D := by
  obtain ⟨J,hj,hd⟩ := hd
  exact ⟨_,inter_mem hj he,(hd.restrict inter_subset_left).change (fun _ hx => hx.2)⟩
lemma LocalResolved.change (hd : L.LocalResolved bg y D) (he : ∀ᶠ u in 𝓝 y, ∀ i, L.dep i → bg i u = bh i u) :
    L.LocalResolved bh y D := by
  obtain ⟨J,hj,hh⟩ := hd.signed.change he
  exact ⟨J,hj,hh,hd.clean⟩
variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] {g : X → Y} {x : X}
theorem LocalSigned.mapOrd (h : L.LocalSigned bg (g x) D) (hg : AnalyticAt ℂ g x) :
    L.LocalSigned (fun i => bg i ∘ g) x (D.mapOrd g) :=
  ⟨_,hg.eventually_analyticAt.and (hg.continuousAt.tendsto.eventually h.choose_spec.1),
    h.choose_spec.2.mapOrd (fun _ hx => hx.1) (fun _ hx => hx.2)⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SignedChange
section -- module Hilbert16.Flags.SignedContour
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : ℂ} {D H : Tree n (Y × ℂ) (n+1)}
omit [CompleteSpace Y] [LocallyCompactSpace Y] in
lemma Development.division {J : Set Y} {D E : Tree n Y (n+1)} (hd : L.Development bg J D)
    (he : L.Resolved bg J E) (hj : IsCompact J) (hn : ∀ y ∈ J, E.centerValue y ≠ 0) :
    ∃ H, L.Development bg J H ∧ H.root = D.root/E.root := by
  let A : Tree n Y (n+1) := Tree.atom le_rfl 0 (fun _ => 1)
  have hA : L.Resolved bg J A := Resolved.atom le_rfl (fun _ _ => analyticAt_const)
  obtain ⟨V,hv,hu,_⟩ := hA.division he hj hn
  refine ⟨D.product V,hd.product hv.signed,?_⟩
  rw [Tree.product_root,hu]
  funext x
  simp [A,Tree.atom_root,Tree.atomFn,div_eq_mul_inv]
omit [CompleteSpace Y] in
lemma LocalSigned.division {D E : Tree n Y (n+1)} (hd : L.LocalSigned bg y D)
    (he : L.LocalResolved bg y E) (hn : E.centerValue y ≠ 0) :
    ∃ H, L.LocalSigned bg y H ∧ H.root = D.root/E.root := by
  let J := {t | t ∈ hd.choose ∧ t ∈ he.choose ∧ E.centerValue t ≠ 0}
  have hj : J ∈ 𝓝 y := inter_mem hd.choose_spec.1 (inter_mem he.choose_spec.1 (he.analytic_center.continuousAt.eventually_ne hn))
  obtain ⟨V,hv,hc,hs⟩ := compact_refine hj
  obtain ⟨H,hH,hh⟩ := Development.division (hd.choose_spec.2.restrict (K := V) (fun _ hx => (hs hx).1))
    (he.choose_spec.2.restrict (fun _ hx => (hs hx).2.1)) hc (fun _ hx => (hs hx).2.2)
  exact ⟨H,⟨V,hv,hH⟩,hh⟩
lemma Development.averageDivision {r : ℝ} (hr : 0 < r) {J : Set (Y × ℂ)} (hj : ∀ t ∈ sphere b r, J ∈ 𝓝 (y,t))
    (hd : L.Resolved (liftBG bg ℂ) J D) (hh : L.Development (liftBG bg ℂ) J H)
    (hn : ∀ t ∈ sphere b r, D.centerValue (y,t) ≠ 0) :
    ∃ G, L.LocalSigned bg y G ∧
      (∀ u, G.root u = mean (contour b hr.le) (fun t => fiber H u t / fiber D u t)) := by
  let S := sphere b r
  let W := {u | ∀ t ∈ S, (u,t) ∈ J ∧ D.centerValue (u,t) ≠ 0}
  have hw : W ∈ 𝓝 y := uniform S (P := fun u t => (u,t) ∈ J ∧ D.centerValue (u,t) ≠ 0)
    fun t ht => Filter.Eventually.and (hj _ ht)
      ((hd.analytic_center _ (mem_of_mem_nhds (hj _ ht))).continuousAt.eventually_ne (hn _ ht))
  obtain ⟨V,hv,hV,hW⟩ := compact_refine hw
  have hk : V ×ˢ S ⊆ J := fun _ h => (hW h.1 _ h.2).1
  obtain ⟨G,hg,he⟩ := (hh.restrict hk).division (hd.restrict hk) (hV.prod (isCompact_sphere _ _)) (fun _ h => (hW h.1 _ h.2).2)
  have : Nonempty S := ⟨⟨_,circleMap_mem_sphere b hr.le 0⟩⟩
  refine ⟨G.average (contour b hr.le),⟨V,hv,hg.average _⟩,?_⟩
  intro u; rw [Tree.average_root,he]; rfl
variable (v : L.CoreSolution bg y b D.root D.centerValue) (hd : L.LocalResolved (liftBG bg ℂ) (y,b) D)
include hd
theorem CoreSolution.evaluate_signed (hh : L.LocalSigned (liftBG bg ℂ) (y,b) H) :
    ∃ G, L.LocalSigned bg y G ∧
      G.root =ᶠ[L.interiorFilter bg y] (fun x => fiber H x (v.value x)) := by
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
  have hA : L.Resolved (liftBG bg ℂ) J A := Resolved.atom le_rfl (fun _ _ => analyticAt_const)
  have ha (x) : fiber A x = fun _ => 1 := by
    funext t; simp [fiber,A,Tree.atom_root,Tree.atomFn]
  have hb (u) : baseFiber A u = fun _ => 1 := by funext t; simp [baseFiber,A,Tree.center_atom]
  obtain ⟨P,hP,hp⟩ := Development.averageDivision hr hc hD hH hn
  obtain ⟨Q,hQ,hq,hq'⟩ := Resolved.averageDivision hr hc hD hA hn
  have hq₀ : Q.centerValue y ≠ 0 := by
    rw [hq',hb,ht.self_of_nhds.mean (H := fun _ => 1) (fun _ _ => analyticAt_const)]
    exact div_ne_zero one_ne_zero ht.self_of_nhds.simple
  obtain ⟨G,hg,he⟩ := hP.division hQ hq₀
  refine ⟨G,hg,?_⟩
  filter_upwards [hs,compact_interior (fun t ht => hH.interior_hol (hj t ht))] with w hs hh
  rw [he,Pi.div_apply,hp,hq,ha]
  apply hs.read
  intro t ht
  have hw : AnalyticAt ℂ (fun t => append (w,t)) t := by
    have h₁ : AnalyticAt ℂ (fun _ : ℂ => w.1) t := analyticAt_const
    have h₂ : AnalyticAt ℂ (fun _ : ℂ => w.2) t := analyticAt_const
    exact h₁.prod (h₂.prod analyticAt_id)
  exact (hh t ht).comp_of_eq hw rfl
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SignedContour
section -- module Hilbert16.Flags.Projected
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {A : B.Axis}
  {G : StateGraph D B} {H : StateGraph D A.rest}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {bh : Fin (D.n+1) → ComplexSpace A.E → ℂ}
  {u : A.rest.Scalar} {K : B.Scalar}
theorem Probe.presented_center (h : G.Probe (incline B.Y) bg Prod.snd)
    (hK : G.Presented (incline B.Y) bg Prod.snd K) (hdK : G.W.Differentiated K) (hc : A.RootGraph K u) (hw : A.Aligned G.W H.W u)
    (hv : H.Probe (incline A.E) bh Prod.snd)
    (hp : ∀ᶠ z in 𝓝 (incline A.E A.b,(A.t:ℂ)), ∀ i, D.M.dep i → bg i (A.complexRead z) = bh i z.1) :
    ∃ (V : Tree D.n (ComplexSpace A.E × ℂ) (D.n+1)), D.M.LocalResolved (liftBG bh ℂ) (incline A.E A.b,(A.t:ℂ)) V ∧
      ∃ s : D.M.CoreSolution bh (incline A.E A.b) (A.t:ℂ) V.root V.centerValue,
        s.value ∘ H.pointAt (incline A.E) Prod.snd =ᶠ[A.rest.nearby] Complex.ofReal ∘ u := by
  let x := incline A.E A.b
  let y := incline B.Y B.b
  obtain ⟨U,hU,hF⟩ := h.bounded_trim hK (Box.bounded_of_limit hc.base)
  have hf := hU.core
  have hr : A.complexRead (x,A.t) = y := A.complexBase_at
  have hz : U.centerValue y = 0 := by
    have : B.ranges.NeBot := B.hits.neBot
    have ht := ((hf.at_base.2.2.comp h.interior).congr' hF).mono_left B.ranges_le_nearby
    exact tendsto_nhds_unique ht (Complex.continuous_ofReal.continuousAt.tendsto.comp hc.base)
  have hg := (Complex.reCLM.analyticAt _).comp
    ((hf.at_base.1.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _))
  obtain ⟨_,hd⟩ := hc.profile (hdK.limits hg (h.core_limit hf hF))
  have hu : D.M.CoreValue (liftBG bh ℂ) (x,(A.t:ℂ))
      (U.root ∘ Prod.map id A.complexRead) (U.centerValue ∘ A.complexRead) := by
    change D.M.CoreValue bg y _ _ at hf
    rw [← hr] at hf
    exact (hf.map (A.analytic_complexRead _)).change hp
  let P := fun t : ℂ => U.centerValue (A.complexRead (x,t))
  have hP : AnalyticAt ℂ P A.t := hu.at_base.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have heP : A.profile (Complex.re ∘ U.centerValue ∘ incline B.Y) = fun t : ℝ => (P t).re := by
    funext t; exact congrArg (Complex.re ∘ U.centerValue) (A.complexRead_eq _ _).symm
  change deriv (A.profile (Complex.re ∘ U.centerValue ∘ incline B.Y)) A.t ≠ 0 at hd
  rw [heP,hP.differentiableAt.hasDerivAt.real_of_complex.deriv] at hd
  have hn : deriv P A.t ≠ 0 := fun h => hd (congrArg Complex.re h)
  obtain ⟨s⟩ := hu.solve (by rw [comp_apply,hr,hz]) hn
  let V := U.mapOrd A.complexRead
  have hV : D.M.LocalResolved (liftBG bh ℂ) (x,(A.t:ℂ)) V := by
    change D.M.LocalResolved bg y U at hU
    rw [← hr] at hU
    exact (hU.mapOrd (A.analytic_complexRead _)).change hp
  refine ⟨V,hV,?_⟩
  dsimp only [V]
  rw [Tree.mapOrd_root,Tree.mapOrd_center]
  refine ⟨s,hv.core_select s (Complex.continuous_ofReal.continuousAt.tendsto.comp hc.near_limit) ?_⟩
  filter_upwards [eventually_all.mpr hw,hc.nearby.eventually hF,hc.zero] with w hw hF hz
  have he : G.pointAt (incline B.Y) Prod.snd (A.plan u w) =
      Prod.map id A.complexRead (append (H.pointAt (incline A.E) Prod.snd w,(u w:ℂ))) :=
    Prod.ext (funext fun j => congrArg Complex.ofReal (hw j.rev)) (A.complexRead_eq w.2 (u w)).symm
  exact (congrArg U.root he).symm.trans (hF.trans (congrArg Complex.ofReal hz))
theorem Probe.presented_pull (h : G.Probe (incline B.Y) bg Prod.snd)
    (hK : G.Presented (incline B.Y) bg Prod.snd K) (hdK : G.W.Differentiated K)
    (hc : A.RootGraph K u) (hw : A.Aligned G.W H.W u) (hv : H.Probe (incline A.E) bh Prod.snd)
    (hp : ∀ᶠ z in 𝓝 (incline A.E A.b,(A.t:ℂ)), ∀ i, D.M.dep i → bg i (A.complexRead z) = bh i z.1)
    {F : B.Scalar} (hf : G.Presented (incline B.Y) bg Prod.snd F) :
    H.Presented (incline A.E) bh Prod.snd (F ∘ A.plan u) := by
  obtain ⟨V,hV,s,hs⟩ := h.presented_center hK hdK hc hw hv hp
  obtain ⟨U,J,hj,hU,hF⟩ := hf
  have he : D.M.LocalSigned bg (A.complexRead (incline A.E A.b,(A.t:ℂ))) U := by
    have hr : A.complexRead (incline A.E A.b,(A.t:ℂ)) = incline B.Y B.b := A.complexBase_at
    rw [hr]
    exact ⟨J,hj,hU⟩
  have hU' : D.M.LocalSigned (liftBG bh ℂ) (incline A.E A.b,(A.t:ℂ)) (U.mapOrd A.complexRead) :=
    (he.mapOrd (A.analytic_complexRead _)).change hp
  obtain ⟨R,⟨W,hW,hR⟩,he⟩ := s.evaluate_signed hV hU'
  refine ⟨R,W,hW,hR,?_⟩
  filter_upwards [eventually_all.mpr hw,hc.nearby.eventually hF,hv.interior.eventually he,hs] with w hw hF he hs
  have ht : G.pointAt (incline B.Y) Prod.snd (A.plan u w) =
      Prod.map id A.complexRead (append (H.pointAt (incline A.E) Prod.snd w,(u w:ℂ))) :=
    Prod.ext (funext fun j => congrArg Complex.ofReal (hw j.rev)) (A.complexRead_eq w.2 (u w)).symm
  change s.value (H.pointAt (incline A.E) Prod.snd w) = (u w:ℂ) at hs
  rw [he,fiber,Tree.mapOrd_root,comp_apply,hs,← ht]
  exact hF
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Projected
section -- module Hilbert16.Flags.PresentedRing
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer Box.GermRing
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ)
public def presented : B.GermRing where
  ring :=
    { carrier := G.Presented (incline B.Y) bg Prod.snd
      zero_mem' := G.presented_const _ _ _ 0
      one_mem' := G.presented_const _ _ _ 1
      neg_mem' := Presented.neg
      add_mem' := Presented.add
      mul_mem' := Presented.mul }
  germ := Presented.congr
  constants := G.presented_const _ _ _
variable {G bg} (h : G.Probe (incline B.Y) bg Prod.snd) {f : B.Scalar}
include h
lemma Probe.bounded_limit (hf : f ∈ (G.presented bg).ring) (hb : B.BoundedValues f) :
    ∃ c, Tendsto f B.nearby (𝓝 c) := by
  obtain ⟨U,hu,he⟩ := h.bounded_trim hf hb
  exact ⟨_,Complex.continuous_re.continuousAt.tendsto.comp ((hu.core.at_base.2.2.comp h.interior).congr' he)⟩
lemma Probe.finite_value {c : ℝ} (hf : f ∈ (G.presented bg).ring) (ht : Tendsto f B.nearby (𝓝 c)) :
    ∃ U, D.M.LocalResolved bg (incline B.Y B.b) U ∧
      U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ f ∧ U.centerValue (incline B.Y B.b) = c := by
  obtain ⟨U,hu,he⟩ := h.bounded_trim hf (Box.bounded_of_limit (ht.mono_left B.ranges_le_nearby))
  have : B.nearby.NeBot := (B.hits.mono_right B.ranges_le_nearby).neBot
  exact ⟨U,hu,he,tendsto_nhds_unique ((hu.core.at_base.2.2.comp h.interior).congr' he)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)⟩
theorem Probe.operates : (G.presented bg).Operates := by
  classical
  intro I _ F b s hf ht hs
  choose U hu he hc using fun i => h.finite_value (hf i) (tendsto_pi_nhds.mp ht i)
  obtain ⟨V,hv,he'⟩ := Complexify.exists_local hs
  have hm : Tree.tipFeed U (incline B.Y B.b) = Complexify.lift b := by
    rw [Tree.center_feed]
    exact funext hc
  have hd := LocalResolved.operation hu (hm.symm ▸ hv)
  refine ⟨_,_,hd.choose_spec.1,hd.choose_spec.2.signed,?_⟩
  rw [Tree.operation_root]
  filter_upwards [eventually_all.mpr he,ht.eventually he'] with w hw hh
  exact (congrArg V (funext hw)).trans hh
theorem Probe.stable_inverse (hf : f ∈ (G.presented bg).full) (hs : B.Stable f) :
    f⁻¹ ∈ (G.presented bg).full := by
  obtain ⟨c,hc,ht⟩ := hs
  have hb := Box.bounded_slice (G := f) (ht.abs.eventually (eventually_le_nhds (lt_add_one _)))
  obtain ⟨a,ha⟩ := h.bounded_limit (mem hf) hb
  have : B.slices.NeBot := by unfold Box.slices; infer_instance
  have he := tendsto_nhds_unique ht ((ha.mono_left B.ranges_le_nearby).comp (B.slice_limit B.b))
  exact inverse h.operates hf ha (he ▸ hc)
lemma Probe.presented_ordinary {g : B.Y → ℝ} (hg : AnalyticAt ℝ g B.b) :
    g ∘ Prod.snd ∈ (G.presented bg).full := by
  have ht := h.limit.self_of_nhds
  intro k
  induction k generalizing g with
  | zero =>
    obtain ⟨V,hv,he⟩ := extend_local hg
    have ha := G.presented_atom (incline B.Y) bg Prod.snd 0 (f := g ∘ Prod.snd) hv (ht.eventually he)
    rw [Scales.one,one_mul] at ha
    exact ⟨ha,(ht.eventually hg.eventually_analyticAt).mono fun _ h => h.comp analyticAt_snd⟩
  | succ k ih =>
    refine ⟨ih hg,fun v => (ih (Scales.analytic_diff hg v.2)).congr ?_⟩
    filter_upwards [ht.eventually hg.eventually_analyticAt] with x hx
    have hd := (hx.differentiableAt.hasFDerivAt.comp x hasFDerivAt_snd).fderiv
    exact (DFunLike.congr_fun hd v).symm
theorem Probe.presented_differentiated (hf : f ∈ (G.presented bg).full) : G.W.Differentiated f := by
  refine ⟨(Box.GermRing.analytic hf).filter_mono B.ranges_le_nearby,fun g hg k v => ?_⟩
  have hu := (G.presented bg).full.sub_mem (jet hf k v) (h.presented_ordinary (axial_analytic hg k v))
  rcases h.presented_order (mem hu) with hz|he
  · left
    filter_upwards [Box.ordinary_near (hz.filter_mono B.ranges_le_nearby)] with y hy
    exact tendsto_const_nhds.congr' (hy.mono fun _ hx => hx.symm)
  exact .inr he
theorem Probe.presented_full_pull {A : B.Axis} {H : StateGraph D A.rest}
    {bh : Fin (D.n+1) → ComplexSpace A.E → ℂ} {u : A.rest.Scalar} {K : B.Scalar}
    (hK : K ∈ (G.presented bg).full) (hc : A.RootGraph K u) (hw : A.Aligned G.W H.W u)
    (hv : H.Probe (incline A.E) bh Prod.snd)
    (hp : ∀ᶠ z in 𝓝 (incline A.E A.b,(A.t:ℂ)), ∀ i, D.M.dep i → bg i (A.complexRead z) = bh i z.1)
    (hf : f ∈ (G.presented bg).full) : f ∘ A.plan u ∈ (H.presented bh).full :=
  pull (S := H.presented bh) h.operates hK hc (fun _ hk =>
    h.presented_pull (mem hK) (h.presented_differentiated hK) hc hw hv hp (mem hk)) hf
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.PresentedRing
section -- module Hilbert16.Insertion.BoundedSlope
noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Insertion
variable {V E F : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public structure BoundedSlope (l : Filter V) (f : V → E) : Prop where
  diff : ∀ᶠ i in l, DifferentiableAt ℝ f i
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ‖fderiv ℝ f i‖ ≤ C
namespace BoundedSlope
variable {l : Filter V} {k : Filter E} {f : V → E} {g : E → F}
theorem linear (A : V →L[ℝ] E) : BoundedSlope l A :=
  ⟨Eventually.of_forall fun _ => A.differentiableAt,‖A‖,norm_nonneg _,
    Eventually.of_forall fun _ => by rw [A.fderiv]⟩
theorem comp (hg : BoundedSlope k g) (hf : BoundedSlope l f) (ht : Tendsto f l k) : BoundedSlope l (g ∘ f) := by
  obtain ⟨C,hC,hb⟩ := hg.bound
  obtain ⟨D,hD,hc⟩ := hf.bound
  refine ⟨?_,C*D,mul_nonneg hC hD,?_⟩
  · filter_upwards [hf.diff,ht.eventually hg.diff] with z hz hx
    exact hx.comp z hz
  filter_upwards [hf.diff,ht.eventually hg.diff,ht.eventually hb,hc] with z hz hx hg hf
  rw [(hx.hasFDerivAt.comp z hz.hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hg hf (norm_nonneg _) hC)
theorem map (hf : BoundedSlope l f) (A : E →L[ℝ] F) : BoundedSlope l (A ∘ f) :=
  (linear A).comp hf tendsto_map
theorem pair {v : V → F} (hf : BoundedSlope l f) (hv : BoundedSlope l v) :
    BoundedSlope l (fun z => (f z,v z)) := by
  obtain ⟨C,hC,hb⟩ := hf.bound
  obtain ⟨D,hD,hc⟩ := hv.bound
  refine ⟨?_,max C D,hC.trans (le_max_left _ _),?_⟩
  · exact (hf.diff.and hv.diff).mono fun _ h => h.1.prodMk h.2
  filter_upwards [hf.diff,hv.diff,hb,hc] with z hz hx hg hf
  rw [(hz.hasFDerivAt.prodMk hx.hasFDerivAt).fderiv,ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  exact max_le_max hg hf
theorem vanish (hf : BoundedSlope l f) (ht : Tendsto f l k) (ha : ∀ᶠ y in k, DifferentiableAt ℝ g y)
    (hz : Tendsto (fderiv ℝ g) k (𝓝 0)) : Tendsto (fderiv ℝ (g ∘ f)) l (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := hf.bound
  have he : Tendsto (fun z => ‖fderiv ℝ g (f z)‖ * C) l (𝓝 0) := by
    simpa only [comp_apply,norm_zero,zero_mul] using (hz.comp ht).norm.mul_const C
  apply squeeze_zero_norm' _ he
  filter_upwards [hf.diff,ht.eventually ha,hb] with z hz hg hh
  rw [(hg.hasFDerivAt.comp z hz.hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
end BoundedSlope
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.BoundedSlope
section -- module Hilbert16.Insertion.LiftAxis
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.GraphLift
open Elimination
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {w : ℕ → ℝ}
  (P : GraphLift G w) (A : B.Axis)
public def extend : ((A.E × P.T.add.Extra) × ℝ) ≃ₗ[ℝ] (B.Y × P.T.add.Extra) where
  toFun q := (A.e (q.1.1,q.2),q.1.2)
  invFun q := (((A.e.symm q.1).1,q.2),(A.e.symm q.1).2)
  left_inv q := by simp
  right_inv q := by simp
  map_add' u v := Prod.ext (A.e.map_add (u.1.1,u.2) (v.1.1,v.2)) rfl
  map_smul' r v := Prod.ext (A.e.map_smul r (v.1.1,v.2)) rfl
public abbrev axis : P.box.Axis :=
  ⟨A.E × P.T.add.Extra,(P.extend A).toContinuousLinearEquiv,(A.origin,0)⟩
public def lower : (P.axis A).rest.X × (P.axis A).rest.Y →L[ℝ] A.rest.X × A.rest.Y :=
  (P.fst.comp (ContinuousLinearMap.fst _ _ _)).prod
    ((ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _))
theorem square_axis (u : (P.axis A).rest.X × (P.axis A).rest.Y) (v : ℝ) :
    P.old ((P.axis A).put (u,v)) = A.put (P.lower A u,v) := rfl
theorem time : (P.axis A).t = A.t := rfl
theorem lower_goes : Tendsto (P.lower A) (P.axis A).rest.ranges A.rest.ranges :=
  (P.inputs.comp tendsto_fst).prodMk ((continuous_fst.tendsto _).comp tendsto_snd)
theorem rest_dim : (P.axis A).rest.dim ≤ B.dim :=
  Nat.le_of_add_le_add_right ((P.axis A).dim.le.trans P.dim)
end Hilbert16.Insertion.GraphLift
end
end -- module Hilbert16.Insertion.LiftAxis
section -- module Hilbert16.Insertion.Displacement
noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Elimination.Floor
variable {ι : Type} {l : Filter ι} {L : Floor l}
  {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {u : ι → E} {v : ι → F}
theorem Negligible.of_bigO (h : L.Negligible u) (k : v =O[l] u) : L.Negligible v :=
  negligible_iff.mpr (fun n _ => k.trans_isLittleO (h.littleO n))
theorem Moderate.of_bigO (h : L.Moderate u) (k : v =O[l] u) : L.Moderate v := by
  obtain ⟨c,hc,hk⟩ := k.exists_pos
  exact (moderate_const c).product h (by simpa only [Real.norm_of_nonneg hc.le] using hk.bound)
theorem Negligible.linear [NormedSpace ℝ E] [NormedSpace ℝ F] (h : L.Negligible u) (T : E →L[ℝ] F) :
    L.Negligible (T ∘ u) :=
  h.of_bigO (IsBigO.of_bound ‖T‖ (Eventually.of_forall fun _ => T.le_opNorm _))
theorem negligible_sum {τ : Type} (s : Finset τ) {f : τ → ι → E} (h : ∀ i ∈ s, L.Negligible (f i)) :
    L.Negligible (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact negligible_of_zero (Eventually.of_forall fun _ => Finset.sum_empty)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
variable {f g : ι → ℝ}
theorem Negligible.exp_minus_one (h : L.Negligible f) : L.Negligible (fun i => Real.exp (f i)-1) := by
  apply h.of_bigO (IsBigO.of_bound 2 ?_)
  filter_upwards [h 0] with i hi
  rw [pow_zero,Real.norm_eq_abs] at hi
  exact Real.abs_exp_sub_one_le hi
theorem Negligible.exp_error (h : L.Negligible (fun i => g i - f i)) (hb : L.Moderate (Real.exp ∘ f)) :
    L.Negligible (fun i => Real.exp (g i) - Real.exp (f i)) := by
  apply h.exp_minus_one.product hb
  refine Eventually.of_forall fun i => ?_
  rw [comp_apply,← norm_mul,sub_mul,← Real.exp_add,sub_add_cancel,one_mul]
end Hilbert16.Elimination.Floor
end
end -- module Hilbert16.Insertion.Displacement
section -- module Hilbert16.Insertion.Response
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination
variable {ι : Type} {l : Filter ι} {L : Floor l}
theorem combination {τ : Type} [Fintype τ] {u v : τ → ι → ℝ} (a : τ → ℝ)
    (h : ∀ j, a j ≠ 0 → L.Negligible (fun i => v j i - u j i)) :
    L.Negligible (fun i => (∑ j, a j * v j i) - (∑ j, a j * u j i)) := by
  simp only [← Finset.sum_sub_distrib,← mul_sub]
  refine Floor.negligible_sum _ fun j _ => ?_
  by_cases hj : a j = 0
  · exact Floor.negligible_of_zero (Eventually.of_forall fun _ => by rw [hj,zero_mul])
  exact (h j hj).product (Floor.moderate_const (a j))
    (Eventually.of_forall fun _ => by rw [norm_mul,mul_comm])
namespace System
variable {α : Type} (D : System α) {p q : ι → Space D.f} {b : Y D.f}
  (hp : Tendsto p l (D.box.free ×ˢ 𝓝 b)) (h : L.Negligible (fun i => q i - p i))
include hp in
theorem before {j k : Fin (D.n+1)} (hjk : j < k) : (D.node j ∘ p) =o[l] (D.node k ∘ p) := by
  have he := (D.W.separated b _ _ (Fin.rev_lt_rev.mpr hjk)).comp_tendsto hp
  change (D.node j.rev.rev ∘ p) =o[l] (D.node k.rev.rev ∘ p) at he
  rwa [Fin.rev_rev,Fin.rev_rev] at he
include h in
theorem background_error (j) : L.Negligible (fun i => D.bg j (q i).2 - D.bg j (p i).2) := by
  let e := (D.affine_bg j).choose.comp (ContinuousLinearMap.snd ℝ (X D.f) (Y D.f))
  refine (h.linear e).congr (Eventually.of_forall fun i => ?_)
  simp only [comp_apply,map_sub,bg,add_sub_add_right_eq_sub]
  rfl
public structure Ordered (p : ι → Space D.f) (l : Filter ι) : Prop where
  grows : ∀ j, Tendsto (D.node j ∘ p) l atTop
  less : ∀ {j k}, j < k → (D.node j ∘ p) =o[l] (D.node k ∘ p)
include hp in
theorem ordered : D.Ordered p l := by
  refine ⟨fun j => ?_,D.before hp⟩
  have he := (D.W.grows b j.rev).comp hp
  change Tendsto (D.node j.rev.rev ∘ p) l atTop at he
  rwa [Fin.rev_rev] at he
include h in
theorem node_error (ho : D.Ordered p l) (j : Fin (D.n+1)) (hm : L.Moderate (D.node j ∘ p)) :
    L.Negligible (fun i => D.node j (q i) - D.node j (p i)) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : D.M.dep j
    · let f := fun z : Space D.f => (∑ k, D.M.coeff j k * D.node k z) + D.bg j z.2
      have hf : D.node j = Real.exp ∘ f := funext (D.dependent hj)
      have hk (k) (hc : D.M.coeff j k ≠ 0) : L.Negligible (fun i => D.node k (q i) - D.node k (p i)) := by
        have hl := (D.M.coeff_le_child hc).trans_lt (D.M.child_lt hj)
        exact ih k hl (hm.of_bigO (ho.less hl).isBigO)
      have he : L.Negligible (fun i => f (q i) - f (p i)) :=
        ((combination _ hk).add (D.background_error h j)).congr (Eventually.of_forall fun _ => by dsimp [f]; abel)
      rw [hf] at hm ⊢
      exact he.exp_error hm
    rw [D.free_node hj]
    exact (h.linear (freeCoord D.f (D.index hj))).congr (Eventually.of_forall fun _ => map_sub _ _ _)
end System
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Response
section -- module Hilbert16.Insertion.Support
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Elimination.Scales
open Flags
variable {B : Box} {n : ℕ} (W : Scales B n) {a : Exponent n} {j : Fin n}
variable {g : Filter (B.X × B.Y)} (hg : ∀ i, Tendsto (W.Z i) g atTop)
  (hs : ∀ i j, i < j → W.Z j =o[g] W.Z i)
include hg hs
theorem support_pos (ha : 0 < a) (hj : ofLex a j ≠ 0) :
    W.Z j =O[g] W.charge a := by
  obtain ⟨i,hi,hp⟩ := ha
  change 0 < ofLex a i at hp
  have ht (k : Fin n) (hk : k ≠ i) (hn : ofLex a k ≠ 0) : W.Z k =o[g] W.Z i := by
    rcases lt_or_gt_of_ne hk with he|he
    · exact (hn (hi k he).symm).elim
    exact hs i k he
  have hr : (W.charge a - ofLex a i • W.Z i) =o[g] W.Z i := by
    simpa only [charge,add_zero] using dominant_sum (b := 0) (isLittleO_zero _ _) ht
  have hx := (controls_of_remainder hp (hg i) hr).2
  by_cases he : j = i
  · rwa [he]
  exact (ht j he hj).isBigO.trans hx
theorem support_bound (hj : ofLex a j ≠ 0) : W.Z j =O[g] W.charge a := by
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · have ht := W.support_pos hg hs (neg_pos.mpr ha) (j := j) (neg_ne_zero.mpr hj)
    rw [W.charge_neg] at ht
    simpa only [Pi.neg_apply,neg_neg] using ht.neg_right
  · exact (hj rfl).elim
  exact W.support_pos hg hs ha hj
variable {ι : Type} {l : Filter ι} {L : Floor l} {p : ι → B.X × B.Y}
omit hg hs in
theorem charge_bound (hm : L.Moderate (W.monomial a ∘ p)) (hv : L.Visible (W.monomial a ∘ p)) :
    L.Moderate (W.charge a ∘ p) := by
  refine (hm.add hv.inverse).of_le (Eventually.of_forall fun i => ?_)
  let t := W.charge a (p i)
  change ‖t‖ ≤ ‖Real.exp (-t) + (Real.exp (-t))⁻¹‖
  rw [← Real.exp_neg,neg_neg,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
  exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp (-t), Real.exp_pos t],
    by linarith [Real.add_one_le_exp t, Real.exp_pos (-t)]⟩
end Hilbert16.Elimination.Scales
end
end -- module Hilbert16.Insertion.Support
section -- module Hilbert16.Insertion.MonomialError
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion.System
open Flags Elimination
variable {α : Type} {D : System α} {ι : Type} {l : Filter ι} {L : Floor l}
  {p q : ι → Space D.f} (ho : D.Ordered p l) (h : L.Negligible (fun i => q i - p i)) {a : Exponent (D.n+1)}
namespace Ordered
include ho
theorem support {j} (hj : ofLex a j ≠ 0) : (D.W.Z j ∘ p) =O[l] (D.W.charge a ∘ p) := by
  have hg (i) : Tendsto (D.W.Z i) (map p l) atTop := tendsto_map'_iff.mpr (ho.grows i.rev)
  have hs (i j) (hij : i < j) : D.W.Z j =o[map p l] D.W.Z i :=
    IsLittleO.of_bound fun _ hr => (ho.less (Fin.rev_lt_rev.mpr hij)).bound hr
  exact (D.W.support_bound hg hs hj).comp_tendsto tendsto_map
include h
theorem charge_error (hc : L.Moderate (D.W.charge a ∘ p)) :
    L.Negligible (fun i => D.W.charge a (q i) - D.W.charge a (p i)) := by
  simp only [Scales.charge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine combination _ fun j hj => ?_
  exact D.node_error h ho j.rev (hc.of_bigO (ho.support hj))
theorem relative (hc : L.Moderate (D.W.charge a ∘ p)) :
    L.Negligible (fun i => D.W.monomial a (q i) / D.W.monomial a (p i) - 1) := by
  have ht := (ho.charge_error h hc).neg.exp_minus_one
  refine ht.congr (Eventually.of_forall fun i => ?_)
  simp only [Scales.monomial,← Real.exp_sub,neg_sub_neg,neg_sub]
theorem ratio (hc : L.Moderate (D.W.charge a ∘ p)) :
    Tendsto (fun i => D.W.monomial a (q i) / D.W.monomial a (p i)) l (𝓝 1) := by
  simpa only [sub_add_cancel,zero_add] using (ho.relative h hc).zero.add_const 1
theorem visible (hm : L.Moderate (D.W.monomial a ∘ p)) (hv : L.Visible (D.W.monomial a ∘ p)) :
    L.Visible (D.W.monomial a ∘ q) := hv.of_ratio (ho.ratio h (D.W.charge_bound hm hv)) one_ne_zero
theorem absolute (hm : L.Moderate (D.W.monomial a ∘ p)) (hv : L.Visible (D.W.monomial a ∘ p)) :
    L.Negligible (fun i => D.W.monomial a (q i) - D.W.monomial a (p i)) := by
  apply (ho.relative h (D.W.charge_bound hm hv)).product hm
  exact Eventually.of_forall fun i => by
    rw [comp_apply,← norm_mul,sub_mul,div_mul_cancel₀ _ (D.W.pos _ _).ne',one_mul]
end Ordered
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Insertion.MonomialError
section -- module Hilbert16.Insertion.Negligible
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16
open Elimination Flags
theorem Elimination.Floor.ultra {ι E : Type} [NormedAddCommGroup E]
    {u : Ultrafilter ι} (L : Floor (u : Filter ι)) (f : ι → E) : L.Visible f ∨ L.Negligible f := by
  by_cases h : L.Negligible f
  · exact .inr h
  unfold Floor.Negligible at h
  push Not at h
  obtain ⟨n,hn⟩ := h
  left
  refine ⟨n,1,one_pos,?_⟩
  filter_upwards [hn] with i hi
  simpa only [one_mul] using hi.le
namespace Insertion.System.Ordered
variable {ι : Type} {l k : Filter ι} {α : Type} {D : System α}
  {p q : ι → Space D.f} {a : Exponent (D.n+1)} {L : Floor l}
theorem mono (h : D.Ordered p l) (hk : k ≤ l) : D.Ordered p k :=
  ⟨fun i => (h.grows i).mono_left hk,fun hij => (h.less hij).mono hk⟩
theorem bounded (h : D.Ordered p l) (ha : 0 ≤ a) : L.Moderate (D.W.monomial a ∘ p) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [D.W.one]
    exact Floor.moderate_const (1:ℝ)
  obtain ⟨i,hi,hp⟩ := ha
  change 0 < ofLex a i at hp
  have hs (j : Fin (D.n+1)) (hj : j ≠ i) (hn : ofLex a j ≠ 0) : D.W.Z j =o[map p l] D.W.Z i := by
    rcases lt_or_gt_of_ne hj with he | he
    · exact (hn (hi j he).symm).elim
    exact IsLittleO.of_bound fun _ hr => (h.less (Fin.rev_lt_rev.mpr he)).bound hr
  have ht : Tendsto (D.W.charge a) (map p l) atTop := by
    have hg : Tendsto (D.W.Z i) (map p l) atTop := tendsto_map'_iff.mpr (h.grows i.rev)
    apply grows_of_remainder hg hp
    simpa only [Scales.charge,add_zero] using dominant_sum (b := 0) (isLittleO_zero _ _) hs
  exact Floor.moderate_of_limit (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (ht.comp tendsto_map)))
theorem error (hp : D.Ordered p l) (hq : D.Ordered q l) (h : L.Negligible (fun i => q i - p i))
    (ha : 0 ≤ a) : L.Negligible (fun i => D.W.monomial a (q i) - D.W.monomial a (p i)) := by
  intro n
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  let R : Floor (u : Filter ι) := ⟨L.r,hu L.pos,L.zero.mono_left hu⟩
  have he : R.Negligible (fun i => q i - p i) := fun k => hu (h k)
  have hx := hp.mono hu
  have hy := hq.mono hu
  suffices hh : R.Negligible (fun i => D.W.monomial a (q i) - D.W.monomial a (p i)) from hh n
  rcases R.ultra (D.W.monomial a ∘ p) with hv | hn
  · exact hx.absolute he (hx.bounded ha) hv
  rcases R.ultra (D.W.monomial a ∘ q) with hv | hk
  · have hb : R.Negligible (fun i => p i - q i) := by simpa only [neg_sub] using he.neg
    exact ((hy.visible hb (hy.bounded ha) hv).not_negligible hn).elim
  simpa only [comp_apply,sub_eq_add_neg] using hk.add hn.neg
theorem negligible (hp : D.Ordered p l) (hq : D.Ordered q l) (h : L.Negligible (fun i => q i - p i))
    (ha : 0 ≤ a) (hn : L.Negligible (D.W.monomial a ∘ p)) : L.Negligible (D.W.monomial a ∘ q) :=
  ((hp.error hq h ha).add hn).congr (Eventually.of_forall fun _ => sub_add_cancel _ _)
end Insertion.System.Ordered
end Hilbert16
end
end -- module Hilbert16.Insertion.Negligible
section -- module Hilbert16.Insertion.Vicinity
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion.System
open Flags Elimination
variable {α ι : Type} (D : System α) (q : ι → Space D.f) (l : Filter ι)
public structure Vicinity where
  σ : ι → ℕ
  far : Tendsto σ l atTop
  c : Y D.f
  snd : Tendsto (Prod.snd ∘ q) l (𝓝 c)
  drift : Tendsto (fun i => (q i).1 - D.box.x (σ i)) l (𝓝 0)
namespace Vicinity
variable {D q l} (U : D.Vicinity q l)
public def change (j : Fin (D.n+1)) (i : ι) := if D.M.dep j then 0 else D.node j (q i) - D.M.scale j (D.x (U.σ i))
theorem change_zero (j) : Tendsto (U.change j) l (𝓝 0) := by
  by_cases hj : D.M.dep j
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => (if_pos hj).symm)
  have ht := tendsto_pi_nhds.mp U.drift (D.index hj)
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  rw [change,if_neg hj,D.free_node hj]
  rfl
public def tilted (j : Fin (D.n+1)) (i : ι) := D.bg j (q i).2 + ∑ k, D.M.coeff j k * U.change k i
theorem bounded (j) (_h : D.M.dep j) : U.tilted j =O[l] fun _ => (1:ℝ) := by
  have ht := ((D.bg_analytic j _).continuousAt.tendsto.comp U.snd).add
    (tendsto_finsetSum Finset.univ (fun k _ => (U.change_zero k).const_mul (D.M.coeff j k)))
  exact isBigO_const_of_tendsto ht one_ne_zero
public def ray := D.M.perturb (tendsto_map.comp U.far) U.tilted U.bounded
theorem restore (j : Fin (D.n+1)) : ∀ᶠ i in l, U.ray.Z j i + U.change j i = D.node j (q i) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : D.M.dep j
    · have ht : ∀ᶠ i in l, ∀ k, k < j → U.ray.Z k i + U.change k i = D.node k (q i) := by
        refine eventually_all.mpr fun k => ?_
        by_cases hh : k < j
        · exact (ih k hh).mono fun _ he _ => he
        exact Eventually.of_forall fun _ hn => (hh hn).elim
      filter_upwards [ht] with i hi
      have he := congrFun (U.ray.eq_dep hj) i
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
      have hh : (∑ k, D.M.coeff j k * U.ray.Z k i) + (∑ k, D.M.coeff j k * U.change k i) =
          ∑ k, D.M.coeff j k * D.node k (q i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hc : D.M.coeff j k = 0
        · simp [hc]
        rw [← mul_add,hi _ ((D.M.coeff_le_child hc).trans_lt (D.M.child_lt hj))]
      rw [change,if_pos hj,add_zero,D.dependent hj]
      apply congrArg Real.exp
      rw [he]
      change _ + (D.bg j _ + ∑ k, D.M.coeff j k * U.change k i) = _
      rw [add_comm (D.bg j _),← add_assoc,hh]
    filter_upwards [D.M.perturb_free (tendsto_map.comp U.far) U.tilted U.bounded hj] with i hi
    change U.ray.Z j i = D.M.scale j (D.x (U.σ i)) at hi
    rw [change,if_neg hj,hi,add_sub_cancel]
theorem remainder (j) : ((D.node j ∘ q) - (1:ℝ) • U.ray.Z j) =o[l] U.ray.Z j := by
  have ht := littleO_of_bounded (isBigO_const_of_tendsto (U.change_zero j) one_ne_zero) (U.ray.Z_grows j)
  refine ht.congr' ?_ .rfl
  filter_upwards [U.restore j] with i hi
  simp only [Pi.sub_apply,comp_apply,one_smul,← hi,add_sub_cancel_left]
include U in
theorem ordered : D.Ordered q l := by
  refine ⟨fun j => grows_of_remainder (U.ray.Z_grows j) one_pos (U.remainder j),fun {j k} hjk => ?_⟩
  exact ((bound_of_remainder (U.remainder j)).trans_isLittleO (U.ray.Z_separated hjk)).trans_isBigO
    (controls_of_remainder one_pos (U.ray.Z_grows k) (U.remainder k)).2
end Vicinity
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Insertion.Vicinity
section -- module Hilbert16.Insertion.HeightMove
noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Insertion
open Flags Elimination
variable {ι : Type} {l : Filter ι} {u v : ι → ℝ}
public structure CloseScale (l : Filter ι) (u v : ι → ℝ) : Prop where
  grows : Tendsto u l atTop
  other : Tendsto v l atTop
  near : ∀ᶠ i in l, |u i - v i| ≤ 1
namespace CloseScale
variable (S : CloseScale l u v)
include S
theorem symm : CloseScale l v u := ⟨S.other,S.grows,S.near.mono fun _ h => (abs_sub_comm _ _).le.trans h⟩
theorem below : Below l u v := by
  refine ⟨1,S.near.mono fun i hi => ?_⟩
  change u i ≤ Real.exp (v i)
  linarith only [(abs_le.mp hi).2,Real.add_one_le_exp (v i)]
theorem bound : u =O[l] v := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [S.near,S.grows.eventually_gt_atTop 0,S.other.eventually_gt_atTop 1] with i hi hu hv
  rw [Real.norm_of_nonneg hu.le,Real.norm_of_nonneg (zero_lt_one.trans hv).le]
  linarith only [(abs_le.mp hi).2,hv]
theorem logarithm : log u =O[l] log v := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [S.near,S.grows.eventually_gt_atTop 1,S.other.eventually_gt_atTop 2] with i hi hu hv
  have hh : u i ≤ v i ^ 2 := by nlinarith only [(abs_le.mp hi).2,hv]
  have ht := Real.log_le_log (zero_lt_one.trans hu) hh
  rw [Real.log_pow] at ht
  simp only [comp_apply,Real.norm_of_nonneg (Real.log_pos hu).le,
    Real.norm_of_nonneg (Real.log_pos (by linarith : 1 < v i)).le]
  exact ht
end CloseScale
namespace System.Vicinity
variable {α β : Type} {D : System α} {a : β → α} {k : Filter β}
  (U : D.Vicinity (read D.f ∘ a) k) {i : Fin (D.n+1)}
theorem free_close (hi : ¬ D.M.dep i) :
    CloseScale k (D.M.scale i ∘ a) (D.M.scale i ∘ D.x ∘ U.σ) := by
  have hu := U.ordered.grows i
  rw [D.free_node hi] at hu
  refine ⟨hu,(D.M.grows i).comp (tendsto_map.comp U.far),?_⟩
  have ht := tendsto_pi_nhds.mp U.drift (D.index hi)
  have he : Tendsto (fun t => |D.M.scale i (a t) - D.M.scale i (D.x (U.σ t))|) k (𝓝 0) :=
    by have hx := ht.abs; rw [Pi.zero_apply,abs_zero] at hx; exact hx
  exact he.eventually (eventually_le_nhds zero_lt_one)
end System.Vicinity
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.HeightMove
section -- module Hilbert16.Insertion.Calibration
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination
variable {α β γ : Type} {D : System α}
theorem Reanchor.rule {q : ℕ → Space D.f} (R : Reanchor D q) : D.M.SameRule R.shifted.M :=
  ⟨rfl,rfl,rfl⟩
namespace System.Vicinity
public def comp {q : β → Space D.f} {l : Filter β} (U : D.Vicinity q l) {r : γ → β} {k : Filter γ}
    (hr : Tendsto r k l) : D.Vicinity (q ∘ r) k :=
  ⟨U.σ ∘ r,U.far.comp hr,U.c,U.snd.comp hr,U.drift.comp hr⟩
theorem motion {a : β → α} {k : Filter β} [k.NeBot] (U : D.Vicinity (read D.f ∘ a) k)
    (ha : ∀ᶠ i in k, a i ∈ active D.f) : Motion D.M (map a k) := by
  have he (j : Fin (D.n+1)) : D.node j ∘ (read D.f ∘ a) =ᶠ[k] D.M.scale j ∘ a :=
    ha.mono fun _ h => (D.spec j).2 _ h
  have ht : Tendsto (D.x ∘ U.σ) k (map D.x atTop) := tendsto_map.comp U.far
  constructor
  · exact fun i => tendsto_map'_iff.mpr ((U.ordered.grows i).congr' (he i))
  · intro i j hij
    exact IsLittleO.of_bound fun _ hr => ((U.ordered.less hij).congr' (he i) (he j)).bound hr
  · intro y hy
    exact ⟨U.c ⟨y,hy⟩,tendsto_map'_iff.mpr (tendsto_pi_nhds.mp U.snd ⟨y,hy⟩)⟩
  · intro i j hi hj hb
    have hb' : Below k (D.M.scale i ∘ a) (D.M.scale j ∘ a) := hb
    obtain ⟨t,hh⟩ := ((U.free_close hi).symm.below.trans hb').trans (U.free_close hj).below
    rcases D.M.heights _ (D.M.index i).2 _ (D.M.index j).2 t with h|h
    · exact h
    obtain ⟨_,hu,hv⟩ := (hh.and (ht.eventually h)).exists
    exact (hu.not_gt hv).elim
  · intro i j hi hj hx
    have he := ((U.free_close hi).logarithm.trans_isLittleO (hx.comp_tendsto ht)).trans_isBigO
      (U.free_close hj).symm.bound
    exact IsLittleO.of_bound fun _ hr => he.bound hr
theorem reanchor {q : ℕ → Space D.f} (U : D.Vicinity q atTop) (h : D.Total) : Nonempty (Reanchor D q) := by
  choose a ha he using fun i => h (q i)
  let u := Ultrafilter.of (map a atTop)
  have ht : Flags.Records u D.f.Decided := by
    refine Flags.Records.finite fun x _ => Flags.Records.finite fun y _ => Flags.Records.all fun j => ?_
    by_cases hb : ∀ᶠ t in (u : Filter α), x t ≤ Real.exp^[j] (y t)
    · exact (Flags.Records.eventually hb).mono fun _ h => .inl h
    push Not at hb
    exact (Flags.Records.eventually hb).mono fun _ h => .inr h
  obtain ⟨σ,hm,hd⟩ := ht.extract (Ultrafilter.of_le _)
  have hu : D.Vicinity (read D.f ∘ (a ∘ σ)) atTop := by
    rw [← comp_assoc,show read D.f ∘ a = q from funext he]
    exact U.comp hm.tendsto_atTop
  exact ⟨h,σ,hm,a ∘ σ,fun _ => he _,hu.motion (Eventually.of_forall fun _ => ha _),hd⟩
end System.Vicinity
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Calibration
section -- module Hilbert16.Insertion.JetTools
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Reexpansion
variable {ι : Type} {l : Filter ι} {L : Floor l}
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public abbrev Paired (L : Floor l) (p q : ι → V) (k : ℕ) (f : V → E) :=
  Reexpansion.Jets L p q k (fun _ => f) (fun _ => f)
namespace Paired
variable {p q : ι → V} {k : ℕ}
theorem projection (T : V →L[ℝ] E) (h : Compared L (T ∘ p) (T ∘ q)) : Paired L p q k T := by
  cases k with
  | zero => exact h
  | succ k =>
    exact Jets.construct h (Eventually.of_forall fun _ => Eventually.of_forall fun _ => T.hasFDerivAt)
      (Eventually.of_forall fun _ => Eventually.of_forall fun _ => T.hasFDerivAt) (Jets.const T)
theorem sum {τ : Type} {f : τ → V → E} (s : Finset τ) (h : ∀ i ∈ s, Paired L p q k (f i)) :
    Paired L p q k (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction with
  | empty => simpa using (Jets.const (D := L) (x := p) (y := q) (k := k) (0:E))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem combination {τ : Type} [Fintype τ] (a : τ → ℝ) {f : τ → V → ℝ}
    (h : ∀ j, a j ≠ 0 → Paired L p q k (f j)) : Paired L p q k (fun z => ∑ j, a j * f j z) := by
  refine sum _ fun j _ => ?_
  by_cases hj : a j = 0
  · simp only [hj,zero_mul]; exact Jets.const _
  exact (h j hj).linear (ContinuousLinearMap.mul ℝ ℝ (a j))
theorem exp {f : V → ℝ} (h : Paired L p q k f) (hm : L.Moderate (Real.exp ∘ f ∘ p)) :
    Paired L p q k (Real.exp ∘ f) := by
  have hv : Compared L (Real.exp ∘ f ∘ p) (Real.exp ∘ f ∘ q) := by
    refine ⟨hm,?_⟩
    simpa only [comp_apply,neg_sub] using (h.value.symm.error.exp_error hm).neg
  induction k with
  | zero => exact hv
  | succ k ih =>
    have ht := (ih h.lower).bilin h.2.2.2 (ContinuousLinearMap.lsmul ℝ ℝ)
    exact Jets.construct hv (h.2.1.mono fun _ hi => hi.mono fun _ hz => hz.hasFDerivAt.exp)
      (h.2.2.1.mono fun _ hi => hi.mono fun _ hz => hz.hasFDerivAt.exp) ht
end Paired
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.JetTools
section -- module Hilbert16.Insertion.NodeJets
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion.System
open Flags Elimination Reexpansion
variable {α : Type} {D : System α} {ι : Type} {l : Filter ι} {L : Floor l} {p q : ι → Space D.f} {k : ℕ}
public structure Comparison (D : System α) (L : Floor l) (p q : ι → Space D.f) : Prop where
  ordered : D.Ordered p l
  error : L.Negligible (fun i => p i - q i)
  bound : L.Moderate (Prod.snd ∘ p)
namespace Comparison
variable (T : D.Comparison L p q)
include T
theorem linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Space D.f →L[ℝ] E) (hm : L.Moderate (A ∘ p)) : Paired L p q k A :=
  Paired.projection A ⟨hm,(T.error.linear A).congr (Eventually.of_forall fun _ => map_sub _ _ _)⟩
theorem ordinary : Paired L p q k Prod.snd := T.linear (ContinuousLinearMap.snd ℝ _ _) T.bound
theorem affine (A : Y D.f →L[ℝ] ℝ) (c : ℝ) : Paired L p q k (fun z => A z.2 + c) :=
  (T.ordinary.linear A).add (Jets.const c)
theorem node (j) (hm : L.Moderate (D.node j ∘ p)) : Paired L p q k (D.node j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : D.M.dep j
    · have ha : Paired L p q k (fun z => D.bg j z.2) := T.affine _ _
      have ht (i) (hi : D.M.coeff j i ≠ 0) : Paired L p q k (D.node i) := by
        have hh := (D.M.coeff_le_child hi).trans_lt (D.M.child_lt hj)
        exact ih i hh (hm.of_bigO (T.ordered.less hh).isBigO)
      let f := fun z : Space D.f => (∑ i, D.M.coeff j i * D.node i z) + D.bg j z.2
      have he : D.node j = Real.exp ∘ f := funext (D.dependent hj)
      rw [he] at hm ⊢
      exact Paired.exp ((Paired.combination _ ht).add ha) hm
    rw [D.free_node hj] at hm ⊢
    exact T.linear _ hm
theorem charge {a : Exponent (D.n+1)} (hm : L.Moderate (D.W.charge a ∘ p)) :
    Paired L p q k (D.W.charge a) := by
  have he : D.W.charge a = fun z => ∑ j, ofLex a j * D.W.Z j z := by
    funext z
    simp only [Scales.charge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact Paired.combination _ fun j hj => T.node j.rev (hm.of_bigO (T.ordered.support hj))
theorem form {f : Space D.f → ℝ} (hf : f ∈ D.W.forms) (hm : L.Moderate (f ∘ p)) : Paired L p q k f := by
  obtain ⟨a,A,c,he⟩ := hf
  have ht := T.affine (k := k) A c
  have hv : L.Moderate (D.W.charge a ∘ p) := by
    refine (hm.neg.add ht.value.bound).congr (Eventually.of_forall fun i => ?_)
    change -f (p i) + (A (p i).2 + c) = _
    rw [he]
    dsimp only [comp_apply]
    ring
  rw [funext he]
  exact (T.charge hv).neg.add ht
theorem monomial {a : Exponent (D.n+1)} (hm : L.Moderate (D.W.monomial a ∘ p))
    (hv : L.Visible (D.W.monomial a ∘ p)) : Paired L p q k (D.W.monomial a) :=
  Paired.exp (T.charge (D.W.charge_bound hm hv)).neg hm
end Comparison
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Insertion.NodeJets
section -- module Hilbert16.Insertion.DampedJets
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Reexpansion
variable {ι : Type} {l : Filter ι} {L : Floor l}
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public abbrev Vanishes (L : Floor l) (p : ι → V) (k : ℕ) (f : V → E) :=
  Reexpansion.Jets L p p k (fun _ => f) (fun _ _ => 0)
namespace Vanishes
variable {p : ι → V} {k : ℕ}
theorem small {f : V → E} (h : Vanishes L p k f) : L.Negligible (f ∘ p) :=
  h.value.error.congr (Eventually.of_forall fun _ => sub_zero _)
theorem derivative {f : V → E} (h : Vanishes L p (k+1) f) : Vanishes L p k (fderiv ℝ f) := by
  refine h.2.2.2.congr (Eventually.of_forall fun _ => .rfl) (Eventually.of_forall fun _ => ?_)
  exact Eventually.of_forall fun _ => fderiv_const_apply _
theorem exp {f : V → ℝ} (h : Paired L p p k f) (hm : L.Negligible (Real.exp ∘ f ∘ p)) :
    Vanishes L p k (Real.exp ∘ f) := by
  have hv : Compared L (Real.exp ∘ f ∘ p) (fun _ => 0) :=
    ⟨hm.moderate,hm.congr (Eventually.of_forall fun i => (sub_zero _).symm)⟩
  induction k with
  | zero => exact hv
  | succ k ih =>
    have ht := (ih h.lower).bilin h.2.2.2 (ContinuousLinearMap.lsmul ℝ ℝ)
    refine Jets.construct hv (h.2.1.mono fun _ hi => hi.mono fun _ hz => hz.hasFDerivAt.exp) ?_ ht
    refine Eventually.of_forall fun _ => Eventually.of_forall fun z => ?_
    change HasFDerivAt (fun _ : V => (0:ℝ)) ((0:ℝ) • fderiv ℝ f z) z
    rw [zero_smul]
    exact hasFDerivAt_const _ _
end Vanishes
variable {u : ι → ℝ} (hu : Tendsto u l atTop)
public def inverseScale : Floor l := ⟨(fun i => (u i)⁻¹),
  (hu.eventually_gt_atTop 0).mono (fun _ h => inv_pos.mpr h),tendsto_inv_atTop_zero.comp hu⟩
theorem inverseScale_bound : (inverseScale hu).Moderate u := by
  refine ⟨1,1,one_pos,?_⟩
  filter_upwards [hu.eventually_gt_atTop 0] with i hi
  change ‖u i‖ * (u i)⁻¹ ^ 1 ≤ 1
  rw [Real.norm_of_nonneg hi.le,pow_one,mul_inv_cancel₀ hi.ne']
theorem inverseScale_small : (inverseScale hu).Negligible (fun i => Real.exp (-u i)) := by
  intro n
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hu
  filter_upwards [ht.eventually (eventually_le_nhds zero_lt_one),hu.eventually_gt_atTop 0] with i he hi
  change ‖Real.exp (-u i)‖ ≤ (u i)⁻¹ ^ n
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,inv_pow,← one_div,le_div_iff₀ (pow_pos hi n),mul_comm]
  exact he
theorem System.damped {α : Type} (D : System α) {v : Space D.f → ℝ}
    {p : ι → Space D.f} {b : Y D.f} (ho : D.Ordered p l) (hy : Tendsto (Prod.snd ∘ p) l (𝓝 b))
    (hv : v ∈ D.W.forms) (ht : Tendsto (v ∘ p) l atTop) (k : ℕ) :
    Vanishes (inverseScale ht) p k (Real.exp ∘ (-v)) := by
  have T : D.Comparison (inverseScale ht) p p :=
    ⟨ho,Floor.negligible_of_zero (Eventually.of_forall fun _ => sub_self _),Floor.moderate_of_limit hy⟩
  exact Vanishes.exp (T.form hv (inverseScale_bound ht)).neg (inverseScale_small ht)
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.DampedJets
section -- module Hilbert16.Insertion.WidthLimits
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
theorem Hilbert16.Elimination.Floor.Negligible.null {ι E : Type} [NormedAddCommGroup E]
    {l : Filter ι} {D : Hilbert16.Elimination.Floor l} {v : ι → E} (h : D.Negligible v) : Tendsto v l (𝓝 0) := by
  apply squeeze_zero_norm' _ D.zero
  simpa only [pow_one] using h 1
namespace Hilbert16.Insertion
open Elimination Flags
variable {α : Type} {D : System α}
theorem System.form_grows {v : Space D.f → ℝ} (hv : v ∈ D.W.forms)
    (ht : Tendsto (v ∘ D.box.atHit) atTop atTop) (y : Y D.f) :
    Tendsto v (D.box.free ×ˢ 𝓝 y) atTop := by
  obtain ⟨a,L,c,he⟩ := hv
  have hg : Tendsto (fun i => -D.W.charge a (D.box.atHit i)) atTop atTop := by
    refine (ht.atTop_add (((L.continuous.tendsto _).comp D.box.hy).add_const c).neg).congr'
      (Eventually.of_forall fun i => ?_)
    change v (D.box.atHit i) + -(L (D.box.y i) + c) = _
    rw [he]
    exact add_neg_cancel_right _ _
  have ha : a < 0 := by
    rcases lt_trichotomy a 0 with h|rfl|h
    · exact h
    · obtain ⟨i,hi⟩ := (hg.eventually_gt_atTop 0).exists
      simp at hi
    have hh := (D.W.charge_grows h D.box.b).comp D.box.hits
    obtain ⟨i,hi,hj⟩ := ((hg.eventually_gt_atTop 0).and (hh.eventually_gt_atTop 0)).exists
    exact ((neg_pos.mp hi).not_gt hj).elim
  have hh := D.W.charge_grows (neg_pos.mpr ha) y
  rw [D.W.charge_neg] at hh
  exact (hh.atTop_add (((L.continuous.tendsto y).comp tendsto_snd).add_const c)).congr'
    (Eventually.of_forall fun z => (he z).symm)
namespace Extension
variable {w : ℕ → ℝ} (T : Extension D w) (hw : Tendsto w atTop atTop)
include hw
theorem grows (y : Y T.E.f) : Tendsto T.logWidth (T.E.box.free ×ˢ 𝓝 y) atTop :=
  System.form_grows T.log_form ((hw.comp T.inc.tendsto_atTop).congr' (T.at_log.mono fun _ h => h.symm)) y
theorem damped (y : Y T.E.f) (k : ℕ) : Vanishes (inverseScale (T.grows hw y)) id k T.width :=
  T.E.damped (T.E.ordered tendsto_id) tendsto_snd T.log_form (T.grows hw y) k
theorem zero (y : Y T.E.f) : Tendsto T.width (T.E.box.free ×ˢ 𝓝 y) (𝓝 0) :=
  (T.damped hw y 0).small.zero
theorem small_derivative (y : Y T.E.f) : Tendsto (fderiv ℝ T.width) (T.E.box.free ×ˢ 𝓝 y) (𝓝 0) :=
  (Vanishes.small (Vanishes.derivative (k := 0) (T.damped hw y 1))).null
end Extension
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.WidthLimits
section -- module Hilbert16.Insertion.LiftSlope
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Reexpansion
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
public def StateGraph.Tame (G : StateGraph D B) := BoundedSlope B.ranges G.state
theorem StateGraph.initial_tame (D : System α) (h : D.Total) : (StateGraph.initial D h).Tame :=
  BoundedSlope.linear (ContinuousLinearMap.snd ℝ D.box.X D.box.Y)
theorem StateGraph.Tame.push (hg : G.Tame) : BoundedSlope B.ranges G.push :=
  (BoundedSlope.linear (G.free.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ B.X B.Y))).pair hg
namespace GraphLift
variable {w : ℕ → ℝ} (P : GraphLift G w)
theorem tame (hg : G.Tame) : P.graph.Tame := by
  have h := BoundedSlope.comp hg (BoundedSlope.linear P.old) P.goes
  let J : (P.box.X × P.box.Y) →L[ℝ] P.T.add.Extra :=
    (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _)
  exact (h.pair (BoundedSlope.linear J)).map P.T.add.fill
theorem smooth_width : ∀ᶠ z in P.box.ranges, AnalyticAt ℝ (P.T.width ∘ P.push) z :=
  P.graph.smooth.mono fun _ hz => (((P.T.add.log_spec P.E.M.valid).1 _).neg.rexp).comp hz
theorem width_small (hw : Tendsto w atTop atTop) : Tendsto (P.T.width ∘ P.push) P.box.ranges (𝓝 0) :=
  (P.T.zero (hw.comp P.R.inc.tendsto_atTop) _).comp P.graph.goes
theorem slope (hg : G.Tame) (hw : Tendsto w atTop atTop) :
    Tendsto (fderiv ℝ (P.T.width ∘ P.push)) P.box.ranges (𝓝 0) :=
  (P.tame hg).push.vanish P.graph.goes
    (Eventually.of_forall fun z => ((P.T.add.log_spec P.E.M.valid).1 z).neg.rexp.differentiableAt)
    (P.T.small_derivative (hw.comp P.R.inc.tendsto_atTop) _)
end GraphLift
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.LiftSlope
section -- module Hilbert16.Flags.DampedScales
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.System
open Elimination Flags
variable {α I : Type} (D : System α) {e : Exponent (D.n+1)}
lemma mono_analytic (e : Exponent (D.n+1)) (p : Space D.f) : AnalyticAt ℝ (D.W.monomial e) p :=
  D.W.analytic_monomial (fun i => (D.spec i.rev).1 _) _
theorem mono_derivative (he : 0 < e) (y : Y D.f) :
    Tendsto (fderiv ℝ (D.W.monomial e)) (D.box.free ×ˢ 𝓝 y) (𝓝 0) := by
  have hc : D.W.charge e ∈ D.W.forms := D.W.forms.sum_mem (fun i _ => D.W.forms.smul_mem _ (D.W.scale_mem i))
  have h := D.damped (D.ordered tendsto_id) tendsto_snd hc (D.W.charge_grows he y) 1
  exact (Vanishes.small (Vanishes.derivative (k := 0) h)).null
variable [Fintype I]
public def powers (s : I → Exponent (D.n+1)) (p : Space D.f) (i : I) := D.W.monomial (s i) p
lemma powers_analytic (s : I → Exponent (D.n+1)) (p : Space D.f) : AnalyticAt ℝ (D.powers s) p :=
  AnalyticAt.pi fun i => D.mono_analytic (s i) p
theorem powers_derivative {s : I → Exponent (D.n+1)} (hs : ∀ i, 0 < s i) (y : Y D.f) :
    Tendsto (fderiv ℝ (D.powers s)) (D.box.free ×ˢ 𝓝 y) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hh := eventually_all.mpr fun i =>
    (D.mono_derivative (hs i) y).norm.eventually_le_const (show ‖(0 : Space D.f →L[ℝ] ℝ)‖ < ε/2 by simpa using half_pos hε)
  filter_upwards [hh] with p hp
  change dist (fderiv ℝ (D.powers s) p) 0 < ε
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  have hd := hasFDerivAt_pi.mpr (fun i => (D.mono_analytic (s i) p).differentiableAt.hasFDerivAt)
  change HasFDerivAt (D.powers s) _ p at hd
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le (fun v => ?_)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (half_pos hε).le (norm_nonneg _))).mpr fun i => ?_
  exact ((fderiv ℝ (D.W.monomial (s i)) p).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hp i) (norm_nonneg _))
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Flags.DampedScales
section -- module Hilbert16.Flags.RegularSlope
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Elimination Flags
variable {α I E : Type} {B : Box} {D : System α} (G : StateGraph D B)
lemma args_eq {s : I → Exponent (D.n+1)} :
    G.W.args s = fun p => (p.2,D.powers s (G.push p)) := by
  funext p
  exact Prod.ext rfl (funext fun i => congrFun (G.mono (s i)) p)
lemma push_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in B.ranges, ‖fderiv ℝ G.push z‖ ≤ C + ‖fderiv ℝ G.state z‖ := by
  let A := G.free.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ B.X B.Y)
  refine ⟨‖A‖,norm_nonneg _,?_⟩
  filter_upwards [G.analytic] with z hz
  have hh := A.hasFDerivAt.prodMk hz.differentiableAt.hasFDerivAt
  change HasFDerivAt G.push _ z at hh
  rw [hh.fderiv,ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : B.X × B.Y → E}
theorem read_slope (hf : G.W.AnalyticRead F) :
    (∀ᶠ z in B.ranges, DifferentiableAt ℝ F z) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in B.ranges, ‖fderiv ℝ F z‖ ≤ C + ‖fderiv ℝ G.state z‖/2 := by
  obtain ⟨I,hI,s,f,hs,hh,he⟩ := hf
  have ht : Tendsto (G.W.args s) B.ranges (𝓝 (B.b,0)) :=
    tendsto_snd.prodMk_nhds (tendsto_pi_nhds.mpr fun i => G.W.small (hs i) _)
  let C := ‖fderiv ℝ f (B.b,0)‖+1
  have hC : 0 < C := by unfold C; positivity
  have hb := (hh.fderiv.continuousAt.tendsto.comp ht).norm.eventually_le_const (lt_add_one _)
  have hm := ((D.powers_derivative hs G.c).comp G.goes).norm
  rw [norm_zero] at hm
  have hq := hm.eventually_le_const (by positivity : (0:ℝ)<1/(2*C))
  obtain ⟨A,hA,hu⟩ := G.push_bound
  let T := ContinuousLinearMap.snd ℝ B.X B.Y
  let J := C * ‖T‖ + A/2
  have hJ : 0 ≤ J := by unfold J; positivity
  suffices ∀ᶠ z in B.ranges, DifferentiableAt ℝ F z ∧ ‖fderiv ℝ F z‖ ≤ J + ‖fderiv ℝ G.state z‖/2 from
    ⟨this.mono (fun _ h => h.1),J,hJ,this.mono (fun _ h => h.2)⟩
  filter_upwards [G.smooth,ht.eventually hh.eventually_analyticAt,hb,hq,hu,eventually_bind.mp he] with z hz hf hb hq hu he
  let U := fderiv ℝ (D.powers s) (G.push z)
  let V := fderiv ℝ G.push z
  have hx : HasFDerivAt (G.W.args s) (T.prod (U.comp V)) z := by
    rw [G.args_eq]
    exact hasFDerivAt_snd.prodMk ((D.powers_analytic _ _).differentiableAt.hasFDerivAt.comp z hz.differentiableAt.hasFDerivAt)
  have hd := (hf.differentiableAt.hasFDerivAt.comp z hx).congr_of_eventuallyEq (Filter.EventuallyEq.symm he)
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.fderiv]
  apply le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
  rw [ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  calc
    _ ≤ C * (‖T‖ + ‖U.comp V‖) := mul_le_mul hb (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))) ((norm_nonneg _).trans (le_max_left _ _)) hC.le
    _ ≤ C * (‖T‖ + 1/(2*C) * (A + ‖fderiv ℝ G.state z‖)) := by
      gcongr
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hq hu (norm_nonneg _) (by positivity))
    _ = _ := by unfold J; field_simp; ring
variable {G}
theorem Regular.tame (h : G.Regular) : G.Tame := by
  obtain ⟨hd,C,hC,hb⟩ := G.read_slope h.2
  exact ⟨hd,2*C,by positivity,hb.mono fun _ hx => by linarith⟩
theorem Tame.read {F : B.X × B.Y → E} (h : G.Tame) (hf : G.W.AnalyticRead F) : BoundedSlope B.ranges F := by
  obtain ⟨hd,C,hC,hb⟩ := G.read_slope hf
  obtain ⟨A,hA,ha⟩ := h.bound
  exact ⟨hd,C+A/2,by positivity,(hb.and ha).mono fun _ hx => by linarith [hx.1,hx.2]⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.RegularSlope
section -- module Hilbert16.Flags.RegularGraphPull
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
lemma StateGraph.scales_analytic : G.W.Analytic :=
  G.smooth.mono fun _ hx i => ((D.spec i.rev).1 _).comp hx
namespace GraphLift
variable {G} {w : ℕ → ℝ} (P : GraphLift G w)
theorem old_scale (i : Fin (D.n+1)) :
    G.W.Z i ∘ P.old = P.graph.W.Z (P.T.index i.rev).rev := by
  funext z
  change D.node i.rev (G.push (P.old z)) = P.E.node (P.T.index i.rev).rev.rev (P.push z)
  rw [Fin.rev_rev,← P.square,← P.R.exact_node]
  exact congrFun (P.T.exact_node i.rev) (P.push z)
theorem regular_pull : G.W.Pull P.graph.W P.old where
  ambient := Box.nearby_map P.goes (Eventually.of_forall fun _ => P.old.continuous.continuousAt)
  ordinary := P.graph.W.read_ordinary analyticAt_fst
  scales i := by
    rw [P.old_scale]
    exact Scales.forms_le_corrected (P.graph.W.scale_mem _)
theorem regular_state (h : G.Regular) : P.graph.W.AnalyticRead P.graph.state :=
  ((P.regular_pull.read G.scales_analytic P.graph.scales_analytic h.2).prod
    (P.graph.W.read_ordinary analyticAt_snd)).map P.T.add.fill.analyticAt
theorem pull_derivatives {f : B.Scalar} (hf : G.W.Derivatives f) : P.graph.W.Derivatives (f ∘ P.old) := by
  have ht := P.regular_pull.ambient.eventually hf.analytic
  refine ⟨ht.mono (fun _ hx => hx.comp (P.old.analyticAt _)),fun v => ?_⟩
  refine (P.regular_pull.regular G.scales_analytic P.graph.scales_analytic (hf.regular (P.old v))).congr ?_
  filter_upwards [ht] with x hx
  exact congrArg (fun d : P.box.X × P.box.Y →L[ℝ] ℝ => d v)
    (hx.differentiableAt.hasFDerivAt.comp x P.old.hasFDerivAt).fderiv.symm
theorem regular_width (h : G.Regular) : P.graph.W.Regular (P.T.width ∘ P.push) := by
  have hp : P.E.W.Pull P.graph.W P.push := by
    refine ⟨Box.nearby_map P.graph.goes (P.graph.smooth.mono fun _ h => h.continuousAt),P.regular_state h,?_⟩
    exact fun i => Scales.forms_le_corrected (P.graph.W.scale_mem i)
  exact hp.regular P.E.differential.analytic P.graph.scales_analytic
    (P.E.W.regular_exp (P.E.W.forms.neg_mem P.T.log_form))
end GraphLift
end Hilbert16.Insertion
end
end -- module Hilbert16.Flags.RegularGraphPull
section -- module Hilbert16.Interior.BridgeAtom
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
public abbrev space (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] : FiniteSpace :=
  {X := X}
public structure Atom where
  A : FiniteSpace
  B : FiniteSpace
  box : Set A.X
  openBox : IsOpen box
  f : A.X → B.X
  extension : AnalyticOnNhd ℝ f (closure box)
namespace Atom
variable (a b : Atom)
theorem analytic : AnalyticOnNhd ℝ a.f a.box := a.extension.mono subset_closure
public abbrev prod : Atom where
  A := space (a.A.X × b.A.X)
  B := space (a.B.X × b.B.X)
  box := a.box ×ˢ b.box
  openBox := a.openBox.prod b.openBox
  f z := (a.f z.1,b.f z.2)
  extension := by
    intro w hw
    have h := closure_minimal (Set.prod_mono subset_closure subset_closure)
      (isClosed_closure.prod isClosed_closure) hw
    exact ((a.extension _ h.1).comp analyticAt_fst).prod ((b.extension _ h.2).comp analyticAt_snd)
public abbrev exponential : Atom :=
  ⟨space ℝ,space ℝ,Set.univ,isOpen_univ,Real.exp,fun _ _ => analyticAt_id.rexp'⟩
end Atom
public inductive Allowed (T : Set Atom) : Atom → Prop
  | compact {a : Atom} (h : IsCompact (closure a.box)) : Allowed T a
  | exp : Allowed T Atom.exponential
  | transfer {a : Atom} (h : a ∈ T) : Allowed T a
  | prod {a b : Atom} : Allowed T a → Allowed T b → Allowed T (a.prod b)
theorem Allowed.mono {T S : Set Atom} {a : Atom} (h : Allowed T a) (hs : T ⊆ S) : Allowed S a := by
  induction h with
  | compact h => exact .compact h
  | exp => exact .exp
  | transfer h => exact .transfer (hs h)
  | prod _ _ h k => exact .prod h k
variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a b : Atom} (r : b.A.X →L[ℝ] a.A.X) (s : a.A.X →L[ℝ] b.A.X)
  (t : b.B.X →L[ℝ] a.B.X) (hs : RightInverse s r)
  (hm : MapsTo r b.box a.box) (he : ∀ z ∈ b.box, t (b.f z) = a.f (r z))
include hs hm he in
theorem project_jet {g : a.A.X → Y} (hg : Jet a.f g) :
    ∃ h, JetPoly b.f (ContinuousLinearMap.id ℝ b.A.X) h ∧ ∀ z ∈ b.box, h z = g (r z) := by
  induction hg with
  | base => exact ⟨_,JetPoly.linear t (.leaf .base),he⟩
  | next h ih =>
    obtain ⟨g,hg,hge⟩ := ih
    obtain ⟨G,hG,hd⟩ := hg.derivative b.analytic
    refine ⟨_,hG.clmComp (.const s),fun z hz => ?_⟩
    have hg' := (h.analytic a.analytic _ (hm hz)).differentiableAt.hasFDerivAt.comp z r.hasFDerivAt
    have hval := (hd _ hz).unique (hg'.congr_of_eventuallyEq ((b.openBox.eventually_mem hz).mono fun x hx => hge x hx))
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.comp_apply,hval,hs w]
include hs hm he in
theorem project_poly {q : X →L[ℝ] b.A.X} {g : X → Y} (hg : JetPoly a.f (r.comp q) g) :
    ∃ h, JetPoly b.f q h ∧ EqOn h g (q ⁻¹' b.box) := by
  induction hg with
  | leaf hj =>
    obtain ⟨g,hg,hge⟩ := project_jet r s t hs hm he hj
    exact ⟨_,hg.pull q,fun _ h => hge _ h⟩
  | const c => exact ⟨_,.const c,fun _ _ => rfl⟩
  | var => exact ⟨_,.var,fun _ _ => rfl⟩
  | linear u _ h =>
    obtain ⟨_,h,hh⟩ := h
    exact ⟨_,h.linear u,fun _ hx => congrArg u (hh hx)⟩
  | add _ _ h k =>
    obtain ⟨_,h,hh⟩ := h
    obtain ⟨_,k,hk⟩ := k
    exact ⟨_,h.add k,fun _ hx => congrArg₂ (·+·) (hh hx) (hk hx)⟩
  | bilin u _ _ h k =>
    obtain ⟨_,h,hh⟩ := h
    obtain ⟨_,k,hk⟩ := k
    exact ⟨_,h.bilin u k,fun _ hx => congrArg₂ (fun x y => u x y) (hh hx) (hk hx)⟩
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeAtom
section -- module Hilbert16.Insertion.Channels
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
public def directions (f : X → Y) : List X → X → Y
  | [] => f
  | v :: l => fun x => fderiv ℝ (directions f l) x v
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
public abbrev baseGraph := StateGraph.initial (System.start C) (System.total_start C)
public abbrev initialRing : Subring C.box.Scalar :=
  (baseGraph C).physical (Complexify.incline C.box.Y) (System.start C).complexBG Prod.snd
public def atHits := atTop.bind (fun i => 𝓝 (C.box.atHit i))
theorem base_weight : (baseGraph C).W = C.weights := by
  have he : (baseGraph C).W.Z = C.weights.Z := funext fun i => System.start_node C i.rev
  exact Scales.equal he rfl
theorem regular_ring {f : C.box.Scalar} (h : C.weights.Regular f) : f ∈ initialRing C := by
  have hc := (System.start C).physical_initial (System.total_start C)
  rw [← base_weight] at h
  exact hc.ordinary.regular hc.probe h
/-- A family of algebras containing the convergent flag expressions.
Extra estimates required of nonconvergent germs can be built into membership. -/
public structure Rings where
  ring : ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z), Subring C.box.Scalar
  regular : ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z) {f}, C.weights.Regular f → f ∈ ring C
public abbrev physicalRings : Rings := ⟨@initialRing _ca,@regular_ring _ca⟩
public def reads (f : C.box.Scalar) (R : Rings := physicalRings) := ∃ g ∈ R.ring C, g =ᶠ[atHits C] f
public def Reads (f : C.box.X × C.box.Y → Y) (R : Rings := physicalRings) := ∀ p : Y →L[ℝ] ℝ, reads C (p ∘ f) R
public def Atom.Channels (a : Atom) (R : Rings := physicalRings) : Prop :=
  ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z) (q : (Fin n → ℝ) →L[ℝ] a.A.X),
    (∀ᶠ i in atTop, q (z (C.σ i)) ∈ a.box) → ∀ l : List a.A.X, Reads C (directions a.f l ∘ q ∘ C.back) R
theorem inside {a : Atom} (q : (Fin n → ℝ) →L[ℝ] a.A.X) (h : ∀ᶠ i in atTop, q (z (C.σ i)) ∈ a.box) :
    ∀ᶠ w in atHits C, q (C.back w) ∈ a.box := by
  refine eventually_bind.mpr ?_
  filter_upwards [C.domain,h] with i hi hh
  have he : q (C.back (C.box.atHit i)) ∈ a.box := by rwa [C.hit,C.back_coords hi]
  exact (q.continuous.continuousAt.comp (C.analytic_back _).continuousAt).eventually (a.openBox.eventually_mem he)
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Insertion.Channels
section -- module Hilbert16.Flags.PresentedRegular
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.GermRing
variable {B : Box} {R : B.GermRing}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : B.X × B.Y → E} {b : E}
lemma Operates.apply (h : R.Operates) (hf : ∀ p : E →L[ℝ] ℝ, p ∘ F ∈ R.ring)
    (ht : Tendsto F B.nearby (𝓝 b)) {s : E → ℝ} (hs : AnalyticAt ℝ s b) : s ∘ F ∈ R.ring := by
  let P : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (LinearEquiv.ofFinrankEq E _ (by simp)).toContinuousLinearEquiv
  have hu := h (F := P ∘ F) (b := P b)
    (fun i => hf ((ContinuousLinearMap.proj i).comp P.toContinuousLinearMap))
    (P.continuous.continuousAt.tendsto.comp ht)
    (hs.comp_of_eq (P.symm.analyticAt _) (P.symm_apply_apply _))
  simpa only [comp_def,ContinuousLinearEquiv.symm_apply_apply] using hu
end Hilbert16.Elimination.Box.GermRing
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer Box.GermRing
variable {α I : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
  (h : G.Probe (incline B.Y) bg Prod.snd) {f : B.Scalar}
include h
theorem Probe.presented_composition [Fintype I] {s : I → Exponent (D.n+1)} (hs : ∀ i, 0 < s i)
    {g : B.Y × (I → ℝ) → ℝ} (hg : AnalyticAt ℝ g (B.b,0)) :
    g ∘ G.W.args s ∈ (G.presented bg).ring := by
  have ht := G.W.args_limit G.scales_analytic hs
  refine Operates.apply h.operates (fun p => ?_) ht hg
  let p₁ := p.comp (ContinuousLinearMap.inl ℝ B.Y (I → ℝ))
  let p₂ := p.comp (ContinuousLinearMap.inr ℝ B.Y (I → ℝ))
  have h₁ := mem (h.presented_ordinary (p₁.analyticAt _))
  have h₂ : p₂ ∘ (Prod.snd ∘ G.W.args s) ∈ (G.presented bg).ring :=
    h.operates (fun i => G.presented_monomial _ _ _ (s i)) (continuous_snd.continuousAt.tendsto.comp ht) (p₂.analyticAt _)
  refine (G.presented bg).germ ((G.presented bg).ring.add_mem h₁ h₂) (.of_forall fun w => ?_)
  change p ((G.W.args s w).1,0) + p (0,(G.W.args s w).2) = p (G.W.args s w)
  rw [← map_add]
  simp
theorem Probe.regular_signed (hf : G.W.Regular f) : f ∈ (G.presented bg).ring := by
  obtain ⟨P,I,hP,hI,A,t,ht,he⟩ := hf
  refine (G.presented bg).germ ?_ he
  rw [Scales.generated_eq_sum]
  exact (G.presented bg).ring.sum_mem (fun i _ => (G.presented bg).ring.mul_mem
    (G.presented_monomial _ _ _ _) (h.presented_composition A.pos (ht i)))
theorem Probe.regular_full (hd : G.W.Differential) (hf : G.W.Regular f) : f ∈ (G.presented bg).full :=
  closed (P := G.W.Regular) (fun _ h' => h.regular_signed h')
    (fun _ h' => (h'.derivatives hd).analytic) (fun _ h' => (h'.derivatives hd).regular) hf
theorem Probe.presented_normalize (hd : G.W.Differential) (hf : f ∈ (G.presented bg).full) (e : Exponent (D.n+1)) :
    G.W.normalize e f ∈ (G.presented bg).full := by
  have hh := h.regular_full hd (G.W.regular_monomial (-e))
  refine Box.GermRing.congr ((G.presented bg).full.mul_mem hf hh) (.of_forall fun w => ?_)
  change f w * G.W.monomial (-e) w = f w / G.W.monomial e w
  rw [eq_div_iff (G.W.pos _ _).ne',mul_assoc,← Pi.mul_apply,← Scales.add,neg_add_cancel,Scales.one,Pi.one_apply,mul_one]
end Hilbert16.Insertion.StateGraph
namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
public abbrev signedRing := ((baseGraph C).presented (System.start C).complexBG).full
theorem regular_signedRing {f : C.box.Scalar} (h : C.weights.Regular f) : f ∈ signedRing C := by
  have hc := (System.start C).physical_initial (System.total_start C)
  rw [← base_weight] at h
  exact hc.probe.regular_full (System.start C).differential h
public def signedRings : Rings := ⟨@signedRing _ca,@regular_signedRing _ca⟩
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Flags.PresentedRegular
section -- module Hilbert16.Flags.ProjectedLower
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
public structure Linked (G : StateGraph D B) (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ) : Prop where
  analytic : ∀ i, D.M.dep i → AnalyticAt ℂ (bg i) (incline B.Y B.b)
  agrees : ∀ᶠ w in B.nearby, ∀ i, D.M.dep i → bg i (incline B.Y w.2) = D.bg i (G.state w)
lemma linked_initial (ht : D.Total) : (initial D ht).Linked D.complexBG :=
  ⟨fun i _ => D.analytic_complexBG i _,.of_forall fun w i _ => D.complexBG_eq i w.2⟩
variable (h : G.Linked bg) {f : B.Scalar}
include h
lemma Linked.probe : G.Probe (incline B.Y) bg Prod.snd :=
  (standard_linked h.analytic h.agrees).probe
lemma Linked.differential : G.W.Differential := by
  apply IndependentBG.differential
  intro i hi
  exact ⟨Complex.re ∘ bg i ∘ incline B.Y,(Complex.reCLM.analyticAt _).comp
    (((h.analytic i hi).restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _)),
    h.agrees.mono fun _ hx => (congrArg Complex.re (hx i hi)).symm⟩
theorem Linked.normalized (hf : f ∈ (G.presented bg).full) :
    B.Identical f ∨ ∃ H : G.W.First f, G.W.normalize H.order f ∈ (G.presented bg).full ∧
      B.Limits (G.W.normalize H.order f) H.coeff := by
  rcases h.probe.presented_order (Box.GermRing.mem hf) with he | ⟨⟨H⟩⟩
  · exact Or.inl (Box.identical_of_nearby he)
  have hr := h.probe.presented_normalize h.differential hf H.order
  exact Or.inr ⟨H,hr,(h.probe.presented_differentiated hr).limits H.analytic H.limit⟩
variable {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m)
theorem Linked.lower (hf : F ∈ (G.presented bg).full)
    (hp : ∀ᶠ z in 𝓝 (incline A.E A.b,(A.t:ℂ)), ∀ i,
      D.M.dep i → bg i (A.complexRead z) = bg i (A.complexBase z.1)) :
    ∃ H : StateGraph D A.rest, H.c = G.c ∧ H.push =ᶠ[A.rest.nearby] G.push ∘ embed C ∧
      H.Linked (fun i => bg i ∘ A.complexBase) ∧
      ∀ f ∈ (G.presented bg).full, f ∘ embed C ∈ (H.presented (fun i => bg i ∘ A.complexBase)).full := by
  obtain ⟨H,hc,hh⟩ := G.lower C
  have hu : H.push =ᶠ[A.rest.nearby] G.push ∘ embed C := eventually_bind.mpr hh
  have hw : A.Aligned G.W H.W C.base := fun i => hu.symm.fun_comp (D.W.Z i)
  have hv := A.root_contact C
  have ht : Tendsto Prod.snd A.rest.nearby (𝓝 A.b) :=
    Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)
  have ha := (((incline A.E).continuous.continuousAt.tendsto.comp ht).prodMk_nhds
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hv.near_limit)).eventually hp
  have hg : H.Linked (fun i => bg i ∘ A.complexBase) := by
    refine ⟨fun i hi => (h.analytic i hi).comp_of_eq (A.analytic_complexBase _) A.complexBase_at,?_⟩
    filter_upwards [hu,hv.nearby.eventually h.agrees,ha] with w hu hl he i hi
    have h₀ := (he i hi).symm
    simp only [comp_apply,A.complexRead_eq] at h₀
    exact (h₀.trans (hl i hi)).trans (congrArg (Complex.ofReal ∘ D.bg i ∘ Prod.snd) hu.symm)
  exact ⟨H,hc,hu,hg,fun _ ht => h.probe.presented_full_pull (Box.GermRing.jet hf (m-1) A.dir) hv hw hg.probe hp ht⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.ProjectedLower
section -- module Hilbert16.Flags.Native
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ)
public inductive Native : (B.X × B.Y → ℂ) → Prop
  | input {F g} (h : D.M.Displaced bg (incline B.Y B.b) F g) : Native (F ∘ G.pointAt (incline B.Y) Prod.snd)
  | real {f} (h : f ∈ (G.presented bg).full) : Native (Complex.ofReal ∘ f)
  | add {f g} (h : Native f) (k : Native g) : Native (f+g)
  | mul {f g} (h : Native f) (k : Native g) : Native (f*g)
  | congr {f g} (h : Native f) (he : f =ᶠ[B.nearby] g) : Native g
lemma Native.const (c : ℂ) : G.Native bg (fun _ => c) :=
  .input (Displaced.ordinary (g := fun _ => c) analyticAt_const)
variable {G bg} {f : B.X × B.Y → ℂ}
lemma Native.sum {I : Type} (s : Finset I) {F : I → B.X × B.Y → ℂ}
    (h : ∀ i ∈ s, G.Native bg (F i)) : G.Native bg (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Native.const _ _ 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))
variable (h : G.Linked bg)
include h
lemma Linked.native_rep (hf : G.Native bg f) :
    ∃ U, D.M.LocalSigned bg (incline B.Y B.b) U ∧ U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] f := by
  induction hf with
  | input h' =>
    obtain ⟨U,hU,he,_⟩ := h'.germ
    exact ⟨U,hU.signed,he.comp_tendsto h.probe.interior⟩
  | real h' =>
    obtain ⟨U,J,hj,hU,he⟩ := Box.GermRing.mem h'
    exact ⟨U,⟨J,hj,hU⟩,he⟩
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
    exact ⟨U,hU,hf.trans he⟩
lemma Linked.native_velocity (v : B.X × B.Y) (p : Point D.n (ComplexSpace B.Y) →L[ℂ] ℂ) :
    G.Native bg (fun x => p (fderiv ℝ (G.pointAt (incline B.Y) Prod.snd) x v)) := by
  let Y := ComplexSpace B.Y
  let ξ := (incline B.Y : B.Y → Y)
  let τ := (Prod.snd : B.X × B.Y → B.Y)
  have hz := eventually_all.mpr fun i => (h.differential i).analytic
  have ha : ∀ᶠ x in B.nearby, AnalyticAt ℝ (ξ ∘ τ) x :=
    .of_forall fun _ => ((incline B.Y).analyticAt _).comp analyticAt_snd
  have hd (i) := h.probe.regular_full h.differential ((h.differential i).regular v)
  have hm (P : Y →L[ℂ] ℂ) : G.Native bg (fun x => P (fderiv ℝ (ξ ∘ τ) x v)) := by
    let L := (incline B.Y).comp (ContinuousLinearMap.snd ℝ B.X B.Y)
    change G.Native bg (fun x => P (fderiv ℝ L x v))
    simp only [ContinuousLinearMap.fderiv]
    exact Native.const _ _ _
  let u := fun j : Fin (D.n+1) => ((Pi.single j (1:ℂ),0) : Point D.n Y)
  let f := fun j x => (Scales.diff (G.W.Z j.rev) v x : ℂ) * p (u j)
  have hf (j : Fin (D.n+1)) : G.Native bg (f j) :=
    Native.mul (.real (hd j.rev)) (Native.const _ _ _)
  let P := p.comp (ContinuousLinearMap.inr ℂ _ _)
  refine ((Native.sum Finset.univ fun i _ => hf i).add (hm P)).congr ?_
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
theorem Linked.native_analytic_input (hf : D.M.Displaced bg (incline B.Y B.b) F g) :
    ∀ᶠ x in B.nearby, AnalyticAt ℝ (F ∘ G.pointAt (incline B.Y) Prod.snd) x := by
  have ha := (standard_linked h.analytic h.agrees).velocity.analytic
  filter_upwards [ha,h.probe.interior.eventually hf.analytic] with x hx hu
  exact hu.restrictScalars.comp hx
theorem Linked.native_diff_input (hf : D.M.Displaced bg (incline B.Y B.b) F g) (v : B.X × B.Y) :
    G.Native bg (slope (F ∘ G.pointAt (incline B.Y) Prod.snd) v) := by
  have ha := (standard_linked h.analytic h.agrees).velocity.analytic
  let t := G.pointAt (incline B.Y) Prod.snd
  let b := Module.finBasis ℂ (Point D.n (ComplexSpace B.Y))
  let Q (i) := fun x => b.repr (fderiv ℝ t x v) i * lineDeriv ℂ F (t x) (b i)
  have hQ (i) : G.Native bg (Q i) :=
    (h.native_velocity v (b.coord i).toContinuousLinearMap).mul (.input (hf.line (b i)))
  refine (Native.sum Finset.univ (fun i _ => hQ i)).congr ?_
  filter_upwards [ha,h.probe.interior.eventually hf.analytic] with x hx hu
  have hd := ((hu.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x hx.differentiableAt.hasFDerivAt).fderiv
  simp only [slope,hd,Finset.sum_apply,Q,t,hu.differentiableAt.lineDeriv_eq_fderiv]
  change (∑ i, b.repr (fderiv ℝ t x v) i • fderiv ℂ F (t x) (b i)) = fderiv ℂ F (t x) (fderiv ℝ t x v)
  simp only [← map_smul,← map_sum,b.sum_repr]
theorem Linked.native_hol (hf : G.Native bg f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x := by
  induction hf with
  | input hf => exact h.native_analytic_input hf
  | real h' => exact (Box.GermRing.analytic h').mono fun _ ha => (Complex.ofRealCLM.analyticAt _).comp ha
  | add _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.add hx.2
  | mul _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.mul hx.2
  | congr _ he ih =>
    apply eventually_bind.mpr
    filter_upwards [ih.filter_mono B.ranges_le_nearby,eventually_bind.mp he] with x hx he
    exact (hx.congr he).eventually_analyticAt
theorem Linked.native_slope_mem (hf : G.Native bg f) (v : B.X × B.Y) :
    G.Native bg (slope f v) := by
  induction hf with
  | input hf => exact h.native_diff_input hf v
  | real h' =>
    refine (Native.real (Box.GermRing.partials h' v)).congr ?_
    filter_upwards [Box.GermRing.analytic h'] with x hx
    exact (DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v).symm
  | add hf hg ih ik =>
    refine (ih.add ik).congr ?_
    filter_upwards [h.native_hol hf,h.native_hol hg] with x hx hy
    simp only [Pi.add_apply,slope,fderiv_add hx.differentiableAt hy.differentiableAt,add_apply]
  | mul hf hg ih ik =>
    refine ((hf.mul ik).add (hg.mul ih)).congr ?_
    filter_upwards [h.native_hol hf,h.native_hol hg] with x hx hy
    simp only [Pi.add_apply,Pi.mul_apply,slope,fderiv_mul hx.differentiableAt hy.differentiableAt,add_apply,smul_apply,smul_eq_mul]
  | congr _ he ih =>
    refine ih.congr (eventually_bind.mpr ?_)
    filter_upwards [eventually_bind.mp he] with x hx
    exact (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hx).mono fun _ ht => congrArg (fun d => d v) ht
theorem Linked.native_full {f : B.Scalar} (hf : G.Native bg (Complex.ofReal ∘ f)) : f ∈ (G.presented bg).full := by
  let P := fun f : B.Scalar => G.Native bg (Complex.ofReal ∘ f)
  have ha (f : B.Scalar) (hf : P f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x :=
    (h.native_hol hf).mono fun _ hx => (Complex.reCLM.analyticAt _).comp hx
  refine Box.GermRing.closed (P := P) ?_ ha ?_ hf
  · intro f hf
    obtain ⟨U,⟨J,hj,hu⟩,he⟩ := h.native_rep hf
    exact ⟨U,J,hj,hu,he⟩
  intro f hf v
  refine (h.native_slope_mem hf v).congr ?_
  filter_upwards [ha f hf] with x hx
  exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v
theorem Linked.model_full {f : B.Scalar} {J : Set (ComplexSpace B.Y)} (P : D.M.Model bg J)
    (hj : J ∈ 𝓝 (incline B.Y B.b))
    (he : P.value ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ f) :
    f ∈ (G.presented bg).full :=
  h.native_full ((Native.input (P.displaced hj)).congr he)
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Native
section -- module Hilbert16.Flags.ModelEmbed
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {g : Frame β} {n q : ℕ}
public structure RateMap (L : Layout f l n) (H : Layout g m q) where
  index : Fin (n+1) → Fin (q+1)
  inc : StrictMono index
  dep : ∀ i, L.dep i → H.dep (index i)
variable {L : Layout f l n} {H : Layout g m q}
namespace RateMap
variable (R : L.RateMap H)
public def weights (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (j : Fin (q+1)) :=
  ∑ i ∈ Finset.Iio r, if R.index i = j then c i else 0
lemma weights_dep {r : Fin (n+1)} {c : Fin (n+1) → ℝ} {j : Fin (q+1)}
    (h : ∀ i < r, c i ≠ 0 → L.dep i) (hj : R.weights r c j ≠ 0) : H.dep j := by
  by_contra hn
  apply hj
  refine Finset.sum_eq_zero fun i hi => ?_
  split
  · rename_i he
    by_contra hh
    exact hn (he ▸ R.dep _ (h _ (Finset.mem_Iio.mp hi) hh))
  rfl
lemma weights_sum (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (w : Fin (q+1) → ℂ) :
    (∑ j ∈ Finset.Iio (R.index r), (R.weights r c j:ℂ)*w j) =
      ∑ i ∈ Finset.Iio r, (c i:ℂ)*w (R.index i) := by
  simp only [weights,Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : R.index i ∈ Finset.Iio (R.index r) := Finset.mem_Iio.mpr (R.inc (Finset.mem_Iio.mp hi))
  rw [Finset.sum_eq_single_of_mem (R.index i) he]
  · simp
  exact fun j _ hj => by rw [if_neg hj.symm,Complex.ofReal_zero,zero_mul]
public def project {X Y : Type} (p : X → Y) (x : Point q X) : Point n Y := (x.1 ∘ R.index,p x.2)
end RateMap
namespace Model
variable {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  {bg : Fin (n+1) → Y → ℂ} {bh : Fin (q+1) → X → ℂ} {J : Set Y} {K : Set X}
  (P : L.Model bg J) (R : L.RateMap H) {p : X → Y}
  (hp : AnalyticOnNhd ℂ p K) (hk : MapsTo p K J) (hb : ∀ i, AnalyticOnNhd ℂ (bh i) K)
public def embed : H.Model bh K where
  r := R.index P.r
  c := R.weights P.r P.c
  γ := P.γ
  ρ := P.ρ
  pos := P.pos
  rate := P.rate
  dep := R.dep P.r P.dep
  support := fun _ _ hj => R.weights_dep P.support hj
  a := P.a ∘ p
  endpt := P.endpt ∘ Prod.map id p
  g := fun v u m => P.g v u m ∘ p
  E := P.E
  background := hb
  affine _ hu := (P.affine _ (hk hu)).comp (hp _ hu)
  analytic v u h m _ ht := (P.analytic v u h m _ (hk ht)).comp (hp _ ht)
  bound v u h m _ ht := P.bound v u h m _ (hk ht)
  endpoint u Q hq hs := by
    obtain ⟨S,hS,hc,hm⟩ := hs
    obtain ⟨⟨C,hC⟩,ha⟩ := P.endpoint (p ∘ u) Q hq
      ⟨p '' S,image_subset_iff.mpr (hS.trans hk),hc.image_of_continuousOn (hp.continuousOn.mono hS),
        hm.mono fun _ hx => mem_image_of_mem _ hx⟩
    refine ⟨⟨C,?_⟩,ha⟩
    filter_upwards [hC,hm] with t ht hm
    have hu : AnalyticAt ℂ (Prod.map id p) (Q t,u t) :=
      analyticAt_fst.prod ((hp _ (hS hm)).comp_of_eq analyticAt_snd rfl)
    exact ⟨ht.1.comp_of_eq hu rfl,ht.2⟩
lemma embed_action (w : Point q X) : (P.embed R hp hk hb).action w = P.action (R.project p w) := by
  unfold action charge
  change P.ρ*w.1 (R.index P.r) + ((∑ j ∈ Finset.Iio (R.index P.r), (R.weights P.r P.c j:ℂ) * w.1 j) + P.a (p w.2)) = _
  rw [R.weights_sum]
  rfl
lemma embed_value : (P.embed R hp hk hb).value = P.value ∘ R.project p := by
  funext w
  rw [value,P.embed_action]
  rfl
end Model
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ModelEmbed
section -- module Hilbert16.Flags.RateCover
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Chart
open Flags Complexify
variable (C E : Chart)
public def positive (i : Fin C.n) := 0 < C.W.Z i.rev 0
public structure Cover (g : E.box.X × E.box.Y → C.box.X × C.box.Y) where
  ambient : Tendsto g E.box.nearby C.box.nearby
  goes : Tendsto g E.box.ranges C.box.ranges
  index : Fin C.n → Fin E.n
  dep : ∀ i, C.positive i → E.positive (index i)
  scale : ∀ i, C.W.Z i.rev ∘ g =ᶠ[E.box.nearby] E.W.Z (index i).rev
  ord : ComplexSpace E.box.Y → ComplexSpace C.box.Y
  analytic : AnalyticAt ℂ ord (incline E.box.Y E.box.b)
  base : ord (incline E.box.Y E.box.b) = incline C.box.Y C.box.b
  real : ∀ᶠ w in E.box.nearby, ord (incline E.box.Y w.2) = incline C.box.Y (g w).2
public def Cover.refl : C.Cover C id :=
  ⟨tendsto_id,tendsto_id,id,fun _ h => h,fun _ => .rfl,id,analyticAt_id,rfl,.of_forall fun _ => rfl⟩
variable {C E} {g : E.box.X × E.box.Y → C.box.X × C.box.Y} (P : C.Cover E g)
public def Cover.comp {F : Chart} {h : F.box.X × F.box.Y → E.box.X × E.box.Y} (Q : E.Cover F h) :
    C.Cover F (g ∘ h) where
  ambient := P.ambient.comp Q.ambient
  goes := P.goes.comp Q.goes
  index := Q.index ∘ P.index
  dep i hi := Q.dep _ (P.dep i hi)
  scale i := ((P.scale i).comp_tendsto Q.ambient).trans (Q.scale _)
  ord := P.ord ∘ Q.ord
  analytic := P.analytic.comp_of_eq Q.analytic Q.base
  base := (congrArg P.ord Q.base).trans P.base
  real := (Q.real.and (Q.ambient.eventually P.real)).mono fun _ h => (congrArg P.ord h.1).trans h.2
lemma strict_scales {i j : Fin C.n} (h : i < j) : ∀ᶠ w in C.box.ranges, C.W.Z i.rev w < C.W.Z j.rev w := by
  have ht := (C.W.separated C.box.b _ _ (Fin.rev_lt_rev.mpr h)).bound (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [ht,(C.W.grows C.box.b j.rev).eventually_gt_atTop 0] with w ht hw
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hw] at ht
  linarith [le_abs_self (C.W.Z i.rev w)]
lemma Cover.inc : StrictMono P.index := by
  intro i j hij
  have ht : ∀ᶠ w in E.box.ranges, E.W.Z (P.index i).rev w < E.W.Z (P.index j).rev w := by
    filter_upwards [P.goes.eventually (strict_scales hij),(P.scale i).filter_mono E.box.ranges_le_nearby,
      (P.scale j).filter_mono E.box.ranges_le_nearby] with w hw hi hj
    rwa [← hi,← hj]
  have : E.box.ranges.NeBot := E.box.hits.neBot
  rcases lt_trichotomy (P.index i) (P.index j) with h|h|h
  · exact h
  · rw [h] at ht
    exact (lt_irrefl _ ht.exists.choose_spec).elim
  obtain ⟨_,ha,hb⟩ := (ht.and (strict_scales h)).exists
  exact (lt_asymm ha hb).elim
end Hilbert16.Elimination.Chart
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination
variable {α β : Type} {B J : Box} {D : System α} {V : System β} (G : StateGraph D B) (H : StateGraph V J)
lemma positive_iff (i : Fin (D.n+1)) : G.chart.positive i ↔ D.M.dep i := by
  change 0 < D.node i.rev.rev (G.push 0) ↔ _
  rw [Fin.rev_rev]
  by_cases hi : D.M.dep i
  · rw [D.dependent hi]
    exact iff_of_true (Real.exp_pos _) hi
  rw [D.free_node hi]
  change 0 < G.free 0 (D.index hi) ↔ _
  rw [map_zero]
  exact iff_of_false (lt_irrefl _) hi
variable {G H} {g : J.X × J.Y → B.X × B.Y}
public def rateMap (P : G.chart.Cover H.chart g) : D.M.RateMap V.M :=
  ⟨P.index,P.inc,fun i h => (H.positive_iff _).mp (P.dep _ ((G.positive_iff i).mpr h))⟩
lemma rateMap_matches (P : G.chart.Cover H.chart g) :
    (rateMap P).project P.ord ∘ H.pointAt (incline J.Y) Prod.snd =ᶠ[J.nearby]
      G.pointAt (incline B.Y) Prod.snd ∘ g := by
  filter_upwards [eventually_all.mpr P.scale,P.real] with w hw he
  exact Prod.ext (funext fun i => congrArg Complex.ofReal (hw i).symm) he
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.RateCover
section -- module Hilbert16.Flags.CoverRing
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Chart
open Flags Complexify Insertion Box.GermRing
variable (C : Chart)
public def Universal (f : C.Scalar) : Prop :=
  ∀ {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {bg}, G.Linked bg →
    ∀ {g}, C.Cover G.chart g → f ∘ g ∈ (G.presented bg).ring
public def universal : C.box.GermRing where
  ring :=
    { carrier := C.Universal
      zero_mem' := by intro α D B G bg h g p; exact (G.presented bg).ring.zero_mem
      one_mem' := by intro α D B G bg h g p; exact (G.presented bg).ring.one_mem
      add_mem' := by intro f k hf hk α D B G bg h g p; exact (G.presented bg).ring.add_mem (hf h p) (hk h p)
      neg_mem' := by intro f hf α D B G bg h g p; exact (G.presented bg).ring.neg_mem (hf h p)
      mul_mem' := by intro f k hf hk α D B G bg h g p; exact (G.presented bg).ring.mul_mem (hf h p) (hk h p) }
  constants := by intro c α D B G bg h g p; exact (G.presented bg).constants c
  germ := by intro f k hf he α D B G bg h g p; exact (G.presented bg).germ (hf h p) (he.comp_tendsto p.ambient)
lemma universal_operations : C.universal.Operates := by
  intro I _ F b s hf ht hs α D B G bg h g P
  exact h.probe.operates (F := F ∘ g) (fun i => hf i h P) (ht.comp P.ambient) hs
variable {C} {E : Chart} {g : E.box.X × E.box.Y → C.box.X × C.box.Y} (P : C.Cover E g) {f : C.Scalar}
include P in
lemma Cover.ring (h : f ∈ C.universal.ring) : f ∘ g ∈ E.universal.ring := by
  intro α D B G bg hg k Q
  exact h hg (P.comp Q)
lemma Cover.linear {a : E.box.X × E.box.Y →L[ℝ] C.box.X × C.box.Y} (P : C.Cover E a)
    (hf : f ∈ C.universal.full) : f ∘ a ∈ E.universal.full := by
  intro k
  induction k generalizing f with
  | zero => exact ⟨P.ring (mem hf),(P.ambient.eventually (Box.GermRing.analytic hf)).mono (fun _ hx => hx.comp (a.analyticAt _))⟩
  | succ k ih =>
    refine ⟨ih hf,fun v => (ih (partials hf (a v))).congr ?_⟩
    filter_upwards [P.ambient.eventually (Box.GermRing.analytic hf)] with x hx
    exact (DFunLike.congr_fun (hx.differentiableAt.hasFDerivAt.comp x a.hasFDerivAt).fderiv v).symm
include P in
theorem Cover.regular_pull : C.W.Pull E.W g := by
  refine ⟨P.ambient,?_,fun i => ?_⟩
  · let p := project C.box.Y Complex.reCLM
    have ht := (p.analyticAt _).comp ((P.analytic.restrictScalars (𝕜 := ℝ)).comp ((incline E.box.Y).analyticAt _))
    refine (E.W.read_ordinary ht).congr ?_
    filter_upwards [P.real] with w hw
    exact (congrArg p hw).trans (project_re _ _)
  have he := P.scale i.rev
  rw [Fin.rev_rev] at he
  obtain ⟨a,ha⟩ := Scales.forms_le_corrected (E.W.scale_mem (P.index i.rev).rev)
  exact ⟨a,ha.congr (he.symm.add .rfl)⟩
theorem universal_regular (hd : C.W.Differential) (hf : C.W.Regular f) : f ∈ C.universal.full := by
  refine closed (P := C.W.Regular) ?_ (fun _ h => (h.derivatives hd).analytic)
    (fun _ h => (h.derivatives hd).regular) hf
  intro f hf α D B G bg h g P
  exact h.probe.regular_signed (P.regular_pull.regular hd.analytic G.scales_analytic hf)
theorem universal_sub (σ : ℕ → ℕ) (hs : StrictMono σ) : (C.sub σ hs).universal.full = C.universal.full := by
  let a := ContinuousLinearMap.id ℝ (C.box.X × C.box.Y)
  have h : C.Cover (C.sub σ hs) a := ⟨tendsto_id,tendsto_id,id,fun _ h => h,fun _ => .rfl,id,analyticAt_id,rfl,.of_forall fun _ => rfl⟩
  have k : (C.sub σ hs).Cover C a := ⟨tendsto_id,tendsto_id,id,fun _ h => h,fun _ => .rfl,id,analyticAt_id,rfl,.of_forall fun _ => rfl⟩
  exact le_antisymm (fun _ hf => k.linear hf) (fun _ hf => h.linear hf)
end Hilbert16.Elimination.Chart
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg) {f : B.Scalar}
include h
theorem Linked.universal_le : G.chart.universal.full ≤ (G.presented bg).full := by
  intro f hf
  refine closed (P := fun f => f ∈ G.chart.universal.full) ?_ (fun _ h => Box.GermRing.analytic h)
    (fun _ h => partials h) hf
  intro f hf
  exact (mem hf) h (Chart.Cover.refl _)
theorem Linked.universal_inv (hf : f ∈ G.chart.universal.full) (hs : B.Stable f) : f⁻¹ ∈ G.chart.universal.full := by
  obtain ⟨c,hc,ht⟩ := hs
  have hb := Box.bounded_slice (G := f) (ht.abs.eventually (eventually_le_nhds (lt_add_one _)))
  obtain ⟨a,ha⟩ := h.probe.bounded_limit (mem (h.universal_le hf)) hb
  have : B.slices.NeBot := by unfold Box.slices; infer_instance
  have he := tendsto_nhds_unique ht ((ha.mono_left B.ranges_le_nearby).comp (B.slice_limit B.b))
  exact inverse G.chart.universal_operations hf ha (he ▸ hc)
theorem Linked.universal_normalize (hf : f ∈ G.chart.universal.full) (e : Exponent (D.n+1)) :
    G.W.normalize e f ∈ G.chart.universal.full := by
  have hh := Chart.universal_regular (C := G.chart) h.differential (G.W.regular_monomial (-e))
  refine Box.GermRing.congr (G.chart.universal.full.mul_mem hf hh) (.of_forall fun w => ?_)
  change f w * G.W.monomial (-e) w = f w / G.W.monomial e w
  rw [eq_div_iff (G.W.pos _ _).ne',mul_assoc,← Pi.mul_apply,← Scales.add,neg_add_cancel,Scales.one,Pi.one_apply,mul_one]
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.CoverRing
section -- module Hilbert16.Insertion.Parameter
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box
variable {α : Type} {D : System α} {B : Box}
public structure Parameter where
  σ : ℕ → ℕ
  inc : StrictMono σ
  u : ℕ → ℝ
  c : ℝ
  lim : Tendsto u atTop (𝓝 c)
namespace Parameter
variable (P : Parameter) (B : Box)
public abbrev box : Box where
  X := B.X
  Y := B.Y × ℝ
  free := B.free
  x := B.x ∘ P.σ
  y := fun i => (B.y (P.σ i),P.u i)
  b := (B.b,P.c)
  hx := B.hx.comp P.inc.tendsto_atTop
  hy := (B.hy.comp P.inc.tendsto_atTop).prodMk_nhds P.lim
public def old : (P.box B).X × (P.box B).Y →L[ℝ] B.X × B.Y :=
  (ContinuousLinearMap.fst _ _ _).prod
    ((ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _))
public def value : (P.box B).X × (P.box B).Y →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _)
theorem values : Tendsto (P.value B) (P.box B).ranges (𝓝 P.c) :=
  (continuous_snd.tendsto _).comp tendsto_snd
theorem goes : Tendsto (P.old B) (P.box B).ranges B.ranges :=
  tendsto_fst.prodMk ((continuous_fst.tendsto _).comp tendsto_snd)
variable {B}
public def graph (G : StateGraph D B) : StateGraph D (P.box B) where
  seeds := (fun f => f ∘ P.old B) '' G.seeds
  free := G.free
  state := G.state ∘ P.old B
  c := G.c
  total := G.total
  inputs := G.inputs
  target := G.target.comp (P.goes B)
  analytic := ((P.goes B).eventually G.analytic).mono fun z h => h.comp ((P.old B).analyticAt z)
  bounded y := by
    obtain ⟨K,hK,h⟩ := G.bounded y.1
    exact ⟨K,hK,(tendsto_fst.prodMk ((continuous_fst.tendsto y).comp tendsto_snd)).eventually h⟩
variable (A : B.Axis)
public def extend (_P : Parameter) (A : B.Axis) : ((A.E × ℝ) × ℝ) ≃ₗ[ℝ] (B.Y × ℝ) where
  toFun q := (A.e (q.1.1,q.2),q.1.2)
  invFun q := (((A.e.symm q.1).1,q.2),(A.e.symm q.1).2)
  left_inv q := by simp
  right_inv q := by simp
  map_add' u v := Prod.ext (A.e.map_add (u.1.1,u.2) (v.1.1,v.2)) rfl
  map_smul' r v := Prod.ext (A.e.map_smul r (v.1.1,v.2)) rfl
public abbrev axis : (P.box B).Axis :=
  ⟨A.E × ℝ,(P.extend A).toContinuousLinearEquiv,(A.origin,0)⟩
public def lower : (P.axis A).rest.X × (P.axis A).rest.Y →L[ℝ] A.rest.X × A.rest.Y :=
  (ContinuousLinearMap.fst _ _ _).prod
    ((ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _))
theorem square_axis (u : (P.axis A).rest.X × (P.axis A).rest.Y) (v : ℝ) :
    P.old B ((P.axis A).put (u,v)) = A.put (P.lower A u,v) := rfl
theorem time : (P.axis A).t = A.t := rfl
theorem lower_goes : Tendsto (P.lower A) (P.axis A).rest.ranges A.rest.ranges :=
  tendsto_fst.prodMk ((continuous_fst.tendsto (P.axis A).rest.b).comp tendsto_snd)
theorem base : (P.axis A).rest.b = (A.b,P.c) := Prod.ext rfl (sub_zero _)
theorem anchor (i) : (P.axis A).rest.y i = (A.y (P.σ i),P.u i) := Prod.ext rfl (sub_zero _)
theorem dim : (P.axis A).rest.dim = B.dim := by
  rw [← A.dim]
  simp only [Box.dim,Axis.rest,axis,Module.finrank_prod,Module.finrank_self]
public abbrev trial : (P.axis A).rest.Axis :=
  ⟨A.E, ContinuousLinearEquiv.refl ℝ _,0⟩
@[simp] theorem coords (z) : (P.trial A).coords z = z := sub_zero _
@[simp] theorem read (z) : (P.trial A).read z = z := zero_add _
end Parameter
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Parameter
section -- module Hilbert16.Flags.CoverInsertion
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Complexify Elimination Box.GermRing
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
namespace Parameter
variable (P : Parameter)
public def cover : G.chart.Cover (P.graph G).chart (P.old B) where
  ambient := Box.nearby_map (P.goes B) (Eventually.of_forall fun _ => (P.old B).continuous.continuousAt)
  goes := P.goes B
  index := id
  dep _ h := h
  scale _ := .rfl
  ord := extendArrow (ContinuousLinearMap.fst ℝ B.Y ℝ)
  analytic := ContinuousLinearMap.analyticAt _ _
  base := extendArrow_eq _ _
  real := .of_forall fun _ => extendArrow_eq _ _
theorem universal {f : B.Scalar} (hf : f ∈ G.chart.universal.full) :
    f ∘ P.old B ∈ (P.graph G).chart.universal.full := (P.cover G).linear hf
public def background (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ) (i) := bg i ∘ (P.cover G).ord
theorem linked {bg} (h : G.Linked bg) : (P.graph G).Linked (P.background G bg) := by
  refine ⟨fun i hi => (h.analytic i hi).comp_of_eq (P.cover G).analytic (P.cover G).base,?_⟩
  filter_upwards [(P.cover G).real,(P.cover G).ambient.eventually h.agrees] with w he ha i hi
  exact (congrArg (bg i) he).trans (ha i hi)
end Parameter
namespace GraphLift
variable {G} {w : ℕ → ℝ} (P : GraphLift G w)
lemma old_index (i : Fin (D.n+1)) : G.W.Z i.rev ∘ P.old = P.graph.W.Z (P.T.index i).rev := by
  simpa only [Fin.rev_rev] using P.old_scale i.rev
public def cover : G.chart.Cover P.graph.chart P.old where
  ambient := P.regular_pull.ambient
  goes := P.goes
  index := P.T.index
  dep i hi := by
    change 0 < P.graph.W.Z (P.T.index i).rev 0
    rw [← P.old_index,comp_apply,map_zero]
    exact hi
  scale i := EventuallyEq.of_eq (P.old_index i)
  ord := extendArrow (ContinuousLinearMap.fst ℝ B.Y P.T.add.Extra)
  analytic := ContinuousLinearMap.analyticAt _ _
  base := extendArrow_eq _ _
  real := .of_forall fun _ => extendArrow_eq _ _
theorem universal {f : B.Scalar} (hf : f ∈ G.chart.universal.full) :
    f ∘ P.old ∈ P.graph.chart.universal.full := P.cover.linear hf
end GraphLift
end Hilbert16.Insertion
end
end -- module Hilbert16.Flags.CoverInsertion
section -- module Hilbert16.Flags.AxisNearby
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination
open Flags
theorem nearby_append {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [LocallyCompactSpace Y] {l : Filter X} {k : Filter Z} {y : Y} {g : X × Y → Z}
    (hg : Continuous g) (ht : Tendsto g (l ×ˢ 𝓝 y) k) :
    Tendsto g (l.bind 𝓝 ×ˢ 𝓝 y) (k.bind 𝓝) := by
  intro s hs
  have h : interior s ∈ k := (eventually_bind.mp hs).mono fun _ hx => mem_interior_iff_mem_nhds.mpr hx
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp (ht h)
  obtain ⟨K,hK,hc,hv⟩ := Layout.compact_refine hV
  let W := {x | ∀ t ∈ K, g (x,t) ∈ s}
  have hW : W ∈ l.bind 𝓝 := by
    apply eventually_bind.mpr
    filter_upwards [hU] with x hx
    have he : ∀ᶠ p in 𝓝 x ×ˢ 𝓝ˢ K, g p ∈ s := hc.mem_prod_nhdsSet_of_forall fun t ht => by
      rw [← nhds_prod_eq]
      exact hg.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (hUV (show (x,t) ∈ U ×ˢ V from ⟨hx,hv ht⟩)))
    exact eventually_prod_principal_iff.mp (he.filter_mono (Filter.prod_mono le_rfl principal_le_nhdsSet))
  exact mem_prod_iff.mpr ⟨W,hW,K,hK,fun _ h => h.1 _ h.2⟩
lemma Box.Axis.put_nearby {B : Box} (A : B.Axis) :
    Tendsto A.put (A.rest.nearby ×ˢ 𝓝 A.t) B.nearby :=
  nearby_append (continuous_iff_continuousAt.mpr fun _ => (A.analytic _).continuousAt) A.put_limit
end Hilbert16.Elimination
namespace Hilbert16.Insertion.Parameter
open Flags Complexify Elimination
variable (P : Parameter) (B : Box)
public def join (w : (B.X × B.Y) × ℝ) : (P.box B).X × (P.box B).Y := (w.1.1,w.1.2,w.2)
public def split (w : (P.box B).X × (P.box B).Y) := (P.old B w,P.value B w)
theorem join_limit : Tendsto (P.join B) (B.ranges ×ˢ 𝓝 P.c) (P.box B).ranges :=
  (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)
theorem join_nearby : Tendsto (P.join B) (B.nearby ×ˢ 𝓝 P.c) (P.box B).nearby :=
  nearby_append ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    (P.join_limit B)
theorem split_nearby : Tendsto (P.split B) (P.box B).nearby (B.nearby ×ˢ 𝓝 P.c) :=
  (Box.nearby_map (P.goes B) (.of_forall fun _ => (P.old B).continuous.continuousAt)).prodMk
    (Box.tendsto_nearby (P.values B) (.of_forall fun _ => (P.value B).continuous.continuousAt))
public def complexJoin (w : ComplexSpace B.Y × ℂ) :=
  extendArrow (ContinuousLinearMap.inl ℝ B.Y ℝ) w.1 + w.2 • incline (P.box B).Y (0,1)
lemma analytic_complexJoin (w) : AnalyticAt ℂ (P.complexJoin B) w :=
  (((extendArrow (ContinuousLinearMap.inl ℝ B.Y ℝ)).analyticAt _).comp analyticAt_fst).add
    (analyticAt_snd.smul analyticAt_const)
lemma complexJoin_eq (y : B.Y) (t : ℝ) :
    P.complexJoin B (incline B.Y y,t) = incline (P.box B).Y (y,t) := by
  unfold complexJoin
  rw [extendArrow_eq]
  change incline (P.box B).Y (y,0) + t • incline (P.box B).Y (0,1) = _
  rw [← map_smul,← map_add]
  simp
lemma complexJoin_fst (w) :
    extendArrow (ContinuousLinearMap.fst ℝ B.Y ℝ) (P.complexJoin B w) = w.1 := by
  have ht : ∀ z : ComplexSpace B.Y, extendArrow (ContinuousLinearMap.fst ℝ B.Y ℝ)
      (extendArrow (ContinuousLinearMap.inl ℝ B.Y ℝ) z) = z := by
    intro z
    rw [← line_I B.Y z,line]
    simp only [map_add,map_smul,extendArrow_eq]
    rfl
  simp [complexJoin,ht,extendArrow_eq]
end Hilbert16.Insertion.Parameter
end
end -- module Hilbert16.Flags.AxisNearby
section -- module Hilbert16.Flags.VerticalCover
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Flags Complexify
variable {α β : Type} {D : System α} {T : System β} {B E : Box}
lemma System.same_nodes {p q : Space D.f} (hx : p.1 = q.1)
    (hb : ∀ i, D.M.dep i → D.bg i p.2 = D.bg i q.2) (i : Fin (D.n+1)) :
    D.node i p = D.node i q := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : D.M.dep i
    · rw [D.dependent hi,D.dependent hi,hb _ hi]
      refine congrArg (fun u => Real.exp (u + D.bg i q.2)) (Finset.sum_congr rfl fun j _ => ?_)
      by_cases hc : D.M.coeff i j = 0
      · simp [hc]
      rw [ih j ((D.M.coeff_le_child hc).trans_lt (D.M.child_lt hi))]
    rw [D.free_node hi]
    exact congrFun hx _
namespace StateGraph
variable {G : StateGraph D B} {A : B.Axis} {H : StateGraph D A.rest}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {K : B.Scalar} {u : A.rest.Scalar}
public def Projects (G : StateGraph D B) (H : StateGraph D A.rest) :=
  ∀ᶠ w in A.rest.nearby ×ˢ 𝓝 A.t, ∀ i, G.W.Z i (A.put w) = H.W.Z i w.1
lemma Linked.projects (h : G.Linked bg) (hc : A.RootGraph K u) (hw : A.Aligned G.W H.W u)
    (hp : ∀ᶠ z in 𝓝 (incline A.E A.b,(A.t:ℂ)), ∀ i,
      D.M.dep i → bg i (A.complexRead z) = bg i (A.complexBase z.1)) : G.Projects H := by
  have ht : Tendsto Prod.snd A.rest.nearby (𝓝 A.b) :=
    Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)
  have ha : ∀ᶠ w in A.rest.nearby ×ˢ 𝓝 A.t, ∀ i,D.M.dep i →
      (D.bg i (G.state (A.put w)) : ℂ) = bg i (A.complexBase (incline A.E w.1.2)) := by
    have hy : Tendsto (fun w : (A.rest.X × A.rest.Y) × ℝ => (incline A.E w.1.2,(w.2:ℂ)))
        (A.rest.nearby ×ˢ 𝓝 A.t) (𝓝 (incline A.E A.b,(A.t:ℂ))) :=
      (((incline A.E).continuous.tendsto _).comp (ht.comp tendsto_fst)).prodMk_nhds
        ((Complex.continuous_ofReal.tendsto _).comp tendsto_snd)
    filter_upwards [A.put_nearby.eventually h.agrees,hy.eventually hp] with w hw he i hi
    exact (hw _ hi).symm.trans ((congrArg (bg i) (A.complexRead_eq _ _).symm).trans (he _ hi))
  have hb := (tendsto_id.prodMk hc.near_limit).eventually ha
  filter_upwards [ha,tendsto_fst.eventually hb,tendsto_fst.eventually (eventually_all.mpr hw)] with w ha hb he i
  have hh (j) (hj : D.M.dep j) : D.bg j (G.state (A.put w)) = D.bg j (G.state (A.plan u w.1)) :=
    Complex.ofReal_injective ((ha j hj).trans (hb j hj).symm)
  exact (System.same_nodes (p := G.push (A.put w)) (q := G.push (A.plan u w.1)) rfl hh i.rev).trans (he i)
variable {I : StateGraph T E} {g : E.X × E.Y → A.rest.X × A.rest.Y}
public def axisParameter (A : B.Axis) : Parameter := ⟨id,strictMono_id,fun _ => A.t,A.t,tendsto_const_nhds⟩
public def liftAxis (A : B.Axis) (g : E.X × E.Y → A.rest.X × A.rest.Y)
    (w : ((axisParameter A).box E).X × ((axisParameter A).box E).Y) :=
  A.put (g ((axisParameter A).old E w),w.2.2)
public def Projects.cover (h : G.Projects H) (R : H.chart.Cover I.chart g) :
    G.chart.Cover ((axisParameter A).graph I).chart (liftAxis A g) := by
  let P := axisParameter A
  let J := P.box E
  let p := (P.cover I).ord
  let t := extendMap J.Y (ContinuousLinearMap.snd ℝ E.Y ℝ)
  let q := fun w : ComplexSpace J.Y => (R.ord (p w),t w)
  have he : q (incline J.Y J.b) = (incline A.E A.b,(A.t:ℂ)) :=
    Prod.ext ((congrArg R.ord (P.cover I).base).trans R.base) (extendMap_eq _ _ _)
  have ha : AnalyticAt ℂ q (incline J.Y J.b) :=
    (R.analytic.comp_of_eq (P.cover I).analytic (P.cover I).base).prod (t.analyticAt _)
  have ht := (R.ambient.prodMap tendsto_id).comp (P.split_nearby E)
  refine ⟨A.put_nearby.comp ht,A.put_limit.comp ((R.goes.comp (P.goes E)).prodMk (P.values E)),
    R.index,?_,?_,A.complexRead ∘ q,(A.analytic_complexRead _).comp ha,
    (congrArg A.complexRead he).trans A.complexBase_at,?_⟩
  · intro i hi
    exact R.dep i ((H.positive_iff _).mpr ((G.positive_iff _).mp hi))
  · intro i
    filter_upwards [ht.eventually h,(P.cover I).ambient.eventually (R.scale i)] with w hw hs
    exact (hw i.rev).trans hs
  filter_upwards [(P.cover I).real,(P.cover I).ambient.eventually R.real] with w hw hr
  have he : q (incline J.Y w.2) = (incline A.E (g (P.old E w)).2,(w.2.2:ℂ)) :=
    Prod.ext ((congrArg R.ord hw).trans hr) (extendMap_eq _ _ _)
  exact (congrArg A.complexRead he).trans (A.complexRead_eq _ _)
end StateGraph
end Hilbert16.Insertion
end
end -- module Hilbert16.Flags.VerticalCover
section -- module Hilbert16.Flags.VerticalSigned
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter
open Elimination Flags Layout Complexify Transfer
variable {α : Type} {D : System α} {B : Box} (P : Parameter) {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {u : B.Scalar}
  {F K : (P.box B).Scalar} {a : ℝ → ℝ}
lemma join_point (w : B.X × B.Y) (t : ℝ) :
    (P.graph G).pointAt (incline (P.box B).Y) Prod.snd (P.join B (w,t)) =
      Prod.map id (P.complexJoin B) (append (G.pointAt (incline B.Y) Prod.snd w,(t:ℂ))) :=
  Prod.ext rfl (P.complexJoin_eq _ _ _).symm
lemma background_join (i : Fin (D.n+1)) (w) :
    P.background G bg i (P.complexJoin B w) = bg i w.1 := congrArg (bg i) (P.complexJoin_fst B w)
public def sectionAt (u : B.Scalar) (w : B.X × B.Y) := P.join B (w,u w)
variable (h : G.Linked bg)
    (hK : K ∈ ((P.graph G).presented (P.background G bg)).ring)
    (hb : Tendsto K (P.box B).ranges (𝓝 0))
    (hz : ∀ᶠ w in B.nearby, K (P.sectionAt u w) = 0)
    (hu : Tendsto u B.nearby (𝓝 P.c))
    (ha : ∀ᶠ t in 𝓝 P.c, Tendsto (fun w => K (P.join B (w,t))) B.ranges (𝓝 (a t)))
    (hd : deriv a P.c ≠ 0)
include h hK hb hz hu ha hd
theorem center :
    ∃ (V : Tree D.n (ComplexSpace B.Y × ℂ) (D.n+1)), D.M.LocalResolved (liftBG bg ℂ) (incline B.Y B.b,(P.c:ℂ)) V ∧
      ∃ s : D.M.CoreSolution bg (incline B.Y B.b) (P.c:ℂ) V.root V.centerValue,
        s.value ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ u := by
  let J := P.box B
  let x := incline B.Y B.b
  let y := incline J.Y J.b
  have hv := (P.linked G h).probe
  obtain ⟨U,hU,hF⟩ := hv.bounded_trim hK (Box.bounded_of_limit hb)
  have hr : P.complexJoin B (x,P.c) = y := P.complexJoin_eq _ _ _
  have h₀ : U.centerValue y = 0 := by
    have : J.ranges.NeBot := J.hits.neBot
    have ht := ((hU.core.at_base.2.2.comp hv.interior).congr' hF).mono_left J.ranges_le_nearby
    exact tendsto_nhds_unique ht (Complex.continuous_ofReal.continuousAt.tendsto.comp hb)
  let V := U.mapOrd (P.complexJoin B)
  have hV : D.M.LocalResolved (liftBG bg ℂ) (x,(P.c:ℂ)) V := by
    change D.M.LocalResolved _ y U at hU
    rw [← hr] at hU
    exact (hU.mapOrd (P.analytic_complexJoin B _)).change (.of_forall fun w i _ => P.background_join i w)
  have hc : V.centerValue = U.centerValue ∘ P.complexJoin B := Tree.mapOrd_center _ _
  let Q := fun t : ℂ => V.centerValue (x,t)
  have hQ : AnalyticAt ℂ Q P.c := hV.core.at_base.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have he : a =ᶠ[𝓝 P.c] (fun t : ℝ => (Q t).re) := by
    have hg := hv.core_limit hU.core hF
    have ht : Tendsto (fun t => (B.b,t)) (𝓝 P.c) (𝓝 J.b) := tendsto_const_nhds.prodMk_nhds tendsto_id
    have : B.ranges.NeBot := B.hits.neBot
    filter_upwards [ha,ht.eventually hg] with t ha hg
    have hv : Tendsto (fun w => P.join B (w,t)) B.ranges (J.free ×ˢ 𝓝 (B.b,t)) :=
      tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)
    have he := tendsto_nhds_unique ha (hg.comp hv)
    rw [he]
    simp only [Q,hc,comp_apply,x,P.complexJoin_eq]
  have hn : deriv Q P.c ≠ 0 := by
    rw [he.deriv_eq,hQ.differentiableAt.hasDerivAt.real_of_complex.deriv] at hd
    exact fun he => hd (congrArg Complex.re he)
  obtain ⟨s⟩ := hV.core.solve (by rw [hc,comp_apply,hr,h₀]) hn
  refine ⟨V,hV,s,h.probe.core_select s (Complex.continuous_ofReal.continuousAt.tendsto.comp hu) ?_⟩
  filter_upwards [((P.join_nearby B).comp (tendsto_id.prodMk hu)).eventually hF,hz] with w he hz
  rw [show V = _ from rfl,Tree.mapOrd_root,comp_apply,comp_apply,← P.join_point]
  exact he.trans (congrArg Complex.ofReal hz)
theorem signed_section (hf : F ∈ ((P.graph G).presented (P.background G bg)).ring) :
    F ∘ P.sectionAt u ∈ (G.presented bg).ring := by
  obtain ⟨V,hV,s,hs⟩ := P.center h hK hb hz hu ha hd
  obtain ⟨U,J,hj,hU,hF⟩ := hf
  have he : D.M.LocalSigned (P.background G bg) (P.complexJoin B (incline B.Y B.b,(P.c:ℂ))) U := by
    rw [P.complexJoin_eq]
    exact ⟨J,hj,hU⟩
  have hU' : D.M.LocalSigned (liftBG bg ℂ) (incline B.Y B.b,(P.c:ℂ)) (U.mapOrd (P.complexJoin B)) :=
    (he.mapOrd (P.analytic_complexJoin B _)).change (.of_forall fun w i _ => P.background_join i w)
  obtain ⟨R,⟨W,hW,hR⟩,he⟩ := s.evaluate_signed hV hU'
  refine ⟨R,W,hW,hR,?_⟩
  filter_upwards [((P.join_nearby B).comp (tendsto_id.prodMk hu)).eventually hF,h.probe.interior.eventually he,hs] with w hF he hs
  change s.value (G.pointAt (incline B.Y) Prod.snd w) = (u w:ℂ) at hs
  rw [he,fiber,Tree.mapOrd_root,comp_apply,hs,← P.join_point]
  exact hF
end Hilbert16.Insertion.Parameter
end
end -- module Hilbert16.Flags.VerticalSigned
section -- module Hilbert16.Flags.CoverLower
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {A : B.Axis} {H : StateGraph D A.rest}
  {u : A.rest.Scalar} {K F : B.Scalar}
  (h : G.Linked bg)
include h
lemma Linked.pivot_profile (hK : K ∈ G.chart.universal.full) (hr : A.RootGraph K u) :
    ∃ g, B.Converges K g ∧ deriv (A.profile g) A.t ≠ 0 := by
  have hh := h.universal_le hK
  obtain ⟨U,hU,hF⟩ := h.probe.bounded_trim (Box.GermRing.mem hh) (Box.bounded_of_limit hr.base)
  have hg := (Complex.reCLM.analyticAt _).comp
    ((hU.analytic_center.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _))
  have hc := h.probe.core_limit hU.core hF
  exact ⟨_,hc,(hr.profile ((h.probe.presented_differentiated hh).limits hg hc)).2⟩
theorem Linked.universal_section (hK : K ∈ G.chart.universal.full) (hr : A.RootGraph K u)
    (hp : G.Projects H) (hf : F ∈ G.chart.universal.ring) :
    F ∘ A.plan u ∈ H.chart.universal.ring := by
  obtain ⟨v,hv,hd⟩ := h.pivot_profile hK hr
  intro β T E I bh hi g R
  let P := axisParameter A
  let Q := hp.cover R
  let r := liftAxis A g
  have he := P.linked I hi
  have hb := hr.base.comp Q.goes
  have hz : ∀ᶠ w in E.nearby,(K ∘ r) (P.sectionAt (u ∘ g) w) = 0 := R.ambient.eventually hr.zero
  have hu := hr.near_limit.comp R.ambient
  have hc : Continuous A.read := continuous_const.add A.e.continuous
  have ha : ∀ᶠ t in 𝓝 A.t, Tendsto (fun w => K (r (P.join E (w,t)))) E.ranges (𝓝 (A.profile v t)) := by
    have ht : Tendsto (fun t => A.read (A.b,t)) (𝓝 A.t) (𝓝 B.b) := by
      have hh := (hc.tendsto (A.b,A.t)).comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
      rw [show A.read (A.b,A.t) = B.b from A.read_coords _] at hh
      exact hh
    filter_upwards [ht.eventually hv] with t hv
    have ht : Tendsto (fun w => A.put (w,t)) A.rest.ranges (B.free ×ˢ 𝓝 (A.read (A.b,t))) :=
      tendsto_fst.prodMk ((hc.tendsto _).comp (tendsto_snd.prodMk_nhds tendsto_const_nhds))
    exact hv.comp (ht.comp R.goes)
  exact P.signed_section hi ((Box.GermRing.mem hK) he Q) hb hz hu ha hd (hf he Q)
theorem Linked.universal_pull (hK : K ∈ G.chart.universal.full) (hr : A.RootGraph K u)
    (hp : G.Projects H) (hf : F ∈ G.chart.universal.full) :
    F ∘ A.plan u ∈ H.chart.universal.full :=
  Box.GermRing.pull (S := H.chart.universal) G.chart.universal_operations hK hr
    (fun _ hh => h.universal_section hK hr hp (Box.GermRing.mem hh)) hf
theorem Linked.universal_lower {m : ℕ} (C : A.Contacts F m) (hf : F ∈ G.chart.universal.full)
    (hp : ∀ᶠ z in 𝓝 (incline A.E A.b,(A.t:ℂ)), ∀ i,
      D.M.dep i → bg i (A.complexRead z) = bg i (A.complexBase z.1)) :
    ∃ H : StateGraph D A.rest, H.c = G.c ∧ H.push =ᶠ[A.rest.nearby] G.push ∘ embed C ∧
      H.Linked (fun i => bg i ∘ A.complexBase) ∧
      ∀ f ∈ G.chart.universal.full, f ∘ embed C ∈ H.chart.universal.full := by
  obtain ⟨H,hc,hu,hg,_⟩ := h.lower C (h.universal_le hf) hp
  have hw : A.Aligned G.W H.W C.base := fun i => hu.symm.fun_comp (D.W.Z i)
  have hv := A.root_contact C
  exact ⟨H,hc,hu,hg,fun _ ht => h.universal_pull (Box.GermRing.jet hf (m-1) A.dir) hv (h.projects hv hw hp) ht⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.CoverLower
section -- module Hilbert16.Flags.RateFaithful
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.RateMap
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {a : Frame β} {n q : ℕ}
  {L : Layout f l n} {H : Layout a m q} (R : L.RateMap H)
public def carry (s : Fin (n+1) → ℝ) : Fin (q+1) → ℝ :=
  ∑ i, s i • Pi.single (R.index i) 1
public def Faithful := ∀ i,L.dep i → H.coeff (R.index i) = R.carry (L.coeff i)
lemma carry_dot (s : Fin (n+1) → ℝ) (v : Fin (q+1) → ℝ) :
    (∑ j, R.carry s j * v j) = ∑ i, s i * v (R.index i) := by
  simp only [carry,Finset.sum_apply,Finset.sum_mul,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp [Pi.single_apply,mul_ite,ite_mul]
variable {R}
lemma Faithful.refl : Faithful (L := L) (H := L) ⟨id,strictMono_id,fun _ h => h⟩ := by
  intro i _
  funext j
  simp [carry,Finset.sum_apply,Pi.single_apply,mul_ite]
lemma Faithful.ratio (h : R.Faithful) {i j k} (hi : L.dep i) (hj : L.dep j) (hk : L.dep k)
    (he : L.coeff i - L.coeff j = L.coeff k) :
    H.coeff (R.index i) - H.coeff (R.index j) = H.coeff (R.index k) := by
  rw [h _ hi,h _ hj,h _ hk,← he]
  simp only [carry,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
end Hilbert16.Flags.Layout.RateMap
namespace Hilbert16.Elimination.Scales
variable {B : Box} {n : ℕ} (D : Scales B n)
lemma sum_limit_zero {a : Fin n → ℝ} {c : ℝ}
    (h : Tendsto (fun w => ∑ i, a i * D.Z i.rev w) B.ranges (𝓝 c)) : a = 0 := by
  let e := toLex (fun i : Fin n => a i.rev)
  have ht : Tendsto (D.charge e) B.ranges (𝓝 c) := by
    refine h.congr' (.of_forall fun w => ?_)
    simp only [charge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change _ = ∑ i : Fin n, a i.rev * D.Z i w
    simpa using (Equiv.sum_comp Fin.revPerm (fun i : Fin n => a i.rev * D.Z i w))
  have : (B.free ×ˢ 𝓝 B.b).NeBot := B.hits.neBot
  rcases lt_trichotomy 0 e with he|he|he
  · obtain ⟨w,h₁,h₂⟩ := ((D.charge_grows he _).eventually_gt_atTop (c+1) |>.and
      (ht.eventually_lt_const (lt_add_one _))).exists
    exact (lt_asymm h₁ h₂).elim
  · funext i
    have hx := congrArg (fun t : Flags.Exponent n => ofLex t i.rev) he.symm
    change a i.rev.rev = 0 at hx
    simpa using hx
  have hu := D.charge_grows (neg_pos.mpr he) B.b
  rw [D.charge_neg] at hu
  obtain ⟨w,h₁,h₂⟩ := ((hu.eventually_gt_atTop (-c+1)).and (ht.neg.eventually_lt_const (lt_add_one _))).exists
  exact (lt_asymm h₁ h₂).elim
end Hilbert16.Elimination.Scales
end
end -- module Hilbert16.Flags.RateFaithful
section -- module Hilbert16.Flags.CoverFaithful
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination
variable {α β : Type} {B J : Box} {D : System α} {V : System β} (G : StateGraph D B) (H : StateGraph V J)
lemma dependent_log {i : Fin (D.n+1)} (h : D.M.dep i) (w) :
    Real.log (G.W.Z i.rev w) = (∑ j, D.M.coeff i j * G.W.Z j.rev w) + D.bg i (G.state w) := by
  simp only [W,System.W,comp_apply,Fin.rev_rev,D.dependent h,Real.log_exp,push]
private lemma log_shift {l : Filter α} {f g : α → ℝ} (hf : Tendsto f l atTop)
    (hg : Tendsto g l atTop) {c : ℝ} (h : Tendsto (f-g) l (𝓝 c)) :
    Tendsto (fun w => Real.log (f w) - Real.log (g w)) l (𝓝 0) := by
  have ht := (h.mul (tendsto_inv_atTop_zero.comp hg)).add_const 1
  rw [mul_zero,zero_add] at ht
  have ha := ht.log one_ne_zero
  rw [Real.log_one] at ha
  refine ha.congr' ?_
  filter_upwards [hf.eventually_gt_atTop 0,hg.eventually_gt_atTop 0] with w hf hg
  change Real.log ((f w-g w) * (g w)⁻¹ + 1) = _
  rw [← Real.log_div hf.ne' hg.ne']
  congr 1
  field_simp
  ring
variable {G H} {g : J.X × J.Y → B.X × B.Y}
theorem faithful_of_shift (R : D.M.RateMap V.M) (ht : Tendsto g J.ranges B.ranges)
    (hs : ∀ i, ∃ c, Tendsto (G.W.Z i.rev ∘ g - H.W.Z (R.index i).rev) J.ranges (𝓝 c)) :
    R.Faithful := by
  intro i hi
  choose c hc using hs
  let j := R.index i
  have hv := log_shift ((G.W.grows _ _).comp ht) (H.W.grows _ _) (hc i)
  have hu := tendsto_finsetSum Finset.univ (fun k _ => (hc k).const_mul (D.M.coeff i k))
  have hx := ((D.bg_analytic i _).continuousAt.tendsto.comp G.target).comp ht
  have hy := (V.bg_analytic j _).continuousAt.tendsto.comp H.target
  apply sub_eq_zero.mp
  apply H.W.sum_limit_zero
  refine (((hu.add hx).sub hy).sub hv).congr' (.of_forall fun w => ?_)
  simp only [Pi.sub_apply,comp_apply,G.dependent_log hi,H.dependent_log (R.dep _ hi),sub_mul,mul_sub,
    Finset.sum_sub_distrib]
  rw [R.carry_dot]
  dsimp only [j]
  ring
theorem rateMap_faithful (P : G.chart.Cover H.chart g) : (rateMap P).Faithful :=
  faithful_of_shift (rateMap P) P.goes fun i => ⟨0,tendsto_const_nhds.congr'
    (((P.scale i).filter_mono J.ranges_le_nearby).mono fun _ h => (sub_eq_zero.mpr h).symm)⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.CoverFaithful
section -- module Hilbert16.Flags.FrozenAt
noncomputable section
open Function Filter Set Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n)
public def lowerPoint (i : Fin (n+1)) (z : Point n Y) : Point n Y :=
  (fun j => if j ≤ i then z.1 j else 0,z.2)
public def compensated (j : Fin (n+1)) (s : Option (Fin (n+1))) (z : Point n Y) :=
  ‖z.1 j‖ * s.elim 1 (fun k => (z.1 k).re / ‖z.1 k‖)
public inductive JetDamped (i : Fin (n+1)) (z : Point n Y) (r : ℝ) : ℝ → Prop
  | zero : JetDamped i z r 0
  | cutoff (j : Fin (n+1)) (s : Option (Fin (n+1))) (dep : L.dep j)
      (ahead : i < j) (lead : L.child j ≤ i) (secondary : ∀ k ∈ s,k ≤ i)
      {v : ℝ} (bound : v ≤ Real.exp (-r * compensated j s z)) : JetDamped i z r v
public def costHeight (i : Fin (n+1)) (x : ℂ) := if i = Fin.last n then 0 else Real.log (1+|x.im|⁻¹)
public def jetPrice (i : Fin (n+1)) (z : Point n Y) (t : ℂ) (C : ℝ) :=
  C*(1+costHeight i t/(1+(z.1 i).re))
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
public def jetSize (N : ℕ) (F : Point n Y → ℂ) (z : Point n Y) :=
  ∑ k ∈ Finset.range (N+1),‖iteratedFDeriv ℝ k F z‖
public structure RowFormula (n : ℕ) (Y : Type) where
  live : Point n Y → ℂ
  frozen : Point n Y → Point n Y → ℂ
public structure FrozenAt (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1))
    (F : Point n Y → ℂ) (S : RowFormula n Y) (N : ℕ) (r C : ℝ) (z : Point n Y) : Prop where
  reads : ∀ᶠ w in 𝓝 (lowerPoint i z),∀ v,L.Balanced bg v → lowerPoint i v = w → F v = S.live w
  smooth : ContDiffAt ℝ N S.live (lowerPoint i z)
  hol : AnalyticAt ℂ (S.frozen z) (lowerPoint i z)
  agrees : S.live (lowerPoint i z) = S.frozen z (lowerPoint i z)
  growth : jetSize N S.live (lowerPoint i z) ≤ Real.exp (C*(1+(z.1 i).re))
  error : L.JetDamped i z r (jetSize N (S.live-S.frozen z) (lowerPoint i z))
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FrozenAt
section -- module Hilbert16.Flags.Freezing.Compensation
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (i : Fin (n+1)) (z : Point n Y) (r C : ℝ)
public structure Compensation : Prop where
  nonneg : 0 ≤ (z.1 i).re
  dominates : ∀ j s,L.dep j → i < j → L.child j ≤ i → (∀ k ∈ s,k ≤ i) →
    0 < compensated j s z ∧ C*(1+(z.1 i).re) ≤ r*compensated j s z
variable {L i z r C} {t v w : ℝ}
lemma Compensation.absorb (h : L.Compensation i z (r/2) C) (hd : L.JetDamped i z r v)
    (hw : 0 ≤ w) (he : w ≤ Real.exp (C*(1+(z.1 i).re))*v) : L.JetDamped i z (r/2) w := by
  cases hd with
  | zero =>
    rw [mul_zero] at he
    rw [le_antisymm he hw]
    exact .zero
  | cutoff j s hj ho hl hs hb =>
    refine .cutoff j s hj ho hl hs (he.trans ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_))
    rw [← Real.exp_add,Real.exp_le_exp]
    have hh := (h.dominates j s hj ho hl hs).2
    linarith
lemma Compensation.reduce (h : L.Compensation i z t C) (hd : L.JetDamped i z r v)
    {r' : ℝ} (hr : r' ≤ r) (hw : 0 ≤ w) (he : w ≤ v) : L.JetDamped i z r' w := by
  cases hd with
  | zero => rw [le_antisymm he hw]; exact .zero
  | cutoff j s hj ho hl hs hb =>
    exact .cutoff j s hj ho hl hs (he.trans (hb.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hr) (h.dominates j s hj ho hl hs).1.le))))
lemma Compensation.unit (h : L.Compensation i z t C) (hd : L.JetDamped i z r v)
    (hr : 0 ≤ r) : v ≤ 1 := by
  cases hd with
  | zero => exact zero_le_one
  | cutoff j s hj ho hl hs hb =>
    exact hb.trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (h.dominates j s hj ho hl hs).1.le))
lemma compensated_eq (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (u : ℂ) (y : Y) j s :
    compensated j s (fun k => Complex.exp (L.path a b k u),y) = L.cutoffWeight a b j s u := by
  cases s <;> simp [compensated,cutoffWeight,Defects.Site.secondary,Complex.norm_exp,Complex.exp_re]
variable {A B U p : ℝ}
lemma TargetFamily.damped (P : L.TargetFamily m B (Y := Y)) {x : β} {w : ℂ}
    (hz : P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i)
    (hp : p ∈ Icc 2 U) (h : L.JetDamped i (P.point x) r v) (hw : ‖w‖ ≤ v) :
    L.Damped (P.anchor x) (P.background x) A B U r i (P.place x) w := by
  cases h with
  | zero =>
    rw [norm_eq_zero.mp (le_antisymm hw (norm_nonneg _))]
    exact .zero
  | cutoff j s hj ho hl hs hb =>
    rw [TargetFamily.point,compensated_eq] at hb
    exact .cutoff i j s le_rfl hz.1 hj ho hl hs ⟨p,hp,hz.2⟩ (fun h => (lt_irrefl _ h).elim) (hw.trans hb)
lemma Moving.compensation [m.NeBot] {d : Option ℝ} (T : L.Moving m A B U p d)
    (ord : β × ℂ → Y) (i k) (hr : 0 < r) (C : ℝ) :
    ∀ᶠ x in T.points k (T.zone i), L.Compensation i (T.point ord x) r C := by
  filter_upwards [T.cost i k (T.zone i) ⟨one_pos,le_rfl⟩ hr (le_max_left 0 C),
    T.here k (T.zone i),(T.val_large i k (T.zone i)).eventually_ge_atTop 0] with x hc hx hv
  let D := T.D x.1
  have hs := D.zone_sector i hx.1
  have hz : 0 ≤ (T.Z i x).re := D.nonneg hs
  refine ⟨hz,fun j s hj ho hl ht => ?_⟩
  have hw : D.Allowed i 1 x.2 (compensated j s (T.point ord x)) := by
    simp only [Moving.point,Moving.Z,TestPath.Z,compensated_eq]
    exact .cutoff i j s le_rfl hs hj ho hl ht ((D.motion i).buffer _ hx.1)
      (fun h => (lt_irrefl _ h).elim)
  obtain ⟨hu,_,_,hh⟩ := hc _ hw
  exact ⟨hu,(mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right hv)
    (by change 0 ≤ 1+(T.Z i x).re; linarith) (le_max_left _ _)).trans hh⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Compensation
section -- module Hilbert16.Flags.Freezing.Price
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K : ℝ}
lemma costHeight_nonneg (i : Fin (n+1)) (x : ℂ) : 0 ≤ costHeight i x := by
  unfold costHeight
  split
  · exact le_rfl
  exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
lemma jetPrice_mul {x : ℂ} (h : 0 ≤ (z.1 i).re) (C : ℝ) :
    jetPrice i z x C * (1+(z.1 i).re) = C*(1+(z.1 i).re+costHeight i x) := by
  have hp : 1+(z.1 i).re ≠ 0 := by linarith
  rw [jetPrice,mul_assoc,add_mul,one_mul,div_mul_cancel₀ _ hp]
lemma jetPrice_le {x : ℂ} (h : 0 ≤ (z.1 i).re) (hC : C ≤ K) :
    jetPrice i z x C ≤ jetPrice i z x K := by
  have hm := costHeight_nonneg i x
  exact mul_le_mul_of_nonneg_right hC (by positivity)
lemma jetPrice_grows {x : ℂ} (h : 0 ≤ (z.1 i).re) (hC : 0 ≤ C) : C ≤ jetPrice i z x C := by
  have hm := costHeight_nonneg i x
  exact le_mul_of_one_le_right hC (le_add_of_nonneg_right (by positivity))
lemma Compensation.smaller (h : L.Compensation i z r K) (hC : C ≤ K) : L.Compensation i z r C := by
  refine ⟨h.nonneg,fun j s hj ho hl hs => ?_⟩
  obtain ⟨hp,hk⟩ := h.dominates j s hj ho hl hs
  exact ⟨hp,(mul_le_mul_of_nonneg_right hC (by linarith [h.nonneg])).trans hk⟩
lemma costHeight_le {x : ℂ} {V : ℝ} (hV : 0 ≤ V) (hx : 1 ≤ |x.im| * Real.exp V) :
    costHeight i x ≤ 1+V := by
  unfold costHeight
  split
  · linarith
  have hh : 0 < |x.im| := pos_of_mul_pos_left (zero_lt_one.trans_le hx) (Real.exp_pos _).le
  have h : |x.im|⁻¹ ≤ Real.exp V := by rw [← one_div,div_le_iff₀ hh,mul_comm]; exact hx
  rw [Real.log_le_iff_le_exp (by positivity),Real.exp_add]
  have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (Real.exp_pos V).le
  linarith [Real.one_le_exp_iff.mpr hV]
variable [m.NeBot] {A B U p e : ℝ} {d : Option ℝ}
theorem Moving.priced (T : L.Moving m A B U p d) (ord : β × ℂ → Y) (he : e ∈ Ioc (0:ℝ) 1) (k : ℕ)
    (hr : 0 < r) (C : ℝ) :
    ∀ᶠ x in T.points k (T.active i e), L.Compensation i (T.point ord x) r (jetPrice i (T.point ord x) x.2 C) := by
  let U := max 1 C
  have hu : 0 < U := one_pos.trans_le (le_max_left _ _)
  let t := r/2/U
  have ht := div_pos (half_pos hr) hu
  filter_upwards [(T.compensation ord i k (half_pos hr) (2*U)).filter_mono (T.active_zone i e k),
    (T.height_cost i k 1 ⟨one_pos,le_rfl⟩ ht).filter_mono (T.active_annulus i k he),
    T.here k (T.active i e)] with x hx hh hv
  refine ⟨hx.nonneg,fun j s hj ho hl hs => ?_⟩
  let D := T.D x.1
  let W := compensated j s (T.point ord x)
  have hw : D.Allowed i 1 x.2 W := by
    simp only [W,Moving.point,Moving.Z,TestPath.Z,compensated_eq]
    exact .cutoff i j s le_rfl (D.zone_sector i hv.1.1) hj ho hl hs ((D.motion i).buffer _ hv.1.1)
      (fun h => (lt_irrefl _ h).elim)
  obtain ⟨hp,hg⟩ := hx.dominates j s hj ho hl hs
  have hm := hh W hw
  rw [pow_one] at hm
  have hb := costHeight_le (i := i) (mul_nonneg ht.le hp.le) hm
  refine ⟨hp,?_⟩
  rw [jetPrice_mul hx.nonneg]
  have hC := costHeight_nonneg i x.2
  refine (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by linarith [hx.nonneg])).trans ?_
  change U*(1+((T.point ord x).1 i).re+costHeight i x.2) ≤ r*W
  have h₁ := mul_le_mul_of_nonneg_left hb hu.le
  change U*costHeight i x.2 ≤ U*(1+(r/2/U)*W) at h₁
  rw [mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ hu.ne'] at h₁
  change 2*U*(1+((T.point ord x).1 i).re) ≤ r/2*W at hg
  linarith [mul_nonneg hu.le hx.nonneg]
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Price
section -- module Hilbert16.Flags.Freezing.Tests
noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Generated Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (i : Fin (n+1))
  (F : Point n Y → ℂ) (S : RowFormula n Y)
public def RowFormula.Stationary := ∀ z y,S.frozen (z,y) = S.frozen (z,0)
public def FreezingTest (A : ℝ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ N, ∃ r > 0, ∃ C, ∀ᶠ x in T.points 0 (T.active i e),
      L.FrozenAt bg i F S N r (jetPrice i (T.point ord x) x.2 C) (T.point ord x)
public def Freezing := ∃ S : RowFormula n Y,S.Stationary ∧ ∀ᶠ A in atTop,L.FreezingTest bg J i F S A
public def FreezingTree : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => L.Freezing bg J (top h) D.root ∧ ∀ t,FreezingTree (D.next t) ((Nat.le_succ _).trans h)
variable {L bg J i F S} {K : Set Y} {D : Tree n Y q} {h : q ≤ n+1}
lemma Freezing.restrict (h : L.Freezing bg J i F) (hk : K ⊆ J) : L.Freezing bg K i F := by
  obtain ⟨S,hs,he⟩ := h
  refine ⟨S,hs,?_⟩
  filter_upwards [he] with A he β m _ B U p T ord W hx
  exact he T ⟨hx.subset.trans hk,hx.band,hx.background,hx.control⟩
lemma FreezingTree.restrict (hf : L.FreezingTree bg J D h) (hk : K ⊆ J) : L.FreezingTree bg K D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.restrict hk,fun t => ih (hf.2 t)⟩
lemma FreezingTree.row (hf : L.FreezingTree bg J D h) (v : List ℝ) (hv : v.length+i.val+1=q) :
    L.Freezing bg J i (D.rows v) := by
  induction v generalizing q with
  | nil =>
    cases q with
    | zero => omega
    | succ q =>
      have he : i = top h := Fin.ext (by simpa [top] using hv)
      subst i
      simpa only [Tree.rows] using hf.1
  | cons a v ih =>
    cases D with
    | pair => omega
    | step => exact ih (hf.2 a) (by simp only [List.length_cons] at hv; omega)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Tests
section -- module Hilbert16.Flags.Freezing.Budget
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K : ℝ}
lemma JetDamped.majorant (L : Layout f l n) (i : Fin (n+1)) (z : Point n Y) (r : ℝ) :
    ∃ D ≥ 0,L.JetDamped i z r D ∧ ∀ v,L.JetDamped i z r v → v ≤ D := by
  let g := fun p : Fin (n+1) × Option (Fin (n+1)) => Real.exp (-r*compensated p.1 p.2 z)
  let s := (insert 0 (Finset.univ.image g)).filter (L.JetDamped i z r)
  have h : 0 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,.zero⟩
  have hn := Finset.nonempty_of_ne_empty (Finset.ne_empty_of_mem h)
  refine ⟨s.max' hn,s.le_max' 0 h,(Finset.mem_filter.mp (s.max'_mem hn)).2,fun v hv => ?_⟩
  cases hv with
  | zero => exact s.le_max' 0 h
  | cutoff j b hj ho hl hs hb =>
    refine hb.trans (s.le_max' _ (Finset.mem_filter.mpr ⟨?_,.cutoff j b hj ho hl hs le_rfl⟩))
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(j,b),Finset.mem_univ _,rfl⟩)
lemma JetDamped.changeOrd {Z : Type} {a : Z} {v : ℝ} (h : L.JetDamped i z r v) :
    L.JetDamped i (z.1,a) r v := by
  cases h with
  | zero => exact .zero
  | cutoff j s hj ho hl hs hb => exact .cutoff j s hj ho hl hs hb
lemma jet_const_cost {u : ℝ} (hu : 1 ≤ u) (W : ℝ) : W ≤ Real.exp (|W| *u) :=
  (le_abs_self _).trans ((le_mul_of_one_le_right (abs_nonneg _) hu).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
lemma jet_pow_cost {u : ℝ} (hu : 1 ≤ u) (W c d : ℝ) (N : ℕ) :
    W * Real.exp (d*u) * (2*Real.exp (c*u))^N ≤ Real.exp ((|W|+d+N*(2+c))*u) := by
  rw [show (|W|+d+N*(2+c))*u= |W| *u+d*u+N*(2*u+c*u) by ring,
    Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_add]
  have h := jet_const_cost hu 2
  rw [abs_of_nonneg (by norm_num)] at h
  gcongr
  exact jet_const_cost hu _
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}
lemma FrozenAt.weaken (h : L.FrozenAt bg i F S N r C z) {r' C' : ℝ}
    (hm : L.Compensation i z t K) (hr : r' ≤ r) (hc : C ≤ C') :
    L.FrozenAt bg i F S N r' C' z := by
  have hz := hm.nonneg
  refine ⟨h.reads,h.smooth,h.hol,h.agrees,h.growth.trans ?_,hm.reduce h.error hr ?_ le_rfl⟩
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (by linarith))
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _
lemma Moving.freeze_simul [m.NeBot] {A B U p e : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {F : ι → Point n Y → ℂ} {S : ι → RowFormula n Y}
    (h : ∀ j,∃ r > 0,∃ C,∀ᶠ x in T.points 0 (T.active i e),L.FrozenAt bg i (F j) (S j) N r (jetPrice i (T.point ord x) x.2 C) (T.point ord x)) :
    ∃ r > 0,∃ C ≥ 0,∀ᶠ x in T.points 0 (T.active i e),∀ j,L.FrozenAt bg i (F j) (S j) N r (jetPrice i (T.point ord x) x.2 C) (T.point ord x) := by
  choose r hr C hc using h
  let s := insert 1 (Finset.univ.image r)
  have hn : s.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have hp : 0 < s.min' hn := by
    rcases Finset.mem_insert.mp (s.min'_mem hn) with h|h
    · rw [h];exact one_pos
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
    rw [← he];exact hr j
  refine ⟨_,hp,∑ j,|C j|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  filter_upwards [eventually_all.mpr hc,(T.compensation ord i 0 one_pos 0).filter_mono (T.active_zone i e 0)]
    with x hx hm j
  refine (hx j).weaken hm (s.min'_le _ (by simp [s])) (jetPrice_le hm.nonneg ((le_abs_self _).trans ?_))
  exact Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
lemma Moving.Frozen_price [m.NeBot] {A B U p e : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y}
    (h : ∃ r > 0,∃ C,∀ᶠ x in T.points 0 (T.active i e),L.FrozenAt bg i F S N r C (T.point ord x)) :
    ∃ r > 0,∃ C,∀ᶠ x in T.points 0 (T.active i e),
      L.FrozenAt bg i F S N r (jetPrice i (T.point ord x) x.2 C) (T.point ord x) := by
  obtain ⟨r,hr,C,hc⟩ := h
  refine ⟨r,hr,|C|,?_⟩
  filter_upwards [hc,(T.compensation ord i 0 one_pos 0).filter_mono (T.active_zone i e 0)] with x hx hm
  exact hx.weaken hm le_rfl ((le_abs_self C).trans (jetPrice_grows hm.nonneg (abs_nonneg C)))
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Budget
section -- module Hilbert16.Flags.Freezing.Jet
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
namespace jetSize
variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n N k : ℕ} {x : Point n Y} {u v : Point n Y → ℂ} {A B D : ℝ}
lemma nonneg (N) (u : Point n Y → ℂ) (x : Point n Y) : 0 ≤ jetSize N u x :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _
lemma single (u : Point n Y → ℂ) (x : Point n Y) (hk : k ≤ N) :
    ‖iteratedFDeriv ℝ k u x‖ ≤ jetSize N u x :=
  Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j u x‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
lemma bound (hb : ∀ k ≤ N,‖iteratedFDeriv ℝ k u x‖ ≤ B) : jetSize N u x ≤ (N+1)*B := by
  simpa [jetSize] using Finset.sum_le_sum (s := Finset.range (N+1))
    (fun k hk => hb k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
lemma add (hu : ContDiffAt ℝ N u x) (hv : ContDiffAt ℝ N v x) :
    jetSize N (u+v) x ≤ jetSize N u x + jetSize N v x := by
  simp only [jetSize,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have h : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [iteratedFDeriv_add_apply (hu.of_le (by exact_mod_cast h)) (hv.of_le (by exact_mod_cast h))]
  exact norm_add_le _ _
lemma sub (hu : ContDiffAt ℝ N u x) (hv : ContDiffAt ℝ N v x) :
    jetSize N (u-v) x ≤ jetSize N u x + jetSize N v x := by
  simp only [jetSize,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have h : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [iteratedFDeriv_sub_apply (hu.of_le (by exact_mod_cast h)) (hv.of_le (by exact_mod_cast h))]
  exact norm_sub_le _ _
lemma mul (hu : ContDiffAt ℝ N u x) (hv : ContDiffAt ℝ N v x) :
    jetSize N (u*v) x ≤ ((N+1)*2^N)*jetSize N u x*jetSize N v x := by
  rw [mul_assoc ((N+1:ℝ)*_),mul_assoc]
  apply bound
  intro k hk
  have hh := Gevrey.jet_mul hu hv hk (fun j hj => single u x (hj.trans hk)) (fun j hj => single v x (hj.trans hk))
  rw [mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
    (mul_nonneg (nonneg _ _ _) (nonneg _ _ _)))
lemma compose_error {g : F → ℂ} {a b : E → F} {x : E} (ha : ContDiffAt ℝ N a x)
    (hb : ContDiffAt ℝ N b x) (he : a x = b x) (hg : ContDiffAt ℝ N g (a x)) (hk : k ≤ N)
    (hA : 1 ≤ A) (hD : 0 ≤ D)
    (ha' : ∀ j ≤ N, ‖iteratedFDeriv ℝ j a x‖ ≤ A)
    (hb' : ∀ j ≤ N, ‖iteratedFDeriv ℝ j b x‖ ≤ A)
    (hg' : ∀ j ≤ N, ‖iteratedFDeriv ℝ j g (a x)‖ ≤ B)
    (hd : ∀ j ≤ N,‖iteratedFDeriv ℝ j (a-b) x‖ ≤ D) :
    ‖iteratedFDeriv ℝ k (g ∘ a-g ∘ b) x‖ ≤ (Fintype.card (OrderedFinpartition k):ℝ)*(B*N*A^N*D) := by
  have hB := (norm_nonneg _).trans (hg' _ le_rfl)
  have hgb : ContDiffAt ℝ N g (b x) := he ▸ hg
  rw [iteratedFDeriv_sub_apply ((hg.comp x ha).of_le (by exact_mod_cast hk))
    ((hgb.comp x hb).of_le (by exact_mod_cast hk)),iteratedFDeriv_comp hg ha (by exact_mod_cast hk),
    iteratedFDeriv_comp hgb hb (by exact_mod_cast hk),← he]
  simp only [FormalMultilinearSeries.taylorComp,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun c _ => ?_
  let h := iteratedFDeriv ℝ c.length g (a x)
  let u := fun i => iteratedFDeriv ℝ (c.partSize i) a x
  let v := fun i => iteratedFDeriv ℝ (c.partSize i) b x
  have hL := c.length_le.trans hk
  have hU : ‖u‖ ≤ A := (pi_norm_le_iff_of_nonneg (zero_le_one.trans hA)).mpr
    fun i => ha' _ ((c.partSize_le i).trans hk)
  have hV : ‖v‖ ≤ A := (pi_norm_le_iff_of_nonneg (zero_le_one.trans hA)).mpr
    fun i => hb' _ ((c.partSize_le i).trans hk)
  have hW : ‖u-v‖ ≤ D := by
    refine (pi_norm_le_iff_of_nonneg hD).mpr fun i => ?_
    have hi := (c.partSize_le i).trans hk
    have hh := hd _ hi
    rw [iteratedFDeriv_sub_apply (ha.of_le (by exact_mod_cast hi)) (hb.of_le (by exact_mod_cast hi))] at hh
    exact hh
  have hh := c.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le h h u v
  simp only [sub_self,norm_zero,zero_mul,add_zero] at hh
  refine hh.trans ?_
  have hp := (pow_le_pow_left₀ (by positivity) (max_le hU hV) (c.length-1)).trans
    (pow_le_pow_right₀ hA ((Nat.sub_le _ _).trans hL))
  have hH := hg' _ hL
  exact mul_le_mul (mul_le_mul (mul_le_mul hH (by exact_mod_cast hL) (by positivity) hB)
    hp (by positivity) (by positivity)) hW (norm_nonneg _) (by positivity)
lemma vector {ι : Type} [Fintype ι] (u : ι → E → ℂ) {x : E}
    (hs : ∀ i,ContDiffAt ℝ N (u i) x) (hk : k ≤ N)
    (ha : 0 ≤ A) (hu : ∀ i,‖iteratedFDeriv ℝ k (u i) x‖ ≤ A) :
    ‖iteratedFDeriv ℝ k (fun w i => u i w) x‖ ≤ A := by
  let f := fun w i => u i w
  have hf : ContDiffAt ℝ N f x := contDiffAt_pi.mpr hs
  refine ContinuousMultilinearMap.opNorm_le_bound ha fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let p : (ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hp := p.iteratedFDeriv_comp_left hf (i := k) (by exact_mod_cast hk)
  have hh := (iteratedFDeriv ℝ k (u i) x).le_opNorm v
  change ‖iteratedFDeriv ℝ k (p ∘ f) x v‖ ≤ _ at hh
  rw [hp] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (hu i) (by positivity))
public def factor (N : ℕ) := ∑ k ∈ Finset.range (N+1),
    ((k.factorial:ℝ)+(Fintype.card (OrderedFinpartition k):ℝ)*N)
lemma composition {g : F → ℂ} {a b : Point n Y → F} (ha : ContDiffAt ℝ N a x)
    (hb : ContDiffAt ℝ N b x) (he : a x = b x) (hg : ContDiffAt ℝ N g (a x))
    (hA : 1 ≤ A) (hD : 0 ≤ D)
    (ha' : ∀ j ≤ N, ‖iteratedFDeriv ℝ j a x‖ ≤ A)
    (hb' : ∀ j ≤ N, ‖iteratedFDeriv ℝ j b x‖ ≤ A)
    (hg' : ∀ j ≤ N, ‖iteratedFDeriv ℝ j g (a x)‖ ≤ B)
    (hd : ∀ j ≤ N,‖iteratedFDeriv ℝ j (a-b) x‖ ≤ D) :
    jetSize N (g ∘ a) x ≤ factor N * B * A^N ∧
    jetSize N (g ∘ a - g ∘ b) x ≤ factor N * B * A^N * D := by
  have hB := (norm_nonneg _).trans (hg' _ le_rfl)
  simp only [jetSize,factor,Finset.sum_mul]
  constructor
  · refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hh := Gevrey.jet_comp ha hg hk' (A := A) (fun j hj hj' =>
      (ha' _ (hj'.trans hk')).trans (by simpa using pow_le_pow_right₀ hA hj))
      (fun j hj => hg' _ (hj.trans hk'))
    exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hB)
      (pow_le_pow_right₀ hA hk') (by positivity) (by positivity))
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  refine (compose_error ha hb he hg hk' hA hD ha' hb' hg' hd).trans ?_
  rw [add_mul,add_mul,add_mul]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact le_of_eq (by ring)
end jetSize
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Jet
section -- module Hilbert16.Flags.Freezing.Operation
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}
lemma FrozenAt.frozen_size (h : L.FrozenAt bg i F S N r C z) (hm : L.Compensation i z t K)
    (hr : 0 ≤ r) (hc : 0 ≤ C) :
    jetSize N (S.frozen z) (lowerPoint i z) ≤ 2*Real.exp (C*(1+(z.1 i).re)) := by
  have hx : 1 ≤ Real.exp (C*(1+(z.1 i).re)) := Real.one_le_exp_iff.mpr (mul_nonneg hc (by linarith [hm.nonneg]))
  have hs : ContDiffAt ℝ N (S.live-S.frozen z) (lowerPoint i z) :=
    h.smooth.sub h.hol.restrictScalars.contDiffAt
  have ht := jetSize.sub h.smooth hs
  rw [sub_sub_cancel] at ht
  linarith [hm.unit h.error hr,h.growth]
public def RowFormula.apply (S : ι → RowFormula n Y) (g : (ι → ℂ) → ℂ) : RowFormula n Y where
  live w := g (fun j => (S j).live w)
  frozen z w := g (fun j => (S j).frozen z w)
variable {T : ι → RowFormula n Y} {G : ι → Point n Y → ℂ} {g : (ι → ℂ) → ℂ}
  {W : ℝ}
omit [Fintype ι] [NormedSpace ℂ Y] [NormedSpace ℝ Y] in
lemma RowFormula.Stationary.apply (ht : ∀ j,(T j).Stationary) (g : (ι → ℂ) → ℂ) :
    (RowFormula.apply T g).Stationary := by
  intro z y
  funext w
  exact congrArg g (funext fun j => congrFun (ht j z y) w)
public def jetSize.opCost (N : ℕ) (C W : ℝ) := |jetSize.factor N|+W+N*(2+C)
theorem FrozenAt.operation (h : ∀ j,L.FrozenAt bg i (G j) (T j) N r C z) (hr : 0 ≤ r) (hc : 0 ≤ C)
    (hm : L.Compensation i z (r/2) (jetSize.opCost N C W))
    (hg : AnalyticAt ℂ g (fun j => (T j).live (lowerPoint i z)))
    (hG : ∀ k ≤ N,‖iteratedFDeriv ℝ k g (fun j => (T j).live (lowerPoint i z))‖ ≤ Real.exp (W*(1+(z.1 i).re))) :
    L.FrozenAt bg i (fun w => g (fun j => G j w)) (RowFormula.apply T g) N (r/2) (jetSize.opCost N C W) z := by
  let x := lowerPoint i z
  let a := fun w j => (T j).live w
  let b := fun w j => (T j).frozen z w
  let A := 2*Real.exp (C*(1+(z.1 i).re))
  have hu : 1 ≤ 1+(z.1 i).re := by linarith [hm.nonneg]
  have hA : 1 ≤ A := by
    unfold A
    linarith [Real.one_le_exp_iff.mpr (mul_nonneg hc (zero_le_one.trans hu))]
  have ha : ContDiffAt ℝ N a x := contDiffAt_pi.mpr (fun j => (h j).smooth)
  have hb : AnalyticAt ℂ b x := analyticAt_pi_iff.mpr (fun j => (h j).hol)
  have he : a x = b x := funext fun j => (h j).agrees
  have hb' : ∀ j,ContDiffAt ℝ N ((T j).frozen z) x := fun j => (h j).hol.restrictScalars.contDiffAt
  have hd' : ∀ j,ContDiffAt ℝ N ((T j).live-(T j).frozen z) x := fun j => (h j).smooth.sub (hb' j)
  obtain ⟨D,hD,hd,hdm⟩ := JetDamped.majorant L i z r
  have h₁ (k) (hk : k ≤ N) : ‖iteratedFDeriv ℝ k a x‖ ≤ A :=
    jetSize.vector _ (fun j => (h j).smooth) hk (zero_le_one.trans hA) fun j =>
      ((jetSize.single _ _ hk).trans (h j).growth).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
  have h₂ (k) (hk : k ≤ N) : ‖iteratedFDeriv ℝ k b x‖ ≤ A :=
    jetSize.vector _ hb' hk (zero_le_one.trans hA) fun j =>
      (jetSize.single _ _ hk).trans ((h j).frozen_size hm hr hc)
  have h₃ (k) (hk : k ≤ N) : ‖iteratedFDeriv ℝ k (a-b) x‖ ≤ D :=
    jetSize.vector _ hd' hk hD fun j => (jetSize.single _ _ hk).trans (hdm _ (h j).error)
  have hk := jet_pow_cost hu (jetSize.factor N) C W N
  have hg' : ContDiffAt ℝ N g (a x) := hg.restrictScalars.contDiffAt
  have hh := jetSize.composition ha hb.restrictScalars.contDiffAt he hg' hA hD h₁ h₂ hG h₃
  refine ⟨?_,hg'.comp x ha,hg.comp_of_eq hb he.symm,congrArg g he,hh.1.trans hk,
    hm.absorb hd (jetSize.nonneg _ _ _) (hh.2.trans (mul_le_mul_of_nonneg_right hk hD))⟩
  filter_upwards [eventually_all.mpr (fun j => (h j).reads)] with w hw v hv he
  exact congrArg g (funext fun j => hw j v hv he)
lemma FrozenAt.priced_op {a : ℂ}
    (h : ∀ j,L.FrozenAt bg i (G j) (T j) N r (jetPrice i z a C) z) (hr : 0 ≤ r) (hc : 0 ≤ C)
    (hm : L.Compensation i z (r/2) (jetPrice i z a (jetSize.opCost N C W)))
    (hg : AnalyticAt ℂ g (fun j => (T j).live (lowerPoint i z)))
    (hG : ∀ k ≤ N,‖iteratedFDeriv ℝ k g (fun j => (T j).live (lowerPoint i z))‖ ≤
      Real.exp (W*(1+(z.1 i).re+costHeight i a))) :
    L.FrozenAt bg i (fun w => g (fun j => G j w)) (RowFormula.apply T g) N (r/2)
      (jetPrice i z a (jetSize.opCost N C W)) z := by
  have hh : jetSize.opCost N (jetPrice i z a C) (jetPrice i z a W) ≤ jetPrice i z a (jetSize.opCost N C W) := by
    have hv := jetPrice_grows (x := a) hm.nonneg (show 0 ≤ |jetSize.factor N|+N*2 by positivity)
    simp only [jetPrice,jetSize.opCost] at hv ⊢
    linarith only [hv]
  have ha := hc.trans (jetPrice_grows (x := a) hm.nonneg hc)
  rw [← jetPrice_mul hm.nonneg W] at hG
  exact (FrozenAt.operation h hr ha (hm.smaller hh) hg hG).weaken hm le_rfl hh
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Operation
section -- module Hilbert16.Flags.Freezing.Uniform
noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Generated Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) (M : ℝ) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (i : Fin (n+1))
  (F : Point n Y → ℂ) (S : RowFormula n Y)
public def FreezingOn := ∃ S : RowFormula n Y,S.Stationary ∧ ∀ A ≥ M,L.FreezingTest bg J i F S A
public def FreezingOnTree : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => L.FreezingOn M bg J (top h) D.root ∧ ∀ t,FreezingOnTree (D.next t) ((Nat.le_succ _).trans h)
variable {L M bg J i F S} {K : Set Y} {D : Tree n Y q} {h : q ≤ n+1}
lemma FreezingOn.restrict (h : L.FreezingOn M bg J i F) (hk : K ⊆ J) : L.FreezingOn M bg K i F := by
  obtain ⟨S,hs,he⟩ := h
  refine ⟨S,hs,?_⟩
  intro A hA β m _ B U p T ord W hx
  exact he A hA T ⟨hx.subset.trans hk,hx.band,hx.background,hx.control⟩
lemma FreezingOnTree.restrict (hf : L.FreezingOnTree M bg J D h) (hk : K ⊆ J) : L.FreezingOnTree M bg K D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.restrict hk,fun t => ih (hf.2 t)⟩
lemma FreezingOnTree.row (hf : L.FreezingOnTree M bg J D h) (v : List ℝ) (hv : v.length+i.val+1=q) :
    L.FreezingOn M bg J i (D.rows v) := by
  induction v generalizing q with
  | nil =>
    cases q with
    | zero => omega
    | succ q =>
      have he : i = top h := Fin.ext (by simpa [top] using hv)
      subst i
      simpa only [Tree.rows] using hf.1
  | cons a v ih =>
    cases D with
    | pair => omega
    | step => exact ih (hf.2 a) (by simp only [List.length_cons] at hv; omega)
lemma FreezingOn.larger (h : L.FreezingOn M bg J i F) {N : ℝ} (hm : M ≤ N) :
    L.FreezingOn N bg J i F := by
  obtain ⟨S,hs,he⟩ := h
  exact ⟨S,hs,fun A ha => he A (hm.trans ha)⟩
lemma FreezingOnTree.larger (hf : L.FreezingOnTree M bg J D h) {N : ℝ} (hm : M ≤ N) :
    L.FreezingOnTree N bg J D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.larger hm,fun t => ih (hf.2 t)⟩
lemma FreezingOn.eventual (h : L.FreezingOn M bg J i F) : L.Freezing bg J i F := by
  obtain ⟨S,hs,he⟩ := h
  exact ⟨S,hs,(eventually_ge_atTop M).mono he⟩
lemma FreezingOnTree.eventual (hf : L.FreezingOnTree M bg J D h) : L.FreezingTree bg J D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.eventual,fun t => ih (hf.2 t)⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Uniform
section -- module Hilbert16.Flags.Freezing.Since
noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Generated Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) (k : ℕ) (M : ℝ) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (i : Fin (n+1))
  (F : Point n Y → ℂ) (S : RowFormula n Y)
public def FreezingTestSince (A : ℝ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ N, ∃ r > 0, ∃ C, ∀ᶠ x in T.points k (T.active i e),
      L.FrozenAt bg i F S N r (jetPrice i (T.point ord x) x.2 C) (T.point ord x)
public def FreezingSince := ∃ S : RowFormula n Y,S.Stationary ∧ ∀ A ≥ M,L.FreezingTestSince k bg J i F S A
public def FreezingSinceTree : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => L.FreezingSince k M bg J (top h) D.root ∧ ∀ t,FreezingSinceTree (D.next t) ((Nat.le_succ _).trans h)
variable {L k M bg J i F S} {K : Set Y} {D : Tree n Y q} {h : q ≤ n+1}
lemma FreezingSince.restrict (h : L.FreezingSince k M bg J i F) (hk : K ⊆ J) : L.FreezingSince k M bg K i F := by
  obtain ⟨S,hs,he⟩ := h
  refine ⟨S,hs,?_⟩
  intro A hA β m _ B U p T ord W hx
  exact he A hA T ⟨hx.subset.trans hk,hx.band,hx.background,hx.control⟩
lemma FreezingSinceTree.restrict (hf : L.FreezingSinceTree k M bg J D h) (hk : K ⊆ J) : L.FreezingSinceTree k M bg K D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.restrict hk,fun t => ih (hf.2 t)⟩
lemma FreezingSinceTree.row (hf : L.FreezingSinceTree k M bg J D h) (v : List ℝ) (hv : v.length+i.val+1=q) :
    L.FreezingSince k M bg J i (D.rows v) := by
  induction v generalizing q with
  | nil =>
    cases q with
    | zero => omega
    | succ q =>
      have he : i = top h := Fin.ext (by simpa [top] using hv)
      subst i
      simpa only [Tree.rows] using hf.1
  | cons a v ih =>
    cases D with
    | pair => omega
    | step => exact ih (hf.2 a) (by simp only [List.length_cons] at hv; omega)
lemma FreezingSince.larger (h : L.FreezingSince k M bg J i F) {N : ℝ} (hm : M ≤ N) :
    L.FreezingSince k N bg J i F := by
  obtain ⟨S,hs,he⟩ := h
  exact ⟨S,hs,fun A ha => he A (hm.trans ha)⟩
lemma FreezingSinceTree.larger (hf : L.FreezingSinceTree k M bg J D h) {N : ℝ} (hm : M ≤ N) :
    L.FreezingSinceTree k N bg J D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.larger hm,fun t => ih (hf.2 t)⟩
lemma FreezingSince.later (h : L.FreezingSince k M bg J i F) {d : ℕ} (hd : k ≤ d) :
    L.FreezingSince d M bg J i F := by
  obtain ⟨S,hs,he⟩ := h
  refine ⟨S,hs,fun A ha β m _ B U p T ord W hx => ?_⟩
  filter_upwards [he A ha T hx] with e he N
  obtain ⟨r,hr,C,hC⟩ := he N
  exact ⟨r,hr,C,hC.filter_mono (T.later hd)⟩
lemma FreezingSinceTree.later (hf : L.FreezingSinceTree k M bg J D h) {d : ℕ} (hd : k ≤ d) :
    L.FreezingSinceTree d M bg J D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.later hd,fun t => ih (hf.2 t)⟩
lemma FreezingOn.since (hf : L.FreezingOn M bg J i F) (k : ℕ) : L.FreezingSince k M bg J i F :=
  FreezingSince.later hf (Nat.zero_le k)
lemma FreezingOnTree.since (hf : L.FreezingOnTree M bg J D h) (k : ℕ) :
    L.FreezingSinceTree k M bg J D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.since k,fun t => ih (hf.2 t)⟩
lemma FreezingSinceTree.on (hf : L.FreezingSinceTree 0 M bg J D h) : L.FreezingOnTree M bg J D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1,fun t => ih (hf.2 t)⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Since
section -- module Hilbert16.Flags.Freezing.Apply
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}
variable {A B U p e : ℝ}
omit [NormedSpace ℝ Y] in
lemma Moving.Inputs.active_balanced [m.NeBot] {T : L.Moving m A B U p}
    {ord : β × ℂ → Y} {V : Set Y} (ho : T.Inputs bg J V ord) (i e) :
    ∀ᶠ x in T.points 0 (T.active i e),L.Balanced bg (T.point ord x) := by
  have he := ho.background.filter_mono ((T.active_zone i e 0).trans (T.zone_le (Fin.zero_le _) 0))
  filter_upwards [he] with x hx
  have ht : T.point ord x = L.jointPoint bg (T.a x.1) (x.2,ord x) :=
    Prod.ext (funext fun i => congrArg Complex.exp (L.jointPath_at hx i).symm) rfl
  rw [ht];exact L.joint_balanced _ _ _
public def JetOperator (g : (ι → ℂ) → ℂ) (N : ℕ) (H : ℝ) (a : ι → ℂ) :=
  AnalyticAt ℂ g a ∧ ∀ k ≤ N,‖iteratedFDeriv ℝ k g a‖ ≤ H
variable {k : ℕ}
lemma Moving.freeze_simul_since [m.NeBot] {A B U p e : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {F : ι → Point n Y → ℂ} {S : ι → RowFormula n Y}
    (h : ∀ j,∃ r > 0,∃ C,∀ᶠ x in T.points k (T.active i e),L.FrozenAt bg i (F j) (S j) N r (jetPrice i (T.point ord x) x.2 C) (T.point ord x)) :
    ∃ r > 0,∃ C ≥ 0,∀ᶠ x in T.points k (T.active i e),∀ j,L.FrozenAt bg i (F j) (S j) N r (jetPrice i (T.point ord x) x.2 C) (T.point ord x) := by
  have he : T.points k (T.active i e) = (T.delay k).points 0 ((T.delay k).active i e) := by
    rw [T.delay_points,add_zero];rfl
  rw [he] at h ⊢
  exact (T.delay k).freeze_simul h
variable {G : ι → Point n Y → ℂ} {g : (ι → ℂ) → ℂ}
public def SinceOp (L : Layout f l n) (k : ℕ) (M : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (i : Fin (n+1))
    (G : ι → Point n Y → ℂ) (g : (ι → ℂ) → ℂ) :=
  ∀ A ≥ M,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {V : Set Y},T.Inputs bg J V ord →
    ∀ᶠ e in 𝓝[>] (0:ℝ),∀ N,∀ C ≥ (0:ℝ),∃ W, ∀ᶠ x in T.points k (T.active i e),
      (∀ j,‖G j (T.point ord x)‖ ≤ Real.exp (C*(1+T.re i x+costHeight i x.2))) →
      JetOperator g N (Real.exp (W*(1+T.re i x+costHeight i x.2))) (fun j => G j (T.point ord x))
theorem FreezingSince.apply (h : ∀ j,L.FreezingSince k M bg J i (G j)) (hg : L.SinceOp k M bg J i G g) :
    L.FreezingSince k M bg J i (fun w => g (fun j => G j w)) := by
  choose S hs ht using h
  refine ⟨_,RowFormula.Stationary.apply hs g,?_⟩
  intro A hA β m _ B U p T ord V ho
  filter_upwards [eventually_all.mpr (fun j => ht j A hA T ho),hg A hA T ho,TestPath.small_parameters one_pos] with e ht hg he N
  obtain ⟨r,hr,C,hc,hx⟩ := T.freeze_simul_since (fun j => ht j N)
  obtain ⟨W,hW⟩ := hg N C hc
  let K := jetSize.opCost N C W
  refine ⟨_,half_pos hr,K,?_⟩
  filter_upwards [hx,hW,(ho.active_balanced i e).filter_mono (T.later (Nat.zero_le k)),
    T.priced (i := i) ord he k (half_pos hr) K] with x hx hW hb hm
  have he (j) := (hx j).reads.self_of_nhds _ hb rfl
  have hv (j) : ‖G j (T.point ord x)‖ ≤ Real.exp (C*(1+T.re i x+costHeight i x.2)) := by
    rw [he]
    have hp := (jetSize.single _ _ (Nat.zero_le N)).trans (hx j).growth
    rw [norm_iteratedFDeriv_zero,jetPrice_mul hm.nonneg] at hp
    exact hp
  have hu := hW hv
  simp only [he] at hu
  exact FrozenAt.priced_op hx hr.le hc hm hu.1 hu.2
public abbrev FreezingOp (L : Layout f l n) (M : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (i : Fin (n+1))
    (G : ι → Point n Y → ℂ) (g : (ι → ℂ) → ℂ) := L.SinceOp 0 M bg J i G g
theorem FreezingOn.apply (h : ∀ j,L.FreezingOn M bg J i (G j)) (hg : L.FreezingOp M bg J i G g) :
    L.FreezingOn M bg J i (fun w => g (fun j => G j w)) :=
  FreezingSince.apply (k := 0) h hg
omit [NormedSpace ℝ Y] in
lemma FreezingOp.since (h : L.FreezingOp M bg J i G g) (k : ℕ) : L.SinceOp k M bg J i G g := by
  intro A hA β m _ B U p T ord V ho
  filter_upwards [h A hA T ho] with e he N C hc
  obtain ⟨W,hW⟩ := he N C hc
  exact ⟨W,hW.filter_mono (T.later (Nat.zero_le k))⟩
lemma JetOperator.compact {V : Set (ι → ℂ)} (hv : IsCompact V) (hg : AnalyticOnNhd ℂ g V) (N) :
    ∃ M,∀ y ∈ V,JetOperator g N M y := by
  have h (k : ℕ) : ContinuousOn (iteratedFDeriv ℝ k g) V := fun y hy =>
    ((hg y hy).restrictScalars.contDiffAt (n := k)).continuousAt_iteratedFDeriv le_rfl |>.continuousWithinAt
  choose M hM using fun k => hv.exists_bound_of_continuousOn (h k)
  refine ⟨∑ k ∈ Finset.range (N+1),|M k|,fun y hy => ⟨hg y hy,fun k hk => ?_⟩⟩
  exact ((hM k y hy).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun j => |M j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
lemma JetOperator.enlarge {v : ι → ℂ} (h : JetOperator g N C v) (hk : C ≤ K) : JetOperator g N K v :=
  ⟨h.1,fun k hh => (h.2 k hh).trans hk⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Apply
section -- module Hilbert16.Implicit.Trial
noncomputable section
open Function Filter Metric Set Topology
open scoped NNReal ContDiff
namespace Hilbert16.Implicit
variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
public structure Trial (f : E → E) (A : E →L[𝕜] E) (θ : ℝ≥0) (T : Set E) : Prop where
  contractive : θ < 1
  injective : Injective A
  convex : Convex ℝ T
  diff : ∀ y ∈ T, DifferentiableAt 𝕜 f y
  error : ∀ y ∈ T, ‖ContinuousLinearMap.id 𝕜 E - A.comp (fderiv 𝕜 f y)‖ ≤ θ
namespace Trial
variable {f : E → E} {A : E →L[𝕜] E} {θ : ℝ≥0} {T : Set E}
  (H : Trial f A θ T) {x y : E} {r : ℝ}
include H
theorem gap : 0 < 1-(θ:ℝ) := sub_pos.mpr H.contractive
theorem contraction (hx : x ∈ T) (hy : y ∈ T) :
    dist (x - A (f x)) (y - A (f y)) ≤ θ * dist x y := by
  have hd (v) (hv : v ∈ T) : HasFDerivAt (fun u => u - A (f u))
      (ContinuousLinearMap.id 𝕜 E - A.comp (fderiv 𝕜 f v)) v :=
    (hasFDerivAt_id v).sub (A.hasFDerivAt.comp v (H.diff _ hv).hasFDerivAt)
  rw [dist_eq_norm,dist_eq_norm]
  exact H.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v hv => (hd v hv).hasFDerivWithinAt) H.error hy hx
theorem distance (hx : x ∈ T) (hy : y ∈ T) :
    dist x y ≤ ‖A‖ / (1-θ) * ‖f x - f y‖ := by
  have h := H.contraction hx hy
  rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_comm,← map_sub] at h
  rw [dist_eq_norm,div_mul_eq_mul_div,le_div_iff₀ H.gap]
  linarith [norm_sub_norm_le (x-y) (A (f x - f y)), A.le_opNorm (f x - f y)]
theorem injOn : InjOn f T := by
  intro x hx y hy he
  have h := H.distance hx hy
  simpa [he] using h
theorem linear (hx : x ∈ T) (v : E) :
    ‖v‖ ≤ ‖A‖ / (1-θ) * ‖fderiv 𝕜 f x v‖ := by
  have h := (ContinuousLinearMap.le_opNorm
    (ContinuousLinearMap.id 𝕜 E - A.comp (fderiv 𝕜 f x)) v).trans
      (mul_le_mul_of_nonneg_right (H.error _ hx) (norm_nonneg _))
  change ‖v - A (fderiv 𝕜 f x v)‖ ≤ _ at h
  rw [div_mul_eq_mul_div,le_div_iff₀ H.gap]
  linarith [norm_sub_norm_le v (A (fderiv 𝕜 f x v)), A.le_opNorm (fderiv 𝕜 f x v)]
theorem inverse [FiniteDimensional 𝕜 E] (hx : x ∈ T) :
    ∃ e : E ≃L[𝕜] E, (e : E →L[𝕜] E) = fderiv 𝕜 f x ∧
      ‖(e.symm : E →L[𝕜] E)‖ ≤ ‖A‖ / (1-θ) := by
  let φ := (fderiv 𝕜 f x).toLinearMap
  have hk : φ.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun v hv => by
    have hh := H.linear hx v
    change fderiv 𝕜 f x v = 0 at hv
    simpa [hv] using hh
  have hi := LinearMap.ker_eq_bot.mp hk
  let e := (LinearEquiv.ofBijective φ ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  refine ⟨e,rfl,ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) H.gap.le) fun v => ?_⟩
  have h := H.linear hx (e.symm v)
  change ‖e.symm v‖ ≤ _ * ‖e (e.symm v)‖ at h
  rwa [e.apply_symm_apply] at h
theorem solve [CompleteSpace E] (hr : 0 ≤ r) (hb : closedBall x r ⊆ T)
    (hc : ‖A (f x)‖ ≤ (1-θ)*r) :
    ∃ y ∈ closedBall x r, f y = 0 ∧ ∀ z ∈ T, f z = 0 → z = y := by
  let S := closedBall x r
  let g := fun y => y - A (f y)
  have hx : x ∈ S := mem_closedBall_self hr
  have he : dist (g x) x = ‖A (f x)‖ := by simp [g]
  have hm : MapsTo g S S := by
    intro y hy
    have h₁ : dist (g y) (g x) ≤ θ*r := (H.contraction (hb hy) (hb hx)).trans
      (mul_le_mul_of_nonneg_left hy θ.coe_nonneg)
    change dist (g y) x ≤ r
    linarith [dist_triangle (g y) (g x) x]
  have ht : ContractingWith θ (hm.restrict g S S) :=
    ⟨H.contractive,LipschitzWith.of_dist_le_mul fun a b => H.contraction (hb a.property) (hb b.property)⟩
  obtain ⟨y,hy,hfix,_⟩ := ht.exists_fixedPoint' isClosed_closedBall.isComplete hm hx (edist_ne_top _ _)
  have hf : f y = 0 := H.injective (by rw [map_zero]; exact sub_eq_self.mp hfix)
  exact ⟨y,hy,hf,fun z hz he => H.injOn hz (hb hy) (he.trans hf.symm)⟩
end Trial
end Hilbert16.Implicit
end
end -- module Hilbert16.Implicit.Trial
section -- module Hilbert16.Implicit.Tube
noncomputable section
open Function Filter Metric Set Topology
open scoped ContDiff NNReal
namespace Hilbert16.Implicit
variable {P E : Type} [NormedAddCommGroup P] [NormedAddCommGroup E]
  {K : P × E → E} {T : Set (P × E)} {p : P} {s : P → E}
/-- The selected root is unique in the whole tube. -/
public structure Selection (T : Set (P × E)) (K : P × E → E) (s : P → E) : Prop where
  atRoot : ∀ p y, (p,y) ∈ T → (p,s p) ∈ T ∧ K (p,s p) = 0
  unique : ∀ p y, (p,y) ∈ T → K (p,y) = 0 → y = s p
omit [NormedAddCommGroup P] in
theorem selection [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E) (θ : ℝ≥0)
    (h : ∀ p y, (p,y) ∈ T → Trial (fun v => K (p,v)) A θ {v | (p,v) ∈ T})
    (x : P → E) (r : P → ℝ)
    (hb : ∀ p y, (p,y) ∈ T → 0 ≤ r p ∧ closedBall (x p) (r p) ⊆ {v | (p,v) ∈ T} ∧
      ‖A (K (p,x p))‖ ≤ (1-θ)*r p) :
    ∃ s, Selection T K s ∧ ∀ p y, (p,y) ∈ T → s p ∈ closedBall (x p) (r p) := by
  classical
  have he (p : P) : ∃ a, ∀ y, (p,y) ∈ T →
      (p,a) ∈ T ∧ K (p,a) = 0 ∧ (K (p,y) = 0 → y = a) ∧ a ∈ closedBall (x p) (r p) := by
    by_cases hp : ∃ y, (p,y) ∈ T
    · obtain ⟨y,hy⟩ := hp
      obtain ⟨hr,hm,hc⟩ := hb _ _ hy
      obtain ⟨a,ha,he,hu⟩ := (h _ _ hy).solve hr hm hc
      exact ⟨a,fun z hz => ⟨hm ha,he,hu _ hz,ha⟩⟩
    exact ⟨0,fun y hy => (hp ⟨y,hy⟩).elim⟩
  choose s hs using he
  exact ⟨s,⟨fun p y hy => ⟨(hs p y hy).1,(hs p y hy).2.1⟩,
    fun p y hy => (hs p y hy).2.2.1⟩,fun p y hy => (hs p y hy).2.2.2⟩
namespace Selection
variable (H : Selection T K s)
include H
theorem solves (ht : T ∈ 𝓝 (p,s p)) : ∀ᶠ q in 𝓝 p, K (q,s q) = 0 := by
  have hc : ContinuousAt (fun q => (q,s p)) p := continuousAt_id.prodMk continuousAt_const
  exact (hc.eventually ht).mono fun q hq => (H.atRoot _ _ hq).2
theorem smooth {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 P] [NormedSpace 𝕜 E]
    [CompleteSpace P] [CompleteSpace E]
    (ht : T ∈ 𝓝 (p,s p)) {n : WithTop ℕ∞} (hn : n ≠ 0) (hK : ContDiffAt 𝕜 n K (p,s p))
    (hi : (fderiv 𝕜 (fun y => K (p,y)) (s p)).IsInvertible) : ContDiffAt 𝕜 n s p := by
  have h₀ := (H.atRoot _ _ (mem_of_mem_nhds ht)).2
  have he : fderiv 𝕜 (fun y => K (p,y)) (s p) =
      (fderiv 𝕜 K (p,s p)).comp (ContinuousLinearMap.inr 𝕜 P E) :=
    ((hK.differentiableAt hn).hasFDerivAt.comp (s p) (hasFDerivAt_prodMk_right p _)).fderiv
  rw [he] at hi
  let g := hK.implicitFunction hn hi
  have h₁ : g p = s p := hK.implicitFunction_apply_self hn hi
  have h₂ : ContDiffAt 𝕜 n g p := hK.contDiffAt_implicitFunction hn hi
  have h₃ : ∀ᶠ q in 𝓝 p, K (q,g q) = 0 := by
    simpa only [h₀] using hK.eventually_apply_implicitFunction hn hi
  rw [← h₁] at ht
  refine h₂.congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_id.prodMk h₂.continuousAt).eventually ht,h₃] with q hq he
  exact (H.unique q _ hq he).symm
variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] [CompleteSpace P]
  {A : E →L[ℝ] E} {θ : ℝ≥0} {n : WithTop ℕ∞}
theorem contDiffAt [NormedSpace ℝ P] (ht : T ∈ 𝓝 (p,s p))
    (h : Trial (fun y => K (p,y)) A θ {v | (p,v) ∈ T})
    (hn : n ≠ 0) (hK : ContDiffAt ℝ n K (p,s p)) : ContDiffAt ℝ n s p := by
  obtain ⟨e,he,_⟩ := h.inverse (x := s p) (show (p,s p) ∈ T from mem_of_mem_nhds ht)
  exact H.smooth ht hn hK ⟨e,he⟩
/-- Complex analyticity follows even when the contraction estimate
was proved for the real Jacobian. -/
theorem analyticAt [NormedSpace ℂ P] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (ht : T ∈ 𝓝 (p,s p)) (h : Trial (fun y => K (p,y)) A θ {v | (p,v) ∈ T})
    (hK : AnalyticAt ℂ K (p,s p)) : AnalyticAt ℂ s p := by
  obtain ⟨e,he,_⟩ := h.inverse (x := s p) (show (p,s p) ∈ T from mem_of_mem_nhds ht)
  have hf : DifferentiableAt ℂ (fun y => K (p,y)) (s p) :=
    hK.differentiableAt.comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
  have hv := (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  have hi : (fderiv ℂ (fun y => K (p,y)) (s p)).IsInvertible := by
    let L := fderiv ℂ (fun y => K (p,y)) (s p)
    have heq : (L.restrictScalars ℝ : E → E) = e := by funext x; change (fderiv ℂ (fun y => K (p, y)) (s p)).restrictScalars ℝ x = e x; rw [← hv, ← he]; rfl
    have hbij : Function.Bijective L := by
      change Function.Bijective (L.restrictScalars ℝ : E → E); rw [heq]; exact e.bijective
    let le := LinearEquiv.ofBijective L.toLinearMap hbij
    refine ⟨{ le with
      continuous_toFun := L.continuous
      continuous_invFun := by
        have hsymm : (le.symm : E → E) = e.symm := funext fun y => by
          apply hbij.1
          change L (le.symm y) = (L.restrictScalars ℝ) (e.symm y)
          rw [heq, e.apply_symm_apply y]
          exact le.apply_symm_apply y
        change Continuous (le.symm : E → E); rw [hsymm]; exact e.continuous_invFun }, rfl⟩
  exact (H.smooth (n := ω) ht (by simp) hK.contDiffAt hi).analyticAt
end Selection
end Hilbert16.Implicit
end
end -- module Hilbert16.Implicit.Tube
section -- module Hilbert16.Transfer.ODE.Contraction
noncomputable section
namespace Hilbert16.Transfer.ODE
open Set Filter Topology
open Metric Function
open scoped NNReal
variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
public structure Contraction (F : P × E → E) (U : Set P) (R : ℝ) : Prop where
  openU : IsOpen U
  pos : 0 < R
  analytic : AnalyticOnNhd ℂ F (U ×ˢ closedBall 0 R)
  maps : ∀ p ∈ U, ∀ x, ‖x‖ ≤ R → ‖F (p,x)‖ < R
  bound : ∀ p ∈ U, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → dist (F (p,x)) (F (p,y)) ≤ dist x y/2
namespace Contraction
variable {F : P × E → E} {U : Set P} {R : ℝ} (H : Contraction F U R)
  {p : P} {x y : E}
include H
omit [CompleteSpace P] [CompleteSpace E] in
lemma compare (hp : p ∈ U) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (he : F (p,x) = x) :
    dist x y ≤ 2 * dist (F (p,y)) y := by
  have h := H.bound p hp _ _ hx hy
  rw [he] at h
  linarith [dist_triangle x (F (p,y)) y]
omit [CompleteSpace P] [CompleteSpace E] in
lemma lipschitz (hp : p ∈ U) : LipschitzOnWith (1/2:ℝ≥0) (fun x => F (p,x)) (closedBall 0 R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa [div_eq_mul_inv,mul_comm] using H.bound p hp x y (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy)
omit [CompleteSpace P] in
lemma solve (hp : p ∈ U) : ∃ x, ‖x‖ < R ∧ F (p,x) = x := by
  let G := fun x => F (p,x)
  let S := closedBall (0:E) R
  have hg : MapsTo G S S := fun x hx => mem_closedBall_zero_iff.mpr (H.maps p hp x (mem_closedBall_zero_iff.mp hx)).le
  have hc : ContractingWith (1/2:ℝ≥0) (hg.restrict G S S) := by
    refine ⟨by norm_num,?_⟩
    exact fun x y => H.lipschitz hp x.2 y.2
  obtain ⟨x,hx,he,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hg hc
    (mem_closedBall_self H.pos.le) (edist_ne_top _ _)
  exact ⟨x,he ▸ H.maps p hp x (mem_closedBall_zero_iff.mp hx),he⟩
theorem analytic_solution : ∃ u : P → E, AnalyticOnNhd ℂ u U ∧ ∀ p ∈ U, ‖u p‖ < R ∧ F (p,u p) = u p := by
  classical
  let u : P → E := fun p => if h : p ∈ U then (H.solve h).choose else 0
  have hu p (hp : p ∈ U) : ‖u p‖ < R ∧ F (p,u p) = u p := by
    simp only [u,dif_pos hp]
    exact (H.solve hp).choose_spec
  let K := fun z : P × E => z.2 - F z
  have hs : Implicit.Selection (U ×ˢ closedBall 0 R) K u := by
    refine ⟨fun p x h => ⟨⟨h.1,mem_closedBall_zero_iff.mpr (hu _ h.1).1.le⟩,sub_eq_zero.mpr (hu _ h.1).2.symm⟩,
      fun p x h he => ?_⟩
    have hh := H.compare h.1 (mem_closedBall_zero_iff.mp h.2) (hu _ h.1).1.le (sub_eq_zero.mp he).symm
    simpa [(hu _ h.1).2] using hh
  refine ⟨u,fun p hp => ?_,hu⟩
  have ht : closedBall (0:E) R ∈ 𝓝 (u p) := mem_of_superset (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr (hu _ hp).1)) ball_subset_closedBall
  have ha := H.analytic (p,u p) ⟨hp,mem_of_mem_nhds ht⟩
  have hb := norm_fderiv_le_of_lipschitzOn ℂ ht (H.lipschitz hp)
  have hd := ha.differentiableAt.comp (u p) (hasFDerivAt_prodMk_right p (u p)).differentiableAt
  let A := fderiv ℂ (fun v => F (p,v)) (u p)
  have hA : ‖A‖ < 1 := hb.trans_lt (by norm_num)
  obtain ⟨v,hv⟩ := isUnit_one_sub_of_norm_lt_one hA
  have hi : (fderiv ℂ (fun v => K (p,v)) (u p)).IsInvertible := by
    have hf := ((hasFDerivAt_id (u p)).sub hd.hasFDerivAt).fderiv
    change fderiv ℂ (fun v => K (p,v)) (u p) = 1-A at hf
    rw [hf,← hv]
    exact ⟨ContinuousLinearEquiv.ofUnit v,rfl⟩
  exact (hs.smooth (prod_mem_nhds (H.openU.mem_nhds hp) ht) top_ne_bot
    (analyticAt_snd.sub ha).contDiffAt hi).analyticAt
end Contraction
end Hilbert16.Transfer.ODE
end
end -- module Hilbert16.Transfer.ODE.Contraction
section -- module Hilbert16.Transfer.ODE.Volterra
noncomputable section
namespace Hilbert16.Transfer.ODE
open Set Filter Topology MeasureTheory
public abbrev Time := Icc (0:ℝ) 1
public abbrev Arc := C(Time,ℂ)
public def run (u : Arc) (t : ℝ) := u (projIcc 0 1 zero_le_one t)
lemma continuous_run (u : Arc) : Continuous (run u) := u.continuous.comp continuous_projIcc
lemma run_eq (u : Arc) (t : Time) : run u t = u t := by simp [run]
public def primitive : Arc →L[ℂ] Arc :=
  LinearMap.mkContinuous {
    toFun := fun u => ⟨fun t => ∫ s in 0..(t:ℝ), run u s,
      (intervalIntegral.continuous_primitive (continuous_run u).intervalIntegrable 0).comp continuous_subtype_val⟩
    map_add' := fun u v => ContinuousMap.ext fun t =>
      intervalIntegral.integral_add ((continuous_run u).intervalIntegrable _ _) ((continuous_run v).intervalIntegrable _ _)
    map_smul' := fun c u => ContinuousMap.ext fun t => intervalIntegral.integral_smul c (run u)
  } 1 (by
    intro u
    rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg _)]
    intro t
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖u‖)
      (fun s _ => u.norm_coe_le_norm _)).trans ?_
    rw [sub_zero,abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_right (norm_nonneg _) t.2.2)
public def clock : Arc := ⟨fun t => ((t:ℝ):ℂ),Complex.continuous_ofReal.comp continuous_subtype_val⟩
public def wave (q : ℂ) := substitute Complex.exp (q • clock)
lemma wave_apply (q) (t : Time) : wave q t = Complex.exp (q*(t:ℝ)) :=
  substitute_apply (fun _ => Complex.continuous_exp.continuousAt) _
lemma wave_hol (q : ℂ) : AnalyticAt ℂ wave q := by
  have ht := (substitution (u := q • clock) (f := Complex.exp) fun t => analyticAt_cexp).1
  exact ht.comp_of_eq (analyticAt_id.smul analyticAt_const) rfl
lemma norm_wave (q) (t : Time) : ‖wave q t‖ = Real.exp (q.re*t) := by
  simp [wave_apply,Complex.norm_exp,Complex.mul_re]
lemma wave_le {q : ℂ} (hq : 0 ≤ q.re) : ‖wave (-q)‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro t
  rw [norm_wave,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) t.2.1
public def volterra (q : ℂ) (u : Arc) := wave (-q) * primitive (wave q * u)
lemma integral_exp {d t : ℝ} (hd : 0 < d) :
    (∫ s in 0..t, Real.exp (d*s)) = (Real.exp (d*t)-1)/d := by
  have hh (x) : HasDerivAt (fun s => Real.exp (d*s)/d) (Real.exp (d*x)) x := by
    simpa [hd.ne'] using (((hasDerivAt_id x).const_mul d).exp.div_const d)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hh x)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp [sub_div]
lemma norm_primitive_wave (q : ℂ) (u : Arc) (t : Time) (h : 0 < q.re) :
    ‖primitive (wave q * u) t‖ ≤ (Real.exp (q.re*t)-1)/q.re * ‖u‖ := by
  have hc : Continuous (fun s => Real.exp (q.re*s)*‖u‖) := by fun_prop
  have ht : ∀ s ∈ Ioc (0:ℝ) t, ‖run (wave q*u) s‖ ≤ Real.exp (q.re*s)*‖u‖ := by
    intro s hs
    let v : Time := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
    change ‖run (wave q*u) v‖ ≤ _
    rw [run_eq,ContinuousMap.mul_apply,norm_mul,norm_wave]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (Real.exp_pos _).le
  refine (intervalIntegral.norm_integral_le_of_norm_le t.2.1 (Eventually.of_forall ht)
    (hc.intervalIntegrable _ _)).trans_eq ?_
  rw [intervalIntegral.integral_mul_const,integral_exp h]
theorem volterra_bound {q : ℂ} (h : 0 < q.re) (u : Arc) : ‖volterra q u‖ ≤ ‖u‖/q.re := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [volterra,ContinuousMap.mul_apply,norm_mul,norm_wave,Complex.neg_re,neg_mul,Real.exp_neg]
  have hs := Real.exp_pos (q.re*t)
  rw [inv_mul_le_iff₀ hs]
  refine (norm_primitive_wave q u t h).trans ?_
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff_of_pos_right h]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
lemma volterra_sub (q : ℂ) (u v : Arc) : volterra q (u-v) = volterra q u - volterra q v := by
  simp [volterra,mul_sub]
theorem volterra_analytic (p : ℂ × Arc) : AnalyticAt ℂ (fun p : ℂ × Arc => volterra p.1 p.2) p := by
  have h : AnalyticAt ℂ (fun p : ℂ × Arc => wave p.1 * p.2) p := ((wave_hol _).comp analyticAt_fst).mul analyticAt_snd
  exact ((wave_hol _).comp analyticAt_fst.neg).mul ((primitive.analyticAt _).comp h)
end Hilbert16.Transfer.ODE
end
end -- module Hilbert16.Transfer.ODE.Volterra
section -- module Hilbert16.Transfer.ODE.Velocity
noncomputable section
namespace Hilbert16.Transfer.ODE
open Set Filter Topology MeasureTheory
open Metric
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
public abbrev State (P : Type) := P × ℂ × ℂ
private def embedding : P × Arc →L[ℂ] C(Time,State P) :=
  LinearMap.mkContinuous {
    toFun := fun u => ⟨fun t => (u.1,0,u.2 t),continuous_const.prodMk (continuous_const.prodMk u.2.continuous)⟩
    map_add' := fun _ _ => ContinuousMap.ext fun t => by simp
    map_smul' := fun _ _ => ContinuousMap.ext fun t => by simp
  } 1 (by
    intro u
    rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg _)]
    intro t
    change ‖(u.1,(0:ℂ),u.2 t)‖ ≤ _
    rw [Prod.norm_def,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact max_le_max_left _ (u.2.norm_coe_le_norm t))
public def trace (u : P × Arc) : C(Time,State P) :=
  ⟨fun t => (u.1,clock t,u.2 t),continuous_const.prodMk (clock.continuous.prodMk u.2.continuous)⟩
lemma trace_analytic (u : P × Arc) : AnalyticAt ℂ trace u := by
  have he : trace (P := P) = fun p => embedding p + trace 0 := by
    funext u
    refine ContinuousMap.ext fun t => ?_
    change (u.1,clock t,u.2 t) = (u.1+0,0+clock t,u.2 t+0)
    simp
  rw [he]
  exact ((embedding (P := P)).analyticAt u).add analyticAt_const
public def velocity (g : State P → ℂ) (u : P × Arc) : Arc := substitute g (trace u)
variable {g : State P → ℂ} {u : Arc} {p : P}
lemma velocity_eq (hg : ∀ t, AnalyticAt ℂ g (p,clock t,u t)) (t : Time) :
    velocity g (p,u) t = g (p,clock t,u t) :=
  substitute_apply (fun t => (hg t).continuousAt) _
lemma velocity_hol (hg : ∀ t, AnalyticAt ℂ g (p,clock t,u t)) : AnalyticAt ℂ (velocity g) (p,u) :=
  (substitution (u := trace (p,u)) hg).1.comp (trace_analytic _)
public def step (g : State P → ℂ) (q a : P → ℂ) (w : P × Arc) :=
  a w.1 • wave (-q w.1) + volterra (q w.1) (velocity g w)
set_option maxHeartbeats 800000 in
lemma step_analytic {q a : P → ℂ} (hq : AnalyticAt ℂ q p) (ha : AnalyticAt ℂ a p)
    (hg : ∀ t, AnalyticAt ℂ g (p,clock t,u t)) : AnalyticAt ℂ (step g q a) (p,u) := by
  have h : AnalyticAt ℂ (fun w : P × Arc => q w.1) (p,u) := hq.comp_of_eq analyticAt_fst rfl
  have e : AnalyticAt ℂ (fun w : P × Arc => a w.1) (p,u) := ha.comp_of_eq analyticAt_fst rfl
  have hw : AnalyticAt ℂ (fun w : P × Arc => wave (-q w.1)) (p,u) := (wave_hol _).comp h.neg
  have hh : AnalyticAt ℂ (fun w : P × Arc => volterra (q w.1) (velocity g w)) (p,u) :=
    (volterra_analytic _).comp (h.prod (velocity_hol hg))
  exact (e.smul hw).add hh
end Hilbert16.Transfer.ODE
end
end -- module Hilbert16.Transfer.ODE.Velocity
section -- module Hilbert16.Transfer.ODE.Stable
noncomputable section
namespace Hilbert16.Transfer.ODE
open Set Filter Topology MeasureTheory
open Metric
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
public structure Stable (g : State P → ℂ) (q a : P → ℂ) (U : Set P) (R M : ℝ) : Prop where
  openU : IsOpen U
  pos : 0 < R
  nonneg : 0 ≤ M
  initial : AnalyticOnNhd ℂ a U
  decay : AnalyticOnNhd ℂ q U
  gap : ∀ p ∈ U, 0 < (q p).re ∧ ‖a p‖ + M/(q p).re < R ∧ M/(q p).re ≤ 1/2
  analytic : ∀ p ∈ U, ∀ t : Time, ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ g (p,clock t,z)
  bound : ∀ p ∈ U, ∀ t : Time, ∀ z, ‖z‖ ≤ R → ‖g (p,clock t,z)‖ ≤ M
  lip : ∀ p ∈ U, ∀ t : Time, ∀ z w, ‖z‖ ≤ R → ‖w‖ ≤ R →
    ‖g (p,clock t,z) - g (p,clock t,w)‖ ≤ M*‖z-w‖
namespace Stable
variable {g : State P → ℂ} {q a : P → ℂ} {U : Set P} {R M : ℝ}
  (H : Stable g q a U R M) {p : P} {u v : Arc}
include H
lemma trace_hol (hp : p ∈ U) (hu : ‖u‖ ≤ R) (t : Time) :
    AnalyticAt ℂ g (p,clock t,u t) := H.analytic _ hp _ _ ((u.norm_coe_le_norm _).trans hu)
lemma size (hp : p ∈ U) (hu : ‖u‖ ≤ R) : ‖velocity g (p,u)‖ ≤ M := by
  rw [ContinuousMap.norm_le _ H.nonneg]
  intro t
  rw [velocity_eq (H.trace_hol hp hu)]
  exact H.bound _ hp _ _ ((u.norm_coe_le_norm _).trans hu)
lemma distance (hp : p ∈ U) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖velocity g (p,u) - velocity g (p,v)‖ ≤ M*‖u-v‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg H.nonneg (norm_nonneg _))]
  intro t
  rw [ContinuousMap.sub_apply,velocity_eq (H.trace_hol hp hu),velocity_eq (H.trace_hol hp hv)]
  exact (H.lip _ hp _ _ _ ((u.norm_coe_le_norm _).trans hu) ((v.norm_coe_le_norm _).trans hv)).trans
    (mul_le_mul_of_nonneg_left ((u-v).norm_coe_le_norm t) H.nonneg)
theorem contraction : Contraction (step g q a) U R := by
  refine ⟨H.openU,H.pos,?_,?_,?_⟩
  · rintro ⟨p,u⟩ ⟨hp,hu⟩
    exact step_analytic (H.decay _ hp) (H.initial _ hp) (H.trace_hol hp (mem_closedBall_zero_iff.mp hu))
  · intro p hp u hu
    obtain ⟨hq,hs,_⟩ := H.gap p hp
    refine ((norm_add_le _ _).trans (add_le_add ?_ ?_)).trans_lt hs
    · rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (wave_le hq.le)
    exact (volterra_bound hq _).trans (div_le_div_of_nonneg_right (H.size hp hu) hq.le)
  intro p hp u v hu hv
  obtain ⟨hq,_,hd⟩ := H.gap p hp
  simp only [step,dist_eq_norm,add_sub_add_left_eq_sub,← volterra_sub]
  refine ((volterra_bound hq _).trans (div_le_div_of_nonneg_right (H.distance hp hu hv) hq.le)).trans ?_
  rw [← div_mul_eq_mul_div]
  linarith only [mul_le_mul_of_nonneg_right hd (norm_nonneg (u-v))]
theorem solution [CompleteSpace P] : ∃ V : P → Arc, AnalyticOnNhd ℂ V U ∧
    ∀ p ∈ U, ‖V p‖ < R ∧ step g q a (p,V p) = V p :=
  H.contraction.analytic_solution
lemma residual (hp : p ∈ U) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (he : step g q a (p,u) = u)
    {r : Arc} (hr : v = step g q a (p,v) + volterra (q p) r) :
    ‖u-v‖ ≤ 2*(‖r‖/(q p).re) := by
  have ht := H.contraction.compare hp hu hv he
  rw [dist_eq_norm,dist_eq_norm] at ht
  rw [show step g q a (p,v)-v = -volterra (q p) r by linear_combination -hr,norm_neg] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (volterra_bound (H.gap _ hp).1 r) two_pos.le)
end Stable
end Hilbert16.Transfer.ODE
end
end -- module Hilbert16.Transfer.ODE.Stable
section -- module Hilbert16.Transfer.ODE.Evolution
noncomputable section
namespace Hilbert16.Transfer.ODE
open Set Filter Topology MeasureTheory
public def signal (q : ℂ) (t : ℝ) := Complex.exp (q*t)
@[simp] lemma signal_zero (q) : signal q 0 = 1 := by simp [signal]
@[simp] lemma signal_cancel (q t) : signal (-q) t * signal q t = 1 := by
  simp [signal,← Complex.exp_add]
lemma signal_deriv (q t) : HasDerivAt (signal q) (q * signal q t) t := by
  have h := ((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul q).cexp
  unfold signal
  simpa [mul_comm] using h
public def evolve (q a : ℂ) (v : Arc) (t : ℝ) :=
  signal (-q) t * (a + ∫ s in 0..t,run (wave q * v) s)
@[simp] lemma evolve_zero (q a v) : evolve q a v 0 = a := by simp [evolve]
lemma evolve_eq (q a v) (t : Time) : evolve q a v t = (a • wave (-q) + volterra q v) t := by
  change _ = a * wave (-q) t + wave (-q) t * (∫ s in 0..(t:ℝ),run (wave q*v) s)
  rw [wave_apply,evolve,signal,mul_add,mul_comm a]
lemma evolve_deriv (q a v) (t : Time) :
    HasDerivAt (evolve q a v) (-q*evolve q a v t+v t) (t:ℝ) := by
  have hc := continuous_run (wave q*v)
  have ht := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ((signal_deriv (-q) t).mul (ht.const_add a)).congr_deriv ?_
  rw [run_eq,ContinuousMap.mul_apply,wave_apply]
  change _ + signal (-q) t * (signal q t * v t) = _
  rw [← mul_assoc (signal _ _),signal_cancel,one_mul,evolve,mul_assoc]
lemma evolve_unique {f : ℝ → ℂ} {q a : ℂ} {v : Arc} (h₀ : f 0 = a)
    (h : ∀ t : Time, HasDerivAt f (-q*f t + v t) (t:ℝ)) (t : Time) : f t = evolve q a v t := by
  have hd (s : ℝ) (hs : s ∈ uIcc 0 (t:ℝ)) :
      HasDerivAt (fun s => signal q s * f s) (run (wave q*v) s) s := by
    rw [uIcc_of_le t.2.1] at hs
    let w : Time := ⟨s,hs.1,hs.2.trans t.2.2⟩
    refine ((signal_deriv q s).mul (h w)).congr_deriv ?_
    change _ = run (wave q*v) w
    rw [run_eq,ContinuousMap.mul_apply,wave_apply]
    unfold w signal
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_run _).intervalIntegrable _ _)
  rw [evolve,he,signal_zero,one_mul,h₀,add_sub_cancel,← mul_assoc,signal_cancel,one_mul]
lemma volterra_add (q : ℂ) (u v : Arc) : volterra q (u+v) = volterra q u + volterra q v := by
  simp [volterra,mul_add]
open Metric
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
variable {g : State P → ℂ} {q a : P → ℂ} {U : Set P} {R M : ℝ} {p : P} {u v r : Arc}
lemma Stable.actual (H : Stable g q a U R M) (hp : p ∈ U) (hu : ‖u‖ ≤ R) (he : step g q a (p,u) = u) :
    ∃ f : ℝ → ℂ, f 0 = a p ∧ ∀ t : Time, f t = u t ∧
      HasDerivAt f (-q p*f t + g (p,clock t,f t)) (t:ℝ) := by
  let f := evolve (q p) (a p) (velocity g (p,u))
  have ht (t : Time) : f t = u t := (evolve_eq _ _ _ t).trans (DFunLike.congr_fun he t)
  refine ⟨f,evolve_zero _ _ _,fun t => ⟨ht t,?_⟩⟩
  have hd := evolve_deriv (q p) (a p) (velocity g (p,u)) t
  rw [velocity_eq (H.trace_hol hp hu),← ht t] at hd
  exact hd
theorem Stable.compare (H : Stable g q a U R M) (hp : p ∈ U) (hu : ‖u‖ ≤ R) (he : step g q a (p,u) = u)
    {f : ℝ → ℂ} (h₀ : f 0 = a p) (hb : ∀ t : Time, ‖f t‖ ≤ R)
    (hd : ∀ t : Time, HasDerivAt f (-q p*f t + g (p,clock t,f t) + r t) (t:ℝ)) (t : Time) :
    ‖u t - f t‖ ≤ 2*(‖r‖/(q p).re) := by
  let v : Arc := ⟨fun t => f t,continuous_iff_continuousAt.mpr fun t =>
    (hd t).continuousAt.comp continuous_subtype_val.continuousAt⟩
  have hv : ‖v‖ ≤ R := (ContinuousMap.norm_le _ H.pos.le).mpr hb
  let w := velocity g (p,v)
  have hh (t : Time) : HasDerivAt f (-q p*f t+(w+r) t) (t:ℝ) := by
    rw [ContinuousMap.add_apply,show w t = g (p,clock t,f t) from velocity_eq (H.trace_hol hp hv) t,
      ← add_assoc]
    exact hd t
  have hx : v = step g q a (p,v) + volterra (q p) r := by
    unfold step
    rw [add_assoc,← volterra_add]
    exact ContinuousMap.ext fun t => (evolve_unique h₀ hh t).trans (evolve_eq _ _ _ t)
  exact ((u-v).norm_coe_le_norm t).trans (H.residual hp hu hv he hx)
end Hilbert16.Transfer.ODE
end
end -- module Hilbert16.Transfer.ODE.Evolution
section -- module Hilbert16.Transfer.ODE.Integral
noncomputable section
namespace Hilbert16.Transfer.ODE
open Set Filter Topology MeasureTheory
open Metric
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
public def left : Time := ⟨0,le_rfl,zero_le_one⟩
public def right : Time := ⟨1,zero_le_one,le_rfl⟩
public def integral : Arc →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ right).comp primitive
lemma integral_bound (u : Arc) : ‖integral u‖ ≤ ‖u‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := run u) (a := 0) (b := 1)
    (C := ‖u‖) (fun s _ => u.norm_coe_le_norm _)
  change ‖∫ s in (0:ℝ)..1, run u s‖ ≤ ‖u‖
  simpa using h
lemma integral_FTC {u : Arc} {f : ℝ → ℂ} (h : ∀ t : Time, HasDerivAt f (u t) (t:ℝ)) :
    integral u = f 1 - f 0 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ((continuous_run _).intervalIntegrable _ _)
  intro s hs
  change s ∈ uIcc (0:ℝ) 1 at hs
  rw [uIcc_of_le zero_le_one] at hs
  change HasDerivAt f (run u (⟨s,hs⟩:Time)) _
  rw [run_eq]
  exact h ⟨s,hs⟩
public def dilation (a : Arc) : P × ℂ →L[ℂ] C(Time,P × ℂ) :=
  LinearMap.mkContinuous {
    toFun := fun w => ⟨fun t => (w.1,w.2*a t),continuous_const.prodMk (continuous_const.mul a.continuous)⟩
    map_add' := fun _ _ => ContinuousMap.ext fun t => by simp [add_mul]
    map_smul' := fun _ _ => ContinuousMap.ext fun t => by simp [mul_assoc]
  } (max 1 ‖a‖) (by
    intro u
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    change max ‖u.1‖ ‖u.2*a t‖ ≤ _
    rw [norm_mul,mul_comm ‖u.2‖]
    exact max_le ((norm_fst_le _).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
      (mul_le_mul ((a.norm_coe_le_norm _).trans (le_max_right _ _)) (norm_snd_le _) (norm_nonneg _) (by positivity)))
public def slope (f : P × ℂ → ℂ) (w : P × ℂ) := fderiv ℂ f w (0,1)
lemma slope_hol {f : P × ℂ → ℂ} {w} (h : AnalyticAt ℂ f w) : AnalyticAt ℂ (slope f) w :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0,1):P × ℂ)).analyticAt _).comp h.fderiv
lemma slope_deriv {f : P × ℂ → ℂ} {p z} (h : AnalyticAt ℂ f (p,z)) :
    HasDerivAt (fun z => f (p,z)) (slope f (p,z)) z :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z p).prodMk (hasDerivAt_id' z))
public def pull (a : Arc) (f : P × ℂ → ℂ) (w : P × ℂ) := substitute f (dilation a w)
public def mean (a b : Arc) (f : P × ℂ → ℂ) (w : P × ℂ) := integral (b * pull a f w)
variable {a b : Arc} {f : P × ℂ → ℂ} {p : P} {z : ℂ}
  (h : ∀ t : Time, AnalyticAt ℂ f (p,z*a t))
include h
lemma pull_eq (t : Time) : pull a f (p,z) t = f (p,z*a t) :=
  substitute_apply (fun t => (h t).continuousAt) _
lemma pull_hol : AnalyticAt ℂ (pull a f) (p,z) :=
  (substitution (u := dilation a (p,z)) h).1.comp ((dilation (P := P) a).analyticAt (p,z))
lemma pull_deriv : HasDerivAt (fun z => pull a f (p,z)) (a*pull a (slope f) (p,z)) z := by
  let A := dilation (P := P) a
  have hs := (substitution (u := A (p,z)) h).1
  have hd := (hs.differentiableAt.hasFDerivAt.comp (p,z) A.hasFDerivAt).comp_hasDerivAt z
    ((hasDerivAt_const z p).prodMk (hasDerivAt_id' z))
  refine hd.congr_deriv (ContinuousMap.ext fun t => ?_)
  change fderiv ℂ (substitute f) (A (p,z)) (A (0,1)) t = _
  rw [substitution_deriv (u := A (p,z)) h,ContinuousMap.mul_apply,pull_eq (fun t => slope_hol (h t))]
  have ht : A (0,1) t = (a t) • ((0,1):P × ℂ) := by change (0,1*a t) = _; simp
  rw [ht,map_smul]
  rfl
lemma mean_hol : AnalyticAt ℂ (mean a b f) (p,z) :=
  (integral.analyticAt _).comp (analyticAt_const.mul (pull_hol h))
lemma mean_deriv : HasDerivAt (fun z => mean a b f (p,z)) (integral (b*(a*pull a (slope f) (p,z)))) z :=
  integral.hasFDerivAt.comp_hasDerivAt _ ((pull_deriv h).const_mul b)
end Hilbert16.Transfer.ODE
end
end -- module Hilbert16.Transfer.ODE.Integral
section -- module Hilbert16.Transfer.ODE.Line
noncomputable section
namespace Hilbert16.Transfer.ODE
open Set Filter Topology MeasureTheory
open Metric
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
public def line (f : P × ℂ → ℂ) (w : P × ℂ) := w.2 * mean clock 1 f w
variable {a b : Arc} {f : P × ℂ → ℂ} {p : P} {z : ℂ}
lemma ofReal_deriv (t : ℝ) : HasDerivAt Complex.ofReal 1 t :=
  (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
lemma mean_bound (h : ∀ t, AnalyticAt ℂ f (p,z*a t)) {M : ℝ}
    (hb : ∀ t, ‖b t * f (p,z*a t)‖ ≤ M) : ‖mean a b f (p,z)‖ ≤ M := by
  have ht := (norm_nonneg _).trans (hb left)
  refine (integral_bound _).trans ((ContinuousMap.norm_le _ ht).mpr fun t => ?_)
  rw [ContinuousMap.mul_apply,pull_eq h]; exact hb t
lemma mean_sub {g : P × ℂ → ℂ} (h : ∀ t, AnalyticAt ℂ f (p,z*a t)) (k : ∀ t, AnalyticAt ℂ g (p,z*a t)) :
    mean a b (f-g) (p,z) = mean a b f (p,z)-mean a b g (p,z) := by
  have hs : pull a (f-g) (p,z) = pull a f (p,z) - pull a g (p,z) := by
    refine ContinuousMap.ext fun t => ?_
    rw [pull_eq (f := f-g) (fun t => (h t).sub (k t)),ContinuousMap.sub_apply,pull_eq h,pull_eq k]
    rfl
  simp only [mean,hs,mul_sub,map_sub]
variable (h : ∀ t, AnalyticAt ℂ f (p,z*clock t))
include h
lemma line_hol : AnalyticAt ℂ (line f) (p,z) := analyticAt_snd.mul (mean_hol h)
lemma line_bound {M : ℝ} (hb : ∀ t, ‖f (p,z*clock t)‖ ≤ M) : ‖line f (p,z)‖ ≤ ‖z‖*M := by
  rw [line,norm_mul]
  exact mul_le_mul_of_nonneg_left (mean_bound h (by simpa using hb)) (norm_nonneg _)
lemma line_deriv : HasDerivAt (fun z => line f (p,z)) (f (p,z)) z := by
  let u := pull clock f (p,z)
  let v := clock * pull clock (slope f) (p,z)
  let g := fun t : ℝ => (t:ℂ) * f (p,z*t)
  have hd (t : Time) : HasDerivAt g ((u+z • v) t) (t:ℝ) := by
    have ht := (ofReal_deriv t).const_mul z
    have he := (slope_deriv (h t)).comp_of_eq (t:ℝ) ht rfl
    refine ((ofReal_deriv t).mul he).congr_deriv ?_
    simp only [Function.comp_apply,u,v,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
      pull_eq h,pull_eq (fun t => slope_hol (h t)),smul_eq_mul]
    change 1*f (p,z*clock t)+clock t * (_ * (z*1)) = _
    ring
  have ht := integral_FTC hd
  simp only [map_add,map_smul,g,Complex.ofReal_zero,Complex.ofReal_one,mul_one,one_mul,zero_mul,sub_zero,
    smul_eq_mul] at ht
  refine ((hasDerivAt_id' z).mul (mean_deriv (b := 1) h)).congr_deriv ?_
  simpa only [mean,one_mul] using ht
end Hilbert16.Transfer.ODE
end
end -- module Hilbert16.Transfer.ODE.Line
section -- module Hilbert16.Transfer.ODE.Rotation
noncomputable section
namespace Hilbert16.Transfer.ODE
open Set Filter Topology MeasureTheory
open Metric
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
public def turn : ℂ := 2*Real.pi*Complex.I
public def circle := wave turn
public def reverse := wave (-turn)
public def ramp := clock - ContinuousMap.const Time (1/2:ℂ)
lemma turn_ne : turn ≠ 0 := by simp [turn,Real.pi_ne_zero]
@[simp] lemma circle_norm (t : Time) : ‖circle t‖ = 1 := by
  simp [circle,norm_wave,turn,Complex.mul_re,Complex.mul_im]
@[simp] lemma reverse_norm (t : Time) : ‖reverse t‖ = 1 := by
  simp [reverse,norm_wave,turn,Complex.mul_re,Complex.mul_im]
@[simp] lemma reverse_circle (t : Time) : reverse t * circle t = 1 := by
  rw [reverse,circle,wave_apply,wave_apply]
  exact signal_cancel _ _
public def resonance (f : P × ℂ → ℂ) := mean circle reverse f
public def invert (f : P × ℂ → ℂ) (w : P × ℂ) := turn * mean circle (ramp*reverse) f w
public def orbit (f : P × ℂ → ℂ) (p : P) (z : ℂ) (t : ℝ) := signal (-turn) t * f (p,z*signal turn t)
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma orbit_zero (f : P × ℂ → ℂ) (p z) : orbit f p z 0 = f (p,z) := by simp [orbit]
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma orbit_one (f : P × ℂ → ℂ) (p z) : orbit f p z 1 = f (p,z) := by
  simp [orbit,signal,turn,Complex.exp_neg,Complex.exp_two_pi_mul_I]
public def rotated (f : P × ℂ → ℂ) (p : P) (z : ℂ) := reverse * pull circle f (p,z)
public def rotatedDeriv (f : P × ℂ → ℂ) (p : P) (z : ℂ) := reverse * (circle * pull circle (slope f) (p,z))
variable {f : P × ℂ → ℂ} {p : P} {z : ℂ}
  (h : ∀ t : Time, AnalyticAt ℂ f (p,z*circle t))
include h
lemma orbit_eq (t : Time) : orbit f p z t = rotated f p z t := by
  rw [rotated,ContinuousMap.mul_apply,pull_eq h]
  simp [orbit,circle,reverse,wave_apply,signal]
lemma orbit_deriv (t : Time) :
    HasDerivAt (orbit f p z) ((turn • (z • rotatedDeriv f p z - rotated f p z)) t) (t:ℝ) := by
  have he := (slope_deriv (h t)).comp_of_eq (t:ℝ) ((signal_deriv turn t).const_mul z)
    (by rw [circle,wave_apply]; rfl)
  refine ((signal_deriv (-turn) t).mul he).congr_deriv ?_
  simp only [Function.comp_apply,rotatedDeriv,rotated,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
    ContinuousMap.sub_apply,pull_eq h,pull_eq (fun t => slope_hol (h t)),smul_eq_mul]
  simp only [circle,reverse,wave_apply,signal]
  ring
lemma resonance_euler : z * slope (resonance f) (p,z) = resonance f (p,z) := by
  have he := integral_FTC (orbit_deriv h)
  rw [orbit_one,orbit_zero,sub_self,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,
    mul_eq_zero,or_iff_right turn_ne,sub_eq_zero] at he
  have hd := (slope_deriv (mean_hol (b := reverse) h)).unique (mean_deriv h)
  unfold resonance
  rw [hd]
  exact he
lemma invert_hol : AnalyticAt ℂ (invert f) (p,z) := analyticAt_const.mul (mean_hol h)
lemma invert_deriv : slope (invert f) (p,z) = turn * integral (ramp * rotatedDeriv f p z) := by
  have hd := (slope_deriv (invert_hol h)).unique ((mean_deriv (b := ramp*reverse) h).const_mul turn)
  rw [hd,rotatedDeriv,mul_assoc]
lemma invert_euler : z * slope (invert f) (p,z) - invert f (p,z) = f (p,z) - resonance f (p,z) := by
  let U := rotated f p z
  let V := rotatedDeriv f p z
  let G := fun t : ℝ => ((t:ℂ)-1/2)*orbit f p z t
  have hd (t : Time) : HasDerivAt G ((U + turn • (z • (ramp*V) - ramp*U)) t) (t:ℝ) := by
    refine (((ofReal_deriv t).sub_const (1/2)).mul (orbit_deriv h t)).congr_deriv ?_
    rw [orbit_eq h t]
    change 1*U t + ramp t * (turn * (z*V t-U t)) = U t + turn * (z*(ramp t*V t) - ramp t*U t)
    ring
  have ht := integral_FTC hd
  simp only [map_add,map_smul,map_sub,smul_eq_mul,G,Complex.ofReal_zero,Complex.ofReal_one,orbit_one,orbit_zero] at ht
  rw [invert_deriv h,invert,mean,mul_assoc ramp]
  change z*(turn*integral (ramp*V)) - turn*integral (ramp*U) = f (p,z)-integral U
  linear_combination ht
end Hilbert16.Transfer.ODE
end
end -- module Hilbert16.Transfer.ODE.Rotation
section -- module Hilbert16.Transfer.ODE.Resonance
noncomputable section
namespace Hilbert16.Transfer.ODE
open Set Filter Topology MeasureTheory
open Metric
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
lemma integral_const (z : ℂ) : integral (ContinuousMap.const Time z) = z := by
  change (∫ _ in (0:ℝ)..1, z) = _
  simp
lemma integral_ramp : integral ramp = 0 := by
  let f := fun t : ℝ => ((t:ℂ)^2-(t:ℂ))/2
  have h (t : Time) : HasDerivAt f (ramp t) (t:ℝ) := by
    refine ((((ofReal_deriv t).pow 2).sub (ofReal_deriv t)).div_const 2).congr_deriv ?_
    change _ = (↑(t:ℝ):ℂ)-1/2
    ring
  simpa [f] using integral_FTC h
lemma norm_ramp (t : Time) : ‖ramp t‖ ≤ 1 := by
  change ‖(↑(t:ℝ):ℂ)-1/2‖ ≤ _
  rw [show (1/2:ℂ) = ↑(1/2:ℝ) by push_cast; rfl,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [t.2.1],by linarith [t.2.2]⟩
lemma norm_turn : ‖turn‖ ≤ 8 := by
  simp [turn,abs_of_pos Real.pi_pos]
  linarith [Real.pi_lt_four]
variable {f : P × ℂ → ℂ} {p : P} {z : ℂ} {R M : ℝ}
theorem invert_bound (h : ∀ t : Time, AnalyticAt ℂ f (p,z*circle t))
    (hb : ∀ t : Time, ‖f (p,z*circle t)‖ ≤ M) : ‖invert f (p,z)‖ ≤ 8*M := by
  rw [invert,norm_mul]
  refine mul_le_mul norm_turn (mean_bound h fun t => ?_) (norm_nonneg _) (by norm_num)
  rw [ContinuousMap.mul_apply,norm_mul,norm_mul,reverse_norm,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ramp t)).trans (hb t)
lemma slopes_zero (ha : AnalyticAt ℂ f (p,0)) :
    slope (resonance f) (p,0) = slope f (p,0) ∧ slope (invert f) (p,0) = 0 := by
  have h (t : Time) : AnalyticAt ℂ f (p,0*circle t) := by rwa [zero_mul]
  have hv : rotatedDeriv f p 0 = ContinuousMap.const Time (slope f (p,0)) := by
    refine ContinuousMap.ext fun t => ?_
    simp only [rotatedDeriv,ContinuousMap.mul_apply,pull_eq (fun t => slope_hol (h t)),zero_mul,
      ← mul_assoc,reverse_circle,one_mul,ContinuousMap.const_apply]
  constructor
  · have hd := (slope_deriv (mean_hol (b := reverse) h)).unique (mean_deriv h)
    change _ = integral (rotatedDeriv f p 0) at hd
    rw [hv,integral_const] at hd
    exact hd
  rw [invert_deriv h,hv,show ramp * ContinuousMap.const Time (slope f (p,0)) = (slope f (p,0)) • ramp by
    ext t; exact mul_comm _ _,map_smul,integral_ramp,smul_zero,mul_zero]
private lemma euler_linear (hz : z ∈ ball 0 R) (ha : ∀ x ∈ ball 0 R, AnalyticAt ℂ f (p,x))
    (he : ∀ x ∈ ball 0 R, x * slope f (p,x) = f (p,x)) : f (p,z) = z*slope f (p,0) := by
  let S := ball (0:ℂ) R
  let g := fun t => slope f (p,t)
  let v := fun t => slope (slope f) (p,t)
  have hd (t) (ht : t ∈ S) : HasDerivAt g (v t) t := slope_deriv (slope_hol (ha _ ht))
  have hu (t) (ht : t ∈ S) (hn : t ≠ 0) : v t = 0 := by
    have h : (fun x => f (p,x)) =ᶠ[𝓝 t] fun x => x*g x :=
      (isOpen_ball.eventually_mem ht).mono fun _ h => (he _ h).symm
    have hh := (slope_deriv (ha _ ht)).unique (((hasDerivAt_id' t).mul (hd _ ht)).congr_of_eventuallyEq h)
    have hh' : t*v t = 0 := by change g t = 1*g t + t*v t at hh; linear_combination -hh
    exact (mul_eq_zero.mp hh').resolve_left hn
  have hw (t) (ht : t ∈ S) : v t = 0 := by
    rcases ne_or_eq t 0 with hn | rfl
    · exact hu _ ht hn
    have h' : v =ᶠ[𝓝[≠] (0:ℂ)] 0 := by
      filter_upwards [(isOpen_ball.eventually_mem ht).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
        with x h hx using hu x h hx
    have hv : ContinuousAt v 0 := (slope_deriv (slope_hol (slope_hol (ha _ ht)))).continuousAt
    exact tendsto_nhds_unique (hv.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' h'.symm)
  have h₀ : (0:ℂ) ∈ S := mem_ball_self ((dist_nonneg).trans_lt hz)
  have hh := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun t ht => (hd _ ht).differentiableAt.differentiableWithinAt)
    (fun t ht => ((hd t ht).deriv).trans (hw _ ht)) hz h₀
  exact (he _ hz).symm.trans (congrArg (z * ·) hh)
theorem invert_equation (hz : ‖z‖ < R) (ha : ∀ w, ‖w‖ < R → AnalyticAt ℂ f (p,w)) :
    z*slope (invert f) (p,z) - invert f (p,z) = f (p,z) - z*slope f (p,0) := by
  have hc (w : ℂ) (hw : w ∈ ball 0 R) (t : Time) : AnalyticAt ℂ f (p,w*circle t) :=
    ha _ (by simpa using mem_ball_zero_iff.mp hw)
  have hz' := mem_ball_zero_iff.mpr hz
  have he := euler_linear (f := resonance f) hz' (fun _ h => mean_hol (hc _ h)) (fun _ h => resonance_euler (hc _ h))
  have h₀ := slopes_zero (ha 0 (by simpa using (norm_nonneg _).trans_lt hz))
  rw [invert_euler (hc _ hz'),he,h₀.1]
end Hilbert16.Transfer.ODE
end
end -- module Hilbert16.Transfer.ODE.Resonance
section -- module Hilbert16.Transfer.Slow.Region
noncomputable section
namespace Hilbert16.Transfer.Slow
open Set Filter Topology Metric ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
public def tube (a : ℝ) : Set ℂ := ⋃ t : Time, ball (clock t) a
lemma tube_open (a) : IsOpen (tube a) := isOpen_iUnion fun _ => isOpen_ball
variable {a b d : ℝ} {s z : ℂ}
lemma tube_time (ha : 0 < a) (t : Time) : clock t ∈ tube a :=
  mem_iUnion_of_mem t (mem_ball_self ha)
lemma tube_zero (ha : 0 < a) : (0:ℂ) ∈ tube a := tube_time ha left
lemma tube_one (ha : 0 < a) : (1:ℂ) ∈ tube a := tube_time ha right
lemma norm_time (t : Time) : ‖clock t‖ ≤ 1 := by
  change ‖(↑(t:ℝ):ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.2.1]
  exact t.2.2
lemma tube_bound (ha : a ≤ 1) (hs : s ∈ tube a) : ‖s‖ ≤ 2 := by
  obtain ⟨t,ht⟩ := mem_iUnion.mp hs
  have h : ‖s-clock t‖ < a := by simpa [dist_eq_norm] using ht
  linarith [norm_sub_norm_le s (clock t),norm_time t]
lemma tube_mul_time (hs : s ∈ tube a) (t : Time) : s*clock t ∈ tube a := by
  obtain ⟨u,hu⟩ := mem_iUnion.mp hs
  let v : Time := ⟨(u:ℝ)*t,mul_nonneg u.2.1 t.2.1,(mul_le_of_le_one_right u.2.1 t.2.2).trans u.2.2⟩
  refine mem_iUnion_of_mem v ?_
  rw [mem_ball,dist_eq_norm,show clock v = clock u * clock t from Complex.ofReal_mul _ _,← sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_time t)).trans_lt (by simpa [dist_eq_norm] using hu)
lemma tube_loss (hab : b+d ≤ a) (hs : s ∈ tube b) : closedBall s d ⊆ tube a := by
  obtain ⟨t,ht⟩ := mem_iUnion.mp hs
  intro w hw
  refine mem_iUnion_of_mem t ?_
  change dist w (clock t) < a
  change dist w s ≤ d at hw
  change dist s (clock t) < b at ht
  linarith [dist_triangle w s (clock t)]
lemma tube_mono (hab : b ≤ a) : tube b ⊆ tube a :=
  iUnion_mono fun _ => ball_subset_ball hab
public abbrev Phase (P : Type) := (P × ℂ) × ℂ
public def speed (f : Phase P → ℂ) (w : Phase P) := fderiv ℂ f w ((0,1),0)
variable {p : P} {f : Phase P → ℂ} {w : Phase P}
lemma speed_hol (h : AnalyticAt ℂ f w) : AnalyticAt ℂ (speed f) w :=
  ((ContinuousLinearMap.apply ℂ ℂ (((0,1),0):Phase P)).analyticAt _).comp h.fderiv
lemma speed_deriv (h : AnalyticAt ℂ f ((p,s),z)) :
    HasDerivAt (fun t => f ((p,t),z)) (speed f ((p,s),z)) s :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt s
    (((hasDerivAt_const s p).prodMk (hasDerivAt_id' s)).prodMk (hasDerivAt_const s z))
lemma mixed (h : AnalyticAt ℂ f w) : slope (speed f) w = speed (slope f) w := by
  have h' (u v : Phase P) :
      fderiv ℂ (fun w => fderiv ℂ f w u) w v = fderiv ℂ (fderiv ℂ f) w v u := by
    have hh := (ContinuousLinearMap.apply ℂ ℂ u).hasFDerivAt.comp w h.fderiv.differentiableAt.hasFDerivAt
    exact congrArg (fun l : Phase P →L[ℂ] ℂ => l v) hh.fderiv
  exact (h' _ _).trans ((h.contDiffAt.isSymmSndFDerivAt_of_omega.eq _ _).trans (h' _ _).symm)
lemma cauchy {g : ℂ → ℂ} {R : ℝ} {u : ℂ}
    (hd : 0 < d) (hg : ∀ x ∈ closedBall u d, DifferentiableAt ℂ g x ∧ ‖g x‖ ≤ R) :
    ‖deriv g u‖ ≤ R/d := by
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
    ⟨fun x hx => (hg x (ball_subset_closedBall hx)).1.differentiableWithinAt,
     fun x hx => (hg x (closure_ball_subset_closedBall hx)).1.continuousAt.continuousWithinAt⟩
    (fun x hx => (hg x (sphere_subset_closedBall hx)).2)
end Hilbert16.Transfer.Slow
end
end -- module Hilbert16.Transfer.Slow.Region
section -- module Hilbert16.Transfer.Layer.Cauchy
noncomputable section
namespace Hilbert16.Transfer.AnalyticSeries
open Set Filter Topology Metric
open scoped NNReal ENNReal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable {f : E → F} {x : E} {r M : ℝ}
public structure Bound (f : E → F) (x : E) (r M : ℝ) : Prop where
  hol : AnalyticOnNhd ℂ f (closedBall x r)
  norm : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M
omit [CompleteSpace F] in
lemma Bound.nonneg (h : Bound f x r M) (hr : 0 ≤ r) : 0 ≤ M :=
  (norm_nonneg _).trans (h.norm x (mem_closedBall_self hr))
omit [CompleteSpace F] in
lemma Bound.first (h : Bound f x r M) (hr : 0 < r) : ‖fderiv ℂ f x‖ ≤ M/r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (h.nonneg hr.le) hr.le) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  let S := fun z : ℂ => x + z • v
  have he (z : ℂ) : HasDerivAt S v z := by
    simpa only [one_smul] using (((hasDerivAt_id' z).smul_const v).const_add x)
  have hk (z : ℂ) (hz : z ∈ closedBall 0 (r/‖v‖)) : S z ∈ closedBall x r := by
    unfold S
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul]
    exact (le_div_iff₀ hp).mp (mem_closedBall_zero_iff.mp hz)
  have hd (z : ℂ) (hz : z ∈ closedBall 0 (r/‖v‖)) :=
    (h.hol _ (hk z hz)).differentiableAt.hasFDerivAt.comp_hasDerivAt z (he z)
  have hg : DiffContOnCl ℂ (f ∘ S) (ball 0 (r/‖v‖)) :=
    ⟨fun z hz => (hd z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
     fun z hz => (hd z (closure_ball_subset_closedBall hz)).continuousAt.continuousWithinAt⟩
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (div_pos hr hp) hg
    (fun z hz => h.norm _ (hk z (sphere_subset_closedBall hz)))
  rw [(hd 0 (mem_closedBall_self (by positivity))).deriv, show S 0 = x by simp [S]] at hh
  exact hh.trans_eq (by field_simp)
lemma Bound.all (h : Bound f x r M) {d : ℝ} (hd : 0 < d) (n : ℕ) {u : E}
    (hu : dist u x + (n:ℝ)*d ≤ r) : ‖iteratedFDeriv ℂ n f u‖ ≤ M/d^n := by
  induction n generalizing u with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,div_one]
    exact h.norm _ (by simpa using hu)
  | succ n ih =>
    have hk (z : E) (hz : z ∈ closedBall u d) : dist z x + (n:ℝ)*d ≤ r := by
      rw [Nat.cast_succ] at hu
      change dist z u ≤ d at hz
      linarith [dist_triangle z u x]
    have h' : Bound (iteratedFDeriv ℂ n f) u d (M/d^n) := by
      refine ⟨fun z hz => ?_,fun z hz => ih (hk z hz)⟩
      have ht := h.hol z ((le_add_of_nonneg_right (by positivity)).trans (hk z hz))
      exact ((ht.contDiffAt (n := ⊤)).iteratedFDeriv_right (m := ⊤) le_top).analyticAt
    rw [← norm_fderiv_iteratedFDeriv,pow_succ,← div_div]
    exact h'.first hd
public def jet (f : E → F) (x : E) : FormalMultilinearSeries ℂ E F :=
  fun n => (n.factorial:ℂ)⁻¹ • iteratedFDeriv ℂ n f x
lemma Bound.jet_norm (h : Bound f x r M) (hr : 0 < r) (n : ℕ) :
    ‖jet f x n‖ ≤ Real.exp 1*M*(Real.exp 1/r)^n := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hd := h.all (div_pos hr hp) n (u := x) (by
    rw [dist_self,zero_add,← mul_div_assoc,div_le_iff₀ hp]
    linarith)
  have ht := Real.pow_div_factorial_le_exp _ hp.le n
  rw [Real.exp_add,show Real.exp (n:ℝ) = Real.exp 1 ^ n by rw [← Real.exp_nat_mul,mul_one]] at ht
  rw [jet,norm_smul,norm_inv,Complex.norm_natCast]
  have hm := h.nonneg hr.le
  calc
    _ ≤ (n.factorial:ℝ)⁻¹ * (M/(r/((n:ℝ)+1))^n) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = M/r^n * (((n:ℝ)+1)^n / n.factorial) := by rw [div_pow,div_div_eq_mul_div]; ring
    _ ≤ M/r^n * (Real.exp 1^n * Real.exp 1) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by rw [div_pow]; ring
end Hilbert16.Transfer.AnalyticSeries
end
end -- module Hilbert16.Transfer.Layer.Cauchy
section -- module Hilbert16.Transfer.Gevrey.Cauchy
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Transfer.AnalyticSeries
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  {f : E → F} {x : E} {r M : ℝ} {n k : ℕ}
lemma Bound.real_jet (h : Bound f x r M) (hr : 0 < r) (k : ℕ) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ M*(((k:ℝ)+1)/r)^k := by
  have hf := (h.hol x (mem_closedBall_self hr.le)).contDiffAt (n := k)
  have hp : 0 < (k:ℝ)+1 := by positivity
  have h' := h.all (div_pos hr hp) k (u := x) (by
    rw [dist_self,zero_add,← mul_div_assoc,div_le_iff₀ hp]
    linarith)
  rw [← hf.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
  change ‖iteratedFDeriv ℂ k f x‖ ≤ _
  refine h'.trans_eq ?_
  rw [div_eq_mul_inv,← inv_pow,inv_div]
lemma Bound.uniform_jet (h : Bound f x r M) (hr : 0 < r) (hk : k ≤ n) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ M*(1+((n:ℝ)+1)/r)^n := by
  have hi : (k:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr hk
  have hh : 1 ≤ 1+((n:ℝ)+1)/r := le_add_of_nonneg_right (by positivity)
  refine (h.real_jet hr k).trans (mul_le_mul_of_nonneg_left ?_ (h.nonneg hr.le))
  refine le_trans ?_ (pow_le_pow_right₀ hh hk)
  gcongr
  exact (div_le_div_of_nonneg_right (by linarith) hr.le).trans (le_add_of_nonneg_left zero_le_one)
end Hilbert16.Transfer.AnalyticSeries
end
end -- module Hilbert16.Transfer.Gevrey.Cauchy
section -- module Hilbert16.Flags.Freezing.Polynomial
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}
variable {G : ι → Point n Y → ℂ} {g : (ι → ℂ) → ℂ} {q : ℕ}
omit [NormedSpace ℝ Y] in
lemma FreezingOp.polynomial (hg : ∀ x,AnalyticAt ℂ g x)
    (hh : ∀ R ≥ (1:ℝ), ∀ x,(∀ j,‖x j‖ ≤ R) → ‖g x‖ ≤ K*R^q) : L.FreezingOp M bg J i G g := by
  refine fun _ _ β m _ B U p T ord V _ => .of_forall fun e N C hc => ?_
  let P := (1+((N:ℝ)+1)/1)^N
  refine ⟨|K*P|+0+q*(2+C),?_⟩
  filter_upwards [((T.re_large i 0).eventually_ge_atTop 0).filter_mono (T.active_zone i e 0)] with x hx h
  let a := fun j => G j (T.point ord x)
  let u := 1+T.re i x+costHeight i x.2
  have hu : 1 ≤ u := by unfold u; linarith [costHeight_nonneg i x.2]
  let R := Real.exp (C*u)
  have hR : 1 ≤ R := Real.one_le_exp_iff.mpr (mul_nonneg hc (zero_le_one.trans hu))
  have hv : AnalyticSeries.Bound g a 1 (K*(2*R)^q) := by
    refine ⟨fun y _ => hg y,fun y hy => hh _ (by linarith) y fun j => ?_⟩
    have hj := (dist_le_pi_dist y a j).trans (Metric.mem_closedBall.mp hy)
    rw [dist_eq_norm] at hj
    have hj' : ‖a j‖ ≤ R := h j
    linarith [norm_sub_norm_le (y j) (a j)]
  refine ⟨hg _,fun k hk => (hv.uniform_jet one_pos hk).trans ?_⟩
  have hp := jet_pow_cost hu (K*P) C 0 q
  rw [zero_mul,Real.exp_zero,mul_one] at hp
  refine le_trans ?_ hp
  exact le_of_eq (by dsimp [P,R]; ring)
variable {k : ℕ}
lemma FreezingSince.univ_sum (h : ∀ j,L.FreezingSince k M bg J i (G j)) : L.FreezingSince k M bg J i (∑ j,G j) := by
  let g : (ι → ℂ) → ℂ := fun u => ∑ j,u j
  have hg : L.FreezingOp M bg J i G g := by
    refine FreezingOp.polynomial (q := 1) (K := Fintype.card ι) ?_ ?_
    · intro x
      exact Finset.analyticAt_fun_sum _ fun j _ => (ContinuousLinearMap.proj j : (ι → ℂ) →L[ℂ] ℂ).analyticAt x
    intro R _ x hx
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hx j)
  rw [show (∑ j,G j) = (fun w => g (fun j => G j w)) from funext (fun _ => Finset.sum_apply _ _ _)]
  exact FreezingSince.apply h (hg.since k)
lemma FreezingSince.sum {I : Type} (s : Finset I) {G : I → Point n Y → ℂ}
    (h : ∀ j ∈ s,L.FreezingSince k M bg J i (G j)) : L.FreezingSince k M bg J i (∑ j ∈ s,G j) := by
  rw [← Finset.sum_attach]
  exact FreezingSince.univ_sum (fun j : s => h j j.property)
lemma FreezingSince.zero : L.FreezingSince k M bg J i 0 := by
  have hh := FreezingSince.sum (L := L) (M := M) (k := k) (bg := bg) (J := J) (i := i) ∅ (G := fun _ : Unit => 0)
    (fun _ h => (Finset.notMem_empty _ h).elim)
  simpa using hh
lemma FreezingSince.mul {G : Point n Y → ℂ} (hf : L.FreezingSince k M bg J i F) (hg : L.FreezingSince k M bg J i G) :
    L.FreezingSince k M bg J i (F*G) := by
  let H : Bool → Point n Y → ℂ := fun b => if b then F else G
  let g : (Bool → ℂ) → ℂ := fun u => u true * u false
  have hh : ∀ b,L.FreezingSince k M bg J i (H b) := by intro b;cases b <;> assumption
  have hk : L.FreezingOp M bg J i H g := by
    refine FreezingOp.polynomial (q := 2) (K := 1) ?_ ?_
    · intro x
      exact ((ContinuousLinearMap.proj true : (Bool → ℂ) →L[ℂ] ℂ).analyticAt x).mul
        ((ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ).analyticAt x)
    intro R hR x hx
    unfold g
    rw [norm_mul,one_mul,pow_two]
    exact mul_le_mul (hx _) (hx _) (norm_nonneg _) (zero_le_one.trans hR)
  exact FreezingSince.apply hh (hk.since k)
lemma FreezingOn.univ_sum (h : ∀ j,L.FreezingOn M bg J i (G j)) : L.FreezingOn M bg J i (∑ j,G j) :=
  FreezingSince.univ_sum (k := 0) h
lemma FreezingOn.sum {I : Type} (s : Finset I) {G : I → Point n Y → ℂ}
    (h : ∀ j ∈ s,L.FreezingOn M bg J i (G j)) : L.FreezingOn M bg J i (∑ j ∈ s,G j) :=
  FreezingSince.sum (k := 0) s h
lemma FreezingOn.zero : L.FreezingOn M bg J i 0 :=
  FreezingSince.zero (k := 0)
lemma FreezingOn.mul {G : Point n Y → ℂ} (hf : L.FreezingOn M bg J i F) (hg : L.FreezingOn M bg J i G) :
    L.FreezingOn M bg J i (F*G) :=
  FreezingSince.mul (k := 0) hf hg
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Polynomial
section -- module Hilbert16.Flags.Freezing.Tree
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
namespace FreezingOnTree
variable {D E : Tree n Y q} {h : q ≤ n+1}
lemma zero (h : q ≤ n+1) : L.FreezingOnTree M bg J 0 h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨FreezingOn.zero,fun _ => ih _⟩
lemma index {I : Type} (Q : Index I) {D : I → Tree n Y q} {h : q+1 ≤ n+1}
    (ht : L.FreezingOn M bg J (top h) F)
    (hd : ∀ t,L.FreezingOnTree M bg J (D t) ((Nat.le_succ _).trans h)) :
    L.FreezingOnTree M bg J (Q.node D F) h := by
  refine ⟨ht,fun t => ?_⟩
  change L.FreezingOnTree M bg J (Q.next D t) _
  unfold Index.next
  split
  · exact hd _
  exact zero _
theorem sum {I : Type} (s : Finset I) {D : I → Tree n Y q}
    (hd : ∀ t ∈ s,L.FreezingOnTree M bg J (D t) h) : L.FreezingOnTree M bg J (Tree.sum s D) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨FreezingOn.sum s (fun t ht => (hd t ht).1),fun t => ih (fun u hu => (hd u hu).2 t)⟩
theorem product (hd : L.FreezingOnTree M bg J D h) (he : L.FreezingOnTree M bg J E h) :
    L.FreezingOnTree M bg J (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨hd.1.mul he.1,fun _ => sum _ (fun u _ => ih (hd.2 _) (he.2 _))⟩
theorem plus (hd : L.FreezingOnTree M bg J D h) (he : L.FreezingOnTree M bg J E h) :
    L.FreezingOnTree M bg J (D.plus E) h := by
  unfold Tree.plus
  apply sum
  intro t _
  cases t <;> assumption
theorem collect {I : Type} {D : I → Tree n Y (q+1)} {h : q+1 ≤ n+1} (Q : Tree.Local D)
    (ht : L.FreezingOn M bg J (top h) F)
    (hd : ∀ a t,L.FreezingOnTree M bg J ((D a).next t) ((Nat.le_succ _).trans h)) :
    L.FreezingOnTree M bg J (Q.collect F) h :=
  ⟨ht,fun t => sum _ (fun a _ => hd a t)⟩
lemma mixed_children {I : Type} {D : I → Tree n Y (q+1)} {h : q+1 ≤ n+1}
    (hd : ∀ j,L.FreezingOnTree M bg J (D j) h)
    (he : L.FreezingOnTree M bg J E ((Nat.le_succ _).trans h)) (w : List I) (t : ℝ) :
    L.FreezingOnTree M bg J ((Tree.mixed D E w).next t) ((Nat.le_succ _).trans h) := by
  induction w generalizing t with
  | nil =>
    simp only [Tree.mixed,Tree.lift,Tree.next]
    split <;> first | exact he | exact zero _
  | cons j w ih =>
    have ht (v) : L.FreezingOnTree M bg J ((D j).increment.next v) ((Nat.le_succ _).trans h) := by
      simp only [Tree.increment,Tree.next]
      split <;> first | exact (hd j).2 _ | exact zero _
    exact sum _ (fun a _ => (ht _).product (ih _))
end FreezingOnTree
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Tree
section -- module Hilbert16.Flags.Freezing.SinceTree
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q k : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}
open Generated
namespace FreezingSinceTree
variable {D E : Tree n Y q} {h : q ≤ n+1}
lemma zero (h : q ≤ n+1) : L.FreezingSinceTree k M bg J 0 h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨FreezingSince.zero,fun _ => ih _⟩
lemma index {I : Type} (Q : Index I) {D : I → Tree n Y q} {h : q+1 ≤ n+1}
    (ht : L.FreezingSince k M bg J (top h) F)
    (hd : ∀ t,L.FreezingSinceTree k M bg J (D t) ((Nat.le_succ _).trans h)) :
    L.FreezingSinceTree k M bg J (Q.node D F) h := by
  refine ⟨ht,fun t => ?_⟩
  change L.FreezingSinceTree k M bg J (Q.next D t) _
  unfold Index.next
  split
  · exact hd _
  exact zero _
theorem sum {I : Type} (s : Finset I) {D : I → Tree n Y q}
    (hd : ∀ t ∈ s,L.FreezingSinceTree k M bg J (D t) h) : L.FreezingSinceTree k M bg J (Tree.sum s D) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨FreezingSince.sum s (fun t ht => (hd t ht).1),fun t => ih (fun u hu => (hd u hu).2 t)⟩
theorem product (hd : L.FreezingSinceTree k M bg J D h) (he : L.FreezingSinceTree k M bg J E h) :
    L.FreezingSinceTree k M bg J (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨hd.1.mul he.1,fun _ => sum _ (fun u _ => ih (hd.2 _) (he.2 _))⟩
theorem plus (hd : L.FreezingSinceTree k M bg J D h) (he : L.FreezingSinceTree k M bg J E h) :
    L.FreezingSinceTree k M bg J (D.plus E) h := by
  unfold Tree.plus
  apply sum
  intro t _
  cases t <;> assumption
theorem collect {I : Type} {D : I → Tree n Y (q+1)} {h : q+1 ≤ n+1} (Q : Tree.Local D)
    (ht : L.FreezingSince k M bg J (top h) F)
    (hd : ∀ a t,L.FreezingSinceTree k M bg J ((D a).next t) ((Nat.le_succ _).trans h)) :
    L.FreezingSinceTree k M bg J (Q.collect F) h :=
  ⟨ht,fun t => sum _ (fun a _ => hd a t)⟩
lemma mixed_children {I : Type} {D : I → Tree n Y (q+1)} {h : q+1 ≤ n+1}
    (hd : ∀ j,L.FreezingSinceTree k M bg J (D j) h)
    (he : L.FreezingSinceTree k M bg J E ((Nat.le_succ _).trans h)) (w : List I) (t : ℝ) :
    L.FreezingSinceTree k M bg J ((Tree.mixed D E w).next t) ((Nat.le_succ _).trans h) := by
  induction w generalizing t with
  | nil =>
    simp only [Tree.mixed,Tree.lift,Tree.next]
    split <;> first | exact he | exact zero _
  | cons j w ih =>
    have ht (v) : L.FreezingSinceTree k M bg J ((D j).increment.next v) ((Nat.le_succ _).trans h) := by
      simp only [Tree.increment,Tree.next]
      split <;> first | exact (hd j).2 _ | exact zero _
    exact sum _ (fun a _ => (ht _).product (ih _))
end FreezingSinceTree
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.SinceTree
section -- module Hilbert16.Flags.Freezing.Analytic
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
variable {k : ℕ} {V : Set (ι → ℂ)} {D : ι → Tree n Y q} {h : q ≤ n+1} {g : (ι → ℂ) → ℂ}
public def FreezeFeed (L : Layout f l n) (k : ℕ) (M : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y)
    (V : Set (ι → ℂ)) (D : ι → Tree n Y q) (h : q ≤ n+1) :=
  ∀ A ≥ M,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord → (T.delay k).ActiveFeed ord V D h
omit [NormedSpace ℝ Y] [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma Moving.CompactFeed.active {T : L.Moving m A B U p} {ord : β × ℂ → Y}
    (hc : T.CompactFeed ord V D h) : T.ActiveFeed ord V D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    obtain ⟨K,hk,ht,hh⟩ := hc.1
    exact ⟨⟨K,hk,ht,(TestPath.small_parameters one_pos).mono fun e he =>
      hh.filter_mono (T.active_annulus _ _ he)⟩,ih hc.2⟩
omit [NormedSpace ℝ Y] [Fintype ι] in
lemma FreezeFeed.of_compact (hc : ∀ A ≥ M,L.CompactAll A bg J V D h) : L.FreezeFeed 0 M bg J V D h := by
  intro A ha β m _ B U p T ord K ho
  rw [T.delay_zero]
  exact (hc A ha T ho).active
omit [NormedSpace ℝ Y] in
lemma FreezeFeed.operator {D : ι → Tree n Y (q+1)} {h : q+1 ≤ n+1}
    (hc : L.FreezeFeed k M bg J V D h) (hg : AnalyticOnNhd ℂ g V) :
    L.SinceOp k M bg J (top h) (fun j => (D j).root) g := by
  intro A hA β m _ B U p T ord K ho
  obtain ⟨K,hk,ht,hh⟩ := (hc A hA T ho).1
  let i := top h
  filter_upwards [hh] with e hh N C _
  obtain ⟨W,hW⟩ := JetOperator.compact ht (hg.mono hk) N
  refine ⟨|W|,?_⟩
  rw [T.delay_points,add_zero] at hh
  filter_upwards [hh,((T.re_large i k).eventually_ge_atTop 0).filter_mono (T.active_zone i e k)] with x hx hv _
  exact (hW _ hx).enlarge (jet_const_cost (by linarith [costHeight_nonneg i x.2]) W)
variable [DecidableEq ι]
theorem FreezingSinceTree.operation (hd : ∀ j,(D j).Clean) (hf : ∀ j,L.FreezingSinceTree k M bg J (D j) h)
    (hc : L.FreezeFeed k M bg J V D h) (hg : AnalyticOnNhd ℂ g V) :
    L.FreezingSinceTree k M bg J (Tree.operation D hd g) h := by
  induction q generalizing g with
  | zero => trivial
  | succ q ih =>
    let D₀ := Tree.centers D
    have hd₀ (j) : (D₀ j).Clean := (hd j).2
    have hf₀ (j) : L.FreezingSinceTree k M bg J (D₀ j) ((Nat.le_succ _).trans h) := (hf j).2 0
    have hc₀ : L.FreezeFeed k M bg J V D₀ ((Nat.le_succ _).trans h) :=
      fun A hA _ _ _ _ _ _ T _ _ ho => (hc A hA T ho).2
    let H := fun w => Tree.operation D₀ hd₀ (divided g w)
    let Q := Tree.local_terms D H hd
    change L.FreezingSinceTree k M bg J (Q.collect (g ∘ Tree.feed D)) h
    exact collect Q (FreezingSince.apply (fun j => (hf j).1) (hc.operator hg))
      (fun w t => mixed_children hf (ih hd₀ hf₀ hc₀ (analytic_divided hg w)) w t)
theorem FreezingOnTree.operation (hd : ∀ j,(D j).Clean) (hf : ∀ j,L.FreezingOnTree M bg J (D j) h)
    (hc : ∀ A ≥ M,L.CompactAll A bg J V D h) (hg : AnalyticOnNhd ℂ g V) :
    L.FreezingOnTree M bg J (Tree.operation D hd g) h :=
  (FreezingSinceTree.operation hd (fun j => (hf j).since 0) (.of_compact hc) hg).on
variable {D : ι → Tree n Y (n+1)}
theorem FreezingOnTree.apply (hd : ∀ j,L.Family bg J (D j))
    (hf : ∀ j,∃ M,L.FreezingOnTree M bg J (D j) le_rfl) (hg : ∀ y ∈ J,AnalyticAt ℂ g (Tree.tipFeed D y)) :
    ∃ M,L.FreezingOnTree M bg J (Tree.operation D (fun j => (hd j).clean) g) le_rfl := by
  let V := {x | AnalyticAt ℂ g x}
  have ht : MapsTo (Tree.tipFeed D) J V := hg
  have hh : ∀ᶠ A in atTop,∀ j,L.FreezingOnTree A bg J (D j) le_rfl := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨M,hM⟩ := hf j
    exact (eventually_ge_atTop M).mono (fun _ h => hM.larger h)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hh.and (eventually_all.mpr fun j => (hd j).concentrates))
  refine ⟨M,operation _ (hM M le_rfl).1 (V := V) (fun A hA => ?_) (fun _ h => h)⟩
  exact ConcentratesAll.compact (hM A hA).2 (fun j => (hd j).tree.legal) ht (isOpen_analyticAt ℂ g)
theorem FreezingSinceTree.apply (hd : ∀ j,L.Development bg J (D j)) (he : ∀ j,(D j).Clean)
    (hf : ∀ j,∃ k M,L.FreezingSinceTree k M bg J (D j) le_rfl)
    (hj : IsCompact J) (hg : ∀ y ∈ J,AnalyticAt ℂ g (Tree.tipFeed D y)) :
    ∃ k M,L.FreezingSinceTree k M bg J (Tree.operation D he g) le_rfl := by
  let V := {x | AnalyticAt ℂ g x}
  have ht : MapsTo (Tree.tipFeed D) J V := hg
  obtain ⟨d,hs⟩ := common_delay (H := fun i k A => L.LimitAll k A bg J (D i) le_rfl)
    (fun _ _ _ _ hu h => LimitAll.later h hu) (fun i => (hd i).recovers (he i) hj)
  obtain ⟨k,hk⟩ := common_delay (H := fun i k A => L.FreezingSinceTree k A bg J (D i) le_rfl)
    (fun _ _ _ _ hu h => h.later hu) (fun i => by
      obtain ⟨j,a,h⟩ := hf i
      exact ⟨j,(eventually_ge_atTop a).mono fun _ ha => h.larger ha⟩)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hk.and hs)
  refine ⟨max k d,M,operation he (fun j => ((hM M le_rfl).1 j).later (le_max_left k d))
    (V := V) ?_ (fun _ h => h)⟩
  intro A hA β m _ B U p T ord K ho
  have h (j) : (T.delay (max k d)).ActiveLimit ord 0 (D j) le_rfl :=
    Moving.activeLimit_delay.mpr (((hM A hA).2 j T ho).later (le_max_right k d))
  exact Moving.active_feed ho.subset (ho.delay _).band (fun j => (hd j).legal) h ht (isOpen_analyticAt ℂ g)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Analytic
section -- module Hilbert16.Flags.JetBundle
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.CompactJet
open scoped Classical
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  (S : Set F) [CompactSpace S] {a : E} {f : E × F → G}
public def act (D : C(S,E × F →L[ℝ] G)) : E →L[ℝ] C(S,G) :=
  let M : E →ₗ[ℝ] C(S,G) :=
    { toFun v := ⟨fun t => D t (v,0),by fun_prop⟩
      map_add' v w := by
        ext t; change D t (v+w,0) = D t (v,0)+D t (w,0)
        rw [← map_add]; simp
      map_smul' c v := by
        ext t; change D t (c • v,0) = c • D t (v,0)
        rw [← map_smul]; simp }
  M.mkContinuous ‖D‖ (fun v => (ContinuousMap.norm_le _ (by positivity)).mpr fun t => by
    change ‖D t (v,0)‖ ≤ _
    simpa using (D t).le_of_opNorm_le (D.norm_coe_le_norm t) (v,0))
lemma norm_act (D : C(S,E × F →L[ℝ] G)) : ‖act S D‖ ≤ ‖D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun v => ?_
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  change ‖D t (v,0)‖ ≤ _
  simpa using (D t).le_of_opNorm_le (D.norm_coe_le_norm t) (v,0)
local instance : NormedAddCommGroup C(S,E × F →L[ℝ] G) := inferInstance
local instance : NormedSpace ℝ C(S,E × F →L[ℝ] G) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] C(S,G)) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] C(S,G)) := inferInstance
public def swapDiff : C(S,E × F →L[ℝ] G) →L[ℝ] (E →L[ℝ] C(S,G)) :=
  let L : C(S,E × F →L[ℝ] G) →ₗ[ℝ] (E →L[ℝ] C(S,G)) :=
    { toFun := act S
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  LinearMap.mkContinuous L 1 (fun D => by rw [one_mul]; exact norm_act (E := E) (G := G) S D)
lemma norm_swapDiff : ‖swapDiff (E := E) (G := G) S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun D => by rw [one_mul]; exact norm_act (E := E) (G := G) S D)
lemma smooth_bundle_zero (hf : ∀ t ∈ S,ContDiffAt ℝ 0 f (a,t)) : ContDiffAt ℝ 0 (bundle S f) a := by
  refine contDiffAt_zero.mpr ⟨{x | ∀ t ∈ S,ContDiffAt ℝ 0 f (x,t)},?_,fun x hx => ?_⟩
  · exact uniform S (P := fun x t => ContDiffAt ℝ 0 f (x,t)) (fun t ht => (hf t ht).eventually (by simp))
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.mpr fun ε he => ?_)
  filter_upwards [uniform S (P := fun x t => ContDiffAt ℝ 0 f (x,t)) (fun t ht => (hx t ht).eventually (by simp)),
    near S (fun t ht => (hx t ht).continuousAt) (half_pos he)] with y hy hb
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos he).le).mpr fun t => ?_) (half_lt_self he)
  change ‖bundle S f y t - bundle S f x t‖ ≤ _
  rw [apply S (fun t ht => (hy t ht).continuousAt),apply S (fun t ht => (hx t ht).continuousAt)]
  exact hb _ t.property
theorem smooth_bundle_order (k : ℕ) (hf : ∀ t ∈ S, ContDiffAt ℝ k f (a,t)) :
    ContDiffAt ℝ k (bundle S f) a := by
  induction k generalizing G with
  | zero => exact smooth_bundle_zero S hf
  | succ k ih =>
    rw [Nat.cast_succ] at hf ⊢
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨diff S f,⟨{x | ∀ t ∈ S,ContDiffAt ℝ 1 f (x,t)},?_,
      fun _ h => derivative S h⟩,?_⟩
    · exact uniform S (P := fun x t => ContDiffAt ℝ 1 f (x,t)) fun t ht =>
        ((hf t ht).of_le (le_add_of_nonneg_left (by positivity))).eventually (by simp)
    change ContDiffAt ℝ k (swapDiff S ∘ bundle S (fderiv ℝ f)) a
    exact (swapDiff S).contDiff.contDiffAt.comp a (ih (fun t ht => (hf t ht).fderiv_right le_rfl))
end Hilbert16.Transfer.CompactJet
end
end -- module Hilbert16.Flags.JetBundle
section -- module Hilbert16.Flags.JetAverage
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.CompactJet
open scoped Classical
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  (S : Set F) [CompactSpace S] {a : E} {f : E × F → G}
private local instance : NormedAddCommGroup C(S,E × F →L[ℝ] G) := inferInstance
private local instance : NormedSpace ℝ C(S,E × F →L[ℝ] G) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] C(S,G)) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] C(S,G)) := inferInstance
set_option maxHeartbeats 1000000 in
theorem bound_bundle_order (k : ℕ) (hf : ∀ t ∈ S,ContDiffAt ℝ k f (a,t))
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ t ∈ S,‖iteratedFDeriv ℝ k f (a,t)‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (bundle S f) a‖ ≤ B := by
  induction k generalizing G with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at h ⊢
    exact (ContinuousMap.norm_le _ hB).mpr fun t => by rw [apply S (fun t ht => (hf t ht).continuousAt)]; exact h _ t.2
  | succ k ih =>
    rw [Nat.cast_succ] at hf
    have hd : ∀ t ∈ S,ContDiffAt ℝ k (fderiv ℝ f) (a,t) := fun t ht => (hf t ht).fderiv_right le_rfl
    have he : fderiv ℝ (bundle S f) =ᶠ[𝓝 a] swapDiff S ∘ bundle S (fderiv ℝ f) := by
      filter_upwards [uniform S (P := fun x t => ContDiffAt ℝ 1 f (x,t)) fun t ht =>
        ((hf t ht).of_le (le_add_of_nonneg_left (by positivity))).eventually (by simp)] with x hx
      exact (derivative S hx).fderiv
    rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ k).eq_of_nhds,
      (swapDiff S).iteratedFDeriv_comp_left (smooth_bundle_order S k hd) le_rfl]
    refine ((swapDiff (E := E) (G := G) S).norm_compContinuousMultilinearMap_le
      (iteratedFDeriv ℝ k (bundle S (fderiv ℝ f)) a)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_swapDiff (E := E) (G := G) S)).trans
      (ih hd (by simpa only [norm_iteratedFDeriv_fderiv] using h))
variable {S} (M : C(S,ℂ) →L[ℂ] ℂ) {f g : E × F → ℂ} {k : ℕ} {B : ℝ}
theorem smooth_mean_order (hf : ∀ t ∈ S, ContDiffAt ℝ k f (a,t)) :
    ContDiffAt ℝ k (fun w => mean M (fun t => f (w,t))) a :=
  (M.restrictScalars ℝ).contDiff.contDiffAt.comp a (smooth_bundle_order S k hf)
theorem bound_mean_order (hf : ∀ t ∈ S, ContDiffAt ℝ k f (a,t))
    (hB : 0 ≤ B) (h : ∀ t ∈ S,‖iteratedFDeriv ℝ k f (a,t)‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun w => mean M (fun t => f (w,t))) a‖ ≤ ‖M‖ * B := by
  change ‖iteratedFDeriv ℝ k ((M.restrictScalars ℝ) ∘ bundle S f) a‖ ≤ _
  rw [(M.restrictScalars ℝ).iteratedFDeriv_comp_left (smooth_bundle_order S k hf) le_rfl]
  exact ((M.restrictScalars ℝ).norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (bound_bundle_order S k hf hB h) (norm_nonneg M))
theorem difference_mean_order (hf : ∀ t ∈ S, ContDiffAt ℝ k f (a,t)) (hg : ∀ t ∈ S, ContDiffAt ℝ k g (a,t))
    (hB : 0 ≤ B) (h : ∀ t ∈ S,‖iteratedFDeriv ℝ k (f-g) (a,t)‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun w => mean M (fun t => f (w,t)) - mean M (fun t => g (w,t))) a‖ ≤ ‖M‖ * B := by
  have he : (fun w => mean M (fun t => f (w,t)) - mean M (fun t => g (w,t))) =ᶠ[𝓝 a]
      (fun w => mean M (fun t => (f-g) (w,t))) := by
    filter_upwards [uniform S (P := fun x t => ContDiffAt ℝ k f (x,t)) (fun t ht => (hf t ht).eventually (by simp)),
      uniform S (P := fun x t => ContDiffAt ℝ k g (x,t)) (fun t ht => (hg t ht).eventually (by simp))] with w hf hg
    change M (bundle S f w) - M (bundle S g w) = M (bundle S (f-g) w)
    rw [← map_sub]
    refine congrArg M (ContinuousMap.ext fun t => ?_)
    change bundle S f w t - bundle S g w t = _
    rw [apply S (fun t ht => (hf t ht).continuousAt),apply S (fun t ht => (hg t ht).continuousAt),
      apply S (f := f-g) (fun t ht => ((hf t ht).sub (hg t ht)).continuousAt)]
    rfl
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  exact bound_mean_order M (fun t ht => (hf t ht).sub (hg t ht)) hB h
end Hilbert16.Transfer.CompactJet
end
end -- module Hilbert16.Flags.JetAverage
section -- module Hilbert16.Flags.JetAverageRow
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open CompactJet
variable {n k : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set F} [CompactSpace S] (M : C(S,ℂ) →L[ℂ] ℂ)
  {z : Point n E} {f g : Point n (E × F) → ℂ} {B : ℝ}
omit [CompactSpace S] in
lemma turn_order (hf : ∀ t ∈ S,ContDiffAt ℝ k f (z.1,z.2,t)) :
    ∀ t ∈ S,ContDiffAt ℝ k (f ∘ (LinearIsometryEquiv.prodAssoc ℝ (Fin (n+1) → ℂ) E F)) (z,t) := fun t ht =>
  (hf t ht).comp (z,t) ((LinearIsometryEquiv.prodAssoc ℝ (Fin (n+1) → ℂ) E F)).toContinuousLinearEquiv.contDiff.contDiffAt
omit [CompactSpace S] in
lemma turn_norm (hf : ∀ t ∈ S,‖iteratedFDeriv ℝ k f (z.1,z.2,t)‖ ≤ B) :
    ∀ t ∈ S,‖iteratedFDeriv ℝ k (f ∘ (LinearIsometryEquiv.prodAssoc ℝ (Fin (n+1) → ℂ) E F)) (z,t)‖ ≤ B := by
  intro t ht
  rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  exact hf t ht
theorem smooth_meanRow (hf : ∀ t ∈ S,ContDiffAt ℝ k f (z.1,z.2,t)) :
    ContDiffAt ℝ k (meanRow M f) z := smooth_mean_order M (turn_order hf)
theorem bound_meanRow (hf : ∀ t ∈ S,ContDiffAt ℝ k f (z.1,z.2,t))
    (hB : 0 ≤ B) (h : ∀ t ∈ S,‖iteratedFDeriv ℝ k f (z.1,z.2,t)‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (meanRow M f) z‖ ≤ ‖M‖ * B := by
  have hh := bound_mean_order (a := z) M (turn_order hf) hB (turn_norm (z := z) h)
  rw [show (fun a => mean M (fun t => (f ∘ (LinearIsometryEquiv.prodAssoc ℝ (Fin (n+1) → ℂ) E F)) (a,t))) = meanRow M f from rfl] at hh
  exact hh
theorem difference_meanRow (hf : ∀ t ∈ S,ContDiffAt ℝ k f (z.1,z.2,t))
    (hg : ∀ t ∈ S,ContDiffAt ℝ k g (z.1,z.2,t)) (hB : 0 ≤ B)
    (h : ∀ t ∈ S,‖iteratedFDeriv ℝ k (f-g) (z.1,z.2,t)‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (meanRow M f - meanRow M g) z‖ ≤ ‖M‖ * B := by
  have hp := turn_norm (z := z) (f := f-g) h
  rw [show (f-g) ∘ (LinearIsometryEquiv.prodAssoc ℝ (Fin (n+1) → ℂ) E F) = f ∘ (LinearIsometryEquiv.prodAssoc ℝ (Fin (n+1) → ℂ) E F) - g ∘ (LinearIsometryEquiv.prodAssoc ℝ (Fin (n+1) → ℂ) E F) from rfl] at hp
  have hh := difference_mean_order (a := z) M (turn_order hf) (turn_order hg) hB hp
  rw [show (fun a => mean M (fun t => (f ∘ (LinearIsometryEquiv.prodAssoc ℝ (Fin (n+1) → ℂ) E F)) (a,t)) - mean M (fun t => (g ∘ (LinearIsometryEquiv.prodAssoc ℝ (Fin (n+1) → ℂ) E F)) (a,t))) =
    meanRow M f - meanRow M g from rfl] at hh
  exact hh
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.JetAverageRow
section -- module Hilbert16.Flags.Freezing.Average
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}
open CompactJet
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  {V : Set X} [CompactSpace V] (D : C(V,ℂ) →L[ℂ] ℂ)
  {G : Point n (Y × X) → ℂ} {P : RowFormula n (Y × X)}
omit [NormedSpace ℂ X] [NormedSpace ℝ X] [CompactSpace V] in
lemma frozen_mean_eq {f g : X → ℂ} (h : EqOn f g V) : mean D f = mean D g := by
  have he : (fun t : V => f t) = (fun t : V => g t) := funext fun t => h t.property
  unfold mean pool ODE.substitute
  simp only [Function.comp_def,ContinuousMap.coe_mk,he]
public def RowFormula.average (P : RowFormula n (Y × X)) : RowFormula n Y :=
  ⟨Tree.meanRow D P.live,fun z => Tree.meanRow D (P.frozen (z.1,0))⟩
lemma FrozenAt.mean_reads
    (h : ∀ u ∈ V,L.FrozenAt (fun j => bg j ∘ Prod.fst) i G P N r C (z.1,z.2,u)) :
    ∀ᶠ w in 𝓝 (lowerPoint i z),∀ v,L.Balanced bg v → lowerPoint i v = w →
      Tree.meanRow D G v = Tree.meanRow D P.live w := by
  let Q := fun y : Point n (Y × X) => ∀ v,L.Balanced (fun j => bg j ∘ Prod.fst) v →
    lowerPoint i v = y → G v = P.live y
  let a := lowerPoint i z
  have hv : IsCompact V := isCompact_iff_compactSpace.mpr inferInstance
  have hh : ∀ᶠ w : Point n Y × X in 𝓝 a ×ˢ 𝓝ˢ V,Q (w.1.1,w.1.2,w.2) := by
    refine hv.mem_prod_nhdsSet_of_forall fun t ht => ?_
    rw [← nhds_prod_eq]
    have hw : ContinuousAt (fun w : Point n Y × X => (w.1.1,w.1.2,w.2)) (a,t) := by fun_prop
    exact hw.eventually (h t ht).reads
  have hu := eventually_prod_principal_iff.mp (hh.filter_mono (Filter.prod_mono le_rfl principal_le_nhdsSet))
  filter_upwards [hu] with w hw v hb he
  exact frozen_mean_eq D fun t ht => hw t ht (v.1,v.2,t) hb (congrArg (fun y => (y.1,y.2,t)) he)
lemma FrozenAt.average {w : ℂ} (hs : P.Stationary)
    (h : ∀ u ∈ V,L.FrozenAt (fun j => bg j ∘ Prod.fst) i G P N r (jetPrice i z w C) (z.1,z.2,u))
    (hm : L.Compensation i z (r/2) (jetPrice i z w (|C|+|(N+1)*‖D‖|))) :
    L.FrozenAt bg i (Tree.meanRow D G) (P.average D) N (r/2) (jetPrice i z w (|C|+|(N+1)*‖D‖|)) z := by
  let a := lowerPoint i z
  let Q := P.frozen (z.1,0)
  let H := (N+1)*‖D‖
  let v := 1+(z.1 i).re+costHeight i w
  have hv : 1 ≤ v := by unfold v;linarith [hm.nonneg,costHeight_nonneg i w]
  have h₁ (u) (hu : u ∈ V) : ContDiffAt ℝ N P.live (a.1,a.2,u) := (h u hu).smooth
  have h₂ (u) (hu : u ∈ V) : AnalyticAt ℂ Q (a.1,a.2,u) := by
    have hx := (h u hu).hol
    rw [hs] at hx
    exact hx
  have h₃ (u) (hu : u ∈ V) : P.live (a.1,a.2,u) = Q (a.1,a.2,u) := by
    have hx := (h u hu).agrees
    rw [hs] at hx
    exact hx
  have h₄ (u) (hu : u ∈ V) : jetSize N P.live (a.1,a.2,u) ≤ Real.exp (C*v) := by
    have hx := (h u hu).growth
    rw [jetPrice_mul hm.nonneg] at hx
    exact hx
  obtain ⟨U,hU,hd,hdom⟩ := JetDamped.majorant L i z r
  have h₅ (u) (hu : u ∈ V) : jetSize N (P.live-Q) (a.1,a.2,u) ≤ U := by
    have hx := (h u hu).error.changeOrd (a := z.2)
    rw [hs] at hx
    exact hdom _ hx
  have hg := jet_const_cost hv H
  have he : H*Real.exp (C*v) ≤ Real.exp (jetPrice i z w (|C|+|H|)*(1+(z.1 i).re)) := by
    rw [jetPrice_mul hm.nonneg,add_mul,Real.exp_add,mul_comm H]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) (zero_le_one.trans hv)))
      hg (by positivity) (Real.exp_pos _).le
  refine ⟨mean_reads D h,Tree.smooth_meanRow D h₁,analytic_meanRow D h₂,frozen_mean_eq D h₃,?_,?_⟩
  · refine le_trans ?_ he
    unfold H
    rw [mul_assoc]
    exact jetSize.bound fun k hk => Tree.bound_meanRow D (fun u hu => (h₁ u hu).of_le (by exact_mod_cast hk))
      (Real.exp_pos _).le (fun u hu => (jetSize.single _ _ hk).trans (h₄ u hu))
  have ht : H ≤ Real.exp (jetPrice i z w (|C|+|H|)*(1+(z.1 i).re)) := by
    rw [jetPrice_mul hm.nonneg]
    exact hg.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _))
      (zero_le_one.trans hv)))
  refine hm.absorb hd (jetSize.nonneg _ _ _) (le_trans ?_ (mul_le_mul_of_nonneg_right ht hU))
  unfold H
  rw [mul_assoc]
  exact jetSize.bound fun k hk => Tree.difference_meanRow D (fun u hu => (h₁ u hu).of_le (by exact_mod_cast hk))
    (fun u hu => (h₂ u hu).restrictScalars.contDiffAt) hU (fun u hu => (jetSize.single _ _ hk).trans (h₅ u hu))
variable [Nonempty V] {k : ℕ}
theorem FreezingSince.average (hf : L.FreezingSince k M (fun j => bg j ∘ Prod.fst) (J ×ˢ V) i G) :
    L.FreezingSince k M bg J i (Tree.meanRow D G) := by
  obtain ⟨P,hs,hP⟩ := hf
  have hv : IsCompact V := isCompact_iff_compactSpace.mpr inferInstance
  have : (𝓟 V).NeBot := principal_neBot_iff.mpr (nonempty_subtype.mp inferInstance)
  refine ⟨P.average D,fun _ _ => rfl,?_⟩
  intro A hA β m _ B U p T ord K ho
  filter_upwards [hP _ hA _ (ho.wide V hv),TestPath.small_parameters one_pos] with e hP he N
  obtain ⟨r,hr,C,hC⟩ := hP N
  let W := |C|+|(N+1)*‖D‖|
  refine ⟨r/2,half_pos hr,W,?_⟩
  filter_upwards [(T.every_wide V (O := T.active i e)).mp hC,T.priced (i := i) ord he k (half_pos hr) W]
    with x hx hm
  exact FrozenAt.average D hs hx hm
theorem FreezingSinceTree.average {E : Tree n (Y × X) q} {h : q ≤ n+1}
    (hf : L.FreezingSinceTree k M (fun j => bg j ∘ Prod.fst) (J ×ˢ V) E h) :
    L.FreezingSinceTree k M bg J (Tree.average D E) h := by
  induction E with
  | pair => trivial
  | step F I H ih => exact ⟨hf.1.average D,fun t => ih t (hf.2 t)⟩
theorem FreezingOnTree.average {E : Tree n (Y × X) q} {h : q ≤ n+1}
    (hf : L.FreezingOnTree M (fun j => bg j ∘ Prod.fst) (J ×ˢ V) E h) :
    L.FreezingOnTree M bg J (Tree.average D E) h := ((hf.since 0).average D).on
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Average
section -- module Hilbert16.Flags.Freezing.Pull
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  {g : X → Y} {V : Set X} {v : Point n X} {H : ℝ} {k : ℕ}
public def RowFormula.mapOrd (g : X → Y) (S : RowFormula n Y) : RowFormula n X :=
  ⟨S.live ∘ Prod.map id g,fun z => S.frozen (Prod.map id g z) ∘ Prod.map id g⟩
omit [NormedSpace ℂ X] [NormedSpace ℝ X] [NormedSpace ℂ Y] [NormedSpace ℝ Y] in
lemma RowFormula.Stationary.mapOrd (h : S.Stationary) (g : X → Y) : (S.mapOrd g).Stationary := by
  intro z y
  exact congrArg (fun f => f ∘ Prod.map id g) ((h z (g y)).trans (h z (g 0)).symm)
omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
lemma jetSize.map_hol (h : AnalyticAt ℂ g v.2) : AnalyticAt ℂ (Prod.map id g) v :=
  analyticAt_fst.prod (h.comp_of_eq analyticAt_snd rfl)
variable [CompleteSpace Y]
lemma jetSize.map_shift (h : AnalyticAt ℂ g v.2) (hk : 1 ≤ k) :
    iteratedFDeriv ℝ k (Prod.map id g) v = iteratedFDeriv ℝ k (Prod.map id g) ((0,v.2) : Point n X) := by
  let P := (Prod.map id g : Point n X → Point n Y)
  let a : Point n X := (0,v.2)
  let b : Point n X := (v.1,0)
  let c : Point n Y := (v.1,0)
  have ht := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := P) k b a
  have hp : (fun w => P (w+b)) = P + fun _ => c := by funext w; simp [P,b,c,Prod.map]
  have ha : a+b=v := by simp [a,b]
  have hd : ContDiffAt ℝ k P a := (map_hol (v := a) h).restrictScalars.contDiffAt
  rw [ha,hp,iteratedFDeriv_add_apply hd contDiffAt_const,iteratedFDeriv_const_of_ne (by omega),Pi.zero_apply,add_zero] at ht
  exact ht.symm
lemma jetSize.map_bound (hg : AnalyticOnNhd ℂ g V) (hc : IsCompact V) (n N : ℕ) :
    ∃ H ≥ 1, ∀ v : Point n X,v.2 ∈ V → ∀ k,1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k (Prod.map id g) v‖ ≤ H^k := by
  let P := (Prod.map id g : Point n X → Point n Y)
  have ht (k : ℕ) : ContinuousOn (fun x => iteratedFDeriv ℝ k P (0,x)) V := by
    intro x hx
    have hh : ContDiffAt ℝ k P (0,x) := (map_hol (v := (0,x)) (hg _ hx)).restrictScalars.contDiffAt
    exact ((hh.continuousAt_iteratedFDeriv le_rfl).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  choose K hK using fun k => hc.exists_bound_of_continuousOn (ht k)
  let H := 1+∑ k ∈ Finset.range (N+1),|K k|
  have hH : 1 ≤ H := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨H,hH,fun v hv k hk hk' => ?_⟩
  rw [map_shift (hg _ hv) hk]
  have hb : |K k| ≤ H := (Finset.single_le_sum (f := fun j => |K j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk'))).trans (le_add_of_nonneg_left zero_le_one)
  exact (((hK k _ hv).trans (le_abs_self _)).trans hb).trans (by simpa using pow_le_pow_right₀ hH hk)
omit [NormedSpace ℂ X] [NormedSpace ℂ Y] [CompleteSpace Y] in
lemma jetSize.pull {Q : Point n X → Point n Y} (hQ : ContDiffAt ℝ N Q v) (hF : ContDiffAt ℝ N F (Q v))
    (hH : 1 ≤ H) (hb : ∀ k,1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k Q v‖ ≤ H^k) :
    jetSize N (F ∘ Q) v ≤ ((N+1)*N.factorial*H^N)*jetSize N F (Q v) := by
  let B := jetSize N F (Q v)
  have hh : 0 ≤ B := nonneg _ _ _
  rw [show ((N+1)*N.factorial*H^N)*jetSize N F (Q v) = (N+1)*(N.factorial*B*H^N) by unfold B;ring]
  refine bound fun k hk => ?_
  have ha := Gevrey.jet_comp hQ hF hk (fun j hj hj' => hb j hj (hj'.trans hk)) (fun j hj => single _ _ (hj.trans hk))
  refine ha.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hk)) hh)
    (pow_le_pow_right₀ hH hk) (by positivity) (by positivity)
set_option maxHeartbeats 600000 in
lemma FrozenAt.mapOrd {a : ℂ} (h : L.FrozenAt bg i F S N r (jetPrice i v a C) (Prod.map id g v))
    (hg : AnalyticAt ℂ g v.2) (hH : 1 ≤ H)
    (hb : ∀ k,1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k (Prod.map id g) (lowerPoint i v)‖ ≤ H^k)
    (hm : L.Compensation i v (r/2) (jetPrice i v a (|C|+|(N+1)*N.factorial*H^N|))) :
    L.FrozenAt (fun j => bg j ∘ g) i (F ∘ Prod.map id g) (S.mapOrd g) N (r/2)
      (jetPrice i v a (|C|+|(N+1)*N.factorial*H^N|)) v := by
  let Q := (Prod.map id g : Point n X → Point n Y)
  let x := lowerPoint i v
  let W := (N+1)*N.factorial*H^N
  let b := 1+(v.1 i).re+costHeight i a
  have hv : 1 ≤ b := by unfold b;linarith [hm.nonneg,costHeight_nonneg i a]
  have hQ : AnalyticAt ℂ Q x := jetSize.map_hol hg
  have hs : ContDiffAt ℝ N Q x := hQ.restrictScalars.contDiffAt
  have ht : 0 ≤ W := by unfold W;positivity
  have hW := jet_const_cost hv W
  have hg' : jetSize N S.live (Q x) ≤ Real.exp (C*b) := by
    have hx := h.growth
    change jetSize N S.live (Q x) ≤ Real.exp (jetPrice i v a C*(1+(v.1 i).re)) at hx
    rwa [jetPrice_mul hm.nonneg] at hx
  have he : Real.exp (|W| * b)*Real.exp (|C| * b) =
      Real.exp (jetPrice i v a (|C|+|W|)*(1+(v.1 i).re)) := by
    rw [jetPrice_mul hm.nonneg,add_mul,Real.exp_add,mul_comm]
  refine ⟨?_,ContDiffAt.comp (f := Q) x h.smooth hs,h.hol.comp_of_eq hQ rfl,h.agrees,?_,?_⟩
  · filter_upwards [hQ.continuousAt.eventually h.reads] with w hw z hz he
    exact hw (Q z) hz (congrArg Q he)
  · refine (jetSize.pull hs h.smooth hH hb).trans ?_
    refine (mul_le_mul hW (hg'.trans ?_) (jetSize.nonneg _ _ _) (Real.exp_pos _).le).trans_eq he
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans hv))
  have hd := h.error.changeOrd (a := v.2)
  have he' := jetSize.pull (F := S.live - S.frozen (Q v)) hs (h.smooth.sub h.hol.restrictScalars.contDiffAt) hH hb
  refine hm.absorb hd (jetSize.nonneg _ _ _) (he'.trans ?_)
  refine mul_le_mul_of_nonneg_right (le_trans hW ?_) (jetSize.nonneg _ _ _)
  exact (le_mul_of_one_le_right (Real.exp_pos _).le
    (Real.one_le_exp_iff.mpr (mul_nonneg (abs_nonneg _) (zero_le_one.trans hv)))).trans_eq he
theorem FreezingSince.mapOrd (h : L.FreezingSince k M bg J i F)
    (hg : AnalyticOnNhd ℂ g V) (hm : MapsTo g V J) :
    L.FreezingSince k M (fun j => bg j ∘ g) V i (F ∘ Prod.map id g) := by
  obtain ⟨S,hs,hh⟩ := h
  refine ⟨_,hs.mapOrd g,?_⟩
  intro A hA β m _ B U p T ord K ho
  filter_upwards [hh A hA T (ho.compose hg hm),TestPath.small_parameters one_pos] with e hh he N
  obtain ⟨r,hr,C,hC⟩ := hh N
  obtain ⟨H,hH,hb⟩ := jetSize.map_bound (hg.mono ho.subset) ho.band.compact n N
  let W := |C|+|(N+1)*N.factorial*H^N|
  refine ⟨r/2,half_pos hr,W,?_⟩
  have ht := ((ho.band.higher (Fin.zero_le i)).mem.filter_mono (T.active_zone i e 0)).filter_mono (T.later (Nat.zero_le k))
  filter_upwards [hC,ht,T.priced (i := i) ord he k (half_pos hr) W] with x hx ht hv
  exact FrozenAt.mapOrd hx (hg _ (ho.subset ht)) hH (hb _ ht) hv
theorem FreezingSinceTree.mapOrd {D : Tree n Y q} {h : q ≤ n+1} (hf : L.FreezingSinceTree k M bg J D h)
    (hg : AnalyticOnNhd ℂ g V) (hm : MapsTo g V J) :
    L.FreezingSinceTree k M (fun j => bg j ∘ g) V (Tree.mapOrd g D) h := by
  induction D with
  | pair => trivial
  | step F I H ih => exact ⟨hf.1.mapOrd hg hm,fun t => ih t (hf.2 t)⟩
theorem FreezingOnTree.mapOrd {D : Tree n Y q} {h : q ≤ n+1} (hf : L.FreezingOnTree M bg J D h)
    (hg : AnalyticOnNhd ℂ g V) (hm : MapsTo g V J) :
    L.FreezingOnTree M (fun j => bg j ∘ g) V (Tree.mapOrd g D) h := ((hf.since 0).mapOrd hg hm).on
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Pull
section -- module Hilbert16.Transfer.Gevrey.GateJets
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Gevrey
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → ℝ} {x : E} {n k : ℕ} {H : ℝ}
private def transition (z : ℝ) : ℂ := Real.smoothTransition z
private lemma transition_smooth (n : ℕ) : ContDiff ℝ n transition :=
  Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff
private lemma transition_bound (n : ℕ) : ∃ B ≥ (1:ℝ), ∀ t k, k ≤ n → ‖iteratedFDeriv ℝ k transition t‖ ≤ B := by
  let M := fun t => ∑ i ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ i transition t‖
  have hm : Continuous M := continuous_finsetSum _ (fun i _ => (transition_smooth i).continuous_iteratedFDeriv'.norm)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hm.continuousOn
  refine ⟨max 1 B,le_max_left _ _,fun t k hk => ?_⟩
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · refine le_trans ?_ ((hB (mem_image_of_mem M ht)).trans (le_max_right _ _))
    exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j transition t‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  rcases eq_or_ne k 0 with rfl|hk
  · rw [norm_iteratedFDeriv_zero,transition,Complex.norm_real,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (Real.smoothTransition.le_one _).trans (le_max_left _ _)
  obtain ⟨c,he⟩ : ∃ c, transition =ᶠ[𝓝 t] fun _ => c := by
    rcases not_and_or.mp ht with h|h
    · refine ⟨0,?_⟩
      filter_upwards [eventually_lt_nhds (lt_of_not_ge h)] with w hw
      rw [transition,Real.smoothTransition.zero_of_nonpos hw.le,Complex.ofReal_zero]
    refine ⟨1,?_⟩
    filter_upwards [eventually_gt_nhds (lt_of_not_ge h)] with w hw
    rw [transition,Real.smoothTransition.one_of_one_le hw.le,Complex.ofReal_one]
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_const_of_ne hk]
  simp
theorem gate_jet (n : ℕ) : ∃ B ≥ (1:ℝ), ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {x : E} {H : ℝ}, ContDiffAt ℝ n V x → 1 ≤ H →
    (∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k V x‖ ≤ H) →
    ∀ (j : ℕ) (a : ℂ), ‖a‖ ≤ 1 → ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun z => gate (V z) j-a) x‖ ≤ B*H^n := by
  obtain ⟨B,hB,hb⟩ := transition_bound n
  refine ⟨max 2 (n.factorial*B),by simp,?_⟩
  intro E _ _ V x H hv hH hr j a ha k hk
  rcases eq_or_ne k 0 with rfl|hp
  · rw [norm_iteratedFDeriv_zero]
    have he : ‖gate (V x) j-a‖ ≤ 2 := by linarith [norm_sub_le (gate (V x) j) a,gate_bound (V x) j]
    exact he.trans ((le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hH)))
  rw [jet_sub_const (gate_smooth hv j) hk hp a]
  have he : ‖iteratedFDeriv ℝ k (fun z => gate (V z) j) x‖ ≤ k.factorial*B*H^k := by
    refine jet_comp (f := fun z => V z-j) (g := transition)
      (hv.sub contDiffAt_const) (transition_smooth n).contDiffAt hk ?_ (fun i hi => hb _ _ (hi.trans hk))
    intro i hi hi'
    rw [jet_sub_const hv (hi'.trans hk) (by omega)]
    exact (hr i hi (hi'.trans hk)).trans (by simpa using pow_le_pow_right₀ hH hi)
  refine he.trans (mul_le_mul ?_ (pow_le_pow_right₀ hH hk) (by positivity) (by positivity))
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hk)) (by positivity)).trans (le_max_right _ _)
end Hilbert16.Transfer.Gevrey
end
end -- module Hilbert16.Transfer.Gevrey.GateJets
section -- module Hilbert16.Transfer.Gevrey.JetSum
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Gevrey
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {n k m s j : ℕ} {H B C h : ℝ} {V : E → ℝ} {A : ℕ → E → ℂ} {a : ℕ → ℂ}
public def jetSum (s : ℕ) (f : E → ℂ) (x : E) := ∑ k ∈ Finset.range (s+1), ‖iteratedFDeriv ℝ k f x‖
lemma jetSum_congr {f g : E → ℂ} (h : f =ᶠ[𝓝 x] g) (s : ℕ) : jetSum s f x = jetSum s g x := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(h.iteratedFDeriv ℝ k).eq_of_nhds]
lemma jetSum_le {f : E → ℂ} (h : ∀ k ≤ s, ‖iteratedFDeriv ℝ k f x‖ ≤ B) :
    jetSum s f x ≤ (s+1)*B := by
  have ht := Finset.sum_le_sum (s := Finset.range (s+1)) fun k hk => h k (by have := Finset.mem_range.mp hk; omega)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,jetSum] using ht
lemma major_tail (hC : 0 ≤ C) (hh : 0 ≤ h) (hm : m ≤ n) (hn : h*n ≤ 1/2) :
    ∑ j ∈ Finset.Ico m n, major C h j ≤ 2 * major C h m := by
  have ht (t : ℕ) (ht : m ≤ t) (ht' : t ≤ n) :
      ∑ j ∈ Finset.Ico m t, major C h j ≤ 2*major C h m - 2*major C h t := by
    induction t,ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      rw [Finset.sum_Ico_succ_top ht]
      linarith [shrink hC hh hn (show t < n from ht'),ih (by omega)]
  linarith [ht n hm le_rfl,major_nonneg hC hh n]
lemma jet_tail (hC : 0 ≤ C) (hh : 0 ≤ h) (hm : m ≤ n) (hn : h*n ≤ 1/2) (hB : 0 ≤ B)
    (ha : ∀ j ∈ Finset.Ico m n, ContDiffAt ℝ s (A j) x)
    (hb : ∀ j ∈ Finset.Ico m n, ∀ k ≤ s, ‖iteratedFDeriv ℝ k (A j) x‖ ≤ B*major C h j) :
    jetSum s (fun z => ∑ j ∈ Finset.Ico m n, A j z) x ≤ (s+1)*(B*(2*major C h m)) := by
  refine jetSum_le fun k hk => ?_
  rw [iteratedFDeriv_fun_sum_apply (n := k) (fun j hj => (ha j hj).of_le (by exact_mod_cast hk))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j hj => hb j hj k hk)).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (major_tail hC hh hm hn) hB
lemma gated_tail (s : ℕ) : ∃ B ≥ (1:ℝ), ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {V : E → ℝ} {A : ℕ → E → ℂ} {a : ℕ → ℂ} {C h H : ℝ} {m n : ℕ},
    0 ≤ C → 0 ≤ h → m ≤ n → h*n ≤ 1/2 → ContDiffAt ℝ s V x → 1 ≤ H →
    (∀ k, 1 ≤ k → k ≤ s → ‖iteratedFDeriv ℝ k V x‖ ≤ H) →
    (∀ j < n, ContDiffAt ℝ s (A j) x) → (∀ j < n, ∀ k ≤ s, ‖iteratedFDeriv ℝ k (A j) x‖ ≤ H*major C h j) →
    (∀ j, ‖a j‖ ≤ 1) →
    jetSum s (fun z => ∑ j ∈ Finset.Ico m n, (gate (V z) j - a j) * A j z) x ≤ B*H^(s+1)*major C h m := by
  obtain ⟨B,hB,hb⟩ := gate_jet s
  let D := ((s:ℝ)+1)*(2^s*B*2)
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro E _ _ x V A a C h H m n hC hh hm hn hv hH hr ha hA hq
  have hj := hb hv hH hr
  have hs (j) : ContDiffAt ℝ s (fun z => gate (V z) j - a j) x := (gate_smooth hv j).sub contDiffAt_const
  let R := fun j z => (gate (V z) j - a j)*A j z
  have hw (j : ℕ) (hl : j ∈ Finset.Ico m n) (k) (hk : k ≤ s) :
      ‖iteratedFDeriv ℝ k (R j) x‖ ≤ (2^s*B*H^(s+1))*major C h j := by
    have h' := (Finset.mem_Ico.mp hl).2
    refine (jet_mul (hs j) (ha j h') hk (fun i hi => hj j _ (hq _) i (hi.trans hk))
      (fun i hi => hA j h' i (hi.trans hk))).trans ?_
    have ht := major_nonneg hC hh j
    calc
      _ ≤ 2^s*(B*H^s)*(H*major C h j) := by gcongr; norm_num
      _ = _ := by rw [pow_succ]; ring
  refine (jet_tail hC hh hm hn (by positivity : 0 ≤ 2^s*B*H^(s+1))
    (A := R) (fun j hl => (hs j).mul (ha _ (Finset.mem_Ico.mp hl).2)) hw).trans ?_
  calc
    _ = D*H^(s+1)*major C h m := by unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (major_nonneg hC hh m)
end Hilbert16.Transfer.Gevrey
end
end -- module Hilbert16.Transfer.Gevrey.JetSum
section -- module Hilbert16.Transfer.Gevrey.Freeze
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Gevrey
variable {E : Type} [NormedAddCommGroup E] {x : E}
  {s j n m : ℕ} {V : E → ℝ} {A : ℕ → E → ℂ} {v K δ X C H : ℝ}
public def freeze (v : ℝ) (A : ℕ → E → ℂ) : E → ℂ := realize (fun _ => v) A
omit [NormedAddCommGroup E] in
lemma freeze_agrees : freeze (V x) A x = realize V A x := rfl
omit [NormedAddCommGroup E] in
lemma freeze_eq (hv : v ≤ n) : freeze v A = fun z => ∑ j ∈ Finset.range n, gate v j * A j z :=
  funext fun _ => truncate_eq hv
lemma freeze_hol [NormedSpace ℂ E] (hv : v ≤ n) (ha : ∀ j < n,AnalyticAt ℂ (A j) x) :
    AnalyticAt ℂ (freeze v A) x := by
  rw [freeze_eq hv]
  exact Finset.analyticAt_fun_sum _ fun j hj => analyticAt_const.mul (ha j (Finset.mem_range.mp hj))
lemma freeze_error (hv : ContinuousAt V x) (hm : (m:ℝ) < V x) (hn : V x < n) :
    realize V A - freeze (V x) A =ᶠ[𝓝 x] fun z => ∑ j ∈ Finset.Ico m n, (gate (V z) j - gate (V x) j) * A j z := by
  filter_upwards [realize_eq (A := A) hv hn,hv.eventually (eventually_gt_nhds hm)] with z hz hm'
  rw [Pi.sub_apply,hz,freeze_eq hn.le,← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  symm
  refine Finset.sum_subset (fun _ hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) ?_
  intro j hj ht
  have hu : j < m := lt_of_not_ge fun h => ht (Finset.mem_Ico.mpr ⟨h,Finset.mem_range.mp hj⟩)
  have hh : (j:ℝ)+1 ≤ m := by exact_mod_cast hu
  rw [gate_one (hh.trans hm'.le),gate_one (hh.trans hm.le),sub_self,zero_mul]
theorem freeze_jet (s : ℕ) : ∃ B ≥ (1:ℝ), ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {V : E → ℝ} {A : ℕ → E → ℂ} {C K δ X H : ℝ},
    Order K δ X → V x = δ*X → 0 ≤ C → ContDiffAt ℝ s V x → 1 ≤ H →
    (∀ k, 1 ≤ k → k ≤ s → ‖iteratedFDeriv ℝ k V x‖ ≤ H) →
    (∀ j < upper δ X, ContDiffAt ℝ s (A j) x) →
    (∀ j < upper δ X, ∀ k ≤ s, ‖iteratedFDeriv ℝ k (A j) x‖ ≤ H*major C (K/X) j) →
    jetSum s (realize V A) x ≤ B*H^(s+1)*C ∧
    jetSum s (realize V A - freeze (V x) A) x ≤ B*H^(s+1)*C*Real.exp (-(δ/8)*X) := by
  obtain ⟨B,hB,hb⟩ := gated_tail s
  refine ⟨B,hB,?_⟩
  intro E _ _ x V A C K δ X H D he hC hv hH hr ha hA
  have hm := D.left.trans_eq he.symm
  have hn := he.trans_lt D.right
  have hmn : lower δ X ≤ upper δ X := Nat.cast_le.mp (hm.trans hn).le
  constructor
  · rw [jetSum_congr (realize_eq hv.continuousAt hn)]
    have hh := hb (a := fun _ => 0) hC D.nonneg (Nat.zero_le _) D.ratio hv hH hr ha hA (by simp)
    simpa only [Nat.Ico_zero_eq_range,sub_zero,major,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one] using hh
  rw [jetSum_congr (freeze_error hv.continuousAt hm hn)]
  have hh := hb hC D.nonneg hmn D.ratio hv hH hr ha hA (gate_bound (V x))
  refine hh.trans ?_
  rw [mul_assoc _ C]
  exact mul_le_mul_of_nonneg_left ((geometric hC D.nonneg D.ratio hmn).trans
    (mul_le_mul_of_nonneg_left D.exp hC)) (by positivity)
end Hilbert16.Transfer.Gevrey
end
end -- module Hilbert16.Transfer.Gevrey.Freeze
section -- module Hilbert16.Transfer.Freeze.Halo
noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  [NormedAddCommGroup Y] (ord : β × ℂ → Y) (i : Fin (n+1)) (e : ℝ)
public abbrev Ambient (β Y : Type) (n : ℕ) := (β × ℂ) × Point n Y
public def halo : Filter (Ambient β Y n) :=
  comap Prod.fst (T.points 0 (T.active i e)) ⊓
    𝓟 {v | v.2 ∈ closedBall (lowerPoint i (T.point ord v.1)) (Real.exp (-T.re i v.1))}
lemma halo_iff {P : Ambient β Y n → Prop} :
    (∀ᶠ v in T.halo ord i e, P v) ↔ ∀ᶠ x in T.points 0 (T.active i e),
      ∀ w ∈ closedBall (lowerPoint i (T.point ord x)) (Real.exp (-T.re i x)), P (x,w) := by
  rw [halo,eventually_inf_principal,eventually_comap]
  constructor
  · exact fun h => h.mono fun x hx w hw => hx (x,w) rfl hw
  exact fun h => h.mono fun _ hx v hv hw => by subst_vars; exact hx v.2 hw
lemma halo_proj : Tendsto Prod.fst (T.halo ord i e) (T.points 0 (T.active i e)) :=
  tendsto_comap.mono_left inf_le_left
lemma halo_zone : Tendsto Prod.fst (T.halo ord i e) (T.points 0 (T.zone i)) :=
  (T.halo_proj ord i e).mono_right (T.active_zone i e 0)
lemma halo_annulus (he : e ∈ Ioc (0:ℝ) 1) :
    Tendsto Prod.fst (T.halo ord i e) (T.points 0 (T.annulus i)) :=
  (T.halo_proj ord i e).mono_right (T.active_annulus i 0 he)
lemma halo_mem : ∀ᶠ v in T.halo ord i e,
    dist v.2 (lowerPoint i (T.point ord v.1)) ≤ Real.exp (-T.re i v.1) :=
  eventually_mem_principal _ |>.filter_mono inf_le_right
lemma halo_large : Tendsto (fun v => T.re i v.1) (T.halo ord i e) atTop :=
  (T.re_large i 0).comp (T.halo_zone ord i e)
lemma halo_small : Tendsto (fun v => Real.exp (-T.re i v.1)) (T.halo ord i e) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (T.halo_large ord i e))
lemma halo_ord : ∀ᶠ v in T.halo ord i e, dist v.2.2 (ord v.1) ≤ Real.exp (-T.re i v.1) := by
  filter_upwards [T.halo_mem ord i e] with v hv
  exact (le_max_right _ _).trans hv
lemma halo_coord {j : Fin (n+1)} (hj : j ≤ i) :
    ∀ᶠ v in T.halo ord i e, dist (v.2.1 j) (T.Z j v.1) ≤ Real.exp (-T.re i v.1) := by
  filter_upwards [T.halo_mem ord i e] with v hv
  have h := (dist_le_pi_dist v.2.1 (lowerPoint i (T.point ord v.1)).1 j).trans ((le_max_left _ _).trans hv)
  simpa only [lowerPoint,point,if_pos hj] using h
lemma ord_gap : Tendsto (fun v => v.2.2 - ord v.1) (T.halo ord i e) (𝓝 0) :=
  squeeze_zero_norm' (by simpa only [dist_eq_norm] using T.halo_ord ord i e) (T.halo_small ord i e)
lemma coord_gap {j : Fin (n+1)} (hj : j ≤ i) :
    Tendsto (fun v => v.2.1 j - T.Z j v.1) (T.halo ord i e) (𝓝 0) :=
  squeeze_zero_norm' (by simpa only [dist_eq_norm] using T.halo_coord ord i e hj) (T.halo_small ord i e)
variable {T ord} [m.NeBot] [NormedSpace ℂ Y] {J K : Set Y}
lemma OnBand.halo_compact (ho : T.OnBand ord K 0) {P : Ambient β Y n → Prop}
    (h : ∀ u ≤ T.halo ord i e, ∀ y ∈ K, Tendsto (ord ∘ Prod.fst) u (𝓝 y) →
      Tendsto (fun v => v.2.2) u (𝓝 y) → ∀ᶠ v in u, P v) : ∀ᶠ v in T.halo ord i e, P v := by
  refine Generated.eventually_compact ho.compact ((T.halo_zone ord i e).eventually (ho.higher (Fin.zero_le i)).mem)
    fun u hu y hy ht => h u hu y hy ht ?_
  simpa only [zero_add,sub_add_cancel] using ((T.ord_gap ord i e).mono_left hu).add ht
lemma OnBand.halo_open (ho : T.OnBand ord K 0) (hj : IsOpen J) (hk : K ⊆ J) :
    ∀ᶠ v in T.halo ord i e, v.2.2 ∈ J :=
  ho.halo_compact i e fun _ _ _ hy _ ht => ht.eventually (hj.mem_nhds (hk hy))
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Freeze.Halo
section -- module Hilbert16.Transfer.Gevrey.ExpJets
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Transfer
namespace Gevrey
variable {D X : ℝ}
lemma constant_exp (C : ℝ) (hX : 1 ≤ X) : C ≤ Real.exp (|C| * X) :=
  (le_abs_self C).trans ((le_mul_of_one_le_right (abs_nonneg _) hX).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
lemma cauchy_factor (hD : 0 ≤ D) (hX : 1 ≤ X) (n : ℕ) :
    (1+((n:ℝ)+1)/Real.exp (-(D*X)))^n ≤ Real.exp ((n*(n+1+D))*X) := by
  have hx := Real.one_le_exp (mul_nonneg hD (zero_le_one.trans hX))
  have hy : (n:ℝ)+2 ≤ Real.exp (((n:ℝ)+1)*X) := by
    linarith only [le_mul_of_one_le_right (by positivity : 0 ≤ (n:ℝ)+1) hX,Real.add_one_le_exp (((n:ℝ)+1)*X)]
  rw [mul_assoc,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul,Real.exp_add,Real.exp_neg,div_inv_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hy (Real.exp_pos (D*X)).le,hx]
end Gevrey
namespace AnalyticSeries
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  {f : E → F} {x : E} {r M D X : ℝ} {n k : ℕ}
lemma Bound.exp_jet (h : Bound f x r M) (hD : 0 ≤ D) (hX : 1 ≤ X)
    (hr : Real.exp (-(D*X)) ≤ r) (hk : k ≤ n) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ Real.exp ((n*(n+1+D))*X)*M := by
  have hp := (Real.exp_pos _).trans_le hr
  rw [mul_comm]
  refine (h.uniform_jet hp hk).trans (mul_le_mul_of_nonneg_left ?_ (h.nonneg hp.le))
  refine le_trans ?_ (Gevrey.cauchy_factor hD hX n)
  gcongr
lemma Bound.exp_sum {F : E → ℂ} (h : Bound F x r (Real.exp (M*X))) (hD : 0 ≤ D) (hX : 1 ≤ X)
    (hr : Real.exp (-(D*X)) ≤ r) (n : ℕ) :
    Gevrey.jetSum n F x ≤ Real.exp ((|(n:ℝ)+1| + n*(n+1+D)+M)*X) := by
  refine (Gevrey.jetSum_le (fun k hk => h.exp_jet hD hX hr hk)).trans ?_
  rw [add_mul _ _ X,add_mul _ _ X,Real.exp_add,Real.exp_add,mul_assoc (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (Gevrey.constant_exp _ hX) (by positivity)
end AnalyticSeries
end Hilbert16.Transfer
end
end -- module Hilbert16.Transfer.Gevrey.ExpJets
section -- module Hilbert16.Transfer.Freeze.Hol
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer AnalyticSeries
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {ord : β × ℂ → Y} {i : Fin (n+1)} {e M : ℝ} {bg : Fin (n+1) → Y → ℂ}
  {F G : Point n Y → ℂ}
public def RowFormula.holo (G : Point n Y → ℂ) : RowFormula n Y := ⟨G,fun _ => G⟩
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
namespace Moving
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma halo_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Q : Point n Y → X} {R : β × ℂ → ℝ}
    (hh : ∀ᶠ v in T.halo ord i e, AnalyticAt ℂ Q v.2 ∧ ‖Q v.2‖ ≤ R v.1) :
    ∀ᶠ x in T.points 0 (T.active i e), Bound Q (lowerPoint i (T.point ord x)) (Real.exp (-T.re i x)) (R x) := by
  filter_upwards [(T.halo_iff _ _ _).mp hh] with x hx
  exact ⟨fun _ h => (hx _ h).1,fun _ h => (hx _ h).2⟩
omit [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma halo_nhds {P : Ambient β Y n → Prop} (hh : ∀ᶠ v in T.halo ord i e, P v) :
    ∀ᶠ x in T.points 0 (T.active i e), ∀ᶠ w in 𝓝 (lowerPoint i (T.point ord x)), P (x,w) := by
  filter_upwards [(T.halo_iff _ _ _).mp hh] with x hx
  filter_upwards [closedBall_mem_nhds _ (Real.exp_pos (-T.re i x))] with w hw using hx w hw
theorem freeze_hol
    (hr : ∀ᶠ v in T.halo ord i e, ∀ w, L.Balanced bg w → lowerPoint i w = v.2 → F w = G v.2)
    (hh : ∀ᶠ v in T.halo ord i e, AnalyticAt ℂ G v.2 ∧ ‖G v.2‖ ≤ Real.exp (M*(1+T.re i v.1))) (N : ℕ) :
    ∃ r > 0, ∃ C, ∀ᶠ x in T.points 0 (T.active i e), L.FrozenAt bg i F (.holo G) N r C (T.point ord x) := by
  refine ⟨1,one_pos,|(N:ℝ)+1|+N*(N+1+1)+M,?_⟩
  filter_upwards [T.halo_nhds hr,T.halo_bound (R := fun x => Real.exp (M*(1+T.re i x))) hh,
    ((T.re_large i 0).eventually_ge_atTop 0).filter_mono (T.active_zone i e 0)] with x hr hb hp
  have ha := hb.hol _ (mem_closedBall_self (Real.exp_pos _).le)
  refine ⟨hr,ha.restrictScalars.contDiffAt,ha,rfl,?_,?_⟩
  · exact hb.exp_sum (M := M) (X := 1+T.re i x) zero_le_one (by linarith) (Real.exp_le_exp.mpr (by linarith)) N
  change L.JetDamped _ _ _ (jetSize N (G-G) _)
  rw [sub_self]
  simpa [jetSize] using JetDamped.zero (L := L) (i := i) (z := T.point ord x) (r := 1)
end Moving
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Freeze.Hol
section -- module Hilbert16.Transfer.Freeze.Cutoff
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer AnalyticSeries
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {ord : β × ℂ → Y} {i j : Fin (n+1)} {s : Option (Fin (n+1))} {e D K δ C : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {V : Point n Y → ℝ} {W : ℕ → Point n Y → ℂ}
public def RowFormula.gated (j : Fin (n+1)) (s : Option (Fin (n+1))) (δ : ℝ)
    (V : Point n Y → ℝ) (W : ℕ → Point n Y → ℂ) : RowFormula n Y :=
  ⟨Gevrey.realize V W,fun z => Gevrey.freeze (δ * compensated j s z) W⟩
variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
theorem Moving.freeze_cutoff (hj : L.dep j) (ho : i < j) (hl : L.child j ≤ i) (hs : ∀ k ∈ s,k ≤ i)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hk : K*δ ≤ 1/4) (hC : 0 ≤ C)
    (hr : ∀ᶠ v in T.halo ord i e,∀ w,L.Balanced bg w → lowerPoint i w = v.2 → F w = Gevrey.realize V W v.2)
    (he : ∀ᶠ x in T.points 0 (T.active i e),V (lowerPoint i (T.point ord x)) = δ * compensated j s (T.point ord x))
    (hw : ∀ᶠ v in T.halo ord i e,∀ k < Gevrey.upper δ (compensated j s (T.point ord v.1)),
      AnalyticAt ℂ (W k) v.2 ∧ ‖W k v.2‖ ≤ Gevrey.major C (K/compensated j s (T.point ord v.1)) k)
    (N : ℕ) (hv : ∀ᶠ x in T.points 0 (T.active i e),ContDiffAt ℝ N V (lowerPoint i (T.point ord x)) ∧
      ∀ k,1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k V (lowerPoint i (T.point ord x))‖ ≤ Real.exp (D*(1+T.re i x))) :
    ∃ r > 0,∃ E,∀ᶠ x in T.points 0 (T.active i e),L.FrozenAt bg i F (.gated j s δ V W) N r E (T.point ord x) := by
  obtain ⟨b,hb,hh⟩ := Gevrey.freeze_jet N
  let M := max D ((N:ℝ)*(N+1+1))
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_right _ _)
  let E := |b| + (N+1)*M + |C|
  refine ⟨δ/16,by positivity,E,?_⟩
  have h1 := (T.compensation ord i 0 hδ 8).filter_mono (T.active_zone i e 0)
  have h2 := (T.compensation ord i 0 (show 0 < δ/16 by positivity) E).filter_mono (T.active_zone i e 0)
  filter_upwards [h1,h2,T.halo_nhds hr,he,(T.halo_iff _ _ _).mp hw,hv] with x h1 h2 hr he hw hv
  let z := T.point ord x
  let y := lowerPoint i z
  let X := compensated j s z
  let u := 1+T.re i x
  have hu : 1 ≤ u := le_add_of_nonneg_right h1.nonneg
  have hu' : 0 ≤ u := zero_le_one.trans hu
  have O : Gevrey.Order K δ X := ⟨hδ,hK,hk,(le_mul_of_one_le_right (by norm_num) hu).trans
    (h1.dominates j s hj ho hl hs).2⟩
  have hW (k) (hk : k < Gevrey.upper δ X) : Bound (W k) y (Real.exp (-T.re i x)) (Gevrey.major C (K/X) k) :=
    ⟨fun v h => (hw v h k hk).1,fun v h => (hw v h k hk).2⟩
  have ha k hk := (hW k hk).hol _ (mem_closedBall_self (Real.exp_pos _).le)
  have hc k (hk : k < Gevrey.upper δ X) : ContDiffAt ℝ N (W k) y := (ha k hk).restrictScalars.contDiffAt
  let H := Real.exp (M*u)
  have hH : 1 ≤ H := Real.one_le_exp (mul_nonneg hM hu')
  have hR : Real.exp (-(1*u)) ≤ Real.exp (-T.re i x) := Real.exp_le_exp.mpr (by unfold u; linarith)
  have hJ := hh O he hC hv.1 hH (fun k h h' => (hv.2 k h h').trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hu'))) hc
    (fun k hk a h => ((hW k hk).exp_jet zero_le_one hu hR h).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hu'))
      ((hW k hk).nonneg (Real.exp_pos _).le)))
  have hG : b*H^(N+1)*C ≤ Real.exp (E*u) := by
    unfold E H
    rw [add_mul,add_mul _ _ u,Real.exp_add,Real.exp_add,mul_assoc ((N:ℝ)+1),← Nat.cast_add_one,Real.exp_nat_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Gevrey.constant_exp b hu) (by positivity))
      (Gevrey.constant_exp C hu) hC (by positivity)
  refine ⟨hr,Gevrey.smooth hv.1 (he.trans_lt O.right) hc,Gevrey.freeze_hol O.right.le ha,?_,hJ.1.trans hG,?_⟩
  · change Gevrey.realize V W y = Gevrey.freeze (δ*X) W y
    rw [← he]; rfl
  change L.JetDamped i z _ (Gevrey.jetSum N (Gevrey.realize V W-Gevrey.freeze (δ*X) W) y)
  rw [← he]
  refine .cutoff j s hj ho hl hs (hJ.2.trans ((mul_le_mul_of_nonneg_right hG (Real.exp_pos _).le).trans ?_))
  rw [← Real.exp_add,Real.exp_le_exp]
  have hh : E*u ≤ δ/16*X := (h2.dominates j s hj ho hl hs).2
  change E*u + -(δ/8)*X ≤ -(δ/16)*X
  linarith
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Freeze.Cutoff
end
namespace H16_SM
open scoped Classical Topology
public def m9 : Prop := type_of% @Hilbert16.Flags.Layout.Moving.freeze_cutoff
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m9
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → H16_SM.m8 → H16_SM.m9 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 a7 a8 => h2 hc a1 a2 a5 a6 a7 a8 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
