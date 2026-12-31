import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[6] wrapped on R_A. -/
section
variable [_ca : H16CutA]
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Defects.Rate
private theorem mono : ∀ {S : Set Real} (g : Defects.Rate S),Convex Real S → MonotoneOn (val g) S := @H16CutA.t11 _ca
end Hilbert16.Defects.Rate
namespace Hilbert16.Elimination
private theorem axial_analytic : ∀ {E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : E → Real} {b : E},AnalyticAt Real f b → ∀ (k : Nat) (v : E),AnalyticAt Real (axial f k v) b := @H16CutA.t139 _ca
private theorem axial_deriv : ∀ {E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : E → Real} {b : E},AnalyticAt Real f b → ∀ (k : Nat) (v : E),HasDerivAt (fun (t : Real) => axial f k v (HAdd.hAdd b (HSMul.hSMul t v))) (axial f (HAdd.hAdd k (1 : Nat)) v b) (0 : Real) := @H16CutA.t140 _ca
@[simp] private theorem axial_zero : ∀ {E : Type} [inst : AddCommGroup E] [inst_1 : Module Real E] (f : E → Real) (v b : E),Eq (axial f (0 : Nat) v b) (f b) := @H16CutA.t141 _ca
end Hilbert16.Elimination
namespace Hilbert16.Elimination.Box
private theorem ordinary_near : ∀ {B : Elimination.Box} {p : Prod (X B) (Y B) → Prop},Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (ranges B) → Filter.Eventually (fun (y : Y B) => Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (SProd.sprod (free B) (nhds y))) (nhds (b B)) := @H16CutA.t49 _ca
private theorem ranges_le_nearby : ∀ (B : Elimination.Box),LE.le (ranges B) (nearby B) := @H16CutA.t50 _ca
end Hilbert16.Elimination.Box
namespace Hilbert16.Elimination.Scales
private theorem analytic_restrict : ∀ {B : Elimination.Box} {I : Type} [inst : Fintype I] {J : Type} [inst_1 : Fintype J] (e : I → J),AnalyticAt Real (restrict e) (Prod.mk (Elimination.Box.b B) ((0 : J → Real))) := @H16CutA.t127 _ca
private theorem normalize_generated : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) {P : Type} {I : Type} [inst : Fintype P] (A : Flags.Generated.Generators n P I) (F : P → Flags.Generated.Space (Elimination.Box.Y B) I Real → Real) (a : Flags.Exponent n),Eq (normalize D a (generated D A F)) fun (q : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => HMul.hMul (DFunLike.coe (character D) (DFunLike.coe Multiplicative.ofAdd (Neg.neg a)) q) (Flags.Generated.Generators.read A (character D) F (Prod.snd q) q) := @H16CutA.t131 _ca
private theorem regular_comp : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) {I : Type} [inst : Fintype I] {s : I → Flags.Exponent n},(∀ (i : I),LT.lt (0 : Flags.Exponent n) (s i)) → ∀ {f : Flags.Generated.Space (Elimination.Box.Y B) I Real → Real},AnalyticAt Real f (Prod.mk (Elimination.Box.b B) ((0 : I → Real))) → Regular D (comp f (args D s)) := @H16CutA.t132 _ca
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
private theorem normalize : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f : Elimination.Box.Scalar B},Elimination.Scales.Regular D f → ∀ (a : Flags.Exponent n),Elimination.Scales.Regular D (Elimination.Scales.normalize D a f) := @H16CutA.t123 _ca
private theorem smul : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f : Elimination.Box.Scalar B},Elimination.Scales.Regular D f → ∀ (c : Real),Elimination.Scales.Regular D (HSMul.hSMul c f) := @H16CutA.t124 _ca
private theorem sub : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f g : Elimination.Box.Scalar B},Elimination.Scales.Regular D f → Elimination.Scales.Regular D g → Elimination.Scales.Regular D (HSub.hSub f g) := @H16CutA.t125 _ca
private theorem sum : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {J : Type} {F : J → Elimination.Box.Scalar B} (s : Finset J),(∀ (i : J),Membership.mem s i → Elimination.Scales.Regular D (F i)) → Elimination.Scales.Regular D (Finset.sum s fun (i : J) => F i) := @H16CutA.t126 _ca
end Hilbert16.Elimination.Scales.Regular
namespace Hilbert16.Expansion.Decays
private theorem tendsto : ∀ {X : Type} {l : Filter X} {V : X → Real} {f : X → Complex},Expansion.Decays l V f → Filter.Tendsto V l Filter.atTop → Filter.Tendsto f l (nhds (0 : Complex)) := @H16CutA.t156 _ca
end Hilbert16.Expansion.Decays
namespace Hilbert16.Flags.Exponent
private theorem cons_add : ∀ {n : Nat} (a b : Real) (x y : Flags.Exponent n),Eq (cons (HAdd.hAdd a b) (HAdd.hAdd x y)) (HAdd.hAdd (cons a x) (cons b y)) := @H16CutA.t164 _ca
end Hilbert16.Flags.Exponent
namespace Hilbert16.Flags.Frame
private theorem extend_heights : ∀ {α : Type} {f : Flags.Frame α} (a : Nat → α) (x : α → Real),Valid f (Filter.map a Filter.atTop) → Saturated f (Filter.map a Filter.atTop) → HeightOrder f (Filter.map a Filter.atTop) → Exists fun (σ : Nat → Nat) => Exists fun (g : Flags.Frame α) => And (StrictMono σ) (And (Extends f g x) (have l := Filter.map (comp a σ) Filter.atTop; And (Valid g l) (And (Saturated g l) (Decided g l)))) := @H16CutA.t175 _ca
end Hilbert16.Flags.Frame
namespace Hilbert16.Flags.Frame.Valid
private theorem layout : ∀ {α : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α},Flags.Frame.Valid f l → Flags.Frame.Saturated f l → Flags.Frame.Decided f l → Finset.Nonempty (Flags.Frame.scales f) → Exists fun (n : Nat) => Nonempty (Flags.Layout f l n) := @H16CutA.t174 _ca
end Hilbert16.Flags.Frame.Valid
namespace Hilbert16.Flags.Generated
private theorem exists_expansion : ∀ {K : Type} {E : Type} {P : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [Fintype P] [inst_4 : Fintype I] [DecidableEq I] {b : E} {F : P → Space E I K → K},(∀ (p : P),AnalyticAt K (F p) (Prod.mk (b) ((0 : I → K)))) → Nonempty (Expansion b F) := @H16CutA.t189 _ca
private theorem sum_basis : ∀ {K : Type} {E : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype I] [inst_4 : DecidableEq I] (u : I → K),Eq (Finset.sum Finset.univ fun (i : I) => HSMul.hSMul (u i) (basisTerm i)) (Prod.mk ((0 : E)) (u)) := @H16CutA.t193 _ca
end Hilbert16.Flags.Generated
namespace Hilbert16.Flags.Generated.Expansion
private theorem scaled_limit : ∀ {K : Type} {E : Type} {P : Type} {I : Type} {α : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype P] [inst_4 : Fintype I] {n : Nat} {b : E} {F : P → Flags.Generated.Space E I K → K} (T : Flags.Generated.Expansion b F) (A : Flags.Generated.Generators n P I) (χ : MonoidHom (Multiplicative (Flags.Exponent n)) (α → K)) [NormedSpace Real E] {l : Filter α} {a : Flags.Exponent n} {ord : α → E} {y : E},(∀ (e : Flags.Exponent n),LT.lt (0 : Flags.Exponent n) e → Filter.Tendsto (DFunLike.coe χ (DFunLike.coe Multiplicative.ofAdd e)) l (nhds (0 : K))) → Membership.mem (Metric.ball b (radius T)) y → Filter.Tendsto ord l (nhds y) → (∀ (e : Flags.Exponent n),LT.lt e a → Eq (Flags.Series.coeff (array T A) e) (0 : Flags.AnalyticGerm K K b)) → Filter.Tendsto (fun (t : α) => HMul.hMul (DFunLike.coe χ (DFunLike.coe Multiplicative.ofAdd (Neg.neg a)) t) (Flags.Generated.Generators.read A χ F (ord t) t)) l (nhds (coeff T A a y)) := @H16CutA.t178 _ca
end Hilbert16.Flags.Generated.Expansion
namespace Hilbert16.Flags.Layout
private theorem exists_fixed : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n),Exists fun (M : Real) => Fixed L M := @H16CutA.t336 _ca
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Fixed
private theorem pos : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {M : Real} {L : Flags.Layout f l n},Flags.Layout.Fixed L M → LT.lt (0 : Real) M := @H16CutA.t222 _ca
end Hilbert16.Flags.Layout.Fixed
namespace Hilbert16.Gluing
private theorem dbar_add : ∀ {f g : Complex → Complex} {z : Complex},DifferentiableAt Real f z → DifferentiableAt Real g z → Eq (CauchyGreen.dbar (fun (v : Complex) => HAdd.hAdd (f v) (g v)) z) (HAdd.hAdd (CauchyGreen.dbar f z) (CauchyGreen.dbar g z)) := @H16CutA.t430 _ca
end Hilbert16.Gluing
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
section -- module Hilbert16.Flags.SliceArray
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Transfer
open Flags Exponent
variable {n q : ℕ} {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {ξ : X → Y} {J : Set X} {b : X}
theorem Read.analytic_slice (hs : AnalyticOnNhd ℝ ξ J) {f : Y → ℂ} (hf : AnalyticOnNhd ℂ f (ξ '' J)) :
    AnalyticOnNhd ℝ (f ∘ ξ) J :=
  fun _ hx => ((hf _ (mem_image_of_mem _ hx)).restrictScalars (𝕜 := ℝ)).comp (hs _ hx)
public def Read.slice (h : AnalyticOnNhd ℝ ξ J) (hb : b ∈ J) :
    Read (ξ '' J) (AnalyticGerm ℝ ℂ b) where
  map f := if ha : AnalyticAt ℝ (f ∘ ξ) b then AnalyticGerm.of (f ∘ ξ) ha else 0
  zero := by rw [dif_pos (show AnalyticAt ℝ ((0 : Y → ℂ) ∘ ξ) b from analyticAt_const)]; rfl
  add hf hg := by
    rw [dif_pos (Read.analytic_slice h hf b hb),dif_pos (Read.analytic_slice h hg b hb),
      dif_pos (Read.analytic_slice h (hf.add hg) b hb)]
    rfl
  mul hf hg := by
    rename_i f g
    have hm : AnalyticOnNhd ℂ (f*g) (ξ '' J) := hf.mul hg
    rw [dif_pos (Read.analytic_slice h hf b hb),dif_pos (Read.analytic_slice h hg b hb),
      dif_pos (Read.analytic_slice h hm b hb)]
    rfl
lemma Read.slice_eq (h : AnalyticOnNhd ℝ ξ J) (hb : b ∈ J) {f : Y → ℂ}
    (hf : AnalyticOnNhd ℂ f (ξ '' J)) :
    (Read.slice h hb).map f = AnalyticGerm.of (f ∘ ξ) (Read.analytic_slice h hf _ hb) :=
  dif_pos _
lemma Read.slice_eq_zero (h : AnalyticOnNhd ℝ ξ J) (ho : IsOpen J) (hc : IsPreconnected J)
    (hb : b ∈ J) {f : Y → ℂ} (hf : AnalyticOnNhd ℂ f (ξ '' J)) :
    (Read.slice h hb).map f = 0 ↔ EqOn f 0 (ξ '' J) := by
  rw [Read.slice_eq h hb hf,AnalyticGerm.of_eq_zero]
  constructor
  · rintro he _ ⟨x,hx,rfl⟩
    exact (Read.analytic_slice h hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hb he hx
  exact fun he => (ho.eventually_mem hb).mono fun _ hx => he (mem_image_of_mem _ hx)
namespace Tree
variable {D : Tree n Y q} {O : Set Y} {v : Exponent q} {F : Y → ℂ} {d : ℕ}
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma First.at_order (h : First O D v F d) : D.array v.toList = F := by
  induction h with
  | pair => rfl
  | step _ _ ih => rw [toList_cons]; exact ih
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma First.agrees (h : First O D v F d) : EqOn (D.sideArray false v.toList) (D.array v.toList) O := by
  induction h with
  | pair _ he => exact he
  | step _ _ ih => rw [toList_cons]; exact ih
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma First.before_both (σ : Bool) (h : First O D v F d) : ∀ t < v, EqOn (D.sideArray σ t.toList) 0 O := by
  induction h with
  | pair =>
    intro t ht
    exact (ht.ne (Subsingleton.elim _ _)).elim
  | step he _ ih =>
    intro t ht
    rw [toList_succ]
    rw [Exponent.lt_iff,head_cons,tail_cons] at ht
    rcases ht with ht|⟨ht,hv⟩
    · exact fun _ hy => he _ ht _ _ hy σ
    rw [ht]
    exact ih _ hv
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma First.before (h : First O D v F d) : ∀ t < v, EqOn (D.array t.toList) 0 O :=
  h.before_both true
theorem formal_slice_zero (hd : D.Legal (ξ '' J)) (h : AnalyticOnNhd ℝ ξ J) (ho : IsOpen J)
    (hc : IsPreconnected J) (hb : b ∈ J)
    (he : ∀ v F d, Lead (ξ '' J) D v F d → (∀ σ,AnalyticOnNhd ℂ (F σ) (ξ '' J)) →
      EqOn (F false) (F true) (ξ '' J)) :
    D.formal (Read.slice h hb) = 0 ↔ D.Null (ξ '' J) := by
  rw [← Series.array_eq_zero_iff]
  constructor
  · intro hz
    by_contra hn
    obtain ⟨v,F,d,hf,ha,y,hy,hne⟩ := hd.first hn he
    have hh := hz v.toList
    rw [formal_array _ hd,hf.at_order,Read.slice_eq_zero h ho hc hb ha] at hh
    exact hne (hh hy)
  intro hn w
  rw [formal_array _ hd,Read.slice_eq_zero h ho hc hb (hd.analytic_array w)]
  exact fun _ hy => hn w _ hy true
end Tree
end Hilbert16.Transfer
end
end -- module Hilbert16.Flags.SliceArray
section -- module Hilbert16.Flags.SliceOrder
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
open Flags Layout Transfer
theorem Scales.First.not_zero {B : Box} {n : ℕ} {D : Scales B n} {g : B.Scalar}
    (P : D.First g) : ¬ g =ᶠ[B.ranges] 0 := by
  intro hz
  apply P.nonzero
  have : B.free.NeBot := B.hx.neBot
  filter_upwards [P.limit,Box.ordinary_near hz] with y ht hz
  have he : Tendsto (D.normalize P.order g) (B.free ×ˢ 𝓝 y) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz] with w hw
    simp [Scales.normalize,hw]
  exact tendsto_nhds_unique ht he
namespace Flagged
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} {C : Flagged x}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ} {J : Set C.box.Y}
  {D : Tree C.n Y (C.n+1)} {g : C.box.Scalar} (h : C.Reading ξ bg J D g)
public def Reading.series : Series (C.n+1) (AnalyticGerm ℝ ℂ C.box.b) :=
  D.formal (Read.slice h.analytic h.mem)
theorem Reading.series_zero : h.series = 0 ↔ D.Null (ξ '' J) :=
  Tree.formal_slice_zero h.tree.legal h.analytic h.isOpen h.conn h.mem h.diagonal
theorem Reading.series_zero_iff : h.series = 0 ↔ g =ᶠ[C.box.ranges] 0 := by
  rw [h.series_zero]
  refine ⟨fun hn => h.identical hn h.mem,fun hz => ?_⟩
  by_contra hn
  exact (h.first_of_nonnull hn).some.not_zero hz
theorem Reading.local_identity_iff (hv : ∀ᶠ w in C.box.nearby, D.root (C.pointAt ξ w) = g w) :
    h.series = 0 ↔ g =ᶠ[C.box.nearby] 0 := by
  refine ⟨fun hh => ?_,fun he => h.series_zero_iff.mpr (he.filter_mono C.box.ranges_le_nearby)⟩
  filter_upwards [h.null_near (h.series_zero.mp hh) h.mem,hv] with w hw he
  exact Complex.ofReal_eq_zero.mp (he.symm.trans hw)
theorem Reading.series_first (hn : h.series ≠ 0) :
    ∃ P : C.weights.First g, IsLeast {e | h.series.coeff e ≠ 0} P.order ∧
      h.series.coeff P.order = AnalyticGerm.of (fun y => (P.coeff y : ℂ))
        ((Complex.ofRealCLM.analyticAt _).comp P.analytic) := by
  obtain ⟨v,f,d,hf,ha,y,hy,hne⟩ := h.tree.legal.first (mt h.series_zero.mpr hn) h.diagonal
  let a := fun y => (f (ξ y)).re
  have hh : AnalyticOnNhd ℝ a J := fun y hy =>
    (Complex.reCLM.analyticAt _).comp (Read.analytic_slice h.analytic ha y hy)
  have ht y (hy : y ∈ J) := h.normalized hf hy (ha _ (mem_image_of_mem _ hy)).continuousAt
  have hb : ¬ a =ᶠ[𝓝 C.box.b] 0 := by
    intro hz
    obtain ⟨z,hz',rfl⟩ := hy
    have he := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero h.conn h.mem hz hz'
    exact hne (Complex.ext he (ht _ hz').1)
  let P : C.weights.First g := ⟨v,a,hh _ h.mem,hb,(h.isOpen.eventually_mem h.mem).mono fun _ hy => (ht _ hy).2⟩
  have he : h.series.coeff v = (Read.slice h.analytic h.mem).map f := by
    rw [Reading.series,Tree.formal_coeff _ h.tree.legal,hf.at_order]
  refine ⟨P,⟨?_,?_⟩,?_⟩
  · intro hz
    have hz' := (Read.slice_eq_zero h.analytic h.isOpen h.conn h.mem ha).mp (he.symm.trans hz)
    exact hne (hz' hy)
  · intro t hne
    by_contra! hl
    apply hne
    rw [Reading.series,Tree.formal_coeff _ h.tree.legal]
    exact (Read.slice_eq_zero h.analytic h.isOpen h.conn h.mem (h.tree.legal.analytic_array _)).mpr (hf.before t hl)
  refine he.trans ?_
  rw [Read.slice_eq h.analytic h.mem ha]
  refine (AnalyticGerm.of_eq (Read.analytic_slice h.analytic ha _ h.mem)
    ((Complex.ofRealCLM.analyticAt _).comp P.analytic)).mpr ?_
  filter_upwards [h.isOpen.eventually_mem h.mem] with z hz
  exact Complex.ext rfl (ht _ hz).1
end Flagged
end Hilbert16.Elimination
end
end -- module Hilbert16.Flags.SliceOrder
section -- module Hilbert16.Flags.Atom
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open Flags Flags.Layout Generated Exponent
variable {n q : ℕ} {Y : Type}
public def atomFn (h : q ≤ n+1) (e : Exponent q) (f : Y → ℂ) (x : Point n Y) :=
  character (fun j (x : Point n Y) => x.1 (down h j)) (.ofAdd e) x * f x.2
public def atom : {q : ℕ} → (q ≤ n+1) → Exponent q → (Y → ℂ) → Tree n Y q
  | 0,_,_,f => .tip f
  | _+1,h,e,f => (Index.single (head e)).node (fun _ => atom ((Nat.le_succ _).trans h) (tail e) f)
      (atomFn h e f)
lemma atom_root (h : q ≤ n+1) (e : Exponent q) (f : Y → ℂ) : (atom h e f).root = atomFn h e f := by
  cases q with
  | zero => rw [Subsingleton.elim e 0]; funext x; simp [atomFn,atom,root]
  | succ q => rfl
lemma atom_next (h : q+1 ≤ n+1) (e : Exponent (q+1)) (f : Y → ℂ) (t : ℝ) :
    (atom h e f).next t = if t = head e then atom ((Nat.le_succ _).trans h) (tail e) f else 0 := by
  simp [atom,Index.node,next,Index.next,Index.single]
lemma atom_array (h : q ≤ n+1) (e t : Exponent q) (f : Y → ℂ) :
    (atom h e f).array t.toList = if t = e then f else 0 := by
  induction q with
  | zero => rw [if_pos (Subsingleton.elim _ _)]; rfl
  | succ q ih =>
    rw [toList_succ,array_next,atom_next]
    by_cases ht : head t = head e
    · rw [if_pos ht,ih]
      by_cases hv : tail t = tail e
      · simp [show t = e by rw [← cons_head_tail t,ht,hv,cons_head_tail]]
      · simp [hv,show t ≠ e from fun he => hv (congrArg tail he)]
    simp [ht,show t ≠ e from fun he => ht (congrArg head he)]
lemma atom_sideArray (σ : Bool) (h : q ≤ n+1) (e t : Exponent q) (f : Y → ℂ) :
    (atom h e f).sideArray σ t.toList = if t = e then f else 0 := by
  induction q with
  | zero => rw [if_pos (Subsingleton.elim _ _)]; rfl
  | succ q ih =>
    rw [toList_succ,sideArray_next,atom_next]
    by_cases ht : head t = head e
    · rw [if_pos ht,ih]
      by_cases hv : tail t = tail e
      · simp [show t = e by rw [← cons_head_tail t,ht,hv,cons_head_tail]]
      · simp [hv,show t ≠ e from fun he => hv (congrArg tail he)]
    simp [ht,show t ≠ e from fun he => ht (congrArg head he)]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {f : Y → ℂ}
theorem legal_atom (h : q ≤ n+1) (e : Exponent q) (hf : AnalyticOnNhd ℂ f J) :
    (atom h e f).Legal J := by
  induction q with
  | zero => exact fun _ => hf
  | succ q ih => exact Index.node_legal _ _ (fun _ => ih _ _)
theorem formal_atom {R : Type} [CommRing R] (φ : Read J R) (h : q ≤ n+1) (e : Exponent q)
    (hf : AnalyticOnNhd ℂ f J) : (atom h e f).formal φ = Series.single e (φ.map f) := by
  refine Series.ext fun t => ?_
  rw [formal_coeff φ (legal_atom _ _ hf),atom_array,Series.coeff_single]
  split <;> first | rfl | exact φ.zero
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout
open Generated Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {ord : β × ℂ → Y} {g : Y → ℂ}
namespace Moving
variable (T : L.Moving m A B U p drift)
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma atom_eval (h : q ≤ n+1) (e : Exponent q) :
    T.eval ord (Tree.atom h e g).root = character (T.stack h) (.ofAdd e) * (g ∘ ord) := by
  rw [Tree.atom_root]; rfl
theorem fits_atom (T : L.Moving m A B U p) [m.NeBot] (h : q ≤ n+1) (e : Exponent q) (hA : 0 < A)
    (ho : T.OnBand ord K 0) (hg : AnalyticOnNhd ℂ g K) : T.Fits ord (Tree.atom h e g) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    have hv := ho.higher (Fin.zero_le (top h))
    obtain ⟨C,hC⟩ := ho.compact.exists_bound_of_continuousOn hg.continuousOn
    have hr : T.Regular (top h) 0 (T.zone (top h)) (g ∘ ord) := by
      refine .of_hol ?_ (.bounded (hv.mem.mono fun x hx => hC _ hx))
      filter_upwards [hv.mem,hv.hol] with x hx ha
      exact (hg _ hx).comp_of_eq ha rfl
    have hr' := (T.character_regular h hA e 0).mul hr
    refine T.fits_single (hq := h) (V := Tree.atomFn h e g) ho Subset.rfl
      (Tree.legal_atom _ (Exponent.tail e) hg) (ih _ _) hr' (Exponent.head e) ?_
    rw [T.atom_eval]
    change character (T.stack h) (.ofAdd e) * (g ∘ ord) = _
    rw [split_character _ e,T.first_character,remaining_character,T.stack_tail,mul_assoc]
end Moving
theorem certified_atom (h : q ≤ n+1) (e : Exponent q) (hg : AnalyticOnNhd ℂ g J) :
    L.Certified bg J (Tree.atom h e g) h := by
  refine ⟨Tree.legal_atom _ _ hg,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
  intro β m _ B U p T ord K hi
  exact T.fits_atom h e hA hi.band (hg.mono hi.subset)
theorem holo_atom (e : Exponent (n+1)) (hg : AnalyticOnNhd ℂ g J) :
    L.HoloAll A bg J (Tree.atom le_rfl e g).root := by
  intro β m _ B U p T ord K hi
  rw [T.atom_eval]
  have hv := hi.band.higher (Fin.zero_le (Fin.last n))
  filter_upwards [hv.mem,hv.hol,T.character_hol le_rfl e 0] with x hx ha hc
  exact hc.mul ((hg _ (hi.subset hx)).comp_of_eq ha rfl)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Atom
section -- module Hilbert16.Flags.RestrictTree
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open Flags
variable {n q : ℕ} {Y : Type} (D E : Tree n Y q)
public def plus := sum Finset.univ fun i : Bool => if i then D else E
@[simp] lemma plus_root : (D.plus E).root = D.root + E.root := by
  simp [plus,sum_root]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y} {D E}
lemma Legal.restrict (h : D.Legal J) (hk : K ⊆ J) : D.Legal K := by
  induction D with
  | pair => exact fun σ _ hx => h σ _ (hk hx)
  | step V S H ih => exact ⟨h.1,fun t => ih _ (h.2 t)⟩
theorem formal_plus {R : Type} [CommRing R] (φ : Read J R) (hd : D.Legal J) (he : E.Legal J) :
    (D.plus E).formal φ = D.formal φ + E.formal φ := by
  unfold plus
  rw [formal_sum φ _ (by intro i _; cases i <;> assumption)]
  simp
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K W : Set Y} {h : q ≤ n+1} {D E : Tree n Y q}
  {F G : Point n Y → ℂ}
lemma Moving.Inputs.mono {T : L.Moving m A B U p} {ord : β × ℂ → Y}
    (hi : T.Inputs bg K W ord) (hk : K ⊆ J) : T.Inputs bg J W ord :=
  ⟨hi.subset.trans hk,hi.band,hi.background,hi.control⟩
theorem Certified.restrict (hf : L.Certified bg J D h) (hk : K ⊆ J) : L.Certified bg K D h := by
  refine ⟨hf.legal.restrict hk,?_⟩
  filter_upwards [hf.fits] with A hf
  intro β m _ B U p T ord W hi
  exact hf T (hi.mono hk)
theorem HoloAll.restrict (hf : L.HoloAll A bg J F) (hk : K ⊆ J) : L.HoloAll A bg K F := by
  intro β m _ B U p T ord W hi
  exact hf T (hi.mono hk)
theorem Certified.sum {I : Type} (s : Finset I) {D : I → Tree n Y q}
    (hf : ∀ i ∈ s, L.Certified bg J (D i) h) : L.Certified bg J (Tree.sum s D) h := by
  have hl := fun i hi => (hf i hi).legal
  refine ⟨Tree.legal_sum _ hl,?_⟩
  filter_upwards [(eventually_all_finset s).mpr (fun i hi => (hf i hi).fits)] with A hf
  intro β m _ B U p T ord W hi
  exact T.fits_sum s hl (fun i hj => hf i hj T hi)
theorem Certified.plus (hd : L.Certified bg J D h) (he : L.Certified bg J E h) :
    L.Certified bg J (D.plus E) h :=
  Certified.sum _ (by intro i _; cases i <;> assumption)
theorem HoloAll.add (hf : L.HoloAll A bg J F) (hg : L.HoloAll A bg J G) : L.HoloAll A bg J (F+G) := by
  intro β m _ B U p T ord W hi
  filter_upwards [hf T hi,hg T hi] with x hf hg using hf.add hg
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.RestrictTree
section -- module Hilbert16.Flags.ClearedPrefix
noncomputable section
open Function Set Topology
namespace Hilbert16.Transfer.Tree
open Flags Exponent
variable {n q : ℕ} {Y : Type} {J : Set Y} {D : Tree n Y q} {v : Exponent q}
public structure Cleared (J : Set Y) (D : Tree n Y q) (v : Exponent q) : Prop where
  earlier : ∀ σ t, t < v → EqOn (D.sideArray σ t.toList) 0 J
  agrees : EqOn (D.sideArray false v.toList) (D.array v.toList) J
lemma null_of_exponents (h : ∀ σ (t : Exponent q), EqOn (D.sideArray σ t.toList) 0 J) : D.Null J := by
  intro w y hy σ
  by_cases hw : w.length = q
  · obtain ⟨t,rfl⟩ := exists_toList hw
    exact h σ t hy
  rw [sideArray_wrong σ hw]
  rfl
lemma Null.cleared (h : D.Null J) (v : Exponent q) : D.Cleared J v :=
  ⟨fun σ t _ _ hy => h t.toList _ hy σ,fun _ hy => (h _ _ hy false).trans (h _ _ hy true).symm⟩
lemma First.cleared {g : Y → ℂ} {d : ℕ} (h : First J D v g d) : D.Cleared J v :=
  ⟨fun σ => h.before_both σ,h.agrees⟩
lemma Cleared.mono {K : Set Y} (h : D.Cleared J v) (hk : K ⊆ J) : D.Cleared K v :=
  ⟨fun σ t ht _ hx => h.earlier σ t ht (hk hx),fun _ hx => h.agrees (hk hx)⟩
lemma Cleared.lower {u : Exponent q} (h : D.Cleared J v) (hu : u ≤ v) : D.Cleared J u := by
  rcases hu.eq_or_lt with rfl|hu
  · exact h
  exact ⟨fun σ t ht => h.earlier σ t (ht.trans hu),
    fun _ hx => (h.earlier false _ hu hx).trans (h.earlier true _ hu hx).symm⟩
lemma Cleared.below {D : Tree n Y (q+1)} {v : Exponent (q+1)}
    (h : Cleared J D v) {s : ℝ} (hs : s < head v) : (D.next s).Null J := by
  apply null_of_exponents
  intro σ t
  rw [← sideArray_next,← toList_cons]
  exact h.earlier σ _ (by rw [Exponent.lt_iff,head_cons]; exact .inl hs)
lemma Cleared.next {D : Tree n Y (q+1)} {v : Exponent (q+1)}
    (h : Cleared J D v) : Cleared J (D.next (head v)) (tail v) := by
  constructor
  · intro σ t ht
    rw [← sideArray_next,← toList_cons]
    exact h.earlier σ _ (by rw [Exponent.lt_iff,head_cons,tail_cons]; exact .inr ⟨rfl,ht⟩)
  have he := h.agrees
  rwa [toList_succ,sideArray_next,array_next] at he
theorem Cleared.first (h : Cleared J D v) : ∃ d, First J D v (D.array v.toList) d := by
  induction D with
  | pair F =>
    rw [Subsingleton.elim v 0]
    exact ⟨0,.pair _ h.agrees⟩
  | step F S W ih =>
    obtain ⟨d,hd⟩ := ih (head v) h.next
    rw [toList_succ,array_next]
    refine ⟨3*(budget S (head v)).card+1+d,?_⟩
    nth_rw 1 [← cons_head_tail v]
    exact .step (fun _ ht => h.below ht) hd
@[simp] lemma plus_array (D E : Tree n Y q) (w : List ℝ) :
    (D.plus E).array w = D.array w + E.array w := by simp [plus,sum_array]
@[simp] lemma plus_sideArray (D E : Tree n Y q) (σ : Bool) (w : List ℝ) :
    (D.plus E).sideArray σ w = D.sideArray σ w + E.sideArray σ w := by simp [plus,sum_sideArray]
public def eraseAt (D : Tree n Y q) (h : q ≤ n+1) (v : Exponent q) :=
  D.plus (atom h v (-(D.array v.toList)))
@[simp] lemma eraseAt_coeff (h : q ≤ n+1) : (D.eraseAt h v).array v.toList = 0 := by
  simp [eraseAt,atom_array]
theorem Cleared.erase (hh : Cleared J D v) (h : q ≤ n+1) : Cleared J (D.eraseAt h v) v := by
  constructor
  · intro σ t ht
    simpa [eraseAt,atom_sideArray,ht.ne] using hh.earlier σ t ht
  rw [eraseAt_coeff]
  intro y hy
  simp [eraseAt,atom_sideArray,hh.agrees hy]
theorem Cleared.erased_first (hh : Cleared J D v) (h : q ≤ n+1) : ∃ d, First J (D.eraseAt h v) v 0 d := by
  simpa only [eraseAt_coeff] using (hh.erase h).first
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.ClearedPrefix
section -- module Hilbert16.Flags.CoreLeaf
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {Y : Type} {ord : β × ℂ → Y} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)}
  {w : List ℝ} {hq : q+1 ≤ n+1}
  [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
theorem Match.leaf_uniform {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Y → ℂ} {d : ℕ}
    {μ : Fin (n+1) → ℝ} {c : ℂ}
    (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.Fits ord D hq)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hg : ∀ σ, T.Lateral (g ∘ ord) σ c) (hv : Tree.First J D v g d)
    (hμ : ∀ u, μ (down hq u) = ofLex v u) :
    T.Leaf R μ c c (top hq) w d := by
  induction q generalizing w d with
  | zero =>
    cases hv with
    | @step q V H S s v F e hz hv =>
      obtain ⟨he,rfl⟩ := hv.terminal
      have hs : μ 0 = s := hμ 0
      have hb := hm.budget hl hf hk ho hz
      have hu : ∀ σ, T.Lateral (Moving.child R w s) σ c := by
        intro σ
        rw [hm.child]
        filter_upwards [tiny,hg σ] with ε hε ht
        refine ht.congr' ?_
        exact (ho.mem.filter_mono (inf_le_left.trans (T.collar_zone 0 0 hε))).mono fun x hx => (he (T.point ord x) (hk hx)).symm
      subst s
      exact .terminal _ _ hb (hu _) (hu _)
  | succ q ih =>
    cases hv with
    | @step j V H S s v F e hz hv =>
      have hi : top hq ≠ 0 := by intro h; have h := congrArg Fin.val h; change q+1=0 at h; omega
      have hs : μ (top hq) = s := by simpa [down_zero,Exponent.cons] using hμ 0
      have hu : ∀ u : Fin (q+1), μ (down ((Nat.le_succ _).trans hq) u) = ofLex v u := by
        intro u
        simpa [down_succ,Exponent.cons] using hμ u.succ
      have ha := ih (hm.next s) (hl.2 s) (hf.2.1 s) hv hu
      have hb := hm.budget hl hf hk ho hz
      subst s
      exact .step _ _ _ hi hb _ ha
theorem Fits.leaf_uniform {D : Tree n Y (n+1)} {v : Exponent (n+1)} {g : Y → ℂ} {d : ℕ} {c : ℂ}
    (hf : T.Fits ord D le_rfl) (hl : D.Legal J) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hg : ∀ σ, T.Lateral (g ∘ ord) σ c)
    (hv : Tree.First J D v g d) :
    T.Leaf (T.bands ord J D) (coefficients v) c c (Fin.last n) [] d := by
  refine (T.match_bands D J ord).leaf_uniform hl hf hk ho hg hv ?_
  intro u
  change ofLex v (u.rev.rev) = _
  rw [Fin.rev_rev]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.CoreLeaf
section -- module Hilbert16.Flags.WideCore
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {i : Fin (n+1)} {k d : ℕ} {G : β × ℂ → ℂ} {ε δ : ℝ}
  {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {s t : ℝ} {I : Finset ℝ} {w : List ℝ}
lemma Budget.lower (h : T.Budget R i w t I) (hs : s ∈ I) (hle : s ≤ t) : T.Budget R i w s I :=
  ⟨hs,h.remainder.imp fun _ hu => ⟨hle.trans_lt hu.1,hu.2⟩,h.next,fun hi b hb hu => h.earlier hi b hb (hu.trans_le hle),
    h.bounded,fun hi b hb hu => h.zero hi b hb (hu.trans_le hle)⟩
lemma cores_le (he : ε ∈ Ioc (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) 1) (h : ε ≤ δ) :
    T.points k (T.core i δ) ≤ T.points k (T.core i ε) := by
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _] with x hx
  obtain ⟨hs,hm⟩ := ((T.D x.1).core_iff hd).mp hx.1
  exact ((T.D x.1).core_iff he).mpr ⟨hs,h.trans hm⟩
lemma sector_in_core (hi : i ≠ 0) : T.points k (T.sector i) ≤ T.points k (T.core (prev i) 1) := by
  refine T.points_le le_rfl ?_
  exact (T.here _ _).mono fun x hx => (T.D x.1).core_nested (prev_lt hi) hx.1
variable [m.NeBot] {μ : Fin (n+1) → ℝ} {c c' : ℂ}
lemma Passable.advance_eventually [Driven drift] (hb : T.Passable R i k w G) (hi : i ≠ 0) (ha : T.Budget R i w t I)
    (h : T.Expands R) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), T.Passable R (prev i) (k+3*I.card+1) (w ++ [t])
      (T.patch i ε (weight (T.Z i) t * G) (child R w t)) := by
  have hh := hb.later (show k ≤ k+3*I.card by omega)
  obtain ⟨hv,hF⟩ := ha.next hi t ha.mem
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/4),hh.isolation (hb.isolate ha h),hF.extend] with ε hε he hf
  have hu := prev_lt hi
  refine ⟨?_,hv,hf hε (hh.normalize (TestPath.full hε) t) he,T.patch_same hu.le (TestPath.full hε)⟩
  have hl := hb.length
  simp only [List.length_append,List.length_singleton,prev]
  change i.val - 1 < i.val at hu
  omega
theorem Leaf.fixed_margin [Driven drift] (hl : T.Leaf R μ c c' i w d) (h : T.Expands R) (hg : T.Passable R i k w G)
    (hd : δ ∈ Ioc (0:ℝ) 1) :
    Tendsto (T.factors μ i * G) (T.points (k+d) (T.core i δ)) (𝓝 c) := by
  cases hl with
  | terminal w I hb hc hc' =>
    let s := k+3*I.card
    have hh := hg.later (show k ≤ s by unfold s; omega)
    have hi := hh.isolation (hg.isolate hb h)
    obtain ⟨ε,hε,hi,h₁,h₂⟩ := ((TestPath.small_parameters hd.1).and (hi.and (hc.and hc'))).exists
    have he : ε ∈ Ioc (0:ℝ) 1 := ⟨hε.1,hε.2.trans hd.2⟩
    have hm := (hh.normalize he (μ 0)).estimate.limit he (T.transfer_edge c he hi 1 h₁)
      (T.transfer_edge c' he hi (-1) h₂)
    rw [T.factors_zero,← Nat.add_assoc]
    exact hm.2.mono_left (cores_le he hd hε.2)
  | step i w I hi hb d ht =>
    obtain ⟨ε,hε,hP⟩ := ((TestPath.small_parameters (half_pos hd.1)).and (hg.advance_eventually hi hb h)).exists
    have he : ε ∈ Ioc (0:ℝ) 1 := ⟨hε.1,by linarith [hε.2,hd.2]⟩
    have hm := (ht.normalized h hP).2
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega,T.factors_next μ hi,mul_assoc]
    refine (hm.mono_left ((T.core_sector _ _ hd).trans (sector_in_core hi))).congr' ?_
    filter_upwards [T.here _ _] with x hx
    obtain ⟨hz,hb⟩ := ((T.D x.1).core_iff hd).mp hx.1
    have hB : T.blend i ε x = 1 :=
      ((T.D x.1).blend_one he hz ((T.back _ _).trans_le hx.2) (by linarith [hε.2,hd.1])).eq_of_nhds
    simp only [Pi.mul_apply,T.patch_inner hB]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.WideCore
section -- module Hilbert16.Flags.Flank
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i : Fin (n+1)} {k j : ℕ} {F G : β × ℂ → ℂ} {δ : ℝ}
public def flank (i : Fin (n+1)) (k : ℕ) : Filter (β × ℂ) where
  sets := {s | ∃ ε > (0:ℝ), ∀ᶠ x in T.points k (T.zone i), (T.D x.1).margin i x.2 < ε → x ∈ s}
  univ_sets := ⟨1,one_pos,Eventually.of_forall fun _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨ε,he,h⟩ hs
    exact ⟨ε,he,h.mono fun _ h hv => hs (h hv)⟩
  inter_sets := by
    rintro _ _ ⟨ε,he,h⟩ ⟨δ,hd,g⟩
    refine ⟨_,lt_min he hd,?_⟩
    filter_upwards [h,g] with x h g hx
    exact ⟨h (hx.trans_le (min_le_left _ _)),g (hx.trans_le (min_le_right _ _))⟩
lemma flank_le (i k) : T.flank i k ≤ T.points k (T.zone i) :=
  fun _ h => ⟨1,one_pos,Eventually.mono h fun _ h _ => h⟩
lemma flank_later (i) (hj : j ≤ k) : T.flank i k ≤ T.flank i j := by
  rintro _ ⟨ε,he,h⟩
  exact ⟨ε,he,h.filter_mono (T.later hj)⟩
lemma flank_out (i k) (hd : δ ∈ Ioc (0:ℝ) 1) : ∀ᶠ x in T.flank i k, x.2 ∉ T.core i δ x.1 :=
  ⟨δ,hd.1,Eventually.of_forall fun x hx hs => hx.not_ge (((T.D x.1).core_iff hd).mp hs).2⟩
lemma flank_patch (i k) (hd : δ ∈ Ioc (0:ℝ) 1) : T.patch i δ G F =ᶠ[T.flank i k] F :=
  (T.flank_out i k hd).mono fun x hx => T.patch_outer ((T.D x.1).blend_zero hd hx).eq_of_nhds
lemma flank_rim [m.NeBot] (hi : i ≠ 0) (k) : T.flank i k ≤ T.points k (T.rim i) := by
  have hl := (T.flank_le i k).trans ((T.sectors k i).trans (T.nested_sector (prev_lt hi) k))
  refine le_inf (hl.trans inf_le_left) (le_principal_iff.mpr ?_)
  filter_upwards [(T.here _ _).filter_mono hl,T.flank_out i k ⟨one_pos,le_rfl⟩] with x hx he
  exact ⟨⟨hx.1,he⟩,hx.2⟩
lemma flank_join {P : β × ℂ → Prop} (hf : ∀ᶠ x in T.flank i k, P x)
    (hc : ∀ δ ∈ Ioc (0:ℝ) 1, ∀ᶠ x in T.points k (T.core i δ), P x) : ∀ᶠ x in T.points k (T.zone i), P x := by
  obtain ⟨ε,he,hf⟩ := hf
  have hd : min ε 1 ∈ Ioc (0:ℝ) 1 := ⟨lt_min he one_pos,min_le_right _ _⟩
  filter_upwards [hf,T.points_on (hc _ hd) _,T.here _ _] with x hf hc hx
  rcases lt_or_ge ((T.D x.1).margin i x.2) ε with h|h
  · exact hf h
  exact hc (((T.D x.1).core_iff hd).mpr ⟨(T.D x.1).zone_sector _ hx.1,(min_le_left _ _).trans h⟩)
lemma flank_ratio (i k) (hd : 0 < δ) : ∀ᶠ x in T.flank i k,T.re i x ≤ δ * T.V i x := by
  refine ⟨δ/2,half_pos hd,?_⟩
  filter_upwards [T.here _ _] with x hx hm
  let D := T.D x.1
  have hs := D.zone_sector _ hx.1
  have hu := (D.strip _ _ hs).amplitude.2
  have hr := D.rate_pos i hs.1
  have he := (Real.exp_pos (L.realPath (T.a x.1) (T.b x.1) i x.2.re)).le
  change L.reScale _ _ _ _ ≤ _ * (Real.exp _ / _)
  rw [← mul_div_assoc,le_div_iff₀ hr]
  unfold TestPath.margin at hm
  linarith only [mul_le_mul_of_nonneg_right hu hr.le,mul_le_mul_of_nonneg_left hm.le he]
lemma flank_decay [m.NeBot] (h : Decays (T.flank i k) (T.V i) G) (t : ℝ) : Expansion.Estimate (T.flank i k) (T.re i) G t := by
  obtain ⟨r,hr,C,h⟩ := h
  have he : 0 < |t|+1 := by positivity
  refine ⟨C,?_⟩
  filter_upwards [h,T.flank_ratio i k (div_pos hr he),((T.re_large i k).eventually_ge_atTop 0).filter_mono (T.flank_le i k)]
    with x hx hv ht
  apply hx.trans
  rw [Real.exp_le_exp,sub_le_sub_iff_left]
  rw [div_mul_eq_mul_div,le_div_iff₀ he] at hv
  linarith [mul_le_mul_of_nonneg_right (le_abs_self t) ht]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Flank
section -- module Hilbert16.Flags.FeedLimit
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open Flags Exponent
variable {n q : ℕ} {Y I : Type}
public def centerValue : {q : ℕ} → Tree n Y q → Y → ℂ
  | 0,D => D.value
  | _+1,D => (D.next 0).centerValue
theorem center_array (D : Tree n Y q) : D.centerValue = D.array (0 : Exponent q).toList := by
  induction q with
  | zero => cases D; rfl
  | succ q ih => rw [← cons_zero,toList_cons,array_next,← ih]; rfl
@[simp] lemma center_zero : (0 : Tree n Y q).centerValue = 0 := by rw [center_array,zero_array]
lemma center_feed (D : I → Tree n Y q) (y : Y) : tipFeed D y = fun i => (D i).centerValue y := by
  induction q with
  | zero => rfl
  | succ q ih => exact ih _
theorem center_operation [Fintype I] [DecidableEq I] (D : I → Tree n Y q)
    (hd : ∀ i, (D i).Clean) (F : (I → ℂ) → ℂ) :
    (operation D hd F).centerValue = F ∘ tipFeed D := by
  induction q with
  | zero => rfl
  | succ q ih => rw [centerValue,operation_center]; exact ih _ _
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) {A B U p : ℝ} {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {S : Set (I → ℂ)} {F : (I → ℂ) → ℂ}
namespace Moving
variable {drift : Option ℝ} {L} (T : L.Moving m A B U p drift)
public def Concentrates (ord : β × ℂ → Y) (K : Set Y) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h =>
    (∀ {k : Filter (β × ℂ)}, k ≤ T.points 0 (T.annulus (top h)) → ∀ y ∈ K, Tendsto ord k (𝓝 y) →
      Tendsto (T.eval ord D.root) k (𝓝 (D.centerValue y))) ∧
    Concentrates ord K (D.next 0) ((Nat.le_succ _).trans h)
variable {ord : β × ℂ → Y} {D : I → Tree n Y q} {h : q ≤ n+1}
omit [NormedSpace ℂ Y] in
lemma concentrates_zero (h : q ≤ n+1) : T.Concentrates ord K 0 h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun _ _ _ _ => ?_,ih _⟩
    rw [Tree.zero_root,eval_zero,Tree.center_zero]
    exact tendsto_const_nhds
theorem compact_of_concentrates [m.NeBot] [Fintype I] (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hl : ∀ i, (D i).Legal J) (hd : ∀ i, T.Concentrates ord K (D i) h)
    (ht : MapsTo (Tree.tipFeed D) J S) (hs : IsOpen S) : T.CompactFeed ord S D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,ih (fun i => (hl i).unroll.2 0) (fun i => (hd i).2) ht⟩
    let a := Tree.tipFeed D
    have ha : ContinuousOn a K := (Tree.analytic_tipFeed D hl).continuousOn.mono hk
    obtain ⟨V,hV,hK,hv⟩ := exists_compact_between (ho.compact.image_of_continuousOn ha) hs
      (image_subset_iff.mpr fun _ hy => ht (hk hy))
    refine ⟨V,hv,hV,?_⟩
    rw [eventually_iff,← le_principal_iff,le_iff_ultrafilter]
    intro u hu
    have hm := ((ho.higher (Fin.zero_le (top h))).mem.filter_mono (hu.trans (T.annulus_zone _ _)))
    obtain ⟨y,hy,ht⟩ := ho.compact.ultrafilter_le_nhds' (u.map ord) hm
    have he : Tendsto (fun x => Tree.feed D (T.point ord x)) (u : Filter (β × ℂ)) (𝓝 (Tree.tipFeed D y)) := by
      rw [Tree.center_feed]
      exact tendsto_pi_nhds.mpr (fun i => (hd i).1 hu y hy ht)
    exact le_principal_iff.mpr (he.eventually (mem_interior_iff_mem_nhds.mp (hK (mem_image_of_mem _ hy))))
omit [NormedSpace ℂ Y] in
theorem concentrates_operation [Fintype I] [DecidableEq I] (hc : ∀ i, (D i).Clean)
    (hd : ∀ i, T.Concentrates ord K (D i) h) (hF : ∀ y ∈ K, ContinuousAt F (Tree.tipFeed D y)) :
    T.Concentrates ord K (Tree.operation D hc F) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    constructor
    · intro k hk y hy ho
      rw [Tree.operation_root,Tree.center_operation]
      have he : Tendsto (fun x => Tree.feed D (T.point ord x)) k (𝓝 (Tree.tipFeed D y)) := by
        rw [Tree.center_feed]
        exact tendsto_pi_nhds.mpr (fun i => (hd i).1 hk y hy ho)
      exact (hF _ hy).tendsto.comp he
    rw [Tree.operation_center]
    exact ih _ (fun i => (hd i).2) hF
end Moving
public def ConcentratesAll (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y q) (h : q ≤ n+1) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → T.Concentrates ord K D h
variable {L} {D : I → Tree n Y q} {h : q ≤ n+1}
theorem ConcentratesAll.restrict {D : Tree n Y q} (hc : L.ConcentratesAll A bg J D h) (hk : K ⊆ J) :
    L.ConcentratesAll A bg K D h := by
  intro β m _ B U p T ord W hi
  exact hc T (hi.mono hk)
theorem ConcentratesAll.compact [Fintype I] (hc : ∀ i, L.ConcentratesAll A bg J (D i) h)
    (hl : ∀ i, (D i).Legal J) (ht : MapsTo (Tree.tipFeed D) J S) (hs : IsOpen S) :
    L.CompactAll A bg J S D h := by
  intro β m _ B U p T ord W hi
  exact T.compact_of_concentrates hi.subset hi.band hl (fun i => hc i T hi) ht hs
theorem ConcentratesAll.operation [Fintype I] [DecidableEq I]
    (hc : ∀ i, L.ConcentratesAll A bg J (D i) h) (hd : ∀ i, (D i).Clean)
    (hf : ∀ y ∈ J, ContinuousAt F (Tree.tipFeed D y)) :
    L.ConcentratesAll A bg J (Tree.operation D hd F) h := by
  intro β m _ B U p T ord W hi
  exact T.concentrates_operation hd (fun i => hc i T hi) (fun y hy => hf _ (hi.subset hy))
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FeedLimit
section -- module Hilbert16.Flags.Wide
noncomputable section
open Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α : Type} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {k : ℕ} {O : β → Set ℂ} (S : Set X)
public def wide : L.Moving (m ×ˢ 𝓟 S) A B U p drift where
  a v := T.a v.1
  b v := T.b v.1
  D v := T.D v.1
  M := T.M
  N := T.N
  common v := T.common v.1
  d v := T.d v.1
  start v := T.start v.1
  large i := (T.large i).comp tendsto_fst
  gaps i j h := (T.gaps i j h).comp tendsto_fst
public def pack (x : β × ℂ) (t : X) := ((x.1,t),x.2)
public def keep (x : (β × X) × ℂ) := (x.1.1,x.2)
lemma every_wide {P : (β × X) × ℂ → Prop} :
    (∀ᶠ x in (T.wide S).points k (O ∘ Prod.fst), P x) ↔ ∀ᶠ x in T.points k O, ∀ t ∈ S, P (pack x t) := by
  rw [every,eventually_prod_principal_iff,every]
  constructor
  · exact fun h => h.mono fun x hx z hz hu t ht => hx t ht z hz hu
  exact fun h => h.mono fun x hx t ht z hz hu => hx z hz hu t ht
lemma wide_le {u : Filter (β × ℂ)} (hu : u ≤ T.points k O) :
    Tendsto (Function.uncurry pack) (u ×ˢ 𝓟 S) ((T.wide S).points k (O ∘ Prod.fst)) := by
  intro s hs
  exact eventually_prod_principal_iff.mpr (((T.every_wide S).mp hs).filter_mono hu)
public def pairOrd (ord : β × ℂ → Y) (x : (β × X) × ℂ) := (ord (keep x),x.1.2)
variable [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {ord : β × ℂ → Y} {J K : Set Y} {bg : Fin (n+1) → Y → ℂ}
lemma Inputs.wide {T : L.Moving m A B U p drift} (h : T.Inputs bg J K ord) (hs : IsCompact S) :
    (T.wide S).Inputs (fun j => bg j ∘ Prod.fst) (J ×ˢ S) (K ×ˢ S) (pairOrd ord) := by
  obtain ⟨M,hM⟩ := h.control
  refine ⟨fun _ hx => ⟨h.subset hx.1,hx.2⟩,⟨h.band.compact.prod hs,?_,?_⟩,?_,M,tendsto_fst.eventually hM⟩
  · exact (T.every_wide S (O := T.zone 0)).mpr (h.band.mem.mono fun _ hx _ ht => ⟨hx,ht⟩)
  · cases drift with
    | none => exact (T.every_wide S (O := T.zone 0)).mpr (h.band.hol.mono fun _ hx _ _ => hx.prod analyticAt_const)
    | some r => exact .of_forall fun _ => trivial
  exact (T.every_wide S (O := T.zone 0)).mpr (h.background.mono fun _ hx _ _ => hx)
omit [NormedSpace ℂ X] [NormedSpace ℂ Y] in
theorem wide_limit {V : Point n (Y × X) → ℂ} {g : Y × X → ℂ} {y : Y} {u : Filter (β × ℂ)}
    (hs : IsCompact S) (hc : ∀ t ∈ S, ContinuousAt g (y,t)) (hu : u ≤ T.points k O)
    (ho : Tendsto ord u (𝓝 y))
    (h : ∀ {v : Filter ((β × X) × ℂ)}, v ≤ (T.wide S).points k (O ∘ Prod.fst) →
      ∀ t ∈ S, Tendsto (pairOrd ord) v (𝓝 (y,t)) → Tendsto ((T.wide S).eval (pairOrd ord) V) v (𝓝 (g (y,t))))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in u, ∀ t ∈ S, ‖V ((T.point ord w).1,ord w,t)-g (y,t)‖ ≤ ε := by
  let P := fun x : (β × ℂ) × X => ‖V ((T.point ord x.1).1,ord x.1,x.2)-g (y,x.2)‖ ≤ ε
  suffices hh : ∀ᶠ w in u ×ˢ 𝓟 S, P w from eventually_prod_principal_iff.mp hh
  rw [eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro v hv
  have hx := tendsto_snd.mono_left hv
  obtain ⟨t,ht,ha⟩ := hs.ultrafilter_le_nhds' (v.map Prod.snd) (hx.eventually (eventually_mem_principal S))
  have ht' : Tendsto Prod.snd (v : Filter ((β × ℂ) × X)) (𝓝 t) := ha
  have hh := (ho.comp (tendsto_fst.mono_left hv)).prodMk_nhds ht'
  have hf := h ((T.wide_le S hu).mono_left hv) t ht (tendsto_map'_iff.mpr hh)
  have hg := (hc t ht).tendsto.comp ((tendsto_const_nhds (x := y)).prodMk_nhds ht')
  have hd := ((tendsto_map'_iff.mp hf).sub hg).norm
  rw [sub_self,norm_zero] at hd
  exact le_principal_iff.mpr (hd.eventually_le_const he)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Wide
section -- module Hilbert16.Flags.FlankAnnulus
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
variable {α : Type} {β X : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
lemma flank_rim_all [m.NeBot] (i k) : T.flank i k ≤ T.points k (T.rim i) := by
  have hl := (T.flank_le i k).trans (T.zone_le (show prev i ≤ i from Nat.sub_le _ _) k)
  refine le_inf (hl.trans inf_le_left) (le_principal_iff.mpr ?_)
  filter_upwards [(T.here _ _).filter_mono hl,T.flank_out i k ⟨one_pos,le_rfl⟩] with x hx he
  exact ⟨⟨hx.1,he⟩,hx.2⟩
lemma flank_annulus [m.NeBot] (i k) : T.flank i k ≤ T.points k (T.annulus i) := by
  have hl := T.flank_le i k
  have ht := (T.flank_rim_all i k).trans (T.rim_annulus i k)
  refine le_inf (hl.trans inf_le_left) (le_principal_iff.mpr ?_)
  filter_upwards [(T.here _ _).filter_mono hl,(T.here _ _).filter_mono ht] with x hx ht
  exact ⟨⟨hx.1,fun j hj => ht.1.2 j ((show prev i ≤ i from Nat.sub_le _ _).trans_lt hj)⟩,hx.2⟩
lemma wide_flank (S : Set X) {i k} {Q : (β × X) × ℂ → Prop}
    (h : ∀ᶠ x in (T.wide S).flank i k, Q x) : ∀ᶠ x in T.flank i k, ∀ t ∈ S, Q (pack x t) := by
  obtain ⟨ε,he,h⟩ := h
  refine ⟨ε,he,?_⟩
  filter_upwards [(T.every_wide S (O := T.zone i)).mp h] with x hx hs t ht
  exact hx t ht hs
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.FlankAnnulus
section -- module Hilbert16.Transfer.ODE.Lift
open Set Filter Function
open scoped Topology
namespace Hilbert16.Transfer.ODE
noncomputable section
variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [CompactSpace X] {n : ℕ}
public def lift₀ (f : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F)
    (u : Fin n → C(X,E)) : C(X,F) :=
  ⟨fun t => f (fun i => u i t),f.cont.comp (continuous_pi (fun i => (u i).continuous))⟩
omit [CompactSpace X] [NormedSpace ℂ E] in
private theorem update_value [DecidableEq (Fin n)] (u : Fin n → C(X,E)) (i : Fin n) (v : C(X,E)) (t : X) :
    (fun j => update u i v j t) = update (fun j => u j t) i (v t) := by
  funext j
  by_cases h : j = i
  · subst j; rw [update_self,update_self]
  rw [update_of_ne h,update_of_ne h]
public def liftLin (f : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F) :
    MultilinearMap ℂ (fun _ : Fin n => C(X,E)) C(X,F) where
  toFun := lift₀ f
  map_update_add' u i x y := by
    apply ContinuousMap.ext; intro t
    change f (fun j => update u i (x+y) j t) = f (fun j => update u i x j t)+f (fun j => update u i y j t)
    rw [update_value,update_value,update_value]
    exact f.map_update_add _ _ _ _
  map_update_smul' u i c x := by
    apply ContinuousMap.ext; intro t
    change f (fun j => update u i (c • x) j t) = c • f (fun j => update u i x j t)
    rw [update_value,update_value]
    exact f.map_update_smul _ _ _ _
theorem bound (f : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F) (u : Fin n → C(X,E)) :
    ‖liftLin f u‖ ≤ ‖f‖ * ∏ i, ‖u i‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  exact fun t => f.le_opNorm_mul_prod_of_le (fun i => (u i).norm_coe_le_norm t)
public def lift (f : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => C(X,E)) C(X,F) :=
  (liftLin (X := X) f).mkContinuous ‖f‖ (bound (X := X) f)
theorem lift_le (f : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F) : ‖lift (X := X) f‖ ≤ ‖f‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) (bound (X := X) f)
public def series (p : FormalMultilinearSeries ℂ E F) : FormalMultilinearSeries ℂ C(X,E) C(X,F) :=
  fun n => lift (p n)
theorem radius (p : FormalMultilinearSeries ℂ E F) : p.radius ≤ (series (X := X) p).radius :=
  FormalMultilinearSeries.radius_le_of_le (fun n => lift_le (p n))
theorem local_lift [CompleteSpace F] {f : E → F} {y : E} (hf : AnalyticAt ℂ f y) :
    ∃ g : C(X,E) → C(X,F), AnalyticAt ℂ g (ContinuousMap.const X y) ∧
      ∀ᶠ u in 𝓝 (ContinuousMap.const X y), ∀ t, g u t = f (u t) := by
  obtain ⟨p,r,hp⟩ := hf
  let q := series (X := X) p
  have hrad : r ≤ q.radius := hp.r_le.trans (radius p)
  have hq := q.hasFPowerSeriesOnBall (hp.r_pos.trans_le hrad)
  let u₀ := ContinuousMap.const X y
  let g := fun u : C(X,E) => q.sum (u-u₀)
  have h₀ : AnalyticAt ℂ q.sum (u₀-u₀) := by rw [sub_self]; exact hq.analyticAt
  refine ⟨g,h₀.comp (f := fun u => u-u₀) (analyticAt_id.sub analyticAt_const),?_⟩
  filter_upwards [Metric.eball_mem_nhds u₀ hp.r_pos] with u hu t
  let v := u-u₀
  have hv : v ∈ Metric.eball 0 r := by simpa [v,Metric.mem_eball,edist_eq_enorm_sub] using hu
  have ht : v t ∈ Metric.eball 0 r := by
    rw [Metric.mem_eball,edist_zero_right] at hv ⊢
    exact (enorm_le_iff_norm_le.mpr (v.norm_coe_le_norm t)).trans_lt hv
  have he := (ContinuousMap.evalCLM ℂ (M := F) t).hasSum
    (hq.hasSum (Metric.eball_subset_eball hrad hv))
  rw [zero_add] at he
  have h : HasSum (fun n => p n (fun _ => v t)) (g u t) := he
  rw [h.unique (hp.hasSum ht)]
  change f (y + (u t-y)) = f (u t)
  rw [add_sub_cancel]
end
end Hilbert16.Transfer.ODE
end -- module Hilbert16.Transfer.ODE.Lift
section -- module Hilbert16.Transfer.ODE.Patch
noncomputable section
namespace Hilbert16.Transfer.ODE
open Set Filter Topology Metric
variable {X E F : Type} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
public def scalar (s : C(X,ℝ)) : C(X,E) →L[ℂ] C(X,E) :=
  LinearMap.mkContinuous {
    toFun := fun u => ⟨fun x => (s x:ℂ) • u x,(Complex.continuous_ofReal.comp s.continuous).smul u.continuous⟩
    map_add' := fun u v => ContinuousMap.ext fun x => smul_add (s x:ℂ) (u x) (v x)
    map_smul' := fun c u => ContinuousMap.ext fun x => smul_comm (s x:ℂ) c (u x)
  } ‖s‖ (by
    intro u
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    change ‖(s t:ℂ) • u t‖ ≤ _
    rw [norm_smul,Complex.norm_real]
    exact mul_le_mul (s.norm_coe_le_norm _) (u.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
lemma scalar_apply (s : C(X,ℝ)) (u : C(X,E)) (x : X) : scalar s u x = (s x:ℂ) • u x := rfl
public def cap (u : C(X,E)) (y : E) (r : ℝ) : C(X,ℝ) :=
  ⟨fun x => min 1 (max 0 (2 - dist (u x) y / r)),by fun_prop⟩
omit [CompactSpace X] [NormedSpace ℂ E] in
lemma cap_one {u : C(X,E)} {y r t} (hr : 0 < r) (ht : dist (u t) y ≤ r) : cap u y r t = 1 :=
  min_eq_left ((show 1 ≤ 2 - dist (u t) y / r by linarith [(div_le_one hr).mpr ht]).trans (le_max_right _ _))
omit [CompactSpace X] [NormedSpace ℂ E] in
lemma cap_size {u : C(X,E)} {y r t} (hr : 0 < r) : |cap u y r t| * dist (u t) y ≤ 2*r := by
  have hs : 0 ≤ cap u y r t := le_min zero_le_one (le_max_left _ _)
  rw [abs_of_nonneg hs]
  by_cases ht : dist (u t) y ≤ 2*r
  · exact (mul_le_of_le_one_left dist_nonneg (min_le_left _ _)).trans ht
  have h : 2 - dist (u t) y / r ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hr).mpr (le_of_not_ge ht))
  have hc : cap u y r t = 0 := by simp [cap,h]
  rw [hc,zero_mul]
  positivity
lemma patch [CompleteSpace F] {u : C(X,E)} {f : E → F} {y : E} (h : AnalyticAt ℂ f y) :
    ∃ r > (0:ℝ), ∃ g : C(X,E) → C(X,F), AnalyticAt ℂ g u ∧
      ∀ᶠ v in 𝓝 u, ∀ t, dist (u t) y < r → g v t = f (v t) := by
  obtain ⟨g,hg,hh⟩ := local_lift (X := X) h
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp (hg.eventually_analyticAt.and hh)
  let r := R/4
  have hr : 0 < r := by positivity
  let y' := ContinuousMap.const X y
  let A := scalar (E := E) (cap u y r)
  let P := fun v => A (v-y') + y'
  have hp : AnalyticAt ℂ P u := ((A.analyticAt _).comp (analyticAt_id.sub analyticAt_const)).add analyticAt_const
  have hn : dist (P u) y' < R := by
    refine lt_of_le_of_lt (b := 2*r) ?_ (by unfold r; linarith)
    rw [dist_eq_norm_sub,show P u - y' = A (u-y') by unfold P; abel,
      ContinuousMap.norm_le _ (by positivity)]
    intro t
    change ‖(cap u y r t:ℂ) • (u t-y)‖ ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,← dist_eq_norm_sub]
    exact cap_size hr
  refine ⟨r,hr,g ∘ P,(h hn).1.comp hp,?_⟩
  filter_upwards [hp.continuousAt.eventually (isOpen_ball.mem_nhds hn)] with v hv t ht
  change g (P v) t = _
  rw [(h hv).2]
  change f ((cap u y r t:ℂ) • (v t-y) + y) = _
  rw [cap_one hr ht.le,Complex.ofReal_one,one_smul,sub_add_cancel]
end Hilbert16.Transfer.ODE
end
end -- module Hilbert16.Transfer.ODE.Patch
section -- module Hilbert16.Transfer.ODE.Along
noncomputable section
namespace Hilbert16.Transfer.ODE
open Set Filter Topology Metric
variable {X E F : Type} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
open scoped Classical
variable [CompleteSpace F] {u : C(X,E)} {f : E → F}
theorem lift_along (h : ∀ t, AnalyticAt ℂ f (u t)) :
    ∃ g : C(X,E) → C(X,F), AnalyticAt ℂ g u ∧ ∀ᶠ v in 𝓝 u, ∀ t, g v t = f (v t) := by
  choose r hr g hg he using fun t => patch (u := u) (h t)
  let U := fun t => u ⁻¹' ball (u t) (r t)
  have ht : univ ⊆ ⋃ t, U t := fun t _ => mem_iUnion_of_mem t (mem_ball_self (hr _))
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_ball.preimage u.continuous) ht
  let a : X → C(X,ℝ) := fun t => ⟨fun x => max 0 (r t - dist (u x) (u t)), by fun_prop⟩
  let b : C(X,ℝ) := ∑ t ∈ S, a t
  have hb (x) : 0 < b x := by
    obtain ⟨t,ht,h⟩ := mem_iUnion₂.mp (hS (mem_univ x))
    change dist (u x) (u t) < r t at h
    unfold b
    rw [ContinuousMap.sum_apply]
    exact Finset.sum_pos' (fun _ _ => le_max_left _ _) ⟨t,ht,(sub_pos.mpr h).trans_le (le_max_right _ _)⟩
  let c : C(X,ℝ) := ⟨fun x => (b x)⁻¹,b.continuous.inv₀ (fun x => (hb x).ne')⟩
  let G := fun v => scalar c (∑ t ∈ S,scalar (a t) (g t v))
  refine ⟨G,((scalar c).analyticAt _).comp (Finset.analyticAt_fun_sum _ fun t _ =>
    ((scalar (a t)).analyticAt _).comp (hg t)),?_⟩
  filter_upwards [(eventually_all_finset S).mpr (fun t _ => he t)] with v hv x
  have ht (t) (ht : t ∈ S) : scalar (a t) (g t v) x = (a t x:ℂ) • f (v x) := by
    rw [scalar_apply]
    by_cases hh : dist (u x) (u t) < r t
    · rw [hv _ ht _ hh]
    have he : a t x = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_gt hh))
    simp [he]
  unfold G
  rw [scalar_apply,ContinuousMap.sum_apply,Finset.sum_congr rfl ht,← Finset.sum_smul,← Complex.ofReal_sum,
    ← ContinuousMap.sum_apply,smul_smul]
  change ((↑((b x)⁻¹):ℂ)*↑(b x)) • f (v x) = _
  simp [(hb x).ne']
/-- Pointwise substitution, totalized outside its natural domain. -/
public def substitute (f : E → F) (u : C(X,E)) : C(X,F) :=
  if h : Continuous (f ∘ u) then ⟨f ∘ u,h⟩ else 0
omit [CompactSpace X] [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace F] in
lemma substitute_apply (h : ∀ t, ContinuousAt f (u t)) (x) : substitute f u x = f (u x) := by
  have hc := continuous_iff_continuousAt.mpr fun t => (h t).comp u.continuous.continuousAt
  rw [substitute,dif_pos hc]; rfl
theorem substitution (h : ∀ t, AnalyticAt ℂ f (u t)) :
    AnalyticAt ℂ (substitute f) u ∧ ∀ᶠ v in 𝓝 u, ∀ t, substitute f v t = f (v t) := by
  obtain ⟨g,hg,he⟩ := lift_along h
  have ht : g =ᶠ[𝓝 u] substitute f := by
    filter_upwards [he] with v hv
    have hc : Continuous (f ∘ v) := (g v).continuous.congr hv
    rw [substitute,dif_pos hc]
    exact ContinuousMap.ext hv
  exact ⟨hg.congr ht,ht.and he |>.mono fun _ hv => hv.1 ▸ hv.2⟩
theorem substitution_deriv (h : ∀ t, AnalyticAt ℂ f (u t)) (v : C(X,E)) (t : X) :
    fderiv ℂ (substitute f) u v t = fderiv ℂ f (u t) (v t) := by
  obtain ⟨ha,he⟩ := substitution h
  let k := ContinuousMap.evalCLM ℂ (M := E) t
  let l := ContinuousMap.evalCLM ℂ (M := F) t
  have hs : l ∘ substitute f =ᶠ[𝓝 u] f ∘ k := he.mono fun _ h => h t
  have hz := hs.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ l.differentiableAt ha.differentiableAt,fderiv_comp u (show DifferentiableAt ℂ f (k u) from (h t).differentiableAt)
    k.differentiableAt,l.fderiv,k.fderiv] at hz
  exact DFunLike.congr_fun hz v
end Hilbert16.Transfer.ODE
end
end -- module Hilbert16.Transfer.ODE.Along
section -- module Hilbert16.Flags.CompactJet
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Hilbert16.Transfer.CompactJet
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  (S : Set F) [CompactSpace S] {a : E} {f : E × F → G}
public def bundle (f : E × F → G) (a : E) : C(S,G) :=
  ODE.substitute f ⟨fun t => (a,t.val),by fun_prop⟩
omit [CompactSpace S] in
lemma apply (h : ∀ t ∈ S, ContinuousAt f (a,t)) (t : S) :
    bundle S f a t = f (a,t.val) := ODE.substitute_apply (fun t => h _ t.property) t
lemma uniform {P : E → F → Prop} (h : ∀ t ∈ S, ∀ᶠ x in 𝓝 (a,t), P x.1 x.2) :
    ∀ᶠ x in 𝓝 a, ∀ t ∈ S, P x t :=
  isCompact_iff_compactSpace.mpr inferInstance |>.eventually_forall_of_forall_eventually h
lemma near {h : E × F → G} (hh : ∀ t ∈ S, ContinuousAt h (a,t)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝 a, ∀ t ∈ S, ‖h (x,t)-h (a,t)‖ ≤ ε := by
  apply uniform
  intro t ht
  have hv := hh t ht
  have hg : ContinuousAt (fun x : E × F => ‖h x-h (a,x.2)‖) (a,t) :=
    (hv.sub (hv.comp_of_eq (continuousAt_const.prodMk continuousAt_snd) rfl)).norm
  exact (hg.eventually_lt continuousAt_const (by simpa using he)).mono (fun _ h => h.le)
section Real
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
public def diff (f : E × F → G) (a : E) : E →L[ℝ] C(S,G) :=
  let D := bundle S (fderiv ℝ f) a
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
lemma diff_apply (hf : ∀ t ∈ S, ContDiffAt ℝ 1 f (a,t)) (v : E) (t : S) :
    diff S f a v t = fderiv ℝ f (a,t.val) (v,0) := by
  change bundle S (fderiv ℝ f) a t (v,0) = _
  rw [apply S (fun t ht => (hf t ht).continuousAt_fderiv one_ne_zero)]
lemma continuous_diff (hf : ∀ t ∈ S, ContDiffAt ℝ 1 f (a,t)) :
    ContinuousAt (diff S f) a := by
  refine Metric.continuousAt_iff'.mpr fun ε he => ?_
  have hc := uniform S (P := fun x t => ContDiffAt ℝ 1 f (x,t))
    (fun t ht => (hf t ht).eventually (by simp))
  have hd := near S (fun t ht => (hf t ht).continuousAt_fderiv one_ne_zero) (half_pos he)
  filter_upwards [hc,hd] with x hx hd
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  apply ContinuousLinearMap.opNorm_le_bound _ (half_pos he).le
  intro v
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  change ‖diff S f x v t - diff S f a v t‖ ≤ _
  rw [diff_apply S hx,diff_apply S hf]
  simpa using (fderiv ℝ f (x,t.val)-fderiv ℝ f (a,t.val)).le_of_opNorm_le (hd t.val t.property) (v,0)
lemma derivative (hf : ∀ t ∈ S, ContDiffAt ℝ 1 f (a,t)) :
    HasFDerivAt (bundle S f) (diff S f a) a := by
  refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.IsLittleO.of_bound fun ε he => ?_)
  have hc := uniform S (P := fun x t => ContDiffAt ℝ 1 f (x,t))
    (fun t ht => (hf t ht).eventually (by simp))
  have hg : ∀ᶠ x in 𝓝 a, ∀ t ∈ S, ‖f (x,t)-f (a,t)-fderiv ℝ f (a,t) (x-a,0)‖ ≤ ε*‖x-a‖ := by
    apply uniform
    intro t ht
    let D := fderiv ℝ f (a,t)
    have hh := ((hf t ht).hasStrictFDerivAt one_ne_zero).isLittleO.def (half_pos he)
    have ha : Tendsto (fun z : E × F => (a,z.2)) (𝓝 (a,t)) (𝓝 (a,t)) :=
      (continuousAt_const.prodMk continuousAt_snd).tendsto
    have hd := Metric.continuousAt_iff'.mp ((hf t ht).continuousAt_fderiv one_ne_zero) _ (half_pos he)
    filter_upwards [(tendsto_id.prodMk_nhds ha).eventually hh,ha.eventually hd] with w hw hd
    obtain ⟨x,s⟩ := w
    have h₁ : ‖f (x,s)-f (a,s)-D (x-a,0)‖ ≤ (ε/2)*‖x-a‖ := by simpa using hw
    rw [dist_comm,dist_eq_norm] at hd
    have h₂ : ‖D (x-a,0)-fderiv ℝ f (a,s) (x-a,0)‖ ≤ (ε/2)*‖x-a‖ := by
      simpa using (D-fderiv ℝ f (a,s)).le_of_opNorm_le hd.le (x-a,0)
    calc
      _ ≤ ‖f (x,s)-f (a,s)-D (x-a,0)‖ + ‖D (x-a,0)-fderiv ℝ f (a,s) (x-a,0)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith
  filter_upwards [hc,hg] with x hx hg
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  change ‖bundle S f x t - bundle S f a t - diff S f a (x-a) t‖ ≤ _
  rw [apply S (fun t ht => (hx t ht).continuousAt),apply S (fun t ht => (hf t ht).continuousAt),diff_apply S hf]
  exact hg _ t.property
theorem smooth (hf : ∀ t ∈ S, ContDiffAt ℝ 1 f (a,t)) : ContDiffAt ℝ 1 (bundle S f) a := by
  refine contDiffAt_one_iff.mpr ⟨diff S f,{x | ∀ t ∈ S, ContDiffAt ℝ 1 f (x,t)},?_,
    fun _ hx => (continuous_diff S hx).continuousWithinAt,fun _ hx => derivative S hx⟩
  exact uniform S (P := fun x t => ContDiffAt ℝ 1 f (x,t)) (fun t ht => (hf t ht).eventually (by simp))
end Real
section Complex
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G] [CompleteSpace G]
theorem analytic (hf : ∀ t ∈ S, AnalyticAt ℂ f (a,t)) : AnalyticAt ℂ (bundle S f) a := by
  let M : E →ₗ[ℂ] C(S,E × F) :=
    { toFun x := ContinuousMap.const _ (x,0)
      map_add' x y := by ext <;> simp
      map_smul' c x := by ext <;> simp }
  let R := M.mkContinuous 1 (fun x => (ContinuousMap.norm_le _ (by positivity)).mpr fun _ => by simp [M])
  let W : C(S,E × F) := ⟨fun t => (0,t.val),by fun_prop⟩
  let H : E → C(S,E × F) := fun x => ⟨fun t => (x,t.val),by fun_prop⟩
  have he : H = fun x => R x + W := by funext x; ext <;> simp [H,R,M,W]
  have ha : AnalyticAt ℂ H a := by rw [he]; exact (R.analyticAt _).add analyticAt_const
  exact (ODE.substitution (u := H a) (fun t => hf _ t.property)).1.comp ha
end Complex
end Hilbert16.Transfer.CompactJet
end
end -- module Hilbert16.Flags.CompactJet
section -- module Hilbert16.Flags.FamilyAverage
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.CompactJet
variable {E F : Type} [NormedAddCommGroup F] {S : Set F} [CompactSpace S]
  (M : C(S,ℂ) →L[ℂ] ℂ)
public def pool (S : Set F) (f : F → ℂ) : C(S,ℂ) :=
  ODE.substitute f ⟨Subtype.val,continuous_subtype_val⟩
omit [CompactSpace S] in
lemma pool_eq {f : F → ℂ} (v : C(S,ℂ)) (hv : ∀ t : S, f t.val = v t) : pool S f = v := by
  have hc : Continuous (fun t : S => f t.val) := v.continuous.congr fun t => (hv t).symm
  unfold pool ODE.substitute
  split
  swap; contradiction
  exact ContinuousMap.ext hv
omit [CompactSpace S] in
@[simp] lemma pool_zero : pool S 0 = 0 := pool_eq _ fun _ => rfl
public def mean (f : F → ℂ) := M (pool S f)
omit [CompactSpace S] in
@[simp] lemma mean_zero : mean M 0 = 0 := by simp [mean]
lemma mean_norm {v : C(S,ℂ)} {a : ℝ} (ha : 0 ≤ a) (h : ∀ t, ‖v t‖ ≤ a) :
    ‖M v‖ ≤ Real.exp ‖M‖ * a :=
  (M.le_opNorm v).trans (mul_le_mul (by linarith [Real.add_one_le_exp ‖M‖])
    ((v.norm_le ha).mpr h) (norm_nonneg _) (Real.exp_pos _).le)
lemma max_norm [Nonempty S] (v : C(S,ℂ)) : ∃ t, ‖M v‖ ≤ Real.exp ‖M‖ * ‖v t‖ := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty v.continuous.norm.continuousOn
  exact ⟨t,mean_norm M (norm_nonneg _) (fun u => ht (mem_univ u))⟩
variable [NormedAddCommGroup E]
omit [CompactSpace S] in
lemma pool_bundle (f : E × F → ℂ) (x : E) : pool S (fun t => f (x,t)) = bundle S f x := rfl
lemma analytic_mean [NormedSpace ℂ E] [NormedSpace ℂ F] {f : E × F → ℂ} {x : E}
    (h : ∀ t ∈ S, AnalyticAt ℂ f (x,t)) :
    AnalyticAt ℂ (fun w => mean M (fun t => f (w,t))) x :=
  (M.analyticAt _).comp (analytic S h)
lemma smooth_mean [NormedSpace ℝ E] [NormedSpace ℝ F] {f : E × F → ℂ} {x : E}
    (h : ∀ t ∈ S, ContDiffAt ℝ 1 f (x,t)) :
    ContDiffAt ℝ 1 (fun w => mean M (fun t => f (w,t))) x :=
  (M.restrictScalars ℝ).contDiff.contDiffAt.comp x (smooth S h)
open CauchyGreen
lemma dbar_mean [NormedSpace ℝ F] {f : ℂ × F → ℂ} {x : ℂ}
    (h : ∀ t ∈ S, ContDiffAt ℝ 1 f (x,t)) :
    ∃ v : C(S,ℂ), dbar (fun w => mean M (fun t => f (w,t))) x = M v ∧
      ∀ t : S, v t = dbar (fun w => f (w,t.val)) x := by
  let D := diff S f x
  refine ⟨(2:ℂ)⁻¹ • (D 1 + Complex.I • D Complex.I),?_,?_⟩
  · have hd := ((M.restrictScalars ℝ).hasFDerivAt.comp x (derivative S h)).fderiv
    change fderiv ℝ (fun w => mean M (fun t => f (w,t))) x = _ at hd
    unfold dbar
    rw [hd,map_smul,map_add,map_smul]
    change (M (D 1)+Complex.I*M (D Complex.I))/2 = 2⁻¹*(M (D 1)+Complex.I*M (D Complex.I))
    ring
  intro t
  have hu := ((h t.val t.property).differentiableAt one_ne_zero).hasFDerivAt
  have hd := (HasFDerivAt.comp (f := fun w => (w,t.val)) x hu
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t.val x))).fderiv
  change fderiv ℝ (fun w => f (w,t.val)) x = _ at hd
  unfold dbar
  rw [hd]
  change (2:ℂ)⁻¹*(D 1 t+Complex.I*D Complex.I t) =
    (fderiv ℝ f (x,t.val) (1,0)+Complex.I*fderiv ℝ f (x,t.val) (Complex.I,0))/2
  unfold D
  rw [diff_apply S h,diff_apply S h]
  ring
end Hilbert16.Transfer.CompactJet
end
end -- module Hilbert16.Flags.FamilyAverage
section -- module Hilbert16.Flags.TreeAverage
noncomputable section
open Set Filter Topology
namespace Hilbert16.Transfer.Tree
open CompactJet
variable {n q : ℕ} {Y X : Type} [NormedAddCommGroup X] {S : Set X}
  (M : C(S,ℂ) →L[ℂ] ℂ)
public def meanRow (V : Point n (Y × X) → ℂ) (x : Point n Y) :=
  mean M fun t => V (x.1,x.2,t)
public def average {q : ℕ} : Tree n (Y × X) q → Tree n Y q
  | .pair f => .pair fun σ y => mean M fun t => f σ (y,t)
  | .step V I H => .step (meanRow M V) I (fun t => average (H t))
variable (D : Tree n (Y × X) q)
@[simp] lemma average_zero : average M (0 : Tree n (Y × X) q) = 0 := by
  induction q with
  | zero =>
    rw [zero_tip,zero_tip]
    unfold tip
    rw [average]
    congr 1; funext σ y; exact mean_zero M
  | succ q ih =>
    rw [zero_step,average,zero_step,ih]
    congr 1; funext x; exact mean_zero M
lemma average_root : (average M D).root = meanRow M D.root := by cases D <;> rfl
lemma average_array (w : List ℝ) (y : Y) :
    (average M D).array w y = mean M (fun t => D.array w (y,t)) := by
  induction D generalizing w with
  | pair f => cases w with
    | nil => rfl
    | cons => exact (mean_zero M).symm
  | step V I H ih => cases w with
    | nil => exact (mean_zero M).symm
    | cons t w => exact ih t w
lemma average_center (y : Y) :
    (average M D).centerValue y = mean M (fun t => D.centerValue (y,t)) := by
  rw [center_array,center_array,average_array]
variable {D}
lemma Clean.average (h : D.Clean) : (average M D).Clean := by
  induction D with
  | pair f =>
    change f false = f true at h
    change (fun y => mean M fun t => f false (y,t)) = _
    rw [h]; rfl
  | step V S H ih => exact ⟨h.1,ih 0 h.2⟩
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℂ X] [CompactSpace S] {J : Set Y}
theorem Legal.average (h : D.Legal (J ×ˢ S)) : (average M D).Legal J := by
  induction D with
  | pair f => exact fun σ y hy => analytic_mean M fun t ht => h σ _ ⟨hy,ht⟩
  | step V I H ih =>
    refine ⟨?_,fun t => ih t (h.2 t)⟩
    intro t ht
    change Tree.average M (H t) = 0
    rw [h.1 t ht,average_zero]
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout.Moving
open Transfer CompactJet
variable {α : Type} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift) {i : Fin (n+1)}
public def loose (V : Point n Y → ℂ) (b : β) (x : ℂ × Y) := V (fun i => T.Z i (b,x.1),x.2)
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
public def Joint (ord : β × ℂ → Y) (i : Fin (n+1)) (V : Point n Y → ℂ) :=
  ∀ᶠ x in T.points 0 (T.zone i), ContDiffAt ℝ 1 (T.loose V x.1) (x.2,ord x)
public def JointRow (ord : β × ℂ → Y) (i : Fin (n+1)) (V : Point n Y → ℂ) :=
  ∀ᶠ x in T.points 0 (T.annulus i), ContDiffAt ℝ 1 (T.loose V x.1) (x.2,ord x)
lemma Joint.row {T : L.Moving m A B U p drift} {ord : β × ℂ → Y} {V : Point n Y → ℂ}
    (h : T.Joint ord i V) : T.JointRow ord i V :=
  h.filter_mono (T.annulus_zone _ _)
public def JointRows (ord : β × ℂ → Y) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => T.JointRow ord (top h) D.root ∧ ∀ t, JointRows ord (D.next t) ((Nat.le_succ _).trans h)
variable [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X} [CompactSpace S]
  (M : C(S,ℂ) →L[ℂ] ℂ) {ord : β × ℂ → Y} {V : Point n (Y × X) → ℂ}
omit [CompactSpace S] in
lemma joint_wide (hv : (T.wide S).JointRow (pairOrd ord) i V) :
    ∀ᶠ x in T.points 0 (T.annulus i), ∀ t ∈ S, ContDiffAt ℝ 1 (T.loose V x.1) (x.2,ord x,t) :=
  (T.every_wide S (O := T.annulus i)).mp hv
lemma joint_mean (hv : (T.wide S).JointRow (pairOrd ord) i V) :
    T.JointRow ord i (Tree.meanRow M V) := by
  filter_upwards [T.joint_wide hv] with x hx
  let f : (ℂ × Y) × X → ℂ := fun w => T.loose V x.1 (w.1.1,w.1.2,w.2)
  have hf (t) (ht : t ∈ S) : ContDiffAt ℝ 1 f ((x.2,ord x),t) :=
    ContDiffAt.comp (f := fun w : (ℂ × Y) × X => (w.1.1,w.1.2,w.2)) ((x.2,ord x),t) (hx t ht)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  exact smooth_mean M hf
lemma joint_average {D : Tree n (Y × X) q} {h : q ≤ n+1}
    (hv : (T.wide S).JointRows (pairOrd ord) D h) : T.JointRows ord (D.average M) h := by
  induction D with
  | pair => trivial
  | step V I H ih => exact ⟨T.joint_mean M hv.1,fun t => ih t (hv.2 t)⟩
variable [NormedSpace ℂ Y] [NormedSpace ℂ X] [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ X]
  {K J : Set Y}
omit [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X] [CompactSpace S] in
lemma joint_path (T : L.Moving m A B U p) [m.NeBot] [CompleteSpace Y] (ho : T.OnBand ord K 0) (hv : (T.wide S).JointRow (pairOrd ord) i V) :
    ∀ᶠ x in T.points 0 (T.annulus i), ∀ t ∈ S, ContDiffAt ℝ 1
      (fun u : ℂ × X => T.loose V x.1 (u.1,ord (x.1,u.1),u.2)) (x.2,t) := by
  filter_upwards [T.joint_wide hv,(ho.higher (Fin.zero_le i)).hol.filter_mono (T.annulus_zone _ _)] with x hx ho t ht
  have hu : ContDiffAt ℝ 1 (fun u : ℂ × X => ord (x.1,u.1)) (x.2,t) :=
    ContDiffAt.comp (f := Prod.fst) (x.2,t) ho.restrictScalars.contDiffAt contDiffAt_fst
  exact ContDiffAt.comp (f := fun u : ℂ × X => (u.1,ord (x.1,u.1),u.2)) _ (hx t ht)
    (contDiffAt_fst.prodMk (hu.prodMk contDiffAt_snd))
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TreeAverage
section -- module Hilbert16.Flags.AverageRows
noncomputable section
open Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer CompactJet
variable {α : Type} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p) {i : Fin (n+1)}
  [NormedAddCommGroup X] {S : Set X} [CompactSpace S]
  (M : C(S,ℂ) →L[ℂ] ℂ) {ord : β × ℂ → Y} {V : Point n (Y × X) → ℂ}
public def packaged (S : Set X) (ord : β × ℂ → Y) (V : Point n (Y × X) → ℂ) (x : β × ℂ) :=
  pool S fun t => T.loose V x.1 (x.2,ord x,t)
omit [CompactSpace S] in
lemma eval_mean (x) : T.eval ord (Tree.meanRow M V) x = M (T.packaged S ord V x) := rfl
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℝ X]
omit [CompactSpace S] in
lemma packaged_joint (hv : (T.wide S).JointRow (pairOrd ord) i V) :
    ∀ᶠ x in T.points 0 (T.annulus i), ∀ t : S,
      T.packaged S ord V x t = (T.wide S).eval (pairOrd ord) V (pack x t.val) := by
  filter_upwards [T.joint_wide hv] with x hx t
  exact ODE.substitute_apply (fun u : S =>
    (hx _ u.property).continuousAt.comp_of_eq (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)) rfl) t
variable [NormedSpace ℂ Y] [NormedSpace ℂ X] [m.NeBot] {K J : Set Y}
omit [CompactSpace S] in
lemma packaged_rows {D : Tree n (Y × X) q} {h : q ≤ n+1}
    (hl : D.Legal (K ×ˢ S)) (ho : T.OnBand ord K 0) (hi : q = i.val) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1)
    (hv : (T.wide S).JointRows (pairOrd ord) D h) :
    ∀ᶠ x in T.points 0 (T.collar i ε), ∀ t : S,
      T.packaged S ord D.root x t = (T.wide S).eval (pairOrd ord) D.root (pack x t.val) := by
  cases D with
  | pair f =>
    filter_upwards [(ho.higher (Fin.zero_le i)).mem.filter_mono (T.collar_zone i 0 he)] with x hx t
    exact CompactJet.apply S (fun u hu => (hl (Tree.sign (T.point ord x)) (ord x,u) ⟨hx,hu⟩).continuousAt) t
  | step V I H =>
    exact (T.packaged_joint hv.1).filter_mono (T.collar_annulus_of (j := top h)
      (by change (top h).val ≤ i.val; unfold top; simp only; omega)
      (by unfold top; simp only; omega) 0 he)
omit [NormedSpace ℂ Y] [NormedSpace ℂ X] [m.NeBot] in
lemma mean_growth (hv : (T.wide S).JointRow (pairOrd ord) i V)
    (hg : (T.wide S).Growth i 0 ((T.wide S).annulus i) ((T.wide S).eval (pairOrd ord) V)) :
    T.Growth i 0 (T.annulus i) (T.eval ord (Tree.meanRow M V)) := by
  obtain ⟨H,hH,K,hK,he⟩ := hg
  refine ⟨H,hH,K+‖M‖,add_nonneg hK (norm_nonneg _),?_⟩
  filter_upwards [T.packaged_joint hv,(T.every_wide S (O := T.annulus i)).mp he] with x hx he
  rw [eval_mean,show H*(T.Z i x).re+(K+‖M‖)=‖M‖+(H*(T.Z i x).re+K) by ring,Real.exp_add]
  exact mean_norm M (Real.exp_pos _).le fun t => by rw [hx]; exact he _ t.property
omit [NormedSpace ℂ Y] [NormedSpace ℂ X] [m.NeBot] in
lemma mean_pole_growth [Nonempty S] (hv : (T.wide S).JointRow (pairOrd ord) i V)
    (hg : (T.wide S).PoleGrowth i 0 ((T.wide S).annulus i) ((T.wide S).eval (pairOrd ord) V)) :
    T.PoleGrowth i 0 (T.annulus i) (T.eval ord (Tree.meanRow M V)) := by
  obtain ⟨N,H,hH,K,hK,he⟩ := hg
  refine ⟨N,H,hH,K+‖M‖,add_nonneg hK (norm_nonneg _),?_⟩
  filter_upwards [T.packaged_joint hv,(T.every_wide S (O := T.annulus i)).mp he] with x hx he
  rw [eval_mean,show H*T.re i x+(K+‖M‖)=‖M‖+(H*T.re i x+K) by ring,Real.exp_add]
  obtain ⟨t,ht⟩ := max_norm M (T.packaged S ord V x)
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  rw [mul_left_comm,hx]
  exact mul_le_mul_of_nonneg_left (he t.val t.property) (Real.exp_pos _).le
variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [Nonempty S]
omit [NormedSpace ℂ X] in
theorem mean_regular (ho : T.OnBand ord K 0) (hv : (T.wide S).JointRow (pairOrd ord) i V)
    (hg : (T.wide S).RowRegular i ((T.wide S).eval (pairOrd ord) V)) :
    T.RowRegular i (T.eval ord (Tree.meanRow M V)) := by
  have hh := T.joint_path ho hv
  refine ⟨⟨hh.mono (fun x hx => smooth_mean M hx),T.mean_pole_growth M hv hg.pole.growth,?_⟩,
    fun hi => T.mean_growth M hv (hg.outer hi)⟩
  obtain ⟨ε,he,r,hr,hc⟩ := hg.pole.costs
  refine ⟨ε,he,r/2,half_pos hr,?_⟩
  filter_upwards [hh,(T.every_wide S (O := T.annulus i)).mp hc,
    T.cost i 0 (T.annulus i) he (half_pos hr) (norm_nonneg M),
    (T.val_large i 0 (T.annulus i)).eventually_ge_atTop 0] with x hx hc hw hn
  obtain ⟨v,hd,hv⟩ := dbar_mean M hx
  change delta (T.eval ord (Tree.meanRow M V)) x = M v at hd
  rw [hd]
  obtain ⟨t,ht⟩ := max_norm M v
  have hs := hc _ t.property
  change T.LocalCost i ε r x (CauchyGreen.dbar (fun w => T.loose V x.1 (w,ord (x.1,w),t.val)) x.2) at hs
  rw [← hv t] at hs
  rcases hs with hz | ⟨W,hW,hb⟩
  · rw [hz,norm_zero,mul_zero] at ht
    exact .inl (norm_le_zero_iff.mp ht)
  obtain ⟨_,hj,_,hk⟩ := hw W hW
  refine .inr ⟨W,hW,ht.trans ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_)⟩
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_nonneg (norm_nonneg M) (add_nonneg hj hn)]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.AverageRows
section -- module Hilbert16.Flags.AverageFits
noncomputable section
open Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer CompactJet
variable {α : Type} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p) {i : Fin (n+1)}
  [NormedAddCommGroup X] {S : Set X} [CompactSpace S]
  (M : C(S,ℂ) →L[ℂ] ℂ) {ord : β × ℂ → Y} {V : Point n (Y × X) → ℂ}
  {H : ℝ → Tree n (Y × X) q} {I : Finset ℝ} {x : β × ℂ}
omit [CompactSpace S] in
lemma averaged_cutoff
    (hv : ∀ t : S, T.packaged S ord V x t = (T.wide S).eval (pairOrd ord) V (pack x t.val))
    (hh : ∀ j ∈ I, ∀ t : S, T.packaged S ord (H j).root x t =
      (T.wide S).eval (pairOrd ord) (H j).root (pack x t.val)) :
    ∃ v : C(S,ℂ), T.eval ord (Tree.meanRow M V) x -
      T.partialSum ord i I (fun j => Tree.average M (H j)) x = M v ∧
      ∀ t : S, v t = ((T.wide S).eval (pairOrd ord) V -
        (T.wide S).partialSum (pairOrd ord) i I H) (pack x t.val) := by
  refine ⟨T.packaged S ord V x - ∑ j ∈ I, Expansion.weight (T.Z i) (-j) x •
    T.packaged S ord (H j).root x,?_,?_⟩
  · simp only [partialSum,Finset.sum_apply,Pi.mul_apply,Tree.average_root,eval_mean,map_sub,map_sum,map_smul,smul_eq_mul]
  intro t
  simp only [ContinuousMap.sub_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,hv,Pi.sub_apply,
    partialSum,Finset.sum_apply,Pi.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [hh j hj]
  rfl
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℝ X]
  [NormedSpace ℂ Y] [NormedSpace ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [m.NeBot] [Nonempty S]
  {K : Set Y} {D : Tree n (Y × X) q} {h : q ≤ n+1}
theorem fits_average (hl : D.Legal (K ×ˢ S)) (ho : T.OnBand ord K 0)
    (hv : (T.wide S).JointRows (pairOrd ord) D h) (hg : (T.wide S).Fits (pairOrd ord) D h) :
    T.Fits ord (D.average M) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨T.mean_regular M ho hv.1 hg.1,fun t => ih t (hl.2 t) (hv.2 t) (hg.2.1 t),?_⟩
    intro d ε he
    let i := top h
    obtain ⟨C,hC⟩ := hg.2.2 d ε he
    have hk := T.collar_annulus i 0 he
    have hr := (T.packaged_joint hv.1).filter_mono hk
    have ht := (eventually_all_finset (I.cut d)).mpr fun j _ =>
      T.packaged_rows (hl.2 j) ho (i := i) rfl he (hv.2 j)
    refine ⟨‖M‖+C,?_⟩
    filter_upwards [hr,ht,(T.every_wide S (O := T.collar i ε)).mp hC] with x hr ht hC
    obtain ⟨v,hv,ht⟩ := T.averaged_cutoff M (i := i) (V := V) hr ht
    change ‖T.eval ord (Tree.meanRow M V) x-T.partialSum ord i (I.cut d) (fun j => Tree.average M (H j)) x‖ ≤ _
    rw [hv,add_sub_assoc,Real.exp_add]
    exact mean_norm M (Real.exp_pos _).le fun t => by rw [ht]; exact hC _ t.property
omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [m.NeBot] [Nonempty S] in
theorem concentrates_average (hl : D.Legal (K ×ˢ S))
    (hv : (T.wide S).JointRows (pairOrd ord) D h)
    (hc : (T.wide S).Concentrates (pairOrd ord) (K ×ˢ S) D h) :
    T.Concentrates ord K (D.average M) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,?_⟩
    · intro u hu y hy ho
      rw [Tree.average_root,Tree.average_center]
      have ha : ∀ t ∈ S, ContinuousAt D.centerValue (y,t) := by
        rw [Tree.center_array]
        exact fun t ht => (hl.analytic_array _ _ ⟨hy,ht⟩).continuousAt
      have ht : Tendsto (T.packaged S ord D.root) u (𝓝 (bundle S D.centerValue y)) := by
        refine Metric.tendsto_nhds.mpr fun ε he => ?_
        have hj := T.wide_limit S (isCompact_iff_compactSpace.mpr inferInstance) ha hu ho
          (fun hk t ht hv => hc.1 hk (y,t) ⟨hy,ht⟩ hv) (half_pos he)
        filter_upwards [(T.packaged_joint hv.1).filter_mono hu,hj] with x hx hj
        rw [dist_eq_norm]
        refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos he).le).mpr fun t => ?_) (half_lt_self he)
        rw [ContinuousMap.sub_apply,hx,CompactJet.apply S ha]
        exact hj _ t.property
      exact M.continuous.continuousAt.tendsto.comp ht
    cases D
    exact ih (hl.2 0) (hv.2 0) hc.2
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.AverageFits
section -- module Hilbert16.Flags.TransferFamily
noncomputable section
open Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer CompactJet
variable {α : Type} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) {A B U p : ℝ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
public def JointAll (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y q) (h : q ≤ n+1) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → T.JointRows ord D h
public def OuterAll (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (V : Point n Y → ℂ) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
    ∀ᶠ x in T.points 0 (T.zone (Fin.last n)), AnalyticAt ℂ V (T.point ord x)
public structure Family (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y (n+1)) : Prop where
  tree : L.Certified bg J D le_rfl
  clean : D.Clean
  concentrates : ∀ᶠ A in atTop, L.ConcentratesAll A bg J D le_rfl
  joint : ∀ᶠ A in atTop, L.JointAll A bg J D le_rfl
  outer : ∀ᶠ A in atTop, L.OuterAll A bg J D.root
variable {L} {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y (n+1)} {V : Point n Y → ℂ}
omit [NormedSpace ℝ Y] in
lemma OuterAll.holo (h : L.OuterAll A bg J V) : L.HoloAll A bg J V := by
  intro β m _ B U p T ord K hi
  have hh := eventually_all.mpr fun j => (T.Z_hol (Fin.le_last j) 0).filter_mono (T.sectors 0 _)
  filter_upwards [h T hi,hh,(hi.band.higher (Fin.zero_le (Fin.last n))).hol] with x hx hz ho
  exact hx.comp_of_eq ((AnalyticAt.pi hz).prod ho) rfl
lemma Family.holo (h : L.Family bg J D) : ∀ᶠ A in atTop, L.HoloAll A bg J D.root :=
  h.outer.mono fun _ h => h.holo
lemma Family.restrict (h : L.Family bg J D) (hk : K ⊆ J) : L.Family bg K D := by
  refine ⟨h.tree.restrict hk,h.clean,h.concentrates.mono (fun _ h => h.restrict hk),?_,?_⟩
  · filter_upwards [h.joint] with A ha
    intro β m _ B U p T ord W hi
    exact ha T (hi.mono hk)
  filter_upwards [h.outer] with A ha
  intro β m _ B U p T ord W hi
  exact ha T (hi.mono hk)
lemma Family.analytic_center (h : L.Family bg J D) : AnalyticOnNhd ℂ D.centerValue J := by
  rw [Tree.center_array]
  exact h.tree.legal.analytic_array _
variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] {S : Set X} [CompactSpace S]
  (M : C(S,ℂ) →L[ℂ] ℂ) {E : Tree n (Y × X) (n+1)}
omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
lemma analytic_meanRow {V : Point n (Y × X) → ℂ} {y : Point n Y}
    (h : ∀ t ∈ S, AnalyticAt ℂ V (y.1,y.2,t)) : AnalyticAt ℂ (Tree.meanRow M V) y := by
  let g : Point n Y × X → ℂ := fun u => V (u.1.1,u.1.2,u.2)
  have hg (t) (ht : t ∈ S) : AnalyticAt ℂ g (y,t) :=
    (h t ht).comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
  exact analytic_mean M hg
theorem Family.average [Nonempty S] [CompleteSpace Y] [IsScalarTower ℝ ℂ Y]
    (h : L.Family (fun i => bg i ∘ Prod.fst) (J ×ˢ S) E) :
    L.Family bg J (Tree.average M E) := by
  have hs : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have : (𝓟 S).NeBot := principal_neBot_iff.mpr (nonempty_subtype.mp inferInstance)
  refine ⟨⟨h.tree.legal.average M,?_⟩,h.clean.average M,?_,?_,?_⟩
  · filter_upwards [h.joint,h.tree.fits] with A hj hf
    intro β m _ B U p T ord K hi
    have hw := hi.wide S hs
    exact T.fits_average M (h.tree.legal.restrict hw.subset) hi.band (hj _ hw) (hf _ hw)
  · filter_upwards [h.joint,h.concentrates] with A hj hc
    intro β m _ B U p T ord K hi
    have hw := hi.wide S hs
    exact T.concentrates_average M (h.tree.legal.restrict hw.subset) (hj _ hw) (hc _ hw)
  · filter_upwards [h.joint] with A hj
    intro β m _ B U p T ord K hi
    exact T.joint_average M (hj _ (hi.wide S hs))
  filter_upwards [h.outer] with A ho
  intro β m _ B U p T ord K hi
  rw [Tree.average_root]
  filter_upwards [(T.every_wide S (O := T.zone (Fin.last n))).mp (ho _ (hi.wide S hs))] with x hx
  exact analytic_meanRow M hx
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.TransferFamily
section -- module Hilbert16.Flags.FamilyOperation
noncomputable section
open Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type} {β X Y I : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
namespace Moving
variable (T : L.Moving m A B U p drift) {ord : β × ℂ → Y} {h : q ≤ n+1}
lemma joint_zero (h : q ≤ n+1) : T.JointRows ord 0 h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨Eventually.of_forall fun _ => contDiffAt_const,fun _ => ih _⟩
lemma joint_sum {P : Type} (s : Finset P) {H : P → Tree n Y q}
    (hg : ∀ j ∈ s, T.JointRows ord (H j) h) : T.JointRows ord (Tree.sum s H) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,fun t => ih fun j hj => (hg j hj).2 t⟩
    filter_upwards [(eventually_all_finset s).mpr (fun j hj => (hg j hj).1)] with x hx
    have he : T.loose (Tree.sum s H).root x.1 = fun z => ∑ j ∈ s, T.loose (H j).root x.1 z := by
      funext z
      simp only [Tree.sum_root,loose,Finset.sum_apply]
    rw [he]
    exact ContDiffAt.sum hx
lemma joint_product {D E : Tree n Y q} (hf : T.JointRows ord D h) (hg : T.JointRows ord E h) :
    T.JointRows ord (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,fun t => T.joint_sum _ fun a _ => ih (hf.2 a.1) (hg.2 a.2)⟩
    filter_upwards [hf.1,hg.1] with x hf hg
    exact hf.mul hg
lemma joint_mixed {D : I → Tree n Y (q+1)} {E : Tree n Y q}
    (hf : ∀ j t, T.JointRows ord ((D j).next t) h) (hg : T.JointRows ord E h) (w : List I) (t : ℝ) :
    T.JointRows ord ((Tree.mixed D E w).next t) h := by
  induction w generalizing t with
  | nil =>
    change T.JointRows ord (if t=0 then E else 0) h
    split
    · exact hg
    exact T.joint_zero h
  | cons i w ih =>
    have hd (s) : T.JointRows ord ((D i).increment.next s) h := by
      change T.JointRows ord (if s=0 then 0 else (D i).next s) h
      split
      · exact T.joint_zero h
      exact hf i s
    exact T.joint_sum _ fun u _ => T.joint_product (hd u.1) (ih u.2)
variable [Fintype I] [DecidableEq I] {S : Set (I → ℂ)} {F : (I → ℂ) → ℂ} {D : I → Tree n Y q}
theorem joint_operation (hd : ∀ i, (D i).Clean) (hj : ∀ i, T.JointRows ord (D i) h)
    (hc : T.CompactFeed ord S D h) (hf : AnalyticOnNhd ℂ F S) :
    T.JointRows ord (Tree.operation D hd F) h := by
  induction q generalizing F with
  | zero => trivial
  | succ q ih =>
    constructor
    · obtain ⟨K,hk,_,hv⟩ := hc.1
      filter_upwards [eventually_all.mpr (fun i => (hj i).1),hv] with x hs hv
      exact ContDiffAt.comp (f := fun u i => T.loose (D i).root x.1 u) (x.2,ord x)
        ((hf _ (hk hv)).restrictScalars (𝕜 := ℝ)).contDiffAt (contDiffAt_pi.mpr hs)
    intro t
    exact T.joint_sum _ fun w _ => T.joint_mixed (fun j => (hj j).2)
      (ih _ (fun j => (hj j).2 0) hc.2 (analytic_divided hf w)) w t
end Moving
variable [NormedSpace ℂ Y] [Fintype I] [DecidableEq I] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  {F : (I → ℂ) → ℂ} {D : I → Tree n Y (n+1)}
theorem Family.operation (hd : ∀ i, L.Family bg J (D i)) (hf : ∀ y ∈ J, AnalyticAt ℂ F (Tree.tipFeed D y)) :
    L.Family bg J (Tree.operation D (fun i => (hd i).clean) F) := by
  let S := {u | AnalyticAt ℂ F u}
  have hs : IsOpen S := isOpen_analyticAt ℂ F
  have ht : MapsTo (Tree.tipFeed D) J S := hf
  have ha : AnalyticOnNhd ℂ F S := fun _ h => h
  have hc := eventually_all.mpr fun i => (hd i).concentrates
  have hk : ∀ᶠ A in atTop, L.CompactAll A bg J S D le_rfl := hc.mono fun _ h => ConcentratesAll.compact h (fun i => (hd i).tree.legal) ht hs
  refine ⟨Certified.operation (fun i => (hd i).tree) _ ht hk ha,Tree.operation_clean _ _ _,?_,?_,?_⟩
  · exact hc.mono fun _ h => ConcentratesAll.operation h _ (fun y hy => (hf y hy).continuousAt)
  · filter_upwards [eventually_all.mpr (fun i => (hd i).joint),hk] with A hj hk
    intro β m _ B U p T ord K hi
    exact T.joint_operation _ (fun i => hj i T hi) (hk T hi) ha
  filter_upwards [eventually_all.mpr (fun i => (hd i).outer),hk] with A hj hk
  intro β m _ B U p T ord K hi
  obtain ⟨V,hv,_,he⟩ := (hk T hi).1
  change ∀ᶠ x in T.points 0 (T.annulus (Fin.last n)), Tree.feed D (T.point ord x) ∈ V at he
  rw [T.annulus_last] at he
  rw [Tree.operation_root]
  filter_upwards [he,eventually_all.mpr (fun i => hj i T hi)] with x hx hf
  exact (ha _ (hv hx)).comp_of_eq (AnalyticAt.pi hf) rfl
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FamilyOperation
section -- module Hilbert16.Flags.FeedAtom
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Exponent
variable {q : ℕ} {e : Exponent (q+1)}
lemma head_nonneg (h : 0 ≤ e) : 0 ≤ head e :=
  le_of_not_gt (fun hn => h.not_gt (lt_iff.mpr (Or.inl hn)))
lemma tail_nonneg (h : 0 ≤ e) (hz : head e = 0) : 0 ≤ tail e :=
  le_of_not_gt (fun hn => h.not_gt (lt_iff.mpr (Or.inr ⟨hz,hn⟩)))
end Hilbert16.Flags.Exponent
namespace Hilbert16.Transfer.Tree
open Flags Exponent
variable {n q : ℕ} {Y : Type}
theorem clean_zero : (0 : Tree n Y q).Clean := by
  induction q with
  | zero => rfl
  | succ q ih => exact ⟨fun _ h => h.elim,ih⟩
theorem center_atom (h : q ≤ n+1) (e : Exponent q) (f : Y → ℂ) :
    (atom h e f).centerValue = if 0 = e then f else 0 := by
  rw [center_array,atom_array]
theorem clean_atom (h : q ≤ n+1) {e : Exponent q} (he : 0 ≤ e) (f : Y → ℂ) :
    (atom h e f).Clean := by
  induction q with
  | zero => trivial
  | succ q ih =>
    constructor
    · rintro _ ⟨_,rfl⟩
      exact head_nonneg he
    rw [atom_next]
    split
    · rename_i hz
      exact ih _ (tail_nonneg he hz.symm)
    exact clean_zero
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout
open Transfer Generated Exponent
variable {α : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
theorem concentrates_atom (h : q ≤ n+1) {e : Exponent q} (he : 0 ≤ e)
    {g : Y → ℂ} (hg : ∀ y ∈ J, ContinuousAt g y) :
    ∀ᶠ A in atTop, L.ConcentratesAll A bg J (Tree.atom h e g) h := by
  induction q with
  | zero => exact Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ _ => trivial
  | succ q ih =>
    let h' := (Nat.le_succ _).trans h
    have hc : ∀ᶠ A in atTop, L.ConcentratesAll A bg J ((Tree.atom h e g).next 0) h' := by
      rw [Tree.atom_next]
      split
      · rename_i hz
        exact ih h' (tail_nonneg he hz.symm)
      filter_upwards [] with A
      intro β m _ B U p T ord K hi
      exact T.concentrates_zero _
    filter_upwards [hc,eventually_gt_atTop (0:ℝ),eventually_buffers (extend h e)] with A hc hA hb
    intro β m _ B U p T ord K hi
    refine ⟨?_,hc T hi⟩
    intro k hk y hy ho
    have ht := (hg y (hi.subset hy)).tendsto.comp ho
    rw [Tree.center_atom,T.atom_eval]
    rcases he.eq_or_lt with rfl|he
    · simpa using ht
    rw [if_neg he.ne]
    have hz := (T.character_small h hA he hb 0).mono_left (hk.trans (T.annulus_zone _ _))
    have hh := hz.mul ht
    rw [zero_mul] at hh
    exact hh
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FeedAtom
section -- module Hilbert16.Flags.FamilyAtoms
noncomputable section
open Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
  [IsScalarTower ℝ ℂ Y] {g : Y → ℂ} {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
namespace Moving
variable (T : L.Moving m A B U p) [m.NeBot] {ord : β × ℂ → Y}
theorem joint_atom (h : q ≤ n+1) (e : Exponent q)
    (ho : T.OnBand ord K 0) (hg : AnalyticOnNhd ℂ g K) :
    T.JointRows ord (Tree.atom h e g) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    constructor
    · apply Joint.row
      filter_upwards [(ho.higher (Fin.zero_le (top h))).mem,T.character_hol h e 0] with x hx hz
      have ha : AnalyticAt ℂ (T.loose (Tree.atom h e g).root x.1) (x.2,ord x) :=
        (hz.comp_of_eq analyticAt_fst rfl).mul ((hg _ hx).comp_of_eq analyticAt_snd rfl)
      exact ha.restrictScalars.contDiffAt
    intro t
    rw [Tree.atom_next]
    split
    · exact ih _ _
    exact T.joint_zero _
variable {P I : Type} [Fintype P] [Fintype I] {H : P → Space Y I ℂ → ℂ}
open scoped Classical
theorem joint_generated (h : q ≤ n+1) (a : Generators q P I)
    (hA : 0 < A) (hb : ∀ j, Buffers A (extend h (a.step j)))
    (ho : T.OnBand ord J 0) (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
    T.JointRows ord (Tree.generated h a H) h := by
  induction q generalizing P I with
  | zero => trivial
  | succ q ih =>
    have ht := ho.higher (Fin.zero_le (top h))
    constructor
    · apply Joint.row
      let χ := character (T.stack h)
      let R := a.inputs χ
      have hr : Tendsto R (T.points 0 (T.zone (top h))) (𝓝 0) :=
        tendsto_pi_nhds.mpr fun j => T.character_small h hA (a.pos j) (hb j) 0
      have hl : ∀ᶠ x in T.points 0 (T.zone (top h)), AnalyticAt ℂ (fun w => R (x.1,w)) x.2 := by
        filter_upwards [eventually_all.mpr (fun j => T.character_hol h (a.step j) 0)] with x hx
        exact AnalyticAt.pi hx
      have he (u : P) : ∀ᶠ x in T.points 0 (T.zone (top h)), AnalyticAt ℂ
          (fun w : ℂ × Y => χ (.ofAdd (a.shift u)) (x.1,w.1)*H u (w.2,R (x.1,w.1))) (x.2,ord x) := by
        obtain ⟨C,hC⟩ := bounded_compact (fun y hy => ha y hy u) ht.compact ht.mem hr
        filter_upwards [hC,hl,T.character_hol h (a.shift u) 0] with x hx hr hz
        exact (hz.comp_of_eq analyticAt_fst rfl).mul
          (hx.2.comp_of_eq (analyticAt_snd.prod (hr.comp_of_eq analyticAt_fst rfl)) rfl)
      filter_upwards [eventually_all.mpr he] with x hx
      exact (Finset.analyticAt_fun_sum _ (fun u _ => hx u)).restrictScalars.contDiffAt
    intro t
    rw [Tree.generated,Tree.next]
    split
    · refine ih _ _ ?_ (fun _ hy => a.fn_analytic (ha _ hy) t)
      intro j
      change Buffers A (extend _ (Exponent.tail (a.step j.val)))
      rw [extend_tail h j.2]
      exact hb j.val
    exact T.joint_zero _
end Moving
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma analytic_atom {x : Point n Y} (h : q ≤ n+1) (e : Exponent q) (hg : AnalyticAt ℂ g x.2) :
    AnalyticAt ℂ (Tree.atom h e g).root x := by
  rw [Tree.atom_root]
  refine AnalyticAt.mul ?_ (hg.comp_of_eq analyticAt_snd rfl)
  change AnalyticAt ℂ (fun z : Point n Y => Complex.exp (-∑ i, (ofLex e i:ℂ)*z.1 (down h i))) x
  refine (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ?_).neg.cexp
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (down h i)).analyticAt _).comp analyticAt_fst
theorem Family.atom {e : Exponent (n+1)} (he : 0 ≤ e) (hg : AnalyticOnNhd ℂ g J) :
    L.Family bg J (Tree.atom le_rfl e g) := by
  refine ⟨certified_atom _ _ hg,Tree.clean_atom _ he _,concentrates_atom _ he (fun y hy => (hg y hy).continuousAt),
    Eventually.of_forall ?_,Eventually.of_forall ?_⟩
  · intro A β m _ B U p T ord K h
    exact T.joint_atom _ _ h.band (hg.mono h.subset)
  intro A β m _ B U p T ord K h
  filter_upwards [(h.band.higher (Fin.zero_le (Fin.last n))).mem] with x hx
  exact analytic_atom _ _ (hg _ (h.subset hx))
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FamilyAtoms
section -- module Hilbert16.Flags.FamilyPull
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
variable {n q : ℕ} {X Y : Type} (g : X → Y)
public def mapOrd {q : ℕ} : Tree n Y q → Tree n X q
  | .pair f => .pair (fun σ => f σ ∘ g)
  | .step V I H => .step (V ∘ Prod.map id g) I fun t => mapOrd (H t)
lemma mapOrd_root (D : Tree n Y q) : (mapOrd g D).root = D.root ∘ Prod.map id g := by cases D <;> rfl
lemma mapOrd_center (D : Tree n Y q) : (mapOrd g D).centerValue = D.centerValue ∘ g := by
  induction D with
  | pair => rfl
  | step _ _ _ ih => exact ih 0
@[simp] lemma mapOrd_zero : mapOrd g (0 : Tree n Y q) = 0 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [zero_step,mapOrd,ih]; rfl
variable {D : Tree n Y q}
lemma Clean.mapOrd (h : D.Clean) : (mapOrd g D).Clean := by
  induction D with
  | pair => exact funext fun x => congrFun h (g x)
  | step _ _ _ ih => exact ⟨h.1,ih 0 h.2⟩
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  {g} {J : Set X} {K : Set Y}
lemma Legal.mapOrd (h : D.Legal K) (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J K) :
    (D.mapOrd g).Legal J := by
  induction D with
  | pair => exact fun σ _ hx => (h σ _ (hm hx)).comp (hg _ hx)
  | step V S H ih =>
    refine ⟨?_,fun t => ih t (h.2 t)⟩
    intro t ht
    change Tree.mapOrd g (H t) = 0
    rw [h.1 t ht,mapOrd_zero]
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {ord : β × ℂ → X} {D : Tree n Y q} {h : q ≤ n+1} {g : X → Y}
namespace Moving
variable (T : L.Moving m A B U p)
lemma eval_mapOrd : T.eval ord (Tree.mapOrd g D).root = T.eval (g ∘ ord) D.root := by
  rw [Tree.mapOrd_root]; rfl
lemma fits_mapOrd (hf : T.Fits (g ∘ ord) D h) : T.Fits ord (Tree.mapOrd g D) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨hf.1,fun t => ih t (hf.2.1 t),fun d ε he => ?_⟩
    simp only [partialSum,eval_mapOrd]
    exact hf.2.2 d ε he
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  {bg : Fin (n+1) → Y → ℂ} {J W : Set X} {K : Set Y}
lemma Inputs.compose {T : L.Moving m A B U p} (h : T.Inputs (fun i => bg i ∘ g) J W ord)
    (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J K) : T.Inputs bg K (g '' W) (g ∘ ord) := by
  refine ⟨image_subset_iff.mpr (fun _ hx => hm (h.subset hx)),
    ⟨h.band.compact.image_of_continuousOn (hg.continuousOn.mono h.subset),
      h.band.mem.mono (fun _ hx => mem_image_of_mem _ hx),?_⟩,h.background,h.control⟩
  filter_upwards [h.band.mem,h.band.hol] with x hx ho
  exact (hg _ (h.subset hx)).comp_of_eq ho rfl
lemma concentrates_mapOrd (hg : AnalyticOnNhd ℂ g W) (hc : T.Concentrates (g ∘ ord) (g '' W) D h) :
    T.Concentrates ord W (Tree.mapOrd g D) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨?_,ih 0 hc.2⟩
    intro k hk y hy ho
    rw [eval_mapOrd,Tree.mapOrd_center]
    exact hc.1 hk _ (mem_image_of_mem _ hy) ((hg _ hy).continuousAt.tendsto.comp ho)
variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y]
  [CompleteSpace Y] [m.NeBot]
lemma joint_mapOrd (ho : T.OnBand ord W 0) (hg : AnalyticOnNhd ℂ g W)
    (hc : T.JointRows (g ∘ ord) D h) : T.JointRows ord (Tree.mapOrd g D) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨?_,fun t => ih t (hc.2 t)⟩
    filter_upwards [(ho.higher (Fin.zero_le (top h))).mem.filter_mono (T.annulus_zone _ _),hc.1] with x hx hc
    have ha : AnalyticAt ℂ (fun w : ℂ × X => (w.1,g w.2)) (x.2,ord x) :=
      analyticAt_fst.prod ((hg _ hx).comp_of_eq analyticAt_snd rfl)
    exact ContDiffAt.comp (f := fun w : ℂ × X => (w.1,g w.2)) (x.2,ord x) hc ha.restrictScalars.contDiffAt
end Moving
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedSpace ℝ X] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set X} {K : Set Y} {D : Tree n Y (n+1)}
theorem Family.mapOrd (h : L.Family bg K D) (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J K) :
    L.Family (fun i => bg i ∘ g) J (Tree.mapOrd g D) := by
  refine ⟨⟨h.tree.legal.mapOrd hg hm,?_⟩,h.clean.mapOrd g,?_,?_,?_⟩
  · filter_upwards [h.tree.fits] with A hf
    intro β m _ B U p T ord W hi
    exact T.fits_mapOrd (hf _ (hi.compose hg hm))
  · filter_upwards [h.concentrates] with A hc
    intro β m _ B U p T ord W hi
    exact T.concentrates_mapOrd (hg.mono hi.subset) (hc _ (hi.compose hg hm))
  · filter_upwards [h.joint] with A hj
    intro β m _ B U p T ord W hi
    exact T.joint_mapOrd hi.band (hg.mono hi.subset) (hj _ (hi.compose hg hm))
  filter_upwards [h.outer] with A ho
  intro β m _ B U p T ord W hi
  rw [Tree.mapOrd_root]
  filter_upwards [(hi.band.higher (Fin.zero_le (Fin.last n))).mem,ho _ (hi.compose hg hm)] with x hx hc
  exact hc.comp_of_eq (analyticAt_fst.prod ((hg _ (hi.subset hx)).comp_of_eq analyticAt_snd rfl)) rfl
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FamilyPull
section -- module Hilbert16.Flags.FamilyGerm
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)
public def ambient : Filter (Point n Y) where
  sets := {s | ∃ J ∈ 𝓝 y, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
    (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
      ∀ᶠ x in T.points 0 (T.zone (Fin.last n)), T.point ord x ∈ s}
  univ_sets := ⟨univ,univ_mem,Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ _ => univ_mem⟩
  sets_of_superset := by
    rintro _ _ ⟨J,hJ,h⟩ ht
    refine ⟨J,hJ,?_⟩
    filter_upwards [h] with A h β m _ B U p T ord K hi
    exact (h T hi).mono fun _ hx => ht hx
  inter_sets := by
    rintro _ _ ⟨J,hJ,h⟩ ⟨K,hK,g⟩
    refine ⟨J ∩ K,inter_mem hJ hK,?_⟩
    filter_upwards [h,g] with A h g β m _ B U p T ord W hi
    exact (h T (hi.mono inter_subset_left)).and (g T (hi.mono inter_subset_right))
lemma ambient_snd : Tendsto Prod.snd (L.ambient bg y) (𝓝 y) := by
  intro s hs
  refine ⟨s,hs,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  exact (hi.band.higher (Fin.zero_le (Fin.last n))).mem.mono fun _ hx => hi.subset hx
variable [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {g : X → Y}
lemma ambient_map [CompleteSpace Y] (hg : AnalyticAt ℂ g x) :
    Tendsto (Prod.map id g) (L.ambient (fun i => bg i ∘ g) x) (L.ambient bg (g x)) := by
  rintro s ⟨J,hJ,h⟩
  let K := {x | AnalyticAt ℂ g x ∧ g x ∈ J}
  refine ⟨K,hg.eventually_analyticAt.and (hg.continuousAt.tendsto.eventually hJ),?_⟩
  filter_upwards [h] with A h β m _ B U p T ord W hi
  exact h T (hi.compose (fun _ hx => hx.1) (fun _ hx => hx.2))
public def append (z : Point n Y × X) : Point n (Y × X) := (z.1.1,z.1.2,z.2)
lemma ambient_append [LocallyCompactSpace X] (x : X) :
    Tendsto append ((L.ambient bg y) ×ˢ 𝓝 x) (L.ambient (fun i => bg i ∘ Prod.fst) (y,x)) := by
  rintro s ⟨U,hU,h⟩
  rw [nhds_prod_eq] at hU
  obtain ⟨J,hJ,K,hK,hU⟩ := mem_prod_iff.mp hU
  obtain ⟨S,hs,hS,hk⟩ := exists_compact_subset (isOpen_interior) (mem_interior_iff_mem_nhds.mpr hK)
  have : (𝓟 S).NeBot := principal_neBot_iff.mpr ⟨x,interior_subset hS⟩
  have hu : J ×ˢ S ⊆ U := fun w hw => hU ⟨hw.1,interior_subset (hk hw.2)⟩
  have he : ∀ᶠ w in L.ambient bg y, ∀ t ∈ S, append (w,t) ∈ s := by
    refine ⟨J,hJ,?_⟩
    filter_upwards [h] with A h β m _ B U p T ord W hi
    exact (T.every_wide S (O := T.zone (Fin.last n))).mp (h _ ((hi.wide S hs).mono hu))
  exact mem_prod_iff.mpr ⟨_,he,_,mem_interior_iff_mem_nhds.mp hS,fun w hw => hw.1 _ hw.2⟩
variable {L bg y} [NormedSpace ℝ Y] {D : Tree n Y (n+1)} {J : Set Y} (h : L.Family bg J D)
include h
theorem Family.ambient_analytic (hj : J ∈ 𝓝 y) : ∀ᶠ x in L.ambient bg y, AnalyticAt ℂ D.root x :=
  ⟨J,hj,h.outer⟩
theorem Family.ambient_limit (hj : J ∈ 𝓝 y) : Tendsto D.root (L.ambient bg y) (𝓝 (D.centerValue y)) := by
  intro s hs
  let W := J ∩ D.centerValue ⁻¹' interior s
  have hm : W ∈ 𝓝 y := inter_mem hj ((h.analytic_center _ (mem_of_mem_nhds hj)).continuousAt.tendsto
    (interior_mem_nhds.mpr hs))
  refine ⟨W,hm,?_⟩
  filter_upwards [h.concentrates] with A hc β m _ B U p T ord K hi
  rw [eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro u hu
  have hh := (hi.band.higher (Fin.zero_le (Fin.last n))).mem.filter_mono hu
  obtain ⟨t,ht,ho⟩ := hi.band.compact.ultrafilter_le_nhds' (u.map ord) hh
  rw [← T.annulus_last] at hu
  have hc := (hc T (hi.mono inter_subset_left)).1 hu t ht ho
  exact le_principal_iff.mpr (hc.eventually (mem_interior_iff_mem_nhds.mp (hi.subset ht).2))
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FamilyGerm
section -- module Hilbert16.Flags.RootContour
noncomputable section
open Function Set Filter Topology Metric Complex
open scoped Classical
namespace Hilbert16.Transfer.RootContour
open CompactJet
variable {b w : ℂ} {R : ℝ}
public def extend (f : C(sphere b R,ℂ)) (t : ℂ) := if h : t ∈ sphere b R then f ⟨t,h⟩ else 0
lemma extend_eq (f : C(sphere b R,ℂ)) {t} (ht : t ∈ sphere b R) : extend f t = f ⟨t,ht⟩ := dif_pos ht
lemma continuous_extend (f : C(sphere b R,ℂ)) : ContinuousOn (extend f) (sphere b R) :=
  continuousOn_iff_continuous_domRestrict.mpr (f.continuous.congr fun t => (extend_eq f t.property).symm)
public def integral (b : ℂ) (R : ℝ) (f : ℂ → ℂ) : ℂ := (2*Real.pi*I : ℂ)⁻¹ • circleIntegral f b R
lemma congr (h : 0 ≤ R) {f g : ℂ → ℂ} (he : EqOn f g (sphere b R)) : integral b R f = integral b R g := by
  unfold integral
  rw [circleIntegral.integral_congr h he]
public def contour (b : ℂ) (h : 0 ≤ R) : C(sphere b R,ℂ) →L[ℂ] ℂ :=
  let D : C(sphere b R,ℂ) →ₗ[ℂ] ℂ :=
    { toFun f := integral b R (extend f)
      map_add' f g := by
        have he : EqOn (extend (f+g)) (fun t => extend f t + extend g t) (sphere b R) := by
          intro _ ht; simp [extend_eq _ ht]
        rw [congr h he,integral,circleIntegral.integral_add ((continuous_extend f).circleIntegrable h)
          ((continuous_extend g).circleIntegrable h),smul_add]
        rfl
      map_smul' c f := by
        have he : EqOn (extend (c • f)) (fun t => c • extend f t) (sphere b R) := by
          intro _ ht; simp [extend_eq _ ht]
        rw [congr h he,integral,circleIntegral.integral_smul,smul_comm]
        rfl }
  D.mkContinuous R (fun f => circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const h
    (fun _ ht => by rw [extend_eq _ ht]; exact f.norm_coe_le_norm _))
lemma mean_eq (h : 0 ≤ R) {f : ℂ → ℂ} (hf : ContinuousOn f (sphere b R)) :
    CompactJet.mean (contour b h) f = integral b R f := by
  let v : C(sphere b R,ℂ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hf⟩
  rw [mean,pool_eq v (fun _ => rfl)]
  exact congr h fun _ ht => extend_eq v ht
lemma cauchy {H : ℂ → ℂ} (h : DifferentiableOn ℂ H (closedBall b R)) (hw : w ∈ ball b R) :
    integral b R (fun t => (t-w)⁻¹*H t) = H w :=
  (h.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
public structure Simple (b : ℂ) (R : ℝ) (F : ℂ → ℂ) (w : ℂ) : Prop where
  mem : w ∈ ball b R
  analytic : AnalyticOnNhd ℂ F (closedBall b R)
  zero : F w = 0
  simple : deriv F w ≠ 0
  unique : ∀ t ∈ closedBall b R, F t = 0 → t = w
variable {H F : ℂ → ℂ} (h : Simple b R F w)
include h
lemma Simple.pos : 0 < R := dist_nonneg.trans_lt h.mem
lemma Simple.circle {t : ℂ} (ht : t ∈ sphere b R) : F t ≠ 0 := by
  intro he
  have hu := h.unique _ (sphere_subset_closedBall ht) he
  exact (mem_ball.mp h.mem).ne (hu ▸ ht)
theorem Simple.integrate (hh : DifferentiableOn ℂ H (closedBall b R)) :
    integral b R (fun t => H t / F t) = H w / deriv F w := by
  let g := dslope F w
  have he (t) : (t-w)*g t = F t := by simpa [h.zero] using sub_smul_dslope F w t
  have hn (t) (ht : t ∈ closedBall b R) : g t ≠ 0 := by
    intro hz
    have hf : F t = 0 := by rw [← he,hz,mul_zero]
    rw [h.unique _ ht hf,show g w = deriv F w from dslope_same _ _] at hz
    exact h.simple hz
  have hg := (differentiableOn_dslope (mem_of_superset (isOpen_ball.mem_nhds h.mem) ball_subset_closedBall)).mpr
    h.analytic.differentiableOn
  rw [← dslope_same F w]
  refine Eq.trans ?_ (cauchy (H := H / dslope F w) (hh.div hg hn) h.mem)
  apply congr h.pos.le
  intro t _
  change H t / F t = (t-w)⁻¹*(H t / g t)
  rw [← he,div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv]
  ring
theorem Simple.mean (hh : AnalyticOnNhd ℂ H (closedBall b R)) :
    CompactJet.mean (contour b h.pos.le) (fun t => H t / F t) = H w / deriv F w := by
  rw [mean_eq h.pos.le]
  · exact h.integrate hh.differentiableOn
  exact (hh.continuousOn.mono sphere_subset_closedBall).div
    (h.analytic.continuousOn.mono sphere_subset_closedBall) (fun _ ht => h.circle ht)
theorem Simple.read (hh : AnalyticOnNhd ℂ H (closedBall b R)) :
    CompactJet.mean (contour b h.pos.le) (fun t => H t / F t) /
      CompactJet.mean (contour b h.pos.le) (fun t => 1 / F t) = H w := by
  rw [h.mean hh,h.mean (H := fun _ => 1) (fun _ _ => analyticAt_const)]
  simp [h.simple]
end Hilbert16.Transfer.RootContour
end
end -- module Hilbert16.Flags.RootContour
section -- module Hilbert16.Flags.RootPerturb
noncomputable section
open Function Set Filter Topology Metric Complex
namespace Hilbert16.Transfer.RootContour
open CompactJet
variable {b w : ℂ} {R : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {G : E × ℂ → ℂ} {a : E}
omit [CompleteSpace E] in
lemma vertical (ha : AnalyticAt ℂ G (a,b)) :
    deriv (fun t => G (a,t)) b = fderiv ℂ G (a,b) (0,1) := by
  exact (ha.differentiableAt.hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)).hasDerivAt.deriv
theorem simple_implicit (ha : AnalyticAt ℂ G (a,b)) (hz : G (a,b) = 0)
    (hd : deriv (fun t => G (a,t)) b ≠ 0) (hR : 0 < R) :
    ∃ r ∈ Ioo 0 R, ∃ v : E → ℂ, v a = b ∧ AnalyticAt ℂ v a ∧
      ∀ᶠ y in 𝓝 a, Simple b r (fun t => G (y,t)) (v y) := by
  have hi : (fderiv ℂ G (a,b) ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible := by
    rw [← (ha.differentiableAt.hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)).fderiv]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), by
      ext
      change (1:ℂ) * deriv (fun t => G (a,t)) b = _
      rw [one_mul]; rfl⟩
  have hc : ContDiffAt ℂ ⊤ G (a,b) := ha.contDiffAt
  let v := hc.implicitFunction top_ne_bot hi
  have hv : AnalyticAt ℂ v a := (hc.contDiffAt_implicitFunction top_ne_bot hi).analyticAt
  have he : v a = b := hc.implicitFunction_apply_self top_ne_bot hi
  have hu := hc.eventually_apply_eq_iff_implicitFunction top_ne_bot hi
  rw [hz] at hu
  have hf : ∀ᶠ x in 𝓝 (a,b), fderiv ℂ G x (0,1) ≠ 0 :=
    ((ha.fderiv.continuousAt.clm_apply continuousAt_const).eventually_ne ((vertical ha) ▸ hd))
  have hj := (hu.and (ha.eventually_analyticAt.and hf))
  rw [nhds_prod_eq] at hj
  obtain ⟨P,hP,Q,hQ,hj⟩ := mem_prod_iff.mp hj
  obtain ⟨d,hd,hQ⟩ := Metric.mem_nhds_iff.mp hQ
  let r := min R d / 2
  have hr : 0 < r := half_pos (lt_min hR hd)
  have hl : r < min R d := half_lt_self (lt_min hR hd)
  refine ⟨r,⟨hr,hl.trans_le (min_le_left _ _)⟩,v,he,hv,?_⟩
  have ht : Tendsto v (𝓝 a) (𝓝 b) := he ▸ hv.continuousAt.tendsto
  filter_upwards [hP,ht.eventually (ball_mem_nhds _ hr)] with y hy hw
  have hg (t) (ht : t ∈ closedBall b r) := hj (show (y,t) ∈ P ×ˢ Q from
    ⟨hy,hQ (closedBall_subset_ball (hl.trans_le (min_le_right _ _)) ht)⟩)
  have hm := hg (v y) (ball_subset_closedBall hw)
  refine ⟨hw,(fun t ht => (hg t ht).2.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl),hm.1.mpr rfl,
    ?_,fun t ht hz => ((hg t ht).1.mp hz).symm⟩
  exact (vertical hm.2.1).symm ▸ hm.2.2
public def disc (b : ℂ) (h : 0 ≤ R) (x : C(sphere b R,ℂ) × ℂ) : ℂ :=
  contour b h (bundle (sphere b R) (fun z : ℂ × ℂ => (z.2-z.1)⁻¹) x.2 * x.1)
lemma kernel {t : ℂ} (hw : w ∈ ball b R) (ht : t ∈ sphere b R) :
    AnalyticAt ℂ (fun z : ℂ × ℂ => (z.2-z.1)⁻¹) (w,t) := by
  refine (analyticAt_snd.sub analyticAt_fst).inv (sub_ne_zero.mpr ?_)
  change t ≠ w
  rintro rfl
  exact (mem_ball.mp hw).ne ht
theorem analytic_disc {h : 0 ≤ R} {u : C(sphere b R,ℂ)} (hw : w ∈ ball b R) :
    AnalyticAt ℂ (disc b h) (u,w) := by
  have hf := CompactJet.analytic (sphere b R) (fun _ ht => kernel hw ht)
  exact ((contour b h).analyticAt _).comp ((hf.comp_of_eq analyticAt_snd rfl).mul analyticAt_fst)
lemma disc_eq {h : 0 ≤ R} {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F (closedBall b R))
    (hw : w ∈ ball b R) : disc b h (pool (sphere b R) F,w) = F w := by
  refine Eq.trans ?_ (cauchy ha.differentiableOn hw)
  apply congr h
  intro t ht
  rw [extend_eq _ ht,ContinuousMap.mul_apply,CompactJet.apply _ (fun _ hu => (kernel hw hu).continuousAt)]
  have hg : pool (sphere b R) F ⟨t,ht⟩ = F t :=
    ODE.substitute_apply (fun u : sphere b R => (ha _ (sphere_subset_closedBall u.property)).continuousAt) _
  rw [hg]
public structure Solver (b : ℂ) (R : ℝ) (g : ℂ → ℂ) where
  r : ℝ
  pos : 0 < r
  lt : r < R
  v : C(sphere b R,ℂ) → ℂ
  value : v (pool (sphere b R) g) = b
  analytic : AnalyticAt ℂ v (pool (sphere b R) g)
  solves : ∀ᶠ u in 𝓝 (pool (sphere b R) g), ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F (closedBall b R) →
    pool (sphere b R) F = u → Simple b r F (v u)
theorem solver {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g (closedBall b R)) (hz : g b = 0)
    (hd : deriv g b ≠ 0) (hR : 0 < R) : Nonempty (Solver b R g) := by
  let u := pool (sphere b R) g
  let G := disc b hR.le
  have he : (fun w => G (u,w)) =ᶠ[𝓝 b] g :=
    (isOpen_ball.eventually_mem (mem_ball_self hR)).mono (fun _ hw => disc_eq ha hw)
  obtain ⟨r,hr,v,hv,hh,hs⟩ := simple_implicit (a := u) (G := G) (analytic_disc (mem_ball_self hR))
    (he.self_of_nhds.trans hz) (he.deriv_eq.symm ▸ hd) hR
  refine ⟨⟨r,hr.1,hr.2,v,hv,hh,?_⟩⟩
  filter_upwards [hs] with x hx F hF he
  have hl : closedBall b r ⊆ ball b R := closedBall_subset_ball hr.2
  have ht : EqOn (fun w => G (x,w)) F (ball b R) := by
    intro w hw
    rw [← he]
    exact disc_eq hF hw
  have ha : (fun w => G (x,w)) =ᶠ[𝓝 (v x)] F :=
    (isOpen_ball.eventually_mem (hl (ball_subset_closedBall hx.mem))).mono fun _ hw => ht hw
  exact ⟨hx.mem,hF.mono (hl.trans ball_subset_closedBall),ha.self_of_nhds.symm.trans hx.zero,
    ha.deriv_eq ▸ hx.simple,fun t ht' hz => hx.unique t ht' ((ht (hl ht')).trans hz)⟩
end Hilbert16.Transfer.RootContour
end
end -- module Hilbert16.Flags.RootPerturb
section -- module Hilbert16.Flags.FamilyDisc
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet
variable {α : Type} {X Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [LocallyCompactSpace X]
  {J : Set (Y × X)} {D : Tree n (Y × X) (n+1)} {S : Set X} [CompactSpace S]
omit [NormedSpace ℝ Y] [NormedSpace ℝ X] in
lemma compact_ambient {P : Point n (Y × X) → Prop}
    (h : ∀ t ∈ S, ∀ᶠ u in L.ambient (fun i => bg i ∘ Prod.fst) (y,t), P u) :
    ∀ᶠ w in L.ambient bg y, ∀ t ∈ S, P (append (w,t)) := by
  have hs : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have ha : ∀ᶠ z in (L.ambient bg y) ×ˢ 𝓝ˢ S, P (append z) :=
    hs.mem_prod_nhdsSet_of_forall fun t ht => (L.ambient_append bg y t).eventually (h t ht)
  exact eventually_prod_principal_iff.mp (ha.filter_mono (Filter.prod_mono le_rfl principal_le_nhdsSet))
public def fiber (D : Tree n (Y × X) (n+1)) (w : Point n Y) (t : X) := D.root (append (w,t))
public def baseFiber (D : Tree n (Y × X) (n+1)) (y : Y) (t : X) := D.centerValue (y,t)
variable (h : L.Family (fun i => bg i ∘ Prod.fst) J D)
  (hj : ∀ t ∈ S, J ∈ 𝓝 (y,t))
include h hj
omit [LocallyCompactSpace X] [CompactSpace S] in
lemma Family.analytic_baseFiber : AnalyticOnNhd ℂ (baseFiber D y) S :=
  fun t ht => (h.analytic_center _ (mem_of_mem_nhds (hj t ht))).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
theorem Family.analytic_fiber : ∀ᶠ w in L.ambient bg y, AnalyticOnNhd ℂ (fiber D w) S := by
  filter_upwards [compact_ambient (fun t ht => h.ambient_analytic (hj t ht))] with w hw t ht
  have hu : AnalyticAt ℂ (fun s : X => (w.1,w.2,s)) t := analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  exact (hw t ht).comp_of_eq hu rfl
theorem Family.fiber_limit : Tendsto (fun w => pool S (fiber D w)) (L.ambient bg y)
    (𝓝 (pool S (baseFiber D y))) := by
  have ha := h.analytic_baseFiber hj
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht : ∀ᶠ w in L.ambient bg y, ∀ t ∈ S, ‖fiber D w t - baseFiber D y t‖ ≤ ε/2 := by
    apply compact_ambient (P := fun z => ‖D.root z - baseFiber D y z.2.2‖ ≤ ε/2)
    intro t ht
    have hd := h.ambient_limit (hj t ht)
    have hb := (ha _ ht).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp
      (L.ambient_snd (fun i => bg i ∘ Prod.fst) (y,t)))
    have hh := (hd.sub hb).norm
    change Tendsto _ _ (𝓝 ‖D.centerValue (y,t) - D.centerValue (y,t)‖) at hh
    rw [sub_self,norm_zero] at hh
    exact hh.eventually_le_const (half_pos he)
  filter_upwards [h.analytic_fiber hj,ht] with w hw ht
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos he).le).mpr fun t => ?_) (half_lt_self he)
  have hg {g : X → ℂ} (hg : AnalyticOnNhd ℂ g S) : pool S g t = g t.val :=
    ODE.substitute_apply (fun u : S => (hg _ u.property).continuousAt) t
  rw [ContinuousMap.sub_apply,hg hw,hg ha]
  exact ht _ t.property
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FamilyDisc
section -- module Hilbert16.Flags.LocalFamily
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y I : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)
public def LocalFamily (D : Tree n Y (n+1)) := ∃ J ∈ 𝓝 y, L.Family bg J D
variable {L bg y} {J : Set Y} {D E : Tree n Y (n+1)} {G : I → Tree n Y (n+1)}
lemma LocalFamily.clean (h : L.LocalFamily bg y D) : D.Clean := h.choose_spec.2.clean
lemma LocalFamily.analytic_center (h : L.LocalFamily bg y D) : AnalyticAt ℂ D.centerValue y :=
  h.choose_spec.2.analytic_center _ (mem_of_mem_nhds h.choose_spec.1)
lemma LocalFamily.ambient_limit (h : L.LocalFamily bg y D) :
    Tendsto D.root (L.ambient bg y) (𝓝 (D.centerValue y)) := h.choose_spec.2.ambient_limit h.choose_spec.1
lemma LocalFamily.ambient_analytic (h : L.LocalFamily bg y D) :
    ∀ᶠ x in L.ambient bg y, AnalyticAt ℂ D.root x := h.choose_spec.2.ambient_analytic h.choose_spec.1
lemma LocalFamily.common [Finite I] (h : ∀ i, L.LocalFamily bg y (G i)) :
    ∃ J ∈ 𝓝 y, ∀ i, L.Family bg J (G i) :=
  ⟨{x | ∀ i, x ∈ (h i).choose},eventually_all.mpr (fun i => (h i).choose_spec.1),
    fun i => (h i).choose_spec.2.restrict (fun _ hu => hu i)⟩
theorem LocalFamily.operation [Fintype I] [DecidableEq I] {F : (I → ℂ) → ℂ}
    (h : ∀ i, L.LocalFamily bg y (G i)) (ha : AnalyticAt ℂ F (Tree.tipFeed G y)) :
    L.LocalFamily bg y (Tree.operation G (fun i => (h i).clean) F) := by
  obtain ⟨J,hj,hg⟩ := LocalFamily.common h
  have ht := (Tree.analytic_tipFeed G (fun i => (hg i).tree.legal) _ (mem_of_mem_nhds hj)).continuousAt
  let K := {t | AnalyticAt ℂ F (Tree.tipFeed G t)}
  have hk : K ∈ 𝓝 y := ht.tendsto.eventually ha.eventually_analyticAt
  exact ⟨J ∩ K,inter_mem hj hk,Family.operation (fun i => (hg i).restrict inter_subset_left) (fun _ hx => hx.2)⟩
theorem Family.division (hd : L.Family bg J D) (he : L.Family bg J E) (hn : ∀ y ∈ J, E.centerValue y ≠ 0) :
    ∃ H, L.Family bg J H ∧ H.root = D.root/E.root ∧ H.centerValue = D.centerValue/E.centerValue := by
  let G := fun i : Bool => if i then D else E
  have hh (i) : L.Family bg J (G i) := by cases i <;> assumption
  let F := fun u : Bool → ℂ => u true / u false
  have hf (y) (hy : y ∈ J) : AnalyticAt ℂ F (Tree.tipFeed G y) := by
    rw [Tree.center_feed]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) true).analyticAt _).div
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) false).analyticAt _) (hn y hy)
  refine ⟨_,Family.operation hh hf,?_,?_⟩
  · rw [Tree.operation_root]; rfl
  funext x
  rw [Tree.center_operation,comp_apply,Tree.center_feed]; rfl
theorem LocalFamily.division (hd : L.LocalFamily bg y D) (he : L.LocalFamily bg y E) (hn : E.centerValue y ≠ 0) :
    ∃ H, L.LocalFamily bg y H ∧ H.root = D.root/E.root ∧ H.centerValue = D.centerValue/E.centerValue := by
  have h := he.analytic_center.continuousAt.eventually_ne hn
  let J := {t | t ∈ hd.choose ∧ t ∈ he.choose ∧ E.centerValue t ≠ 0}
  have hj : J ∈ 𝓝 y := inter_mem hd.choose_spec.1 (inter_mem he.choose_spec.1 h)
  obtain ⟨H,hH,hh⟩ := Family.division (hd.choose_spec.2.restrict (K := J) (fun _ hx => hx.1))
    (he.choose_spec.2.restrict (fun _ hx => hx.2.1)) (fun _ hx => hx.2.2)
  exact ⟨H,⟨J,hj,hH⟩,hh⟩
variable [IsScalarTower ℝ ℂ Y]
theorem LocalFamily.ordinary {g : Y → ℂ} (hg : AnalyticAt ℂ g y) :
    ∃ D, L.LocalFamily bg y D ∧ D.root = g ∘ Prod.snd ∧ D.centerValue = g := by
  refine ⟨Tree.atom le_rfl 0 g,⟨_,hg.eventually_analyticAt,Family.atom le_rfl (fun _ hx => hx)⟩,?_,?_⟩
  · rw [Tree.atom_root]; funext x; simp [Tree.atomFn]
  simp [Tree.center_atom]
variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  [CompleteSpace Y] {g : X → Y} {x : X}
theorem LocalFamily.mapOrd (h : L.LocalFamily bg (g x) D) (hg : AnalyticAt ℂ g x) :
    L.LocalFamily (fun i => bg i ∘ g) x (D.mapOrd g) :=
  ⟨_,hg.eventually_analyticAt.and (hg.continuousAt.tendsto.eventually h.choose_spec.1),
    h.choose_spec.2.mapOrd (fun _ hx => hx.1) (fun _ hx => hx.2)⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.LocalFamily
section -- module Hilbert16.Flags.FamilyRoot
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : ℂ} {D : Tree n (Y × ℂ) (n+1)}
omit [NormedSpace ℂ Y] [NormedSpace ℝ Y] in
lemma near_disc {J : Set (Y × ℂ)} (hj : J ∈ 𝓝 (y,b)) :
    ∃ R > 0, ∀ t ∈ closedBall b R, J ∈ 𝓝 (y,t) := by
  have ht : ∀ᶠ t in 𝓝 b, (y,t) ∈ interior J :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (interior_mem_nhds.mpr hj)
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp ht
  exact ⟨d/2,half_pos hd,fun _ ht => mem_interior_iff_mem_nhds.mp (h (closedBall_subset_ball (half_lt_self hd) ht))⟩
lemma LocalFamily.disc (h : L.LocalFamily (fun i => bg i ∘ Prod.fst) (y,b) D) :
    ∃ R > 0, (∀ᶠ x in L.ambient bg y, AnalyticOnNhd ℂ (fiber D x) (closedBall b R)) ∧
      ∀ᶠ u in 𝓝 y, AnalyticOnNhd ℂ (baseFiber D u) (closedBall b R) := by
  obtain ⟨J,hj,h⟩ := h
  obtain ⟨R,hR,ht⟩ := near_disc hj
  refine ⟨R,hR,h.analytic_fiber ht,?_⟩
  have he := uniform (closedBall b R) (P := fun u t => (u,t) ∈ J) ht
  filter_upwards [he] with u hu t ht
  exact (h.analytic_center _ (hu _ ht)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
public structure ImplicitBranch (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : Y) (b : ℂ)
    (D : Tree n (Y × ℂ) (n+1)) where
  value : Point n Y → ℂ
  center : Y → ℂ
  radius : ℝ
  pos : 0 < radius
  analytic : AnalyticAt ℂ center y
  base : center y = b
  limit : Tendsto value (L.ambient bg y) (𝓝 b)
  solves : ∀ᶠ w in L.ambient bg y, Simple b radius (fiber D w) (value w)
  central : ∀ᶠ u in 𝓝 y, Simple b radius (baseFiber D u) (center u)
theorem LocalFamily.implicit_branch (h : L.LocalFamily (fun i => bg i ∘ Prod.fst) (y,b) D)
    (hz : D.centerValue (y,b) = 0) (hd : deriv (baseFiber D y) b ≠ 0) :
    Nonempty (L.ImplicitBranch bg y b D) := by
  obtain ⟨J,hj,h⟩ := h
  obtain ⟨R,hR,ht⟩ := near_disc hj
  have hs : ∀ t ∈ sphere b R, J ∈ 𝓝 (y,t) := fun _ hu => ht _ (sphere_subset_closedBall hu)
  obtain ⟨Q⟩ := solver (h.analytic_baseFiber ht) hz hd hR
  let v := fun w => pool (sphere b R) (fiber D w)
  let c := fun u => pool (sphere b R) (baseFiber D u)
  have hv : Tendsto v (L.ambient bg y) (𝓝 (c y)) := h.fiber_limit hs
  have hc : AnalyticAt ℂ c y := analytic (sphere b R) (fun t ht => h.analytic_center _ (mem_of_mem_nhds (hs _ ht)))
  refine ⟨⟨Q.v ∘ v,Q.v ∘ c,Q.r,Q.pos,Q.analytic.comp_of_eq hc rfl,Q.value,?_,?_,?_⟩⟩
  · have hh := Q.analytic.continuousAt.tendsto.comp hv
    rw [Q.value] at hh
    exact hh
  · filter_upwards [h.analytic_fiber ht,hv.eventually Q.solves] with x hx hs
    exact hs _ hx rfl
  have he := uniform (closedBall b R) (P := fun u t => (u,t) ∈ J) ht
  filter_upwards [he,hc.continuousAt.tendsto.eventually Q.solves] with u hu hs
  exact hs _ (fun t ht => (h.analytic_center _ (hu _ ht)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) rfl
namespace ImplicitBranch
omit [NormedSpace ℝ Y]
variable (v : L.ImplicitBranch bg y b D) {r : ℝ}
lemma shrink (hr : 0 < r) (hl : r ≤ v.radius) :
    (∀ᶠ w in L.ambient bg y, Simple b r (fiber D w) (v.value w)) ∧
      ∀ᶠ u in 𝓝 y, Simple b r (baseFiber D u) (v.center u) := by
  have he {F : ℂ → ℂ} {a : ℂ} (ha : Simple b v.radius F a) (ht : a ∈ ball b r) : Simple b r F a :=
    ⟨ht,ha.analytic.mono (closedBall_subset_closedBall hl),ha.zero,ha.simple,
      fun _ ht => ha.unique _ (closedBall_subset_closedBall hl ht)⟩
  have hc : Tendsto v.center (𝓝 y) (𝓝 b) := by
    have ht := v.analytic.continuousAt.tendsto
    rw [v.base] at ht
    exact ht
  exact ⟨(v.solves.and (v.limit.eventually (ball_mem_nhds _ hr))).mono (fun _ h => he h.1 h.2),
    (v.central.and (hc.eventually (ball_mem_nhds _ hr))).mono (fun _ h => he h.1 h.2)⟩
lemma uniqueness : ∀ᶠ x in (L.ambient bg y) ×ˢ 𝓝 b,
    fiber D x.1 x.2 = 0 ↔ v.value x.1 = x.2 := by
  filter_upwards [tendsto_fst.eventually v.solves,tendsto_snd.eventually (ball_mem_nhds b v.pos)] with x hv ht
  exact ⟨fun hz => (hv.unique _ (ball_subset_closedBall ht) hz).symm,fun h => h ▸ hv.zero⟩
end ImplicitBranch
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FamilyRoot
section -- module Hilbert16.Flags.FamilySolve
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : ℂ} {D H : Tree n (Y × ℂ) (n+1)}
public def liftBG (bg : Fin (n+1) → Y → ℂ) (X : Type) (j : Fin (n+1)) (p : Y × X) := bg j p.1
lemma Family.averageDivision {r : ℝ} (hr : 0 < r) {J : Set (Y × ℂ)} (hj : ∀ t ∈ sphere b r, J ∈ 𝓝 (y,t))
    (hd : L.Family (liftBG bg ℂ) J D) (hh : L.Family (liftBG bg ℂ) J H)
    (hn : ∀ t ∈ sphere b r, D.centerValue (y,t) ≠ 0) :
    ∃ G, L.LocalFamily bg y G ∧
      (∀ u, G.root u = mean (contour b hr.le) (fun t => fiber H u t / fiber D u t)) ∧
      (∀ u, G.centerValue u = mean (contour b hr.le) (fun t => baseFiber H u t / baseFiber D u t)) := by
  let S := sphere b r
  let W := {u | ∀ t ∈ S, (u,t) ∈ J ∧ D.centerValue (u,t) ≠ 0}
  have hw : W ∈ 𝓝 y := uniform S (P := fun u t => (u,t) ∈ J ∧ D.centerValue (u,t) ≠ 0)
    fun t ht => Filter.Eventually.and (hj _ ht)
      ((hd.analytic_center _ (mem_of_mem_nhds (hj _ ht))).continuousAt.eventually_ne (hn _ ht))
  have hk : W ×ˢ S ⊆ J := fun _ h => (h.1 _ h.2).1
  obtain ⟨G,hg,he,hf⟩ := (hh.restrict hk).division (hd.restrict hk) (fun _ h => (h.1 _ h.2).2)
  have : Nonempty S := ⟨⟨_,circleMap_mem_sphere b hr.le 0⟩⟩
  refine ⟨G.average (contour b hr.le),⟨W,hw,hg.average (contour b hr.le)⟩,?_,?_⟩
  · intro u; rw [Tree.average_root,he]; rfl
  intro u; rw [Tree.average_center,hf]; rfl
variable (v : L.ImplicitBranch bg y b D) (hd : L.LocalFamily (liftBG bg ℂ) (y,b) D)
include hd
theorem ImplicitBranch.evaluate (hh : L.LocalFamily (liftBG bg ℂ) (y,b) H) :
    ∃ G, L.LocalFamily bg y G ∧
      G.root =ᶠ[L.ambient bg y] (fun x => fiber H x (v.value x)) ∧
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
  have hA : L.Family (liftBG bg ℂ) J A := Family.atom le_rfl (fun _ _ => analyticAt_const)
  have ha (x) : fiber A x = fun _ => 1 := by
    funext t; simp [fiber,A,Tree.atom_root,Tree.atomFn]
  have hb (u) : baseFiber A u = fun _ => 1 := by funext t; simp [baseFiber,A,Tree.center_atom]
  obtain ⟨P,hP,hp,hp'⟩ := Family.averageDivision hr hc hD hH hn
  obtain ⟨Q,hQ,hq,hq'⟩ := Family.averageDivision hr hc hD hA hn
  have hq₀ : Q.centerValue y ≠ 0 := by
    rw [hq',hb,ht.self_of_nhds.mean (H := fun _ => 1) (fun _ _ => analyticAt_const)]
    exact div_ne_zero one_ne_zero ht.self_of_nhds.simple
  obtain ⟨G,hg,he,hf⟩ := hP.division hQ hq₀
  refine ⟨G,hg,?_,?_⟩
  · filter_upwards [hs,hH.analytic_fiber hj] with x hs hh
    rw [he,Pi.div_apply,hp,hq,ha]
    exact hs.read hh
  have hm := uniform (closedBall b r) (P := fun u t => (u,t) ∈ J) hj
  filter_upwards [ht,hm] with u ht hm
  rw [hf,Pi.div_apply,hp',hq',hb]
  exact ht.read (fun t ht => (hH.analytic_center _ (hm _ ht)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
theorem ImplicitBranch.represents :
    ∃ G, L.LocalFamily bg y G ∧ G.root =ᶠ[L.ambient bg y] v.value ∧ G.centerValue =ᶠ[𝓝 y] v.center := by
  obtain ⟨H,hh,he,hf⟩ := LocalFamily.ordinary (L := L) (bg := liftBG bg ℂ) (y := (y,b)) analyticAt_snd
  obtain ⟨G,hg,hx,hy⟩ := v.evaluate hd hh
  simp only [fiber,he,comp_apply,append] at hx
  simp only [baseFiber,hf] at hy
  exact ⟨G,hg,hx,hy⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FamilySolve
section -- module Hilbert16.Flags.GermValue
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y E Z I : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)
public def GermValue (F : Point n Y → ℂ) (g : Y → ℂ) := ∃ D, L.LocalFamily bg y D ∧
  D.root =ᶠ[L.ambient bg y] F ∧ D.centerValue =ᶠ[𝓝 y] g
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
public def GermMap (F : Point n Y → E) (g : Y → E) :=
  ∀ p : E →L[ℂ] ℂ, L.GermValue bg y (p ∘ F) (p ∘ g)
variable {L bg y} {F G : Point n Y → ℂ} {g u : Y → ℂ}
lemma LocalFamily.germ {D : Tree n Y (n+1)} (h : L.LocalFamily bg y D) :
    L.GermValue bg y D.root D.centerValue := ⟨D,h,.rfl,.rfl⟩
lemma GermValue.congr (h : L.GermValue bg y F g) (he : F =ᶠ[L.ambient bg y] G) (hc : g =ᶠ[𝓝 y] u) :
    L.GermValue bg y G u := by
  obtain ⟨D,hd,hf,hg⟩ := h
  exact ⟨D,hd,hf.trans he,hg.trans hc⟩
lemma GermValue.analytic (h : L.GermValue bg y F g) : AnalyticAt ℂ g y := by
  obtain ⟨D,hd,_,he⟩ := h
  exact hd.analytic_center.congr he
lemma GermValue.limit (h : L.GermValue bg y F g) : Tendsto F (L.ambient bg y) (𝓝 (g y)) := by
  obtain ⟨D,hd,hf,hg⟩ := h
  rw [← hg.self_of_nhds]
  exact hd.ambient_limit.congr' hf
theorem GermValue.operation [Fintype I] [DecidableEq I]
    {F : Point n Y → I → ℂ} {g : Y → I → ℂ} {u : (I → ℂ) → ℂ}
    (h : ∀ i, L.GermValue bg y (fun x => F x i) (fun x => g x i)) (ha : AnalyticAt ℂ u (g y)) :
    L.GermValue bg y (u ∘ F) (u ∘ g) := by
  choose D hd hf hg using h
  have hc : Tree.tipFeed D =ᶠ[𝓝 y] g := by
    filter_upwards [eventually_all.mpr hg] with x hx
    rw [Tree.center_feed]
    exact funext hx
  rw [← hc.self_of_nhds] at ha
  refine ⟨_,LocalFamily.operation hd ha,?_,?_⟩
  · rw [Tree.operation_root]
    exact (eventually_all.mpr hf).mono fun _ h => congrArg u (funext h)
  rw [Tree.center_operation]
  exact hc.fun_comp u
lemma GermValue.apply (h : L.GermValue bg y F g) {v : ℂ → ℂ} (ha : AnalyticAt ℂ v (g y)) :
    L.GermValue bg y (v ∘ F) (v ∘ g) := by
  let p : (Unit → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj ()
  exact GermValue.operation (F := fun x _ => F x) (g := fun x _ => g x)
    (u := v ∘ p) (fun _ => h) (ha.comp_of_eq (p.analyticAt _) rfl)
lemma GermValue.toMap (h : L.GermValue bg y F g) : L.GermMap bg y F g := fun p => h.apply (p.analyticAt _)
lemma GermMap.scalar (h : L.GermMap bg y F g) : L.GermValue bg y F g := h (ContinuousLinearMap.id ℂ ℂ)
theorem GermMap.pi [Fintype I] [DecidableEq I] {F : Point n Y → I → ℂ} {g : Y → I → ℂ}
    (h : ∀ i, L.GermValue bg y (fun x => F x i) (fun x => g x i)) :
    L.GermMap bg y F g := fun p => GermValue.operation h (p.analyticAt _)
variable [NormedAddCommGroup Z] [NormedSpace ℂ Z] {V : Point n Y → E} {v : Y → E}
lemma GermMap.map (h : L.GermMap bg y V v) (p : E →L[ℂ] Z) :
    L.GermMap bg y (p ∘ V) (p ∘ v) := fun q => h (q.comp p)
lemma GermValue.ordinary [IsScalarTower ℝ ℂ Y] (ha : AnalyticAt ℂ g y) :
    L.GermValue bg y (g ∘ Prod.snd) g := by
  obtain ⟨D,hd,he,hf⟩ := LocalFamily.ordinary (L := L) (bg := bg) ha
  rw [← he,← hf]
  exact hd.germ
variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] {x : X} {r : X → Y}
theorem GermValue.pull (h : L.GermValue bg (r x) F g) (ha : AnalyticAt ℂ r x) :
    L.GermValue (fun i => bg i ∘ r) x (F ∘ Prod.map id r) (g ∘ r) := by
  obtain ⟨D,hd,he,hf⟩ := h
  refine ⟨D.mapOrd r,hd.mapOrd ha,?_,?_⟩
  · rw [Tree.mapOrd_root]
    exact he.comp_tendsto (L.ambient_map bg ha)
  rw [Tree.mapOrd_center]
  exact hf.comp_tendsto ha.continuousAt.tendsto
theorem GermMap.pull (h : L.GermMap bg (r x) V v) (ha : AnalyticAt ℂ r x) :
    L.GermMap (fun i => bg i ∘ r) x (V ∘ Prod.map id r) (v ∘ r) := fun p => (h p).pull ha
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.GermValue
section -- module Hilbert16.Flags.ConstantCenter
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Flags.Generated.Generators
open Exponent
variable {n : ℕ} {P I : Type} (a : Generators (n+1) P I)
theorem head_advance (w : List a.Active) : 0 ≤ head (a.front.advance w) := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih =>
    exact add_nonneg (a.active_pos i).le ih
lemma level_le (u : P × List a.Active) : head (a.shift u.1) ≤ a.level u :=
  le_add_of_nonneg_right (a.head_advance _)
lemma level_eq (u : P × List a.Active) (h : a.level u ≤ head (a.shift u.1)) : u.2 = [] := by
  obtain ⟨p,w⟩ := u
  cases w with
  | nil => rfl
  | cons i w =>
    exact ((lt_add_of_pos_right _ (add_pos_of_pos_of_nonneg (a.active_pos i) (a.head_advance w))).not_ge h).elim
end Hilbert16.Flags.Generated.Generators
namespace Hilbert16.Transfer.Tree
open Flags Flags.Layout Exponent Generated
variable {n q : ℕ} {Y P I : Type}
public def Stationary (g : Y → ℂ) : {q : ℕ} → Tree n Y q → Prop
  | 0,D => ∀ σ,D.values σ = g
  | _+1,D => 0 ∈ lowerBounds D.support.set ∧ D.root = g ∘ Prod.snd ∧ Stationary g (D.next 0)
variable {g : Y → ℂ} {D : Tree n Y q}
theorem Stationary.clean (h : D.Stationary g) : D.Clean := by
  induction q with
  | zero => exact (h false).trans (h true).symm
  | succ q ih => exact ⟨h.1,ih h.2.2⟩
theorem Stationary.center (h : D.Stationary g) : D.centerValue = g := by
  induction q with
  | zero => exact h true
  | succ q ih => exact ih h.2.2
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype P] [Fintype I]
lemma stationary_generated (h : q ≤ n+1) (a : Generators q P I) (u : P) (hu : ∀ p, p=u)
    (hz : a.shift u=0) {F : P → Space Y I ℂ → ℂ} (hf : F u = g ∘ Prod.fst) :
    (generated h a F).Stationary g := by
  induction q generalizing P I with
  | zero =>
    intro σ
    change (fun y => ∑ p, F p (y,0)) = g
    funext y
    rw [Finset.sum_eq_single u (fun i _ hi => (hi (hu i)).elim) (by simp),hf]
    rfl
  | succ q ih =>
    have he : a.level (u,[]) = 0 := by simp [Generators.level,Generators.index,Generators.advance,Generators.front,hz]
    have hm : 0 ∈ range a.level := ⟨(u,[]),he⟩
    let v : ↥(a.pieces 0) := ⟨(u,[]),a.mem_pieces.mpr he⟩
    have hv (p : ↥(a.pieces 0)) : p = v := by
      refine Subtype.ext (Prod.ext (hu _) (a.level_eq _ ?_))
      rw [a.mem_pieces.mp p.2,hu p.1.1,hz,head_zero]
    have hz' : (a.child 0).shift v = 0 := by
      simp [Generators.child,v,Generators.index,Generators.advance,Generators.front,hz]
    have hf' : a.fn F 0 v = g ∘ Prod.fst := by
      funext x
      have hh (b : Fin 0 → Space (Space Y a.Dormant ℂ) a.Active ℂ) :
          iteratedFDeriv ℂ 0 (a.mixed F u) (x,0) b / ((0:ℕ).factorial:ℂ) = g x.1 := by
        rw [iteratedFDeriv_zero_apply,Generators.mixed,hf]
        simp only [Nat.factorial_zero,Nat.cast_one,div_one]
        rfl
      exact hh _
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨p,rfl⟩
      simpa only [hu p.1,hz,head_zero] using a.level_le p
    · funext x
      change generatedFn h a F x = _
      unfold generatedFn Generators.read
      rw [Finset.sum_eq_single u (fun i _ hi => (hi (hu i)).elim) (by simp),hf,hz]
      simp
    rw [generated,next,if_pos hm]
    exact ih _ _ v hv hz' hf'
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {A : ℝ} {D : Tree n Y q} {g : Y → ℂ}
theorem concentrates_stationary (hd : D.Stationary g) (hg : AnalyticOnNhd ℂ g J) (h : q ≤ n+1) :
    L.ConcentratesAll A bg J D h := by
  induction q with
  | zero =>
    intro β m _ B U p T ord K hi
    trivial
  | succ q ih =>
    intro β m _ B U p T ord K hi
    refine ⟨?_,ih hd.2.2 _ T hi⟩
    intro k _ y hy ht
    rw [hd.center,hd.2.1]
    exact (hg _ (hi.subset hy)).continuousAt.tendsto.comp ht
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ConstantCenter
section -- module Hilbert16.Transfer.One.Generator
noncomputable section
namespace Hilbert16.Flags.Layout
open Generated Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {i j r : Fin (n+1)} {c : Fin (n+1) → ℝ}
public def rowShift (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (γ : ℝ) (v u a : ℕ) :=
  exponent (L.child r) (((v:ℝ)*γ) • c - ((u:ℝ)-(a:ℝ)) • L.coeff r)
lemma rowShift_head (r c γ v u a) : Exponent.head (L.rowShift r c γ v u a) =
    (v:ℝ)*γ*c (L.child r) + ((a:ℝ)-(u:ℝ))*L.coeff r (L.child r) := by
  unfold rowShift exponent Exponent.head
  change (v:ℝ)*γ*c (down _ 0) - ((u:ℝ)-(a:ℝ))*L.coeff r (down _ 0) = _
  rw [down_zero]
  change _*c (L.child r) - _*L.coeff r (L.child r) = _
  ring
lemma shifts_large (hr : L.dep r) (γ : ℝ) (v : ℕ) (d : ℝ) :
    ∀ᶠ a : ℕ in atTop, ∀ u ≤ v, d < Exponent.head (L.rowShift r c γ v u a) := by
  have h := L.coeff_pos hr
  have hs := tendsto_natCast_atTop_atTop.atTop_mul_const h
  filter_upwards [hs.eventually_gt_atTop (d - v*γ*c (L.child r) + v*L.coeff r (L.child r))]
    with a ha u hu
  rw [L.rowShift_head]
  linarith only [ha,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu : (u:ℝ) ≤ v) h.le]
public def generators [l.NeBot] (hr : L.dep r) (hc : ∀ j < r, c j ≠ 0 → L.dep j)
    (γ : ℝ) (v N : ℕ) : Generators ((L.child r).val+1) (Fin (v+1) × Fin N) (Fin (n+1)) where
  shift p := L.rowShift r c γ v p.1 p.2
  step j := exponent (L.child r) (L.relative r c j)
  pos j := L.relative_pos hr hc j
variable {Y : Type} (b : Fin (n+1) → Y → ℂ) (G : Y → ℂ) (g : Transfer.One.Columns Y)
public def rowFn (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (γ ρ : ℝ) (v u a : ℕ)
    (x : Y × (Fin (n+1) → ℂ)) : ℂ :=
  let V := aux r c ρ (fun j => b j x.1) (G x.1) x.2
  Complex.exp (-((v:ℂ)*γ)*G x.1 + ((u:ℂ)-(a:ℂ))*b r x.1) * (V^u * g v u a x.1 / V^a)
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {y : Y} {ρ : ℝ}
lemma analytic_aux (hG : AnalyticAt ℂ G y) (hb : ∀ i, AnalyticAt ℂ (b i) y) :
    AnalyticAt ℂ (fun x : Y × (Fin (n+1) → ℂ) => aux r c ρ (fun j => b j x.1) (G x.1) x.2) (y,0) := by
  let x : Y × (Fin (n+1) → ℂ) := (y,0)
  have h (j) : AnalyticAt ℂ (fun z : Y × (Fin (n+1) → ℂ) => z.2 j) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+1) => ℂ) j).analyticAt _).comp analyticAt_snd
  have hp (j) : AnalyticAt ℂ (fun z : Y × (Fin (n+1) → ℂ) => b j z.1) x := (hb j).comp analyticAt_fst
  exact analyticAt_const.add ((Finset.analyticAt_fun_sum _ fun j _ =>
    (analyticAt_const.mul ((hp j).sub (hp r)).cexp).mul (h j)).add
    (((hp r).neg.cexp.mul (hG.comp analyticAt_fst)).mul (h r)))
lemma analytic_rowFn {γ : ℝ} {v u a : ℕ} (hρ : 0 < ρ) (hG : AnalyticAt ℂ G y)
    (hb : ∀ i, AnalyticAt ℂ (b i) y) (hg : AnalyticAt ℂ (g v u a) y) :
    AnalyticAt ℂ (rowFn b G g r c γ ρ v u a) (y,0) := by
  have h := analytic_aux (r := r) (c := c) (ρ := ρ) b G hG hb
  exact ((analyticAt_const.mul (hG.comp analyticAt_fst)).add
    (analyticAt_const.mul ((hb _).comp analyticAt_fst))).cexp.mul
    (((h.pow u).mul (hg.comp analyticAt_fst)).div (h.pow a) (by simp [hρ.ne']))
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.One.Generator
section -- module Hilbert16.Transfer.One.Read
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Generated
open Transfer
variable {r : Fin (n+1)} {M C ρ γ : ℝ} {c : Fin (n+1) → ℝ}
  {g : One.Columns (β × ℂ)} {E : ℕ → One.Cutoff ρ} {v u : ℕ}
lemma rowShift_eq (hr : L.dep r) (x : β × ℂ) (v u a : ℕ) :
    character (T.stack (L.child r).isLt) (.ofAdd (L.rowShift r c γ v u a)) x *
        Complex.exp (-((v:ℂ)*γ)*G x + ((u:ℂ)-(a:ℂ))*T.b x.1 r x.2) =
      Expansion.weight (T.layer c (Finset.Iic (L.child r))+G) (-((v:ℝ)*γ)) x *
        (T.Z r x^u / T.Z r x^a) := by
  change Complex.exp (-charge _ (L.rowShift r c γ v u a) x) * _ = _
  rw [rowShift,T.charge_eq,T.layer_sub,T.layer_mul,T.layer_mul,T.child_eq hr le_rfl,
    ← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_sub]
  simp only [Expansion.weight,Pi.add_apply,← Complex.exp_add,Complex.ofReal_neg,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 1
  ring
variable {Y : Type} {b : Fin (n+1) → Y → ℂ} {a : Y → ℂ} {d : One.Columns Y}
  {y : Y} {x : β × ℂ} [l.NeBot]
lemma read_term (hr : L.dep r) (hc : ∀ j < r, c j ≠ 0 → L.dep j)
    (he : ∀ j, L.dep j → b j y = T.b x.1 j x.2) (ha : a y = G x)
    (hd : d v u k y = g v u k x) :
    character (T.stack (L.child r).isLt) (.ofAdd (L.rowShift r c γ v u k)) x *
      rowFn b a d r c γ ρ v u k (y,T.relativeInput r c x) =
    Expansion.weight (T.layer c (Finset.Iic (L.child r))+G) (-((v:ℝ)*γ)) x *
      (T.action c r ρ G x^u * (g v u k x / T.action c r ρ G x^k)) := by
  dsimp only [rowFn]
  rw [ha,hd,he _ hr,← mul_assoc,T.rowShift_eq hr,T.action_aux hr hc _ x he,mul_pow,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
theorem read_finite (hr : L.dep r) (hc : ∀ j < r, c j ≠ 0 → L.dep j) {N : ℕ}
    (he : ∀ j, L.dep j → b j y = T.b x.1 j x.2) (ha : a y = G x)
    (hd : ∀ u ≤ v, ∀ k < N, d v u k y = g v u k x) :
    (L.generators hr hc γ v N).read (character (T.stack (L.child r).isLt))
      (fun w => rowFn b a d r c γ ρ v w.1 w.2) y x = T.finiteRow c r γ ρ G g v N x := by
  unfold Generators.read
  rw [Fintype.sum_prod_type]
  simp only [finiteRow,One.child,One.row,Pi.mul_apply,Pi.pow_apply,Finset.sum_apply,
    Gevrey.sum,One.Cutoff.term,Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact T.read_term hr hc he ha (hd _ (Nat.le_of_lt_succ u.isLt) _ k.isLt)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.One.Read
section -- module Hilbert16.Transfer.One.Model
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
public structure Model (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) where
  r : Fin (n+1)
  c : Fin (n+1) → ℝ
  γ : ℝ
  ρ : ℝ
  pos : 0 < γ
  rate : 0 < ρ
  dep : L.dep r
  support : ∀ j < r, c j ≠ 0 → L.dep j
  a : Y → ℂ
  endpt : ℂ × Y → ℂ
  g : One.Columns Y
  E : ℕ → One.Cutoff ρ
  background : ∀ j, AnalyticOnNhd ℂ (bg j) J
  affine : AnalyticOnNhd ℂ a J
  analytic : ∀ v u, u ≤ v → ∀ m, AnalyticOnNhd ℂ (g v u m) J
  bound : ∀ v u, u ≤ v → ∀ m y, y ∈ J → ‖g v u m y‖ ≤ Gevrey.major (E v).C (E v).K m
  endpoint : ∀ {X : Type} {l : Filter X} (u : X → Y) (Q : X → ℂ), One.Domain l Q →
    (∃ K ⊆ J, IsCompact K ∧ ∀ᶠ x in l, u x ∈ K) →
    (∃ C : ℝ, ∀ᶠ x in l, AnalyticAt ℂ endpt (Q x,u x) ∧ ‖endpt (Q x,u x)‖ ≤ C) ∧
    One.Approximates l γ Q (fun v i k x => g v i k (u x)) (fun x => endpt (Q x,u x))
namespace Model
variable (P : L.Model bg J)
public def Safe (A : ℝ) := 0 < A ∧ L.GapBuffer A ∧ (∑ j ∈ Finset.Iio P.r, |P.c j|)/A < P.ρ ∧
  ∀ j, Buffers A (extend (L.child P.r).isLt (exponent (L.child P.r) (L.relative P.r P.c j)))
lemma safe : ∀ᶠ A in atTop, P.Safe A := by
  have h := eventually_all.mpr fun j =>
    eventually_buffers (extend (L.child P.r).isLt (exponent (L.child P.r) (L.relative P.r P.c j)))
  filter_upwards [h,L.gapBuffer,eventually_gt_atTop 0,
    eventually_gt_atTop ((∑ j ∈ Finset.Iio P.r,|P.c j|)/P.ρ)] with A h hg hA hb
  refine ⟨hA,hg,?_,h⟩
  rw [div_lt_iff₀ P.rate] at hb
  rwa [div_lt_iff₀ hA,mul_comm]
public def charge (S : Finset (Fin (n+1))) (x : Point n Y) : ℂ :=
  (∑ j ∈ S, (P.c j:ℂ) * x.1 j) + P.a x.2
public def action (x : Point n Y) := P.ρ*x.1 P.r + P.charge (Finset.Iio P.r) x
public def value (x : Point n Y) := P.endpt (P.action x,x.2)
public def columns {X : Type} (ord : X → Y) : One.Columns X := fun v u k x => P.g v u k (ord x)
public def row (i : Fin (n+1)) (v : ℕ) : Point n Y → ℂ :=
  One.child P.γ (P.charge (Finset.Iic i)) P.action
    (One.smooth P.E (fun x => ‖x.1 P.r‖) P.action (P.columns Prod.snd)) v
variable {β : Type} {m : Filter β} (T : L.Moving m A B U p) (ord : β × ℂ → Y)
lemma action_read : T.eval ord P.action = T.action P.c P.r P.ρ (P.a ∘ ord) := rfl
lemma row_read (i v) : T.eval ord (P.row i v) = T.bandRow P.c P.r i P.γ (P.a ∘ ord) P.E (P.columns ord) v := by
  funext x
  simp only [Moving.eval,row,Moving.bandRow,One.child,One.row,Pi.mul_apply,Pi.pow_apply,Finset.sum_apply,
    One.smooth,One.Cutoff.smooth,T.modulus_eq]
  rfl
variable {T ord}
lemma ordinary (h : T.Inputs bg J K ord) :
    ∃ C, T.Ordinary (P.a ∘ ord) (P.columns ord) P.E C (T.zone 0) 0 := by
  have ht := P.affine.continuousOn.mono h.subset
  obtain ⟨C,hC⟩ := (h.band.compact.image_of_continuousOn ht.norm).bddAbove
  have hs := h.band.mem.mono fun _ hx => h.subset hx
  refine ⟨C,h.band.mem.mono (fun _ hx => hC (mem_image_of_mem _ hx)),?_,?_,?_⟩
  · filter_upwards [hs,h.band.hol] with x h ho
    exact (P.affine _ h).comp_of_eq ho rfl
  · exact fun v u hu => hs.mono fun _ h j => P.bound v u hu j _ h
  intro v u hu
  filter_upwards [hs,h.band.hol] with x h ho j
  exact (P.analytic v u hu j _ h).comp_of_eq ho rfl
variable [m.NeBot]
theorem passage (h : T.Inputs bg J K ord) (hs : P.Safe A) :
    ∃ M C C', T.OnePassage P.c P.r P.γ (P.a ∘ ord) P.E (P.columns ord) (T.eval ord P.value) M C ∧
      ∀ᶠ x in T.points 0 (T.zone P.r), AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord P.value)) x.2 ∧
        ‖T.eval ord P.value x‖ ≤ C' := by
  obtain ⟨C,hC⟩ := P.ordinary h
  obtain ⟨M,hM⟩ := h.control
  have hb := hC.restrict (T.zone_le (Fin.zero_le P.r) 0)
  have ho := h.band.higher (Fin.zero_le P.r)
  have hq := T.action_domain P.c hs.1 hs.2.2.1 hb.bound
  obtain ⟨⟨D,hd⟩,he⟩ := P.endpoint ord _ hq ⟨K,h.subset,ho.compact,ho.mem⟩
  refine ⟨M,C,D,⟨P.pos,P.rate,⟨hs.1,hs.2.1,hM,P.dep,P.support,le_rfl,L.child_lt P.dep⟩,
    hC.restrict (T.zone_le (Fin.zero_le _) 0),he⟩,?_⟩
  have hz := (T.Z_hol (i := P.r) le_rfl 0).filter_mono (T.sectors 0 _)
  have hl := (T.layer_hol P.c (Finset.Iio P.r) (fun _ h _ => (Finset.mem_Iio.mp h).le) 0).filter_mono
    (T.sectors 0 _)
  filter_upwards [hd,hb.hol,ho.hol,hz,hl] with x h ha ho hz hl
  have hu : AnalyticAt ℂ (Moving.sectionAt x.1 (T.action P.c P.r P.ρ (P.a ∘ ord))) x.2 :=
    (analyticAt_const.mul hz).add (hl.add ha)
  exact ⟨h.1.comp_of_eq (hu.prod ho) rfl,h.2⟩
end Model
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.One.Model
section -- module Hilbert16.Transfer.One.Coefficients
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
namespace Model
variable [l.NeBot] (P : L.Model bg J)
public def actions (v k : ℕ) : Generators ((L.child P.r).val+1) (Fin (v+1)) (Fin (n+1)) where
  step j := exponent (L.child P.r) (L.relative P.r P.c j)
  pos j := L.relative_pos P.dep P.support j
  shift u := L.rowShift P.r P.c P.γ v u k
public def coefficient (v k : ℕ) :=
  Tree.generated (L.child P.r).isLt (P.actions v k) fun u => rowFn bg P.a P.g P.r P.c P.γ P.ρ v u k
lemma coefficient_legal (v k) : (P.coefficient v k).Legal J :=
  Tree.generated_legal _ _ fun _ hy u => analytic_rowFn _ _ _ P.rate (P.affine _ hy)
    (fun i => P.background i _ hy) (P.analytic _ _ (Nat.le_of_lt_succ u.isLt) _ _ hy)
lemma coefficient_fits (v k) (h : P.Safe A) : L.FitsAll A bg J (P.coefficient v k) (L.child P.r).isLt := by
  intro β m _ B U p T ord K hi
  exact T.fits_generated _ _ h.1 h.2.2.2 hi.band fun _ hy u =>
    analytic_rowFn _ _ _ P.rate (P.affine _ (hi.subset hy))
      (fun i => P.background i _ (hi.subset hy)) (P.analytic _ _ (Nat.le_of_lt_succ u.isLt) _ _ (hi.subset hy))
lemma locally_finite (v) : Tree.Local (P.coefficient v) := by
  refine ⟨fun d => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (L.shifts_large (c := P.c) P.dep P.γ v d)
  refine (finite_Iio N).subset ?_
  rintro k ⟨t,⟨⟨u,w⟩,rfl⟩,ht⟩
  let a := P.actions v k
  have hc : ∀ w : List a.Active, 0 ≤ Exponent.head (a.front.advance w) := by
    intro w
    induction w with
    | nil => exact le_rfl
    | cons j w ih =>
      change 0 ≤ Exponent.head (a.front.step j + a.front.advance w)
      rw [Exponent.head_add]
      exact add_nonneg (a.active_pos j).le ih
  have hle : Exponent.head (L.rowShift P.r P.c P.γ v u k) ≤ a.level (u,w) :=
    le_add_of_nonneg_right (hc w)
  exact lt_of_not_ge fun hk => (hN k hk u.val (Nat.le_of_lt_succ u.isLt)).not_ge (hle.trans ht)
public def released (v : ℕ) := (P.locally_finite v).collect (P.row (L.child P.r) v)
lemma released_legal (v) : (P.released v).Legal J :=
  (P.locally_finite v).legal_collect (P.coefficient_legal v)
variable {β : Type} {m : Filter β} (T : L.Moving m A B U p) (ord : β × ℂ → Y)
lemma coefficient_sum (v N) {x : β × ℂ} (he : ∀ j, L.dep j → bg j (ord x) = T.b x.1 j x.2) :
    (∑ k ∈ Finset.range N, T.eval ord (P.coefficient v k).root) x =
      T.finiteRow P.c P.r P.γ P.ρ (P.a ∘ ord) (P.columns ord) v N x := by
  have h := T.read_finite (γ := P.γ) (ρ := P.ρ) (a := P.a) (G := P.a ∘ ord)
    (N := N) (v := v) (d := P.g) (g := P.columns ord) P.dep P.support he rfl (fun _ _ _ _ => rfl)
  rw [← h]
  simp only [Finset.sum_apply,coefficient,T.generated_eval,Moving.read,Generators.read]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  rfl
lemma released_fits (v) (h : P.Safe A) : L.FitsAll A bg J (P.released v) (L.child P.r).isLt := by
  intro β m _ B U p T ord K hi
  obtain ⟨M,C,_,H,_⟩ := P.passage hi h
  let r := L.child P.r
  let t := P.locally_finite v
  refine T.fits_collect t (P.coefficient_legal v) (fun k => P.coefficient_fits v k h T hi) ?_ ?_
  · rw [P.row_read]; exact H.row_regular le_rfl (L.child_lt P.dep) v
  intro d ε he
  have ht : ∀ᶠ N : ℕ in atTop, t.index d ⊆ Finset.range N := by
    exact (eventually_all_finset _).mpr fun k _ => (eventually_gt_atTop k).mono fun _ h => Finset.mem_range.mpr h
  obtain ⟨N,hN,D,hd⟩ := (ht.and (H.release v d)).exists
  have hb := T.collar_zone r 0 he
  refine ⟨Finset.range N,hN,D,?_⟩
  rw [P.row_read]
  filter_upwards [hd.filter_mono hb,hi.background.filter_mono (hb.trans (T.zone_le (Fin.zero_le r) 0))]
    with x hx hc
  rw [Pi.sub_apply,P.coefficient_sum T ord v N hc]
  exact hx
end Model
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.One.Coefficients
section -- module Hilbert16.Transfer.One.Certified
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
namespace Model
variable (P : L.Model bg J) {i : Fin (n+1)} {V : Point n Y → ℂ}
public def Carries (i : Fin (n+1)) (V : Point n Y → ℂ) :=
  ∃ D : Tree n Y (i.val+1), D.root = V ∧ D.Legal J ∧ ∀ A, P.Safe A → L.FitsAll A bg J D i.isLt
lemma lower (hi : i ≠ 0) (hc : P.Carries (prev i) V) :
    ∃ D : Tree n Y i.val, D.root = V ∧ D.Legal J ∧ ∀ A, P.Safe A → L.FitsAll A bg J D i.isLt.le := by
  have ht : (prev i).val+1 = i.val := by have h : i.val ≠ 0 := fun h => hi (Fin.ext h); unfold prev; simp only; omega
  have h : ∀ q (hq : q ≤ n+1), (prev i).val+1 = q →
      ∃ D : Tree n Y q, D.root = V ∧ D.Legal J ∧ ∀ A, P.Safe A → L.FitsAll A bg J D hq := by
    rintro q hq rfl
    exact hc
  exact h _ _ ht
variable [l.NeBot]
lemma carry_row (v : ℕ) (hi : L.child P.r ≤ i) (hr : i < P.r) : P.Carries i (P.row i v) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl | hi
    · exact ⟨P.released v,rfl,P.released_legal v,fun _ h => P.released_fits v h⟩
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    have hp := prev_lt hz
    obtain ⟨D,hd,hl,hf⟩ := P.lower hz (ih _ hp (le_prev hi) (hp.trans hr))
    let t := (v:ℝ)*P.γ*P.c i
    let Q := Transfer.Index.single t
    refine ⟨Q.node (fun _ => D) (P.row i v),rfl,Q.node_legal _ (fun _ => hl),?_⟩
    intro A h β m _ B U p T ord K H
    obtain ⟨_,_,_,he,_⟩ := P.passage H h
    refine T.fits_single H.band H.subset hl (hf _ h T H) ?_ t ?_
    · rw [P.row_read]; exact he.row_regular hi.le hr v
    rw [hd,P.row_read,P.row_read]
    exact T.peel hz
lemma carry_rate : P.Carries P.r P.value := by
  have hl := L.child_lt P.dep
  have hz := ((Fin.zero_le _).trans_lt hl).ne'
  choose D hd hp hf using (fun v => P.lower hz (P.carry_row v (le_prev hl) (prev_lt hz)))
  let Q := Transfer.Index.actions P.pos P.rate
  refine ⟨Q.node D P.value,rfl,Q.node_legal D hp,?_⟩
  intro A h β m _ B U p T ord K H
  obtain ⟨_,_,C,he,hb⟩ := P.passage H h
  refine T.fits_index Q D H.band H.subset hp (fun u => hf u _ h T H)
    (.of_hol (hb.mono fun _ h => h.1) (.bounded (hb.mono fun _ h => h.2))) ?_
  intro d ε he'
  have ht := (tendsto_natCast_atTop_atTop.atTop_mul_const P.pos).atTop_mul_const P.rate
  obtain ⟨v,hv⟩ := (ht.eventually_gt_atTop d).exists
  have hv' : d < Moving.frequency P.γ P.ρ (v+1) := hv.trans (Moving.frequency_strict P.pos P.rate (Nat.lt_succ_self _))
  refine ⟨Finset.range (v+1),fun k hk => ?_,?_⟩
  · exact Finset.mem_range.mpr ((Moving.frequency_strict P.pos P.rate).lt_iff_lt.mp
      (((Q.mem_cut _ _).mp hk).trans_lt hv'))
  simp only [hd,P.row_read]
  exact he.extraction he' hv'
lemma carry_above (hi : P.r ≤ i) : P.Carries i P.value := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl | hi
    · exact P.carry_rate
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    obtain ⟨D,hd,hl,hf⟩ := P.lower hz (ih _ (prev_lt hz) (le_prev hi))
    let Q := Transfer.Index.single 0
    refine ⟨Q.node (fun _ => D) P.value,rfl,Q.node_legal _ (fun _ => hl),?_⟩
    intro A h β m _ B U p T ord K H
    obtain ⟨_,_,_,_,hb⟩ := P.passage H h
    have he := hb.filter_mono (T.zone_le hi.le 0)
    refine T.fits_single H.band H.subset hl (hf _ h T H)
      (.of_hol (he.mono fun _ h => h.1) (.bounded (he.mono fun _ h => h.2))) 0 ?_
    rw [hd]
    funext x
    simp [Expansion.weight]
theorem certified : ∃ D : Tree n Y (n+1), D.root = P.value ∧ L.Certified bg J D le_rfl ∧
    ∀ᶠ A in atTop, L.HoloAll A bg J D.root := by
  obtain ⟨D,hd,hl,hf⟩ := P.carry_above (Fin.le_last P.r)
  refine ⟨D,hd,⟨hl,P.safe.mono fun _ h => hf _ h⟩,?_⟩
  rw [hd]
  filter_upwards [P.safe] with A h
  intro β m _ B U p T ord K H
  obtain ⟨_,_,_,_,hb⟩ := P.passage H h
  exact (hb.filter_mono (T.zone_le (Fin.le_last P.r) 0)).mono fun _ h => h.1
end Model
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.One.Certified
section -- module Hilbert16.Flags.EndpointLimit
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.One
variable {X : Type} {l : Filter X} {Q : X → ℂ} {γ ρ : ℝ}
theorem Domain.power_exp_zero (h : Domain l Q) (hγ : 0 < γ) (N : ℕ) :
    Tendsto (fun x => (1+‖Q x‖)^N * Real.exp (-γ*(Q x).re)) l (𝓝 0) := by
  have hz : Tendsto (fun x => (2+‖Q x‖)⁻¹) l (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono' _ ?_ h.large)
    exact Eventually.of_forall fun x => by linarith
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hz
  filter_upwards [h.cone.eventually_ge_atTop (((N:ℝ)+1)/γ)] with x hx
  let v := 2+‖Q x‖
  have hp : 1 < v := by unfold v; linarith [norm_nonneg (Q x)]
  have ht : ((N:ℝ)+1)*Real.log v ≤ (Q x).re * γ :=
    (div_le_div_iff₀ hγ (Real.log_pos hp)).mp hx
  have he : Real.exp (Real.log v) = v := Real.exp_log (zero_lt_one.trans hp)
  calc
    _ ≤ v^N * Real.exp (-γ*(Q x).re) := by gcongr; unfold v; linarith
    _ = Real.exp ((N:ℝ)*Real.log v-γ*(Q x).re) := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_nat_mul,he,neg_mul]
    _ ≤ Real.exp (-Real.log v) := Real.exp_le_exp.mpr (by linarith only [ht])
    _ = _ := by rw [Real.exp_neg,he]
lemma Cutoff.frozen_zero (P : Cutoff ρ) {g : ℕ → X → ℂ} (hg : P.Bounds l g)
    (hq : Tendsto (fun x => ‖Q x‖) l atTop) {a : ℝ} (ha : 0 < a) (hs : P.K*a ≤ 1/4) :
    Tendsto (Cutoff.frozen a Q g - g 0) l (𝓝 0) := by
  have hz : Tendsto (fun x => 2*P.C*P.K*‖Q x‖⁻¹) l (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hq).const_mul (2*P.C*P.K)
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [hg,(hq.const_mul_atTop ha).eventually_ge_atTop 8] with x hg hx
  have H : Gevrey.Order P.K a ‖Q x‖ := ⟨ha,P.base,hs,hx⟩
  have ht (j) : ‖Cutoff.term Q g j x‖ ≤ Gevrey.major P.C (P.K/‖Q x‖) j := by
    simpa only [Cutoff.term,div_one] using
      Gevrey.major_div one_pos H.size (hg j) (show 1*‖Q x‖ ≤ ‖Q x‖ by simp)
  have hh := Gevrey.tail (a := fun j => Cutoff.term Q g j x) P.prefactor H.nonneg
    (show 1 ≤ Gevrey.upper a ‖Q x‖ from Nat.succ_le_succ (Nat.zero_le _)) H.ratio (fun j _ _ => ht j)
  have he : Gevrey.sum (fun j => Cutoff.term Q g j x) 1 = g 0 x := by simp [Gevrey.sum,Cutoff.term]
  rw [he] at hh
  simpa [Cutoff.frozen,Gevrey.upper,Gevrey.major,div_eq_mul_inv,mul_assoc] using hh
theorem Approximates.zero_column (hγ : 0 < γ) {g : Columns X} {F : X → ℂ}
    (ha : Approximates l γ Q g F) (hq : Domain l Q) {P : Cutoff ρ} (hg : P.Bounds l (g 0 0)) :
    Tendsto (F-g 0 0 0) l (𝓝 0) := by
  obtain ⟨N,hN⟩ := ha 0
  have ht : ∀ᶠ a in 𝓝[>] (0:ℝ), P.K*a ≤ 1/4 := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    exact (continuousAt_const.mul continuousAt_id).eventually (eventually_le_nhds (by norm_num))
  have hp : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,ht,B,c,hc,hb⟩ := (hp.and (ht.and hN)).exists
  have he := (Real.tendsto_exp_atBot.comp (hq.large.const_mul_atTop_of_neg (neg_neg_of_pos hc)))
  have hs : Tendsto (fun x => B*((1+‖Q x‖)^N*Real.exp (-γ*(Q x).re)+Real.exp (-c*‖Q x‖))) l (𝓝 0) := by
    simpa using ((hq.power_exp_zero hγ N).add he).const_mul B
  have hv : rows γ Q (frozen a Q g) 0 = Cutoff.frozen a Q (g 0 0) := by
    ext x
    simp [rows,row,frozen,Expansion.weight]
  have hs' : Tendsto (F-Cutoff.frozen a Q (g 0 0)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hs
    simpa only [hv,Nat.cast_zero,zero_add,one_mul] using hb
  have hh := hs'.add (P.frozen_zero hg hq.large ha ht)
  simp only [Pi.sub_apply,sub_add_sub_cancel,zero_add] at hh
  exact hh
end Hilbert16.Transfer.One
end
end -- module Hilbert16.Flags.EndpointLimit
section -- module Hilbert16.Flags.ModelCenter
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Model
open Transfer Generated Exponent
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ} (P : L.Model bg J)
public def base := P.g 0 0 0
lemma analytic_base : AnalyticOnNhd ℂ P.base J := P.analytic 0 0 le_rfl 0
variable [l.NeBot]
lemma base_shift : (P.actions 0 0).shift 0 = 0 := by
  simp [actions,rowShift,exponent]
  rfl
lemma base_stationary : (P.coefficient 0 0).Stationary P.base := by
  refine Tree.stationary_generated _ _ 0 (fun p => Fin.eq_zero _) P.base_shift ?_
  funext x
  simp [rowFn,base]
lemma base_parent (k : ℕ) {t : ℝ} (ht : t ∈ (P.coefficient 0 k).support.set) :
    (k:ℝ) * L.coeff P.r (L.child P.r) ≤ t := by
  obtain ⟨⟨u,w⟩,rfl⟩ := ht
  have hd := (P.actions 0 k).level_le (u,w)
  change head (L.rowShift P.r P.c P.γ 0 u k) ≤ _ at hd
  simpa [L.rowShift_head,Fin.eq_zero u] using hd
lemma base_index : (P.locally_finite 0).index 0 = {0} := by
  ext k
  rw [Tree.Local.mem_index,Finset.mem_singleton]
  constructor
  · rintro ⟨t,ht,he⟩
    by_contra hn
    exact (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (L.coeff_pos P.dep)).not_ge
      ((P.base_parent k ht).trans he)
  rintro rfl
  refine ⟨0,⟨(0,[]),?_⟩,le_rfl⟩
  simp [Generators.level,Generators.index,Generators.front,Generators.advance,P.base_shift]
lemma released_next : ((P.released 0).next 0).Stationary P.base := by
  change (Tree.sum ((P.locally_finite 0).index 0) (fun k => (P.coefficient 0 k).next 0)).Stationary P.base
  rw [P.base_index,Tree.sum_singleton]
  exact P.base_stationary.2.2
theorem clean_released : (P.released 0).Clean := by
  refine ⟨?_,P.released_next.clean⟩
  intro t ht
  obtain ⟨k,hk⟩ := mem_iUnion.mp ht
  exact (mul_nonneg (Nat.cast_nonneg k) (L.coeff_pos P.dep).le).trans (P.base_parent k hk)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
omit [l.NeBot] in
lemma endpoint_base (h : T.Inputs bg J K ord) (hs : P.Safe A) :
    Tendsto (T.eval ord P.value - P.base ∘ ord) (T.points 0 (T.zone P.r)) (𝓝 0) := by
  obtain ⟨_,_,_,H,_⟩ := P.passage h hs
  have ho := H.ordinary H.path.upper.le
  have hd := T.action_domain P.c hs.1 hs.2.2.1 ho.bound
  exact One.Approximates.zero_column P.pos H.approximation hd (ho.coeff 0 0 le_rfl)
lemma row_base (h : T.Inputs bg J K ord) (hs : P.Safe A) (i : Fin (n+1)) :
    Tendsto (T.eval ord (P.row i 0) - P.base ∘ ord) (T.points 0 (T.zone (L.child P.r))) (𝓝 0) := by
  obtain ⟨_,_,_,H,_⟩ := P.passage h hs
  obtain ⟨x,_⟩ := (eventually_true (f := m)).exists
  have ht : 0 < T.M := (T.common x).1 ▸ (T.D x).fixed.pos
  let Q := T.action P.c P.r P.ρ (P.a ∘ ord)
  have he := H.release_column (show 0 ≤ 0 from le_rfl) 1
  have hh : T.eval ord (P.row i 0) = One.smooth P.E (T.modulus P.r) Q (P.columns ord) 0 0 := by
    rw [P.row_read]
    funext x
    simp [Moving.bandRow,One.child,One.row,Expansion.weight,Q]
  have hv : (fun x => Gevrey.sum (fun k => One.Cutoff.term Q (P.columns ord 0 0) k x) 1) = P.base ∘ ord := by
    funext x
    simp [Gevrey.sum,One.Cutoff.term,columns,base]
  have hu : Expansion.Decays (T.points 0 (T.zone (L.child P.r))) (T.re (L.child P.r))
      (T.eval ord (P.row i 0) - P.base ∘ ord) := by
    rw [hh,← hv]
    exact ⟨(1:ℕ)*(8/T.M),by positivity,he⟩
  exact hu.tendsto (T.re_large _ _)
end Hilbert16.Flags.Layout.Model
end
end -- module Hilbert16.Flags.ModelCenter
section -- module Hilbert16.Flags.RegularDerivative
noncomputable section
open Function Set Filter Metric Topology
namespace Hilbert16.Elimination.Scales
open Flags Flags.Generated
variable {B : Box} {n : ℕ} {D : Scales B n} {f g : B.Scalar}
public def diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (v q : E) := fderiv ℝ f q v
theorem analytic_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {q : E} (h : AnalyticAt ℝ f q) (v : E) :
    AnalyticAt ℝ (diff f v) q :=
  ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp h.fderiv
public structure Derivatives (D : Scales B n) (f : B.Scalar) : Prop where
  analytic : ∀ᶠ q in B.nearby, AnalyticAt ℝ f q
  regular : ∀ v, D.Regular (diff f v)
namespace Derivatives
theorem congr (hf : D.Derivatives f) (he : f =ᶠ[B.nearby] g) : D.Derivatives g := by
  have he' : ∀ᶠ q in B.ranges, f =ᶠ[𝓝 q] g := eventually_bind.mp he
  constructor
  · apply eventually_bind.mpr
    filter_upwards [hf.analytic.filter_mono B.ranges_le_nearby,he'] with q hq ha
    exact (hq.congr ha).eventually_analyticAt
  intro v
  refine (hf.regular v).congr (eventually_bind.mpr ?_)
  filter_upwards [he'] with q hq
  exact (hq.fderiv (𝕜 := ℝ)).mono (fun t ht => congrArg (fun d => d v) ht)
theorem affine (D : Scales B n) (L : B.X × B.Y →L[ℝ] ℝ) (c : ℝ) :
    D.Derivatives (fun q => L q + c) where
  analytic := .of_forall fun q => (L.analyticAt q).add analyticAt_const
  regular v := (D.regular_const (L v)).congr (.of_forall fun q => by
    simp [diff])
theorem smul (hf : D.Derivatives f) (c : ℝ) : D.Derivatives (c • f) where
  analytic := hf.analytic.mono fun _ ha => ha.const_smul
  regular v := ((hf.regular v).smul c).congr (hf.analytic.mono fun _ ha => by
    simp only [Pi.smul_apply,diff,fderiv_const_smul ha.differentiableAt,smul_apply])
theorem add (hf : D.Derivatives f) (hg : D.Derivatives g) : D.Derivatives (f+g) where
  analytic := (hf.analytic.and hg.analytic).mono fun _ h => h.1.add h.2
  regular v := ((hf.regular v).add (hg.regular v)).congr ((hf.analytic.and hg.analytic).mono fun _ h => by
    simp only [Pi.add_apply,diff,fderiv_add h.1.differentiableAt h.2.differentiableAt,add_apply])
theorem sum {I : Type} {F : I → B.Scalar} (s : Finset I)
    (h : ∀ i ∈ s, D.Derivatives (F i)) : D.Derivatives (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hh := affine D 0 0
    simpa only [zero_apply,add_zero,Finset.sum_empty,Pi.zero_def] using hh
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem mul (hf : D.Derivatives f) (hg : D.Derivatives g)
    (hr : D.Regular f) (hs : D.Regular g) : D.Derivatives (f*g) where
  analytic := (hf.analytic.and hg.analytic).mono fun _ h => h.1.mul h.2
  regular v := ((hr.mul (hg.regular v)).add (hs.mul (hf.regular v))).congr
    ((hf.analytic.and hg.analytic).mono fun _ h => by
      simp only [Pi.add_apply,Pi.mul_apply,diff,fderiv_mul h.1.differentiableAt h.2.differentiableAt,
        add_apply,smul_apply,smul_eq_mul])
theorem exp (hf : D.Derivatives f) (hr : D.Regular (Real.exp ∘ f)) :
    D.Derivatives (Real.exp ∘ f) where
  analytic := hf.analytic.mono fun _ h => h.rexp
  regular v := (hr.mul (hf.regular v)).congr (hf.analytic.mono fun _ h => by
    simp only [comp_def,Pi.mul_apply,diff,fderiv_exp h.differentiableAt,smul_apply,smul_eq_mul])
end Derivatives
public def Differential (D : Scales B n) := ∀ i, D.Derivatives (D.Z i)
theorem Differential.analytic (hD : D.Differential) : D.Analytic :=
  eventually_all.mpr fun i => (hD i).analytic.filter_mono B.ranges_le_nearby
theorem Differential.monomial (hD : D.Differential) (a : Exponent n) :
    D.Derivatives (D.monomial a) := by
  have hh : D.Derivatives (D.charge a) :=
    Derivatives.sum _ fun i _ => (hD i).smul _
  have hm : D.Derivatives (-D.charge a) := by simpa using hh.smul (-1)
  exact hm.exp (D.regular_monomial a)
theorem Differential.comp {I : Type} [Fintype I] (hD : D.Differential) {s : I → Exponent n}
    (hs : ∀ i, 0 < s i) {F : Space B.Y I ℝ → ℝ} (hf : AnalyticAt ℝ F (B.b,0)) :
    D.Derivatives (F ∘ D.args s) := by
  classical
  refine ⟨(D.regular_comp hs hf).analytic hD.analytic,fun v => ?_⟩
  let a := fun i => diff (D.monomial (s i)) v
  let b := fun i => diff F (basisTerm i) ∘ D.args s
  have ha (i) : D.Regular (a i) := (hD.monomial _).regular _
  have hb (i) : D.Regular (b i) := D.regular_comp hs (analytic_diff hf _)
  refine ((D.regular_comp hs (analytic_diff hf (v.2,0))).add
    (Regular.sum Finset.univ fun i _ => (ha i).mul (hb i))).congr ?_
  have hh := (D.args_limit hD.analytic hs).eventually hf.eventually_analyticAt
  filter_upwards [hh,eventually_all.mpr fun i => (hD.monomial (s i)).analytic] with q hq hm
  have hu := hasFDerivAt_pi.mpr (fun i => (hm i).differentiableAt.hasFDerivAt)
  have hc := hq.differentiableAt.hasFDerivAt.comp q (hasFDerivAt_snd.prodMk hu)
  dsimp only [diff]
  rw [hc.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply]
  change _ = fderiv ℝ F (D.args s q) (v.2,fun i => a i q)
  have he : (v.2,fun i => a i q) = (v.2,0) + ∑ i, a i q • basisTerm i := by
    rw [sum_basis]
    simp
  rw [he,map_add,map_sum]
  simp only [Pi.add_apply,Pi.mul_apply,Finset.sum_apply,map_smul,smul_eq_mul,b,comp_apply,diff]
theorem Regular.derivatives (hf : D.Regular f) (hD : D.Differential) : D.Derivatives f := by
  obtain ⟨P,I,hP,hI,A,F,hF,hf⟩ := hf
  apply Derivatives.congr _ hf
  rw [generated_eq_sum]
  exact Derivatives.sum _ fun p _ => (hD.monomial _).mul (hD.comp A.pos (hF p))
    (D.regular_monomial _) (D.regular_comp A.pos (hF p))
end Hilbert16.Elimination.Scales
end
end -- module Hilbert16.Flags.RegularDerivative
section -- module Hilbert16.Flags.RegularField
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Elimination.Scales
variable {B : Box} {n : ℕ} {D : Scales B n} {F : B.Scalar}
public def jet (F : B.Scalar) (k : ℕ) (v : B.Y) (q : B.X × B.Y) :=
  axial (fun y => F (q.1,y)) k v q.2
theorem Regular.jet (hf : D.Regular F) (hd : D.Differential) (k : ℕ) (v : B.Y) :
    D.Regular (jet F k v) := by
  induction k with
  | zero =>
    exact hf.congr (.of_forall fun _ => by simp [Scales.jet])
  | succ k ih =>
    have he := ih.derivatives hd
    refine (he.regular (0,v)).congr ?_
    filter_upwards [hf.analytic hd.analytic,he.analytic] with q hq ha
    have hx : AnalyticAt ℝ (fun y => F (q.1,y)) q.2 := hq.comp (analyticAt_const.prod analyticAt_id)
    have hu : HasDerivAt (fun t : ℝ => (q.1,q.2 + t • v)) (0,v) 0 := by
      have he : (fun t : ℝ => (q.1,q.2 + t • v)) = fun t => q + t • (0,v) := by
        ext <;> simp
      rw [he]
      simpa using (((hasDerivAt_id (0:ℝ)).smul_const ((0,v) : B.X × B.Y)).const_add q)
    exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)).unique
      (axial_deriv hx k v)
theorem Regular.differentiated (hf : D.Regular F) (hd : D.Differential) : D.Differentiated F where
  analytic := (hf.analytic hd.analytic).filter_mono B.ranges_le_nearby
  derivative _ hg k v :=
    ((hf.jet hd k v).sub (D.regular_ordinary (axial_analytic hg k v))).asymptotic hd.analytic
/-- The normalized equation remains in the same regular algebra,
and all ordinary jets tend to those of the leading germ. -/
theorem Regular.normalized (hf : D.Regular F) (hd : D.Differential) :
    B.Identical F ∨ ∃ H : D.First F, D.Regular (D.normalize H.order F) ∧
      B.Limits (D.normalize H.order F) H.coeff := by
  rcases hf.order hd.analytic with he | ⟨⟨H⟩⟩
  · exact Or.inl (Box.identical_of_nearby he)
  have hr := hf.normalize H.order
  exact Or.inr ⟨H,hr,(hr.differentiated hd).limits H.analytic H.limit⟩
end Hilbert16.Elimination.Scales
end
end -- module Hilbert16.Flags.RegularField
section -- module Hilbert16.Flags.RegularLayout
noncomputable section
open Filter Function Set Topology
open scoped Classical
namespace Hilbert16.Elimination
open Flags
namespace Scales
variable {B : Box} {n : ℕ} (D : Scales B n)
public def forms : Submodule ℝ B.Scalar where
  carrier := {f | ∃ (a : Exponent n) (L : B.Y →L[ℝ] ℝ) (c : ℝ),
    ∀ q, f q = -D.charge a q + (L q.2 + c)}
  zero_mem' := ⟨0,0,0,fun _ => by simp⟩
  add_mem' := by
    rintro f g ⟨a,A,c,ha⟩ ⟨b,L,d,hb⟩
    exact ⟨a+b,A+L,c+d,fun _ => by simp only [Pi.add_apply,ha,hb,charge_add,add_apply]; ring⟩
  smul_mem' := by
    rintro c f ⟨a,A,b,h⟩
    refine ⟨toLex (c • ofLex a),c • A,c*b,fun q => ?_⟩
    have he : D.charge (toLex (c • ofLex a)) = c • D.charge a := by
      change (∑ i, (c * ofLex a i) • D.Z i) = c • ∑ i, ofLex a i • D.Z i
      rw [Finset.smul_sum]
      simp only [smul_smul]
    simp only [Pi.smul_apply,he,h,smul_apply,smul_eq_mul]
    ring
theorem affine_mem (L : B.Y →L[ℝ] ℝ) (c : ℝ) : (fun q => L q.2 + c) ∈ D.forms :=
  ⟨0,L,c,fun _ => by simp⟩
theorem scale_mem (i : Fin n) : D.Z i ∈ D.forms := by
  let a : Exponent n := toLex (Pi.single i (-1))
  refine ⟨a,0,0,fun q => ?_⟩
  have he : D.charge a = -D.Z i := by
    change (∑ k, (Pi.single i (-1) : Fin n → ℝ) k • D.Z k) = _
    simp [Pi.single_apply,ite_smul]
  simp [he]
theorem regular_exp {f : B.Scalar} (h : f ∈ D.forms) : D.Regular (Real.exp ∘ f) := by
  obtain ⟨a,L,c,he⟩ := h
  have ha : AnalyticAt ℝ (fun y => Real.exp (L y + c)) B.b :=
    ((L.analyticAt _).add analyticAt_const).rexp
  refine ((D.regular_monomial a).mul (D.regular_ordinary ha)).congr (.of_forall fun q => ?_)
  simp only [monomial,Pi.mul_apply,comp_apply,he,Real.exp_add]
end Scales
namespace Flagged
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)
  {j : Fin (C.n+1)} {f : (ι → ℝ) → ℝ}
theorem node_form (h : f ∈ Submodule.span ℝ (insert 1 (↑C.frame.nodes : Set _))) :
    f ∘ C.back ∈ C.weights.forms := by
  induction h using Submodule.span_induction with
  | zero => exact C.weights.forms.zero_mem
  | add _ _ _ _ hf hg => exact C.weights.forms.add_mem hf hg
  | smul c _ _ hf => exact C.weights.forms.smul_mem c hf
  | mem z hz =>
    rcases hz with rfl | hz
    · exact ⟨0,0,1,fun _ => by simp⟩
    rcases Finset.mem_union.mp hz with hs | ho
    · obtain ⟨i,hi⟩ := C.layout.index.surjective ⟨z,hs⟩
      simpa only [weights,Fin.rev_rev,scales,Layout.scale,hi] using C.weights.scale_mem i.rev
    obtain ⟨L,b,he⟩ := C.affine (Submodule.subset_span (mem_insert_of_mem _ ho))
    exact ⟨0,L,b,fun q => by simp [he]⟩
theorem dependent_form (h : f ∈ C.frame.dependent) : Flags.log f ∘ C.back ∈ C.weights.forms := by
  refine C.node_form (Submodule.span_mono ?_ (C.layout.valid.triangular _ h))
  rintro z ((hz | hz) | hz)
  · exact Or.inr (Finset.mem_union_left _ hz.1)
  · exact Or.inr (Finset.mem_union_right _ hz)
  · exact Or.inl hz
theorem regular_dependent (h : f ∈ C.frame.dependent) : C.weights.Regular (f ∘ C.back) :=
  (C.weights.regular_exp (C.dependent_form h)).congr (.of_forall fun q =>
    Real.exp_log (C.back_mem q _ h))
theorem scale_derivatives (j : Fin (C.n+1)) : C.weights.Derivatives (C.scales j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hd : C.layout.dep j
    · have hb : C.layout.background j ∈ Submodule.span ℝ (insert 1 (↑C.frame.ordinary : Set _)) := by
        rw [Layout.background,dif_pos hd]
        exact (C.layout.eqn _ hd).affine
      obtain ⟨L,c,hL⟩ := C.affine hb
      let H : C.box.Scalar := (∑ i, C.layout.coeff j i • C.scales i) + (fun q => L q.2 + c)
      have he : C.scales j = Real.exp ∘ H := by
        ext q
        simpa [H,Finset.sum_apply,hL] using C.scales_dep hd q
      have hu (i) : C.weights.Derivatives (C.layout.coeff j i • C.scales i) := by
        by_cases hi : C.layout.coeff j i = 0
        · rw [hi,zero_smul]
          simpa only [zero_apply,add_zero,Pi.zero_def] using Scales.Derivatives.affine C.weights 0 0
        exact (ih i ((C.layout.coeff_le_child hi).trans_lt (C.layout.child_lt hd))).smul _
      have hv : C.weights.Derivatives H :=
        (Scales.Derivatives.sum _ fun i _ => hu i).add
          (Scales.Derivatives.affine C.weights (L.comp (ContinuousLinearMap.snd ℝ _ _)) c)
      have hr : C.weights.Regular (C.scales j) := C.regular_dependent hd
      rw [he] at hr ⊢
      exact hv.exp hr
    let i : ↥C.frame.free := ⟨_,Finset.mem_sdiff.mpr ⟨(C.layout.index j).2,hd⟩⟩
    let L : C.box.X × C.box.Y →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
    refine (Scales.Derivatives.affine C.weights L 0).congr (.of_forall fun q => ?_)
    simp only [add_zero]
    exact (C.scales_free hd q).symm
theorem differential : C.weights.Differential := fun i => C.scale_derivatives i.rev
theorem regular_initial (h : f ∈ Submodule.span ℝ (↑C.first.nodes : Set _)) :
    C.weights.Regular (f ∘ C.back) := by
  induction h using Submodule.span_induction with
  | zero => exact C.weights.regular_const 0
  | add _ _ _ _ hf hg => exact hf.add hg
  | smul c _ _ hf => exact hf.smul c
  | mem z hz =>
    rcases Finset.mem_union.mp hz with hs | ho
    · exact C.regular_dependent (C.logged hs)
    obtain ⟨L,c,he⟩ := C.affine (Submodule.subset_span (mem_insert_of_mem _ (C.reached.ordinary ho)))
    exact (C.weights.regular_ordinary ((L.analyticAt _).add analyticAt_const)).congr
      (.of_forall fun q => (he q).symm)
theorem regular_coord (i : ι) : C.weights.Regular (fun q => C.back q i) := by
  apply C.regular_initial (f := fun x => x i)
  rw [C.initial.span]
  exact Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i))
end Flagged
end Hilbert16.Elimination
end
end -- module Hilbert16.Flags.RegularLayout
section -- module Hilbert16.Flags.AnalyticRead
noncomputable section
open Filter Function Set Topology
open scoped Classical
namespace Hilbert16.Elimination
open Flags Flags.Generated
variable {B : Box} {n : ℕ}
theorem Box.BoundedValues.sub {f g : B.Scalar} (hf : B.BoundedValues f) (hg : B.BoundedValues g) :
    B.BoundedValues (f-g) := by
  filter_upwards [hf,hg] with y hf hg
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := hg
  exact ⟨M+N,(hM.and hN).mono fun _ h => (norm_sub_le _ _).trans (add_le_add h.1 h.2)⟩
theorem Box.BoundedValues.congr {f g : B.Scalar} (hf : B.BoundedValues f) (he : f =ᶠ[B.ranges] g) :
    B.BoundedValues g := by
  filter_upwards [hf,ordinary_near he] with y hf he
  obtain ⟨M,hM⟩ := hf
  refine ⟨M,?_⟩
  filter_upwards [hM,(B.hx.prodMk tendsto_const_nhds).eventually he] with i hi hu
  rwa [← hu]
theorem Box.bounded_of_limit {f : B.Scalar} {c : ℝ} (h : Tendsto f B.ranges (𝓝 c)) :
    B.BoundedValues f := by
  have hb := h.norm.eventually (eventually_le_nhds (lt_add_one ‖c‖))
  exact (ordinary_near hb).mono fun _ he => ⟨‖c‖+1,(B.hx.prodMk tendsto_const_nhds).eventually he⟩
namespace Scales
variable (D : Scales B n)
  {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
public def AnalyticRead (f : B.X × B.Y → E) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s : I → Exponent n) (F : Space B.Y I ℝ → E),
    (∀ i, 0 < s i) ∧ AnalyticAt ℝ F (B.b,0) ∧ F ∘ D.args s =ᶠ[B.nearby] f
theorem read_args {I : Type} [Fintype I] {s : I → Exponent n} (hs : ∀ i, 0 < s i)
    {F : Space B.Y I ℝ → E} (hf : AnalyticAt ℝ F (B.b,0)) : D.AnalyticRead (F ∘ D.args s) :=
  ⟨I,inferInstance,s,F,hs,hf,.rfl⟩
theorem read_const (c : E) : D.AnalyticRead (fun _ => c) :=
  D.read_args (s := Empty.elim) (fun i => i.elim) (F := fun _ => c) analyticAt_const
theorem read_ordinary {f : B.Y → E} (hf : AnalyticAt ℝ f B.b) :
    D.AnalyticRead (fun q => f q.2) :=
  D.read_args (s := Empty.elim) (fun i => i.elim) (F := f ∘ Prod.fst) (hf.comp analyticAt_fst)
theorem read_monomial {a : Exponent n} (ha : 0 ≤ a) : D.AnalyticRead (D.monomial a) := by
  rcases ha.eq_or_lt with rfl | hp
  · rw [one]; exact D.read_const 1
  exact D.read_args (s := fun _ : Unit => a) (fun _ => hp) (F := fun z => z.2 ())
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()).analyticAt _).comp analyticAt_snd)
namespace AnalyticRead
variable {D} {f g : B.X × B.Y → E} {u : B.X × B.Y → V}
theorem congr (h : D.AnalyticRead f) (he : f =ᶠ[B.nearby] g) : D.AnalyticRead g := by
  obtain ⟨I,hI,s,F,hs,hf,h⟩ := h
  exact ⟨I,hI,s,F,hs,hf,h.trans he⟩
theorem regular {f : B.Scalar} (h : D.AnalyticRead f) : D.Regular f := by
  obtain ⟨I,hI,s,F,hs,hf,h⟩ := h
  exact (D.regular_comp hs hf).congr h
theorem limit (h : D.AnalyticRead f) (hD : D.Analytic) : ∃ c, Tendsto f B.nearby (𝓝 c) := by
  obtain ⟨I,hI,s,F,hs,hf,h⟩ := h
  exact ⟨_,(hf.continuousAt.tendsto.comp (D.args_limit hD hs)).congr' h⟩
theorem bounded {f : B.Scalar} (h : D.AnalyticRead f) (hD : D.Analytic) : B.BoundedValues f := by
  obtain ⟨c,hc⟩ := h.limit hD
  exact Box.bounded_of_limit (hc.mono_left B.ranges_le_nearby)
theorem map (h : D.AnalyticRead f) {p : E → V} (hp : ∀ x, AnalyticAt ℝ p x) :
    D.AnalyticRead (p ∘ f) := by
  obtain ⟨I,hI,s,F,hs,hf,he⟩ := h
  exact (D.read_args hs ((hp _).comp hf)).congr (he.mono fun _ h => congrArg p h)
theorem prod (hf : D.AnalyticRead f) (hu : D.AnalyticRead u) :
    D.AnalyticRead (fun q => (f q,u q)) := by
  obtain ⟨I,hI,s,F,hs,hF,hf⟩ := hf
  obtain ⟨J,hJ,t,G,ht,hG,hu⟩ := hu
  let r := Sum.elim s t
  have hr : ∀ i, 0 < r i := by rintro (i|j); exacts [hs i,ht j]
  have h₁ := hF.comp_of_eq (analytic_restrict (B := B) (Sum.inl : I → I ⊕ J)) rfl
  have h₂ := hG.comp_of_eq (analytic_restrict (B := B) (Sum.inr : J → I ⊕ J)) rfl
  exact (D.read_args hr (h₁.prod h₂)).congr ((hf.and hu).mono fun _ h => Prod.ext h.1 h.2)
theorem add (hf : D.AnalyticRead f) (hg : D.AnalyticRead g) : D.AnalyticRead (f+g) :=
  (hf.prod hg).map (p := fun q => q.1 + q.2) (fun _ => analyticAt_fst.add analyticAt_snd)
theorem mul {f g : B.Scalar} (hf : D.AnalyticRead f) (hg : D.AnalyticRead g) :
    D.AnalyticRead (f*g) :=
  (hf.prod hg).map (p := fun q => q.1 * q.2) (fun _ => analyticAt_fst.mul analyticAt_snd)
theorem sum {J : Type} (s : Finset J) {f : J → B.X × B.Y → E}
    (h : ∀ j ∈ s, D.AnalyticRead (f j)) : D.AnalyticRead (∑ j ∈ s, f j) := by
  induction s using Finset.induction with
  | empty => exact D.read_const 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem of_nonneg {P I : Type} [Fintype P] [Fintype I] (A : Generators n P I)
    {F : P → Space B.Y I ℝ → ℝ} (hf : ∀ p, AnalyticAt ℝ (F p) (B.b,0)) (ha : ∀ p, 0 ≤ A.shift p) :
    D.AnalyticRead (D.generated A F) := by
  rw [generated_eq_sum]
  exact sum _ fun p _ => (D.read_monomial (ha p)).mul (D.read_args A.pos (hf p))
theorem comp (h : D.AnalyticRead f) (hD : D.Analytic) {c : E} (ht : Tendsto f B.ranges (𝓝 c))
    {p : E → V} (hp : AnalyticAt ℝ p c) : D.AnalyticRead (p ∘ f) := by
  obtain ⟨I,hI,s,F,hs,hf,he⟩ := h
  have hh := (hf.continuousAt.tendsto.comp (D.args_limit hD hs)).congr' he
  have he' : F (B.b,0) = c := tendsto_nhds_unique
    ((hh.mono_left B.ranges_le_nearby).comp B.hits) (ht.comp B.hits)
  exact (D.read_args hs (hp.comp_of_eq hf he')).congr (he.mono fun _ h => congrArg p h)
end AnalyticRead
end Scales
end Hilbert16.Elimination
end
end -- module Hilbert16.Flags.AnalyticRead
section -- module Hilbert16.Flags.CoordinateDivision
noncomputable section
open Filter Function Set Topology
open scoped Classical
namespace Hilbert16.Weierstrass
open BoundedContinuousFunction
theorem split_coefficients (n : ℕ) (b : B) :
    b = (∑ k : Fin n, b k.val • basisVector k.val) + shift n (drop n b) := by
  ext i
  change b i = (evalCLM ℝ i : B →L[ℝ] ℝ) ((∑ k : Fin n, b k.val • basisVector k.val) + shift n (drop n b))
  rw [map_add,map_sum]
  simp only [map_smul,smul_eq_mul]
  change b i = (∑ k : Fin n, b k.val * basisVector k.val i) + shift n (drop n b) i
  by_cases hi : i < n
  · rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin n)]
    · simp [hi.not_ge]
    · intro k _ hk
      have he : i ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [he]
    · simp
  rw [Finset.sum_eq_zero]
  · simp [le_of_not_gt hi]
  intro k _
  have h : i ≠ k.val := fun h => hi (h.symm ▸ k.isLt)
  simp [h]
theorem coordinate_division {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {a : E} (hf : AnalyticAt ℝ f (a,0)) (n : ℕ) :
    ∃ (L : Fin n → E → ℝ) (R : E × ℝ → ℝ), (∀ k, AnalyticAt ℝ (L k) a) ∧
      AnalyticAt ℝ R (a,0) ∧ ∀ᶠ z in 𝓝 (a,0),
        f z = (∑ k : Fin n, z.2^k.val * L k z.1) + z.2^n * R z := by
  obtain ⟨r,b,_,hb,he⟩ := exists_lift hf
  let L := fun (k : Fin n) y => b y k.val / r^k.val
  let R := fun z : E × ℝ => ev (z.2/r) (drop n (b z.1)) / r^n
  have hv : AnalyticAt ℝ (fun z : E × ℝ => z.2 / r) (a,0) := analyticAt_snd.div_const
  have hu := ((drop n).analyticAt _).comp (hb.comp (f := Prod.fst) (x := (a,(0:ℝ))) analyticAt_fst)
  refine ⟨L,R,fun k => (((evalCLM ℝ k.val : B →L[ℝ] ℝ).analyticAt _).comp hb).div_const,
    ((analyticAt_ev (drop n (b a))).comp_of_eq (hv.prod hu) (by simp)).div_const,?_⟩
  have ht : Tendsto (fun z : E × ℝ => z.2 / r) (𝓝 (a,0)) (𝓝 0) := by
    simpa using hv.continuousAt.tendsto
  filter_upwards [he,ht.eventually eventually_ev] with z he hv
  rw [he,split_coefficients n (b z.1),map_add,map_sum,hv.1]
  simp only [map_smul,hv.2,smul_eq_mul,div_pow,L,R]
  congr 1
  · exact Finset.sum_congr rfl (fun _ _ => by ring)
  ring
end Hilbert16.Weierstrass
namespace Hilbert16.Flags.Generated
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] (i : I)
public abbrev Others := {j : I // j ≠ i}
public def remove (z : Space E I ℝ) : Space E (Others i) ℝ := (z.1,fun j => z.2 j.val)
public def insertVar (z : Space E (Others i) ℝ × ℝ) : Space E I ℝ :=
  (z.1.1,fun j => if h : j = i then z.2 else z.1.2 ⟨j,h⟩)
theorem analytic_insert (x : Space E (Others i) ℝ × ℝ) : AnalyticAt ℝ (insertVar i) x := by
  refine (analyticAt_fst.comp analyticAt_fst).prod (AnalyticAt.pi fun j => ?_)
  by_cases h : j = i
  · simp only [dif_pos h]
    exact analyticAt_snd
  simp only [dif_neg h]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Others i => ℝ) ⟨j,h⟩).analyticAt _).comp
    (analyticAt_snd.comp analyticAt_fst)
theorem divide {F : Space E I ℝ → ℝ} {b : E} (hf : AnalyticAt ℝ F (b,0)) (m : ℕ) :
    ∃ (L : Fin m → Space E (Others i) ℝ → ℝ) (R : Space E I ℝ → ℝ),
      (∀ k, AnalyticAt ℝ (L k) (b,0)) ∧ AnalyticAt ℝ R (b,0) ∧ ∀ᶠ z in 𝓝 (b,0),
        F z = (∑ k : Fin m, (z.2 i)^k.val * L k (remove i z)) + (z.2 i)^m * R z := by
  have h : AnalyticAt ℝ (F ∘ insertVar i) ((b,0),0) :=
    hf.comp_of_eq (analytic_insert i _) (by ext <;> simp [insertVar])
  obtain ⟨L,R,hL,hR,he⟩ := Weierstrass.coordinate_division h m
  let U := fun z : Space E I ℝ => (remove i z,z.2 i)
  have hp (j : I) : AnalyticAt ℝ (fun z : Space E I ℝ => z.2 j) (b,0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j).analyticAt _).comp analyticAt_snd
  have hu : AnalyticAt ℝ U (b,0) :=
    (analyticAt_fst.prod (AnalyticAt.pi fun j : Others i => hp j.val)).prod (hp i)
  have hi (z : Space E I ℝ) : insertVar i (U z) = z := by
    ext j
    · rfl
    simp only [insertVar,U,remove]
    split <;> simp_all
  refine ⟨L,R ∘ U,hL,hR.comp_of_eq hu rfl,?_⟩
  filter_upwards [hu.continuousAt.eventually he] with z hz
  rw [Function.comp_apply,hi] at hz
  exact hz
end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.CoordinateDivision
section -- module Hilbert16.Flags.NegativeShifts
noncomputable section
open Set Filter Function Metric Topology
open scoped Classical
namespace Hilbert16.Flags.Generated.Generators
variable {n : ℕ} {P I : Type} (A : Generators n P I)
public def reaches (p : P) : Prop := ∃ w, 0 ≤ A.index (p,w)
public def select (s : P → Prop) : Generators n {p // s p} I :=
  ⟨fun p => A.shift p,A.step,A.pos⟩
theorem advance_nonneg (w : List I) : 0 ≤ A.advance w := by
  induction w with
  | nil => exact le_rfl
  | cons i _ ih => exact add_nonneg (A.pos i).le ih
theorem excluded_lt {p q : P} (hp : ¬ A.reaches p) (hq : A.reaches q) (u v : List I) :
    A.index (p,u) < A.index (q,v) := by
  obtain ⟨w,hw⟩ := hq
  have hu : A.index (p,u) + A.advance w < 0 := by
    have h : A.index (p,u++w) < 0 := lt_of_not_ge (fun h => hp ⟨u++w,h⟩)
    simpa only [index,advance,List.map_append,List.sum_append,add_assoc] using h
  have hv : A.shift q ≤ A.index (q,v) := le_add_of_nonneg_right (A.advance_nonneg _)
  exact ((add_lt_add_iff_right _).mp (hu.trans_le hw)).trans_le hv
end Hilbert16.Flags.Generated.Generators
namespace Hilbert16.Elimination.Scales
open Flags Flags.Generated
variable {B : Box} {n : ℕ} {P I : Type} [Fintype P] [Fintype I]
  (D : Scales B n) (A : Generators n P I) {F : P → Space B.Y I ℝ → ℝ}
  (T : Flags.Generated.Expansion B.b F)
theorem coeff_outside {a : Exponent n} (h : a ∉ range A.index) : T.coeff A a = 0 := by
  have he : A.terms a = ∅ := by
    ext u
    simpa using (show A.index u ≠ a from fun he => h ⟨u,he⟩)
  simp [Flags.Generated.Expansion.coeff,he]
theorem first_index (h : T.array A ≠ 0) : ∃ H : D.First (D.generated A F), H.order ∈ range A.index := by
  obtain ⟨a,hn,hz⟩ := Series.exists_leading h
  have he : ¬ T.coeff A a =ᶠ[𝓝 B.b] 0 :=
    fun he => hn ((AnalyticGerm.of_eq_zero (T.center A a)).mpr he)
  have ht : B.Converges (D.normalize a (D.generated A F)) (T.coeff A a) := by
    rw [normalize_generated]
    filter_upwards [ball_mem_nhds B.b T.pos] with y hy
    exact T.scaled_limit A D.character (fun _ he => D.small he y) hy tendsto_snd hz
  exact ⟨⟨a,_,T.center A a,he,ht⟩,by_contra fun h => he (by rw [coeff_outside A T h])⟩
include T in
theorem before_index {a : Exponent n} (h : ∀ u, a < A.index u) :
    B.Small (D.normalize a (D.generated A F)) := by
  have he (e) (hl : e ≤ a) : T.coeff A e = 0 :=
    coeff_outside A T (by rintro ⟨u,rfl⟩; exact (h u).not_ge hl)
  have hz (e) (hl : e < a) : (T.array A).coeff e = 0 :=
    (AnalyticGerm.of_eq_zero (T.center A e)).mpr (by rw [he e hl.le])
  rw [normalize_generated]
  filter_upwards [ball_mem_nhds B.b T.pos] with y hy
  simpa only [he a le_rfl,Pi.zero_apply] using
    T.scaled_limit A D.character (fun _ he => D.small he y) hy tendsto_snd hz
variable {D}
theorem discard_negative (hD : D.Analytic) (hf : ∀ p, AnalyticAt ℝ (F p) (B.b,0))
    (hb : B.BoundedValues (D.generated A F)) :
    D.generated (A.select A.reaches) (fun p => F p.val) =ᶠ[B.nearby] D.generated A F := by
  let U := A.select A.reaches
  let V := A.select (fun p => ¬ A.reaches p)
  let G := fun p : {p // A.reaches p} => F p.val
  let J := fun p : {p // ¬ A.reaches p} => F p.val
  have he : D.generated U G + D.generated V J = D.generated A F := by
    funext q
    exact Fintype.sum_subtype_add_sum_subtype A.reaches
      (fun p => D.monomial (A.shift p) q * F p (D.args A.step q))
  obtain ⟨T⟩ := exists_expansion (F := J) (fun p => hf p.val)
  have hz : T.array V = 0 := by
    by_contra hn
    obtain ⟨H,⟨⟨p,w⟩,hp⟩⟩ := D.first_index V T hn
    have hneg : H.order < 0 := hp ▸ lt_of_not_ge (fun h => p.2 ⟨w,h⟩)
    obtain ⟨S⟩ := exists_expansion (F := G) (fun p => hf p.val)
    have hh : B.Small (D.normalize H.order (D.generated U G)) := by
      apply D.before_index U S
      rintro ⟨q,v⟩
      rw [← hp]
      exact A.excluded_lt p.2 q.2 w v
    have ht : B.Converges (D.normalize H.order (D.generated A F)) H.coeff := by
      rw [← he]
      filter_upwards [hh,H.limit] with y hy hu
      simpa only [normalize,Pi.div_def,Pi.add_apply,add_div,zero_add] using hy.add hu
    let L : D.First (D.generated A F) := ⟨H.order,H.coeff,H.analytic,H.nonzero,ht⟩
    exact hneg.not_ge (L.nonneg hb)
  rw [← he]
  filter_upwards [D.generated_vanishes V hD T hz] with q hq
  simp only [Pi.add_apply,hq,Pi.zero_apply,add_zero]
  rfl
end Hilbert16.Elimination.Scales
end
end -- module Hilbert16.Flags.NegativeShifts
section -- module Hilbert16.Flags.BoundedRead
noncomputable section
open Set Filter Function Topology
open scoped Classical
namespace Hilbert16.Flags.Generated.Generators
variable {P I : Type} {n : ℕ} (A : Generators n P I)
theorem common_power [Fintype P] [Fintype I] [Nonempty I] (h : ∀ p, A.reaches p) :
    ∃ i : I, ∃ m : ℕ, ∀ p, 0 ≤ A.shift p + m • A.step i := by
  obtain ⟨i,hi⟩ := Finite.exists_max A.step
  have hh : ∀ᶠ m : ℕ in atTop, ∀ p, 0 ≤ A.shift p + m • A.step i := by
    refine eventually_all.mpr fun p => ?_
    obtain ⟨w,hw⟩ := h p
    have he : A.advance w ≤ w.length • A.step i := by
      unfold advance
      clear hw
      induction w with
      | nil => simp
      | cons j ws ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, add_nsmul, one_nsmul]
        exact (add_le_add (hi j) ih).trans_eq (add_comm _ _)
    filter_upwards [eventually_ge_atTop w.length] with k hk
    exact hw.trans (add_le_add_right (he.trans (nsmul_le_nsmul_left (A.pos i).le hk)) _)
  exact ⟨i,hh.exists⟩
public def remainder (i : I) (m : ℕ) : Generators n P I :=
  ⟨fun p => A.shift p + m • A.step i,A.step,A.pos⟩
public def polynomial (i : I) (m : ℕ) : Generators n (P × Fin m) (Others i) :=
  ⟨fun p => A.shift p.1 + p.2.val • A.step i,fun j => A.step j.val,fun j => A.pos j.val⟩
end Hilbert16.Flags.Generated.Generators
namespace Hilbert16.Elimination.Scales
open Flags Flags.Generated
variable {B : Box} {n : ℕ} {D : Scales B n} {P I : Type} [Fintype P] [Fintype I]
  (A : Generators n P I) {F : P → Space B.Y I ℝ → ℝ}
theorem monomial_pow (D : Scales B n) (a : Exponent n) (m : ℕ) :
    D.monomial (m • a) = D.monomial a ^ m := map_pow D.character (.ofAdd a) m
theorem split_coordinate (hD : D.Analytic) (hf : ∀ p, AnalyticAt ℝ (F p) (B.b,0))
    (i : I) (m : ℕ) :
    ∃ (L : P × Fin m → Space B.Y (Others i) ℝ → ℝ) (R : P → Space B.Y I ℝ → ℝ),
    (∀ p, AnalyticAt ℝ (L p) (B.b,0)) ∧ (∀ p, AnalyticAt ℝ (R p) (B.b,0)) ∧
      D.generated A F =ᶠ[B.nearby] D.generated (A.polynomial i m) L + D.generated (A.remainder i m) R := by
  choose L R hL hR he using fun p => divide i (hf p) m
  refine ⟨fun p => L p.1 p.2,R,fun p => hL p.1 p.2,hR,?_⟩
  have hu := (D.args_limit hD A.pos).eventually (eventually_all.mpr he)
  filter_upwards [hu] with q hq
  simp only [generated_eq_sum,Pi.add_apply,Finset.sum_apply,Pi.mul_apply,comp_apply,
    Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hq p,mul_add,Finset.mul_sum]
  simp only [Generators.polynomial,Generators.remainder,add,monomial_pow,Pi.mul_apply,Pi.pow_apply,
    mul_assoc]
  rfl
private theorem read_by_card (hD : D.Analytic) (d : ℕ) :
    ∀ {P I : Type} [Fintype P] [Fintype I] (A : Generators n P I) {F : P → Space B.Y I ℝ → ℝ},
      Fintype.card I = d → (∀ p, AnalyticAt ℝ (F p) (B.b,0)) →
        B.BoundedValues (D.generated A F) → D.AnalyticRead (D.generated A F) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P I hP hI A F hd hf hb
    let T := A.select A.reaches
    let G := fun p : {p // A.reaches p} => F p.val
    have hg (p) : AnalyticAt ℝ (G p) (B.b,0) := hf p.val
    have hr (p) : T.reaches p := p.2
    have he : D.generated T G =ᶠ[B.nearby] D.generated A F := discard_negative A hD hf hb
    have hbg := hb.congr (he.symm.filter_mono B.ranges_le_nearby)
    refine AnalyticRead.congr ?_ he
    rcases isEmpty_or_nonempty I with h | h
    · refine AnalyticRead.of_nonneg T hg fun p => ?_
      obtain ⟨w,hw⟩ := hr p
      cases w with
      | nil => simpa only [Generators.index,Generators.advance,List.map_nil,List.sum_nil,add_zero] using hw
      | cons i _ => exact isEmptyElim i
    obtain ⟨i,m,hm⟩ := T.common_power hr
    obtain ⟨L,R,hL,hR,hf⟩ := split_coordinate T hD hg i m
    have he : D.AnalyticRead (D.generated (T.remainder i m) R) := AnalyticRead.of_nonneg _ hR hm
    have hl : B.BoundedValues (D.generated (T.polynomial i m) L) := by
      refine (hbg.sub (he.bounded hD)).congr ?_
      filter_upwards [hf.filter_mono B.ranges_le_nearby] with q hq
      simp [hq]
    have hlt : Fintype.card (Others i) < d := hd ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
    exact ((ih _ hlt _ rfl hL hl).add he).congr hf.symm
theorem Regular.read {f : B.Scalar} (hf : D.Regular f) (hD : D.Analytic) (hb : B.BoundedValues f) :
    D.AnalyticRead f := by
  obtain ⟨P,I,hP,hI,A,F,hF,he⟩ := hf
  have ha := hb.congr (he.symm.filter_mono B.ranges_le_nearby)
  exact (read_by_card hD _ A rfl hF ha).congr he
theorem analyticRead_iff (hD : D.Analytic) (f : B.Scalar) :
    D.AnalyticRead f ↔ D.Regular f ∧ B.BoundedValues f :=
  ⟨fun h => ⟨h.regular,h.bounded hD⟩,fun h => h.1.read hD h.2⟩
theorem Regular.normalize_read {f : B.Scalar} (hf : D.Regular f) (hD : D.Analytic) (H : D.First f) :
    D.AnalyticRead (D.normalize H.order f) :=
  (hf.normalize H.order).read hD (Box.bounded_of_limit H.limit.self_of_nhds)
end Hilbert16.Elimination.Scales
end
end -- module Hilbert16.Flags.BoundedRead
section -- module Hilbert16.Flags.Complexify
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Flags.Complexify
variable {I : Type} [Fintype I] {n : ℕ}
public def lift (x : I → ℝ) (i : I) : ℂ := x i
theorem analytic_lift (x : I → ℝ) : AnalyticAt ℝ lift x :=
  AnalyticAt.pi (fun i => (Complex.ofRealCLM.analyticAt _).comp
    ((ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).analyticAt x))
omit [Fintype I] in
lemma lift_sub (x y : I → ℝ) : lift (x-y) = lift x - lift y := funext fun _ => Complex.ofReal_sub _ _
public abbrev Multi (K : Type) [NontriviallyNormedField K] (I : Type) [Fintype I] (n : ℕ) :=
  ContinuousMultilinearMap K (fun _ : Fin n => I → K) K
public def coord (w : Fin n → I) : Multi ℂ I n :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (w j))
lemma coord_apply (w : Fin n → I) (v : Fin n → I → ℂ) : coord w v = ∏ j, v j (w j) := rfl
lemma norm_coord (w : Fin n → I) : ‖coord w‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  rw [coord_apply,norm_prod,one_mul]
  gcongr with j
  exact norm_le_pi_norm _ _
public def extend (P : Multi ℝ I n) : Multi ℂ I n :=
  ∑ w : Fin n → I, (P (fun j => Pi.single (w j) 1):ℂ) • coord w
lemma sum_basis (x : I → ℝ) : (∑ i, x i • Pi.single i (1:ℝ)) = x := by
  simp [← Pi.single_smul,Finset.univ_sum_single]
lemma extend_apply (P : Multi ℝ I n) (x : I → ℝ) :
    extend P (fun _ => lift x) = P (fun _ => x) := by
  conv_rhs => rw [← sum_basis x,ContinuousMultilinearMap.map_sum,Complex.ofReal_sum]
  rw [extend,sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_prod,mul_comm]
  rfl
lemma norm_extend (P : Multi ℝ I n) : ‖extend P‖ ≤ (Fintype.card I:ℝ)^n * ‖P‖ := by
  unfold extend
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _w : Fin n → I, ‖P‖ := Finset.sum_le_sum fun w _ => by
      rw [norm_smul,Complex.norm_real]
      have h : ‖P (fun j => Pi.single (w j) 1)‖ ≤ ‖P‖ := by
        simpa [Pi.norm_single] using P.le_opNorm (fun j => Pi.single (w j) 1)
      exact (mul_le_mul h (norm_coord w) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    _ = _ := by simp
public def series (P : FormalMultilinearSeries ℝ (I → ℝ) ℝ) : FormalMultilinearSeries ℂ (I → ℂ) ℂ :=
  fun n => extend (P n)
lemma radius_pos {P : FormalMultilinearSeries ℝ (I → ℝ) ℝ} (hp : 0 < P.radius) : 0 < (series P).radius := by
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  obtain ⟨C,_,hc⟩ := P.norm_mul_pow_le_of_lt_radius hr'
  let M : NNReal := Fintype.card I + 1
  have hm : 0 < M := by unfold M; positivity
  have hq : 0 < r / M := div_pos (ENNReal.coe_pos.mp hr) hm
  refine (ENNReal.coe_pos.mpr hq).trans_le ((series P).le_radius_of_bound C fun n => ?_)
  have hle : (Fintype.card I:ℝ) ≤ M := by simp [M]
  calc
    _ ≤ ((M:ℝ)^n * ‖P n‖) * (↑(r/M):ℝ)^n := by
      refine mul_le_mul_of_nonneg_right ((norm_extend _).trans ?_) (by positivity)
      gcongr
    _ = ‖P n‖ * (r:ℝ)^n := by
      rw [mul_comm _ ‖P n‖,mul_assoc,← mul_pow,NNReal.coe_div,mul_div_cancel₀ _ (NNReal.coe_ne_zero.mpr hm.ne')]
    _ ≤ C := hc n
theorem exists_local {F : (I → ℝ) → ℝ} {x : I → ℝ} (hf : AnalyticAt ℝ F x) :
    ∃ G : (I → ℂ) → ℂ, AnalyticAt ℂ G (lift x) ∧ ∀ᶠ y in 𝓝 x, G (lift y) = F y := by
  obtain ⟨P,hP⟩ := hf
  let Q := series P
  have hQ := (Q.hasFPowerSeriesOnBall (radius_pos hP.radius_pos)).hasFPowerSeriesAt
  let G := fun u => Q.sum (u - lift x)
  refine ⟨G,hQ.analyticAt.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self _),?_⟩
  have ht : Tendsto (fun y => lift y - lift x) (𝓝 x) (𝓝 0) := by
    simpa using (analytic_lift x).continuousAt.tendsto.sub_const (lift x)
  filter_upwards [hP.eventually_hasSum_sub,ht.eventually hQ.eventually_hasSum] with y hy hz
  rw [zero_add] at hz
  apply hz.unique
  have he : (fun n => Q n (fun _ => lift y - lift x)) = (fun n => (P n (fun _ => y-x):ℂ)) := by
    funext n
    rw [← lift_sub]
    exact extend_apply _ _
  rw [he]
  exact hy.mapL Complex.ofRealCLM
end Hilbert16.Flags.Complexify
end
end -- module Hilbert16.Flags.Complexify
section -- module Hilbert16.Flags.LocalReading
noncomputable section
open Function Filter Set Metric Topology
namespace Hilbert16.Elimination.Flagged
open Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} (C : Flagged x)
  (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
public structure SliceMap where
  lift : C.box.Y → Y
  analytic : ∀ᶠ y in 𝓝 C.box.b, AnalyticAt ℝ lift y
  bg : Fin (C.n+1) → Y → ℂ
  background : ∀ᶠ y in 𝓝 C.box.b, ∀ k i, C.layout.dep i → bg i (lift y) = C.bg i (k,y)
namespace SliceMap
variable {C Y} (S : C.SliceMap Y)
public def Fits (J : Set C.box.Y) (D : Tree C.n Y (C.n+1)) : Prop :=
  C.layout.Certified S.bg (S.lift '' J) D le_rfl ∧
    ∀ᶠ A in atTop, C.layout.HoloAll A S.bg (S.lift '' J) D.root
public structure Represents (D : Tree C.n Y (C.n+1)) (g : C.box.Scalar) : Prop where
  fits : ∃ J ∈ 𝓝 C.box.b, S.Fits J D
  value : ∀ᶠ w in C.box.nearby, D.root (C.pointAt S.lift w) = g w
variable {S} {D E : Tree C.n Y (C.n+1)} {J K : Set C.box.Y} {g f : C.box.Scalar}
omit [IsScalarTower ℝ ℂ Y] in
lemma Fits.restrict (h : S.Fits J D) (hk : K ⊆ J) : S.Fits K D :=
  ⟨h.1.restrict (image_mono hk),h.2.mono fun _ hh => hh.restrict (image_mono hk)⟩
omit [IsScalarTower ℝ ℂ Y] in
theorem Represents.reading (h : S.Represents D g) :
    ∃ J, C.Reading S.lift S.bg J D g := by
  obtain ⟨K,hK,hf⟩ := h.fits
  have hv := Box.ordinary_near (h.value.filter_mono C.box.ranges_le_nearby)
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp
    ((show ∀ᶠ y in 𝓝 C.box.b, y ∈ K from hK).and
      (S.analytic.and (S.background.and hv)))
  let J := ball C.box.b r
  have ht := hf.restrict (show J ⊆ K from fun _ hy => (he hy).1)
  refine ⟨J,isOpen_ball,(convex_ball _ _).isPreconnected,mem_ball_self hr,
    fun y hy => (he hy).2.1,fun w hw => (he hw).2.2.1 w.1,?_,ht.1,ht.2⟩
  intro y hy
  have hv := (he hy).2.2.2
  rw [C.input_filter] at hv
  exact hv
public def Represents.series (h : S.Represents D g) := h.reading.choose_spec.series
theorem Represents.series_formal (h : S.Represents D g) (hl : D.Legal (S.lift '' J))
    (ha : AnalyticOnNhd ℝ S.lift J) (hb : C.box.b ∈ J) :
    h.series = D.formal (Read.slice ha hb) := by
  let R := h.reading.choose_spec
  refine Series.ext fun e => ?_
  change (D.formal (Read.slice R.analytic R.mem)).coeff e = _
  rw [Tree.formal_coeff _ R.tree.legal,Tree.formal_coeff _ hl]
  rfl
theorem Represents.zero_iff (h : S.Represents D g) : h.series = 0 ↔ g =ᶠ[C.box.nearby] 0 :=
  h.reading.choose_spec.local_identity_iff h.value
theorem Represents.first (h : S.Represents D g) (hn : h.series ≠ 0) :
    ∃ P : C.weights.First g, IsLeast {e | h.series.coeff e ≠ 0} P.order ∧
      h.series.coeff P.order = AnalyticGerm.of (fun y => (P.coeff y : ℂ))
        ((Complex.ofRealCLM.analyticAt _).comp P.analytic) :=
  h.reading.choose_spec.series_first hn
omit [IsScalarTower ℝ ℂ Y] in
theorem Represents.congr (h : S.Represents D g) (he : g =ᶠ[C.box.nearby] f) : S.Represents D f :=
  ⟨h.fits,(h.value.and he).mono fun _ hv => hv.1.trans (congrArg Complex.ofReal hv.2)⟩
omit [IsScalarTower ℝ ℂ Y] in
lemma Represents.common (h : S.Represents D g) (h' : S.Represents E f) :
    ∃ J ∈ 𝓝 C.box.b, AnalyticOnNhd ℝ S.lift J ∧ S.Fits J D ∧ S.Fits J E := by
  obtain ⟨U,hu,hd⟩ := h.fits
  obtain ⟨V,hv,he⟩ := h'.fits
  refine ⟨{y | AnalyticAt ℝ S.lift y} ∩ (U ∩ V),
    inter_mem S.analytic (inter_mem hu hv),fun _ hy => hy.1,
    hd.restrict (fun _ hy => hy.2.1),he.restrict (fun _ hy => hy.2.2)⟩
omit [IsScalarTower ℝ ℂ Y] in
theorem Represents.add (h : S.Represents D g) (h' : S.Represents E f) : S.Represents (D.plus E) (g+f) := by
  obtain ⟨J,hj,_,hd,he⟩ := h.common h'
  refine ⟨⟨J,hj,hd.1.plus he.1,?_⟩,?_⟩
  · rw [Tree.plus_root]
    filter_upwards [hd.2,he.2] with A hd he using hd.add he
  filter_upwards [h.value,h'.value] with w hd he
  simp [hd,he]
omit [IsScalarTower ℝ ℂ Y] in
theorem Represents.mul (h : S.Represents D g) (h' : S.Represents E f) : S.Represents (D.product E) (g*f) := by
  obtain ⟨J,hj,_,hd,he⟩ := h.common h'
  refine ⟨⟨J,hj,hd.1.product he.1,?_⟩,?_⟩
  · rw [Tree.product_root]
    filter_upwards [hd.2,he.2] with A hd he using hd.mul he
  filter_upwards [h.value,h'.value] with w hd he
  simp [hd,he]
theorem Represents.series_add (h : S.Represents D g) (h' : S.Represents E f) :
    (h.add h').series = h.series + h'.series := by
  obtain ⟨J,hj,ha,hd,he⟩ := h.common h'
  have hb := mem_of_mem_nhds hj
  rw [(h.add h').series_formal (hd.1.plus he.1).legal ha hb,h.series_formal hd.1.legal ha hb,
    h'.series_formal he.1.legal ha hb,Tree.formal_plus _ hd.1.legal he.1.legal]
theorem Represents.series_mul (h : S.Represents D g) (h' : S.Represents E f) :
    (h.mul h').series = h.series * h'.series := by
  obtain ⟨J,hj,ha,hd,he⟩ := h.common h'
  have hb := mem_of_mem_nhds hj
  rw [(h.mul h').series_formal (hd.1.product he.1).legal ha hb,h.series_formal hd.1.legal ha hb,
    h'.series_formal he.1.legal ha hb,Tree.formal_product _ hd.1.legal he.1.legal]
end SliceMap
end Hilbert16.Elimination.Flagged
end
end -- module Hilbert16.Flags.LocalReading
section -- module Hilbert16.Flags.SignedTree
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Flagged
open Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} (C : Flagged x)
  {Y : Type} (ξ : C.box.Y → Y)
lemma point_character (e : Exponent (C.n+1)) (w : C.box.X × C.box.Y) :
    Generated.character (fun j (t : Point C.n Y) => t.1 (down le_rfl j)) (.ofAdd e)
      (C.pointAt ξ w) = C.weights.monomial e w := by
  change Complex.exp (-∑ j, ofLex e j • (C.weights.Z j.rev.rev w : ℂ)) = _
  simp [Scales.monomial,Scales.charge,Finset.sum_apply,Complex.real_smul]
namespace SliceMap
variable {C} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  (S : C.SliceMap Y) {D E : Tree C.n Y (C.n+1)} {g f : C.box.Scalar}
omit [IsScalarTower ℝ ℂ Y] in
theorem atom (e : Exponent (C.n+1)) {a : Y → ℂ} {b : C.box.Y → ℝ}
    (ha : AnalyticAt ℂ a (S.lift C.box.b)) (he : ∀ᶠ y in 𝓝 C.box.b, a (S.lift y) = b y) :
    S.Represents (Tree.atom le_rfl e a) (C.weights.monomial e * (b ∘ Prod.snd)) := by
  let J := {y | AnalyticAt ℂ a (S.lift y)}
  have hj : J ∈ 𝓝 C.box.b := S.analytic.self_of_nhds.continuousAt.eventually ha.eventually_analyticAt
  have hu : AnalyticOnNhd ℂ a (S.lift '' J) := fun _ ⟨_,hy,hx⟩ => hx ▸ hy
  refine ⟨⟨J,hj,certified_atom _ _ hu,Eventually.of_forall fun _ => holo_atom e hu⟩,?_⟩
  have hv : Tendsto Prod.snd C.box.nearby (𝓝 C.box.b) :=
    Box.tendsto_nearby tendsto_snd (Eventually.of_forall fun _ => continuousAt_snd)
  filter_upwards [hv.eventually he] with w he
  rw [Tree.atom_root,Tree.atomFn,C.point_character]
  change _ * a (S.lift w.2) = _
  rw [he,Pi.mul_apply,Complex.ofReal_mul]
  rfl
omit [IsScalarTower ℝ ℂ Y] in
theorem scalar (e : Exponent (C.n+1)) (c : ℝ) :
    S.Represents (Tree.atom le_rfl e (fun _ => (c:ℂ))) (fun w => C.weights.monomial e w * c) :=
  S.atom e (b := fun _ => c) analyticAt_const (Eventually.of_forall fun _ => rfl)
theorem series_scalar (e : Exponent (C.n+1)) (c : ℝ) :
    (S.scalar e c).series = Series.single e (AnalyticGerm.of (fun _ => (c:ℂ)) analyticAt_const) := by
  let R := (S.scalar e c).reading.choose_spec
  have ha : AnalyticOnNhd ℂ (fun _ : Y => (c:ℂ)) (S.lift '' (S.scalar e c).reading.choose) :=
    fun _ _ => analyticAt_const
  rw [(S.scalar e c).series_formal R.tree.legal R.analytic R.mem,Tree.formal_atom _ _ _ ha,
    Read.slice_eq R.analytic R.mem ha]
  rfl
variable {S}
lemma Represents.series_congr (h : S.Represents D g) (h' : S.Represents D f) : h.series = h'.series := by
  let R := h.reading.choose_spec
  rw [h.series_formal R.tree.legal R.analytic R.mem,h'.series_formal R.tree.legal R.analytic R.mem]
omit [IsScalarTower ℝ ℂ Y] in
theorem Represents.neg (h : S.Represents D g) :
    S.Represents ((Tree.atom le_rfl 0 (fun _ => ((-1:ℝ):ℂ))).product D) (-g) := by
  refine ((S.scalar 0 (-1)).mul h).congr ?_
  exact Eventually.of_forall fun w => by simp
theorem Represents.series_neg (h : S.Represents D g) : h.neg.series = -h.series := by
  rw [h.neg.series_congr ((S.scalar 0 (-1)).mul h),(S.scalar 0 (-1)).series_mul h,series_scalar]
  refine Series.ext fun e => ?_
  rw [Series.coeff_single_mul,sub_zero,Series.coeff_neg]
  have he : AnalyticGerm.of (a := C.box.b) (𝕜 := ℝ) (fun _ => ((-1:ℝ):ℂ)) analyticAt_const = -1 := by
    simp only [Complex.ofReal_neg,Complex.ofReal_one]
    rfl
  rw [he,neg_one_mul]
omit [IsScalarTower ℝ ℂ Y] in
theorem Represents.normalize (h : S.Represents D g) (e : Exponent (C.n+1)) :
    S.Represents ((Tree.atom le_rfl (-e) (fun _ => ((1:ℝ):ℂ))).product D) (C.weights.normalize e g) := by
  refine ((S.scalar (-e) 1).mul h).congr ?_
  filter_upwards [] with w
  simp [Scales.normalize,Scales.monomial,Scales.charge_neg,Real.exp_neg,div_eq_mul_inv,mul_comm]
theorem Represents.series_normalize (h : S.Represents D g) (e : Exponent (C.n+1)) :
    (h.normalize e).series = h.series.shift e := by
  rw [(h.normalize e).series_congr ((S.scalar (-e) 1).mul h),(S.scalar (-e) 1).series_mul h,series_scalar]
  rfl
theorem Represents.series_eq (h : S.Represents D g) (h' : S.Represents E f) :
    h.series = h'.series ↔ g =ᶠ[C.box.nearby] f := by
  have he := (h.add h'.neg).zero_iff
  rw [h.series_add h'.neg,h'.series_neg,← sub_eq_add_neg,sub_eq_zero] at he
  rw [he]
  simp only [EventuallyEq,Pi.add_apply,Pi.neg_apply,Pi.zero_apply,← sub_eq_add_neg,sub_eq_zero]
end SliceMap
end Hilbert16.Elimination.Flagged
end
end -- module Hilbert16.Flags.SignedTree
section -- module Hilbert16.Flags.RealizationRing
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Flagged.SliceMap
open Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} {C : Flagged x}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  (S : C.SliceMap Y) {D E : Tree C.n Y (C.n+1)} {g f : C.box.Scalar}
omit [IsScalarTower ℝ ℂ Y] in
theorem constant (c : ℝ) : S.Represents (Tree.atom le_rfl 0 (fun _ => (c:ℂ))) (fun _ => c) :=
  (S.scalar 0 c).congr (Eventually.of_forall fun _ => by simp)
public def functions : Subring (Germ C.box.nearby ℝ) where
  carrier := {v | ∃ D g, S.Represents D g ∧ (g : Germ C.box.nearby ℝ) = v}
  zero_mem' := ⟨_,_,S.constant 0,rfl⟩
  one_mem' := ⟨_,_,S.constant 1,rfl⟩
  add_mem' := by
    rintro _ _ ⟨_,_,h,rfl⟩ ⟨_,_,k,rfl⟩
    exact ⟨_,_,h.add k,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨_,_,h,rfl⟩ ⟨_,_,k,rfl⟩
    exact ⟨_,_,h.mul k,rfl⟩
  neg_mem' := by rintro _ ⟨_,_,h,rfl⟩; exact ⟨_,_,h.neg,rfl⟩
public abbrev Coefficients (C : Flagged x) := Series (C.n+1) (AnalyticGerm ℝ ℂ C.box.b)
public def Represents.germ {S : C.SliceMap Y} (h : S.Represents D g) : S.functions := ⟨g,⟨D,g,h,rfl⟩⟩
omit [IsScalarTower ℝ ℂ Y] in
lemma exists_germ (v : S.functions) : ∃ D g, ∃ h : S.Represents D g, h.germ = v := by
  obtain ⟨D,g,h,he⟩ := v.2
  exact ⟨D,g,h,Subtype.ext he⟩
lemma exists_unique_series (v : S.functions) :
    ∃! a : Coefficients C, ∃ D g, ∃ h : S.Represents D g, h.germ = v ∧ h.series = a := by
  obtain ⟨D,g,h,rfl⟩ := S.exists_germ v
  refine ⟨h.series,⟨D,g,h,rfl,rfl⟩,?_⟩
  rintro _ ⟨_,_,h',he,rfl⟩
  exact (h'.series_eq h).mpr (Germ.coe_eq.mp (congrArg Subtype.val he))
public def array (v : S.functions) : Coefficients C := (S.exists_unique_series v).choose
lemma Represents.array_germ {S : C.SliceMap Y} (h : S.Represents D g) : S.array h.germ = h.series :=
  ((S.exists_unique_series h.germ).choose_spec.2 _ ⟨D,g,h,rfl,rfl⟩).symm
public def expansionMap : S.functions →+* Coefficients C where
  toFun := S.array
  map_zero' := by
    change S.array (S.constant 0).germ = 0
    rw [(S.constant 0).array_germ,(S.constant 0).zero_iff]
    rfl
  map_one' := by
    change S.array (S.constant 1).germ = 1
    rw [(S.constant 1).array_germ,(S.constant 1).series_congr (S.scalar 0 1),S.series_scalar]
    exact Series.single_zero_one
  map_add' a b := by
    obtain ⟨_,_,h,rfl⟩ := S.exists_germ a
    obtain ⟨_,_,k,rfl⟩ := S.exists_germ b
    change S.array (h.add k).germ = S.array h.germ + S.array k.germ
    rw [(h.add k).array_germ,h.array_germ,k.array_germ,h.series_add]
  map_mul' a b := by
    obtain ⟨_,_,h,rfl⟩ := S.exists_germ a
    obtain ⟨_,_,k,rfl⟩ := S.exists_germ b
    change S.array (h.mul k).germ = S.array h.germ * S.array k.germ
    rw [(h.mul k).array_germ,h.array_germ,k.array_germ,h.series_mul]
theorem expansion_injective : Injective S.expansionMap := by
  intro a b he
  obtain ⟨_,_,h,rfl⟩ := S.exists_germ a
  obtain ⟨_,_,k,rfl⟩ := S.exists_germ b
  change S.array h.germ = S.array k.germ at he
  rw [h.array_germ,k.array_germ,h.series_eq k] at he
  exact Subtype.ext (Germ.coe_eq.mpr he)
theorem series_of {D} (h : S.Represents D g) : S.expansionMap h.germ = h.series := h.array_germ
theorem detect (h : (g : Germ C.box.nearby ℝ) ∈ S.functions) :
    C.box.Identical g ∨ Nonempty (C.weights.First g) := by
  obtain ⟨_,_,h,he⟩ := h
  have hg := h.congr (Germ.coe_eq.mp he)
  rcases hg.reading.choose_spec.nearby_or_first hg.value with he|he
  · exact Or.inl (Box.identical_of_nearby he)
  exact Or.inr he
end Hilbert16.Elimination.Flagged.SliceMap
end
end -- module Hilbert16.Flags.RealizationRing
section -- module Hilbert16.Flags.SliceInput
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Flagged.SliceMap
open Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} {C : Flagged x}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (S : C.SliceMap Y) {D : Tree C.n Y (C.n+1)} {g f : C.box.Scalar}
public structure Input (D : Tree C.n Y (C.n+1)) (g : C.box.Scalar) : Prop extends S.Represents D g where
  clean : D.Clean
  concentrates : ∃ J ∈ 𝓝 C.box.b, ∀ᶠ A in atTop, C.layout.ConcentratesAll A S.bg (S.lift '' J) D le_rfl
theorem input_atom {e : Exponent (C.n+1)} (he : 0 ≤ e) {a : Y → ℂ} {b : C.box.Y → ℝ}
    (ha : AnalyticAt ℂ a (S.lift C.box.b)) (hv : ∀ᶠ y in 𝓝 C.box.b, a (S.lift y) = b y) :
    S.Input (Tree.atom le_rfl e a) (C.weights.monomial e * (b ∘ Prod.snd)) := by
  refine ⟨S.atom e ha hv,Tree.clean_atom _ he a,?_⟩
  let J := {y | AnalyticAt ℂ a (S.lift y)}
  have hj : J ∈ 𝓝 C.box.b := S.analytic.self_of_nhds.continuousAt.eventually ha.eventually_analyticAt
  exact ⟨J,hj,concentrates_atom _ he (by rintro _ ⟨_,hy,rfl⟩; exact hy.continuousAt)⟩
variable {S}
lemma Input.congr (h : S.Input D g) (he : g =ᶠ[C.box.nearby] f) : S.Input D f :=
  ⟨h.toRepresents.congr he,h.clean,h.concentrates⟩
lemma Input.site_limit (h : S.Input D g) (m : Ultrafilter C.Site)
    (hm : (m : Filter C.Site) ≤ C.around C.box.b) :
    Tendsto (fun w : C.Site => D.root (C.pointAt S.lift w.2)) m (𝓝 (D.centerValue (S.lift C.box.b))) := by
  obtain ⟨J,hj,hc⟩ := h.concentrates
  obtain ⟨M,hM⟩ := C.layout.exists_fixed
  obtain ⟨A,hA,hc⟩ := ((eventually_ge_atTop M).and hc).exists
  obtain ⟨T,hs,he,ht⟩ := C.near_tests hm hM hA (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩
  obtain ⟨W,hW,hW',hw⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem hj (inter_mem S.analytic S.background)))
  have hp := hw.trans interior_subset
  obtain ⟨P,hP⟩ := C.ordinary_holo C.box.b 1
  let ord := fun w : C.Site × ℂ => S.lift w.1.2.2
  have ho := (C.ordinaryAround C.box.b).mono_left hm
  have hv : Tendsto (fun w : C.Site × ℂ => w.1.2.2) (T.points 0 (T.zone 0)) (𝓝 C.box.b) :=
    (tendsto_snd.comp ho).comp (T.anchor _ _)
  have hz := hv.eventually (mem_interior_iff_mem_nhds.mp hW')
  have hL : ContinuousOn S.lift W := fun _ hy => (hp hy).2.1.continuousAt.continuousWithinAt
  have hi : T.Inputs S.bg (S.lift '' J) (S.lift '' W) ord := by
    refine ⟨image_mono (fun _ hy => (hp hy).1),⟨hW.image_of_continuousOn hL,
      hz.mono (fun _ hx => mem_image_of_mem _ hx),Eventually.of_forall fun w =>
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => S.lift w.1.2.2) w.2)⟩,?_,P,?_⟩
    · filter_upwards [hz,(T.anchor _ _).eventually he] with w hw he i hi
      rw [he]
      exact (hp hw).2.2 w.1.1 _ hi
    filter_upwards [he,ho.eventually hP] with w he hP
    rw [he]
    exact hP.on_smaller (by norm_num)
  have ho' : Tendsto ord (T.points 0 (T.zone (Fin.last C.n))) (𝓝 (S.lift C.box.b)) :=
    (S.analytic.self_of_nhds.continuousAt.tendsto.comp hv).mono_left (T.zone_le (Fin.zero_le _) _)
  have hl := (hc T hi).1 (show T.points 0 (T.zone (Fin.last C.n)) ≤ T.points 0 (T.annulus (Fin.last C.n)) by rw [T.annulus_last]) _ (mem_image_of_mem _ (interior_subset hW')) ho'
  have h₀ : Tendsto (fun w : C.Site => (w,(0:ℂ))) m (T.points 0 (T.zone (Fin.last C.n))) := by
    refine tendsto_def.mpr fun U hU => ?_
    filter_upwards [T.every.mp hU] with w hw
    exact hw 0 ((T.D w).ray_zone _ ((T.back 0 w).le.trans (hs w))) (hs w)
  refine (hl.comp h₀).congr' ?_
  filter_upwards [ht] with w ht
  have he : T.point ord (w,0) = C.pointAt S.lift w.2 := by
    refine Prod.ext (funext fun i => ?_) rfl
    exact ((T.D w).scale_ray _ ((T.back 0 w).le.trans (hs w))).trans (congrArg Complex.ofReal (ht i))
  exact congrArg D.root he
theorem Input.limit (h : S.Input D g) :
    Tendsto (fun w => (g w:ℂ)) C.box.nearby (𝓝 (D.centerValue (S.lift C.box.b))) := by
  refine Tendsto.congr' h.value ?_
  rw [Box.nearby,Box.ranges,← C.map_site,tendsto_map'_iff,Tendsto,map_le_iff_le_comap]
  exact le_iff_ultrafilter.mpr fun m hm => map_le_iff_le_comap.mp (h.site_limit m hm)
theorem Input.real_limit (h : S.Input D g) :
    (D.centerValue (S.lift C.box.b)).im = 0 ∧
    Tendsto g C.box.nearby (𝓝 (D.centerValue (S.lift C.box.b)).re) := by
  have : C.box.nearby.NeBot := (C.box.hits.mono_right C.box.ranges_le_nearby).neBot
  exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp h.limit) tendsto_const_nhds,
    Complex.continuous_re.continuousAt.tendsto.comp h.limit⟩
end Hilbert16.Elimination.Flagged.SliceMap
end
end -- module Hilbert16.Flags.SliceInput
section -- module Hilbert16.Flags.SliceOperation
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Flagged.SliceMap
open Flags Layout Transfer
variable {ι I : Type} [Fintype ι] [Fintype I] {x : ℕ → ι → ℝ} {C : Flagged x}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {S : C.SliceMap Y} {D : I → Tree C.n Y (C.n+1)} {g : I → C.box.Scalar}
  (h : ∀ i, S.Input (D i) (g i))
public def target (S : C.SliceMap Y) (D : I → Tree C.n Y (C.n+1)) (i : I) :=
  ((D i).centerValue (S.lift C.box.b)).re
include h
omit [Fintype I] in
lemma Input.lift_target : Complexify.lift (S.target D) = Tree.tipFeed D (S.lift C.box.b) := by
  rw [Tree.center_feed]
  exact funext fun i => Complex.ext rfl (h i).real_limit.1.symm
lemma Input.common :
    ∃ J ∈ 𝓝 C.box.b, AnalyticOnNhd ℝ S.lift J ∧ (∀ i, S.Fits J (D i)) ∧
      ∀ᶠ A in atTop, ∀ i, C.layout.ConcentratesAll A S.bg (S.lift '' J) (D i) le_rfl := by
  choose U hu hf using fun i => (h i).fits
  choose V hv hc using fun i => (h i).concentrates
  let J := {y | AnalyticAt ℝ S.lift y ∧ ∀ i, y ∈ U i ∩ V i}
  have hj : J ∈ 𝓝 C.box.b := S.analytic.and (eventually_all.mpr fun i => inter_mem (hu i) (hv i))
  refine ⟨J,hj,fun _ hy => hy.1,fun i => (hf i).restrict (fun _ hy => (hy.2 i).1),?_⟩
  filter_upwards [eventually_all.mpr hc] with A hc i
  exact ConcentratesAll.restrict (hc i) (image_mono (fun _ hy => (hy.2 i).2))
lemma Input.domain {U : Set (I → ℂ)} (hu : U ∈ 𝓝 (Tree.tipFeed D (S.lift C.box.b))) :
    ∃ J ∈ 𝓝 C.box.b, AnalyticOnNhd ℝ S.lift J ∧ MapsTo (Tree.tipFeed D) (S.lift '' J) U ∧
      (∀ i, S.Fits J (D i)) ∧
      ∀ᶠ A in atTop, ∀ i, C.layout.ConcentratesAll A S.bg (S.lift '' J) (D i) le_rfl := by
  obtain ⟨J,hj,ha,hf,hc⟩ := Input.common h
  have hh := Tree.analytic_tipFeed D (fun i => (hf i).1.legal) _ (mem_image_of_mem _ (mem_of_mem_nhds hj))
  have ht := hh.continuousAt.comp S.analytic.self_of_nhds.continuousAt
  refine ⟨J ∩ (Tree.tipFeed D ∘ S.lift) ⁻¹' U,inter_mem hj (ht hu),ha.mono inter_subset_left,
    fun _ ⟨_,hy,he⟩ => he ▸ hy.2,fun i => (hf i).restrict inter_subset_left,?_⟩
  exact hc.mono fun _ hc i => ConcentratesAll.restrict (hc i) (image_mono inter_subset_left)
variable [DecidableEq I] {F : (I → ℂ) → ℂ} {f : (I → ℝ) → ℝ}
theorem Input.operation (hF : AnalyticAt ℂ F (Complexify.lift (S.target D)))
    (he : ∀ᶠ y in 𝓝 (S.target D), F (Complexify.lift y) = f y) :
    S.Input (Tree.operation D (fun i => (h i).clean) F) (fun w => f (fun i => g i w)) := by
  let hd := fun i => (h i).clean
  rw [Input.lift_target h] at hF
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp hF.eventually_analyticAt
  have hA : AnalyticOnNhd ℂ F U := fun _ hx => hU hx
  obtain ⟨J,hj,_,ht,hf,hc⟩ := Input.domain h (ho.mem_nhds hm)
  have hl := fun i => (hf i).1
  have hk : ∀ᶠ A in atTop, C.layout.CompactAll A S.bg (S.lift '' J) U D le_rfl :=
    hc.mono (fun _ hc => ConcentratesAll.compact hc (fun i => (hl i).legal) ht ho)
  refine ⟨⟨⟨J,hj,Certified.operation hl hd ht hk hA,?_⟩,?_⟩,Tree.operation_clean _ _ _,J,hj,?_⟩
  · filter_upwards [eventually_all.mpr (fun i => (hf i).2),hk] with A hh hk
    exact HoloAll.operation hh hd hk hA
  · have hv : Tendsto (fun w i => g i w) C.box.nearby (𝓝 (S.target D)) :=
      tendsto_pi_nhds.mpr fun i => (h i).real_limit.2
    filter_upwards [eventually_all.mpr (fun i => (h i).value),hv.eventually he] with w hw he
    rw [Tree.operation_root,comp_apply,← he]
    exact congrArg F (funext hw)
  exact hc.mono fun _ hc => ConcentratesAll.operation hc hd (fun _ hy => (hA _ (ht hy)).continuousAt)
theorem Input.analytic (hf : AnalyticAt ℝ f (S.target D)) :
    ∃ T, S.Input T (fun w => f (fun i => g i w)) := by
  obtain ⟨F,hF,he⟩ := Complexify.exists_local hf
  exact ⟨_,Input.operation h hF he⟩
end Hilbert16.Elimination.Flagged.SliceMap
end
end -- module Hilbert16.Flags.SliceOperation
section -- module Hilbert16.Flags.CanonicalSlice
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Elimination.Flagged
open Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} (C : Flagged x)
public abbrev ComplexOrdinary := ↥C.frame.ordinary → ℂ
lemma background_extension (i : Fin (C.n+1)) :
    ∃ b : C.ComplexOrdinary → ℂ, (∀ z, AnalyticAt ℂ b z) ∧
      ∀ w : ℕ × C.box.Y, C.layout.dep i → b (Complexify.lift w.2) = C.bg i w := by
  by_cases hi : C.layout.dep i
  swap
  · exact ⟨fun _ => 0,fun _ => analyticAt_const,fun _ h => (hi h).elim⟩
  obtain ⟨A,c,h⟩ := C.affine (C.layout.eqn _ hi).affine
  let B := fun z : C.ComplexOrdinary => (∑ j, z j * (A (Pi.single j 1):ℂ)) + c
  refine ⟨B,fun z => (Finset.analyticAt_fun_sum _ (fun j _ =>
    ((ContinuousLinearMap.proj j : C.ComplexOrdinary →L[ℂ] ℂ).analyticAt z).mul analyticAt_const)).add
      analyticAt_const,fun w _ => ?_⟩
  have hb : C.bg i w = A w.2 + c := by
    unfold bg
    rw [Layout.background,dif_pos hi]
    exact h _
  have he : A w.2 = ∑ j, w.2 j * A (Pi.single j 1) := by
    nth_rw 1 [← Complexify.sum_basis w.2]
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    congr!
  simp [B,hb,he,Complexify.lift]
public def standardSlice : C.SliceMap C.ComplexOrdinary where
  lift := Complexify.lift
  analytic := Eventually.of_forall Complexify.analytic_lift
  bg i := (C.background_extension i).choose
  background := Eventually.of_forall fun y k i hi => (C.background_extension i).choose_spec.2 (k,y) hi
theorem standardSlice_holo (i : Fin (C.n+1)) (z : C.ComplexOrdinary) :
    AnalyticAt ℂ (C.standardSlice.bg i) z := (C.background_extension i).choose_spec.1 z
namespace SliceMap
variable {C} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (S : C.SliceMap Y)
public def Ready (g : C.box.Scalar) (c : ℝ) : Prop :=
  ∃ D, S.Input D g ∧ (D.centerValue (S.lift C.box.b)).re = c
variable {S} {g f : C.box.Scalar} {c : ℝ}
theorem Ready.congr (h : S.Ready g c) (he : g =ᶠ[C.box.nearby] f) : S.Ready f c := by
  obtain ⟨D,hd,hv⟩ := h
  exact ⟨D,hd.congr he,hv⟩
theorem Ready.limit (h : S.Ready g c) : Tendsto g C.box.nearby (𝓝 c) := by
  obtain ⟨D,hd,rfl⟩ := h
  exact hd.real_limit.2
theorem Ready.mem (h : S.Ready g c) : (g : Germ C.box.nearby ℝ) ∈ S.functions := by
  obtain ⟨D,hd,_⟩ := h
  exact ⟨_,_,hd.toRepresents,rfl⟩
theorem Ready.analytic {I : Type} [Fintype I] {g : I → C.box.Scalar} {c : I → ℝ}
    (hg : ∀ i, S.Ready (g i) (c i)) {f : (I → ℝ) → ℝ} (hf : AnalyticAt ℝ f c) :
    S.Ready (fun w => f (fun i => g i w)) (f c) := by
  have ht' : Tendsto (fun w i => g i w) C.box.nearby (𝓝 c) := tendsto_pi_nhds.mpr fun i => (hg i).limit
  choose D hd hv using hg
  have he : S.target D = c := funext hv
  obtain ⟨T,ht⟩ := Input.analytic hd (he.symm ▸ hf)
  have : C.box.nearby.NeBot := (C.box.hits.mono_right C.box.ranges_le_nearby).neBot
  exact ⟨T,ht,tendsto_nhds_unique ht.real_limit.2 (hf.continuousAt.tendsto.comp ht')⟩
theorem ready_monomial (S : C.SliceMap Y) {e : Exponent (C.n+1)} (he : 0 < e) :
    S.Ready (C.weights.monomial e) 0 := by
  have h := S.input_atom he.le (a := fun _ => 1) (b := fun _ => 1) analyticAt_const
    (Eventually.of_forall fun _ => rfl)
  refine ⟨_,h.congr (Eventually.of_forall fun w => mul_one _),?_⟩
  simp [Tree.center_atom,he.ne]
theorem monomial_mem (S : C.SliceMap Y) (e : Exponent (C.n+1)) :
    (C.weights.monomial e : Germ C.box.nearby ℝ) ∈ S.functions :=
  ⟨_,_,S.scalar e 1,Germ.coe_eq.mpr (Eventually.of_forall fun _ => mul_one _)⟩
end SliceMap
theorem ready_ordinary {f : C.box.Y → ℝ} (hf : AnalyticAt ℝ f C.box.b) :
    C.standardSlice.Ready (f ∘ Prod.snd) (f C.box.b) := by
  obtain ⟨F,hF,he⟩ := Complexify.exists_local hf
  have h := C.standardSlice.input_atom (e := 0) le_rfl hF he
  rw [C.weights.one,one_mul] at h
  refine ⟨_,h,?_⟩
  rw [Tree.center_atom,if_pos rfl]
  exact congrArg Complex.re he.self_of_nhds
end Hilbert16.Elimination.Flagged
end
end -- module Hilbert16.Flags.CanonicalSlice
section -- module Hilbert16.Flags.RegularTransfer
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Elimination.Flagged
open Flags Generated SliceMap
variable {ι I : Type} [Fintype ι] [Fintype I] {x : ℕ → ι → ℝ} (C : Flagged x)
  {f : C.box.Scalar}
theorem ready_args {s : I → Exponent (C.n+1)} (hs : ∀ i, 0 < s i)
    {F : Space C.box.Y I ℝ → ℝ} (hf : AnalyticAt ℝ F (C.box.b,0)) :
    C.standardSlice.Ready (F ∘ C.weights.args s) (F (C.box.b,0)) := by
  let J := ↥C.frame.ordinary ⊕ I
  let g : J → C.box.Scalar := Sum.elim (fun j w => w.2 j) (fun i => C.weights.monomial (s i))
  let c : J → ℝ := Sum.elim C.box.b 0
  let read : (J → ℝ) → Space C.box.Y I ℝ := fun v => (v ∘ Sum.inl,v ∘ Sum.inr)
  have ha : AnalyticAt ℝ read c :=
    (AnalyticAt.pi (fun j => (ContinuousLinearMap.proj (.inl j) : (J → ℝ) →L[ℝ] ℝ).analyticAt _)).prod
      (AnalyticAt.pi (fun i => (ContinuousLinearMap.proj (.inr i) : (J → ℝ) →L[ℝ] ℝ).analyticAt _))
  have hg : ∀ j, C.standardSlice.Ready (g j) (c j) := by
    rintro (j|i)
    · exact C.ready_ordinary ((ContinuousLinearMap.proj j : C.box.Y →L[ℝ] ℝ).analyticAt _)
    exact C.standardSlice.ready_monomial (hs _)
  exact Ready.analytic hg (hf.comp_of_eq ha rfl)
theorem ready_read (h : C.weights.AnalyticRead f) : ∃ c, C.standardSlice.Ready f c := by
  obtain ⟨I,hI,s,F,hs,hF,he⟩ := h
  exact ⟨_,(C.ready_args hs hF).congr he⟩
theorem ready_bounded_regular (h : C.weights.Regular f) (hb : C.box.BoundedValues f) :
    ∃ c, C.standardSlice.Ready f c :=
  C.ready_read (h.read C.differential.analytic hb)
theorem ready_normalized_regular (h : C.weights.Regular f) (P : C.weights.First f) :
    C.standardSlice.Ready (C.weights.normalize P.order f) (P.coeff C.box.b) := by
  obtain ⟨c,hc⟩ := C.ready_read (h.normalize_read C.differential.analytic P)
  have : C.box.ranges.NeBot := C.box.hits.neBot
  have he := tendsto_nhds_unique (hc.limit.mono_left C.box.ranges_le_nearby) P.limit.self_of_nhds
  exact he ▸ hc
theorem regular_transfer (h : C.weights.Regular f) :
    (f : Germ C.box.nearby ℝ) ∈ C.standardSlice.functions := by
  obtain ⟨P,I,hP,hI,A,F,hF,he⟩ := h
  let v := fun p => C.weights.monomial (A.shift p) * (F p ∘ C.weights.args A.step)
  have hv : C.weights.generated A F = ∑ p, v p := by funext q; rw [Finset.sum_apply]; rfl
  rw [← Germ.coe_eq.mpr he,hv]
  change Germ.coeRingHom C.box.nearby (∑ p, v p) ∈ _
  rw [map_sum]
  exact C.standardSlice.functions.sum_mem fun p _ => C.standardSlice.functions.mul_mem
    (C.standardSlice.monomial_mem (A.shift p)) (C.ready_args A.pos (hF p)).mem
theorem initial_transfer (i : ι) :
    ((fun q => C.back q i) : Germ C.box.nearby ℝ) ∈ C.standardSlice.functions :=
  C.regular_transfer (C.regular_coord i)
end Hilbert16.Elimination.Flagged
end
end -- module Hilbert16.Flags.RegularTransfer
section -- module Hilbert16.Flags.ModelInput
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Model
open Transfer Generated
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} (P : L.Model bg J) {q : ℕ}
public structure Centered (D : Tree n Y q) (h : q ≤ n+1) : Prop where
  clean : D.Clean
  center : D.centerValue = P.base
  concentrates : ∀ A, P.Safe A → L.ConcentratesAll A bg J D h
public def Centers (i : Fin (n+1)) (V : Point n Y → ℂ) :=
  ∃ D : Tree n Y (i.val+1), D.root = V ∧ D.Legal J ∧
    (∀ A, P.Safe A → L.FitsAll A bg J D i.isLt) ∧ P.Centered D i.isLt
variable {i : Fin (n+1)} {V : Point n Y → ℂ}
lemma lower_center (hi : i ≠ 0) (hc : P.Centers (prev i) V) :
    ∃ D : Tree n Y i.val, D.root = V ∧ D.Legal J ∧
      (∀ A, P.Safe A → L.FitsAll A bg J D i.isLt.le) ∧ P.Centered D i.isLt.le := by
  have ht : (prev i).val+1 = i.val := by have h : i.val ≠ 0 := fun h => hi (Fin.ext h); unfold prev; simp only; omega
  have h : ∀ q (hq : q ≤ n+1), (prev i).val+1 = q →
      ∃ D : Tree n Y q, D.root = V ∧ D.Legal J ∧
        (∀ A, P.Safe A → L.FitsAll A bg J D hq) ∧ P.Centered D hq := by
    rintro q hq rfl
    exact hc
  exact h _ _ ht
public def NearBase (i : Fin (n+1)) (V : Point n Y → ℂ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → P.Safe A →
    Tendsto (T.eval ord V - P.base ∘ ord) (T.points 0 (T.zone i)) (𝓝 0)
lemma centered_step {D : Tree n Y (i.val+1)} (hd : 0 ∈ lowerBounds D.support.set)
    (hc : P.Centered (D.next 0) i.isLt.le) (hf : P.NearBase i D.root) :
    P.Centered D i.isLt := by
  refine ⟨⟨hd,hc.clean⟩,hc.center,?_⟩
  intro A h β m _ B U p T ord K hi
  refine ⟨?_,hc.concentrates A h T hi⟩
  intro k hk y hy ho
  have ht := (P.analytic_base _ (hi.subset hy)).continuousAt.tendsto.comp ho
  have he := ((hf T hi h).mono_left (hk.trans (T.annulus_zone _ _))).add ht
  simp only [Pi.sub_apply,sub_add_cancel,zero_add] at he
  rw [Tree.centerValue,hc.center]
  exact he
lemma centered_single {D : Tree n Y i.val} (hc : P.Centered D i.isLt.le) (hf : P.NearBase i V) :
    P.Centered ((Index.single 0).node (fun _ => D) V) i.isLt := by
  refine P.centered_step (by rintro _ ⟨_,rfl⟩; exact le_rfl) ?_ hf
  change P.Centered ((Index.single 0).next (fun _ => D) ((Index.single 0).rate ())) _
  rw [Index.next_rate]
  exact hc
lemma near_value (hi : P.r ≤ i) : P.NearBase i P.value := by
  intro β m _ A B U p T ord K h hs
  exact (P.endpoint_base h hs).mono_left (T.zone_le hi 0)
variable [l.NeBot]
lemma near_row (hi : L.child P.r ≤ i) : P.NearBase i (P.row i 0) := by
  intro β m _ A B U p T ord K h hs
  exact (P.row_base h hs i).mono_left (T.zone_le hi 0)
lemma center_row (hi : L.child P.r ≤ i) (hr : i < P.r) : P.Centers i (P.row i 0) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · refine ⟨P.released 0,rfl,P.released_legal 0,fun _ h => P.released_fits 0 h,?_⟩
      exact P.centered_step P.clean_released.1 ⟨P.released_next.clean,P.released_next.center,
        fun _ _ => concentrates_stationary P.released_next P.analytic_base _⟩ (P.near_row le_rfl)
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    obtain ⟨D,hd,hl,hf,hc⟩ := P.lower_center hz (ih _ (prev_lt hz) (le_prev hi) ((prev_lt hz).trans hr))
    let Q := Index.single 0
    refine ⟨Q.node (fun _ => D) _,rfl,Q.node_legal _ (fun _ => hl),?_,P.centered_single hc (P.near_row hi.le)⟩
    intro A h β m _ B U p T ord K H
    obtain ⟨_,_,_,he,_⟩ := P.passage H h
    refine T.fits_single H.band H.subset hl (hf _ h T H) ?_ 0 ?_
    · rw [P.row_read]; exact he.row_regular hi.le hr 0
    rw [hd,P.row_read,P.row_read]
    rw [T.peel hz,Nat.cast_zero,zero_mul,zero_mul]
    rfl
lemma center_rate : P.Centers P.r P.value := by
  have hl := L.child_lt P.dep
  have hz := ((Fin.zero_le _).trans_lt hl).ne'
  have hd (v : ℕ) : ∃ D : Tree n Y P.r.val, D.root = P.row (prev P.r) v ∧ D.Legal J ∧
      (∀ A, P.Safe A → L.FitsAll A bg J D P.r.isLt.le) ∧ (v=0 → P.Centered D P.r.isLt.le) := by
    by_cases hv : v=0
    · subst v
      obtain ⟨D,hd,hl,hf,hc⟩ := P.lower_center hz (P.center_row (le_prev hl) (prev_lt hz))
      exact ⟨D,hd,hl,hf,fun _ => hc⟩
    obtain ⟨D,hd,hl,hf⟩ := P.lower hz (P.carry_row v (le_prev hl) (prev_lt hz))
    exact ⟨D,hd,hl,hf,fun he => (hv he).elim⟩
  choose D hd hp hf hc using hd
  let Q := Index.actions P.pos P.rate
  have h₀ : Q.rate 0 = 0 := by simp [Q,Index.actions,Moving.frequency]
  refine ⟨Q.node D P.value,rfl,Q.node_legal D hp,?_,?_⟩
  · intro A h β m _ B U p T ord K H
    obtain ⟨_,_,C,he,hb⟩ := P.passage H h
    refine T.fits_index Q D H.band H.subset hp (fun u => hf u _ h T H)
      (.of_hol (hb.mono fun _ h => h.1) (.bounded (hb.mono fun _ h => h.2))) ?_
    intro d ε he'
    have ht := (tendsto_natCast_atTop_atTop.atTop_mul_const P.pos).atTop_mul_const P.rate
    obtain ⟨v,hv⟩ := (ht.eventually_gt_atTop d).exists
    have hv' : d < Moving.frequency P.γ P.ρ (v+1) := hv.trans (Moving.frequency_strict P.pos P.rate (Nat.lt_succ_self _))
    refine ⟨Finset.range (v+1),fun k hk => ?_,?_⟩
    · exact Finset.mem_range.mpr ((Moving.frequency_strict P.pos P.rate).lt_iff_lt.mp
        (((Q.mem_cut _ _).mp hk).trans_lt hv'))
    simp only [hd,P.row_read]
    exact he.extraction he' hv'
  refine P.centered_step ?_ ?_ (P.near_value le_rfl)
  · rintro _ ⟨v,rfl⟩
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) P.pos.le) P.rate.le
  change P.Centered (Q.next D 0) _
  rw [← h₀,Index.next_rate]
  exact hc 0 rfl
lemma center_above (hi : P.r ≤ i) : P.Centers i P.value := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · exact P.center_rate
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    obtain ⟨D,hd,hl,hf,hc⟩ := P.lower_center hz (ih _ (prev_lt hz) (le_prev hi))
    let Q := Index.single 0
    refine ⟨Q.node (fun _ => D) _,rfl,Q.node_legal _ (fun _ => hl),?_,P.centered_single hc (P.near_value hi.le)⟩
    intro A h β m _ B U p T ord K H
    obtain ⟨_,_,_,_,hb⟩ := P.passage H h
    have he := hb.filter_mono (T.zone_le hi.le 0)
    refine T.fits_single H.band H.subset hl (hf _ h T H)
      (.of_hol (he.mono fun _ h => h.1) (.bounded (he.mono fun _ h => h.2))) 0 ?_
    rw [hd]
    funext x
    simp [Expansion.weight]
theorem centered_certified : ∃ D : Tree n Y (n+1), D.root = P.value ∧ P.Centered D le_rfl ∧
    L.Certified bg J D le_rfl ∧ ∀ᶠ A in atTop, L.HoloAll A bg J D.root := by
  obtain ⟨D,hd,hl,hf,hc⟩ := P.center_above (Fin.le_last P.r)
  obtain ⟨D',hd',_,hh⟩ := P.certified
  refine ⟨D,hd,hc,⟨hl,P.safe.mono fun _ h => hf _ h⟩,?_⟩
  rw [hd,← hd']
  exact hh
end Hilbert16.Flags.Layout.Model
namespace Hilbert16.Elimination.Flagged.SliceMap
open Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} {C : Flagged x}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (S : C.SliceMap Y) {g : C.box.Scalar} {J : Set Y}
theorem ready_model (P : C.layout.Model S.bg J) (hj : S.lift ⁻¹' J ∈ 𝓝 C.box.b)
    (hv : ∀ᶠ w in C.box.nearby, P.value (C.pointAt S.lift w) = g w) :
    S.Ready g (P.base (S.lift C.box.b)).re := by
  obtain ⟨D,hd,hc,hf,hh⟩ := P.centered_certified
  have ht := image_preimage_subset S.lift J
  refine ⟨D,⟨⟨⟨_,hj,hf.restrict ht,hh.mono fun _ ha => ha.restrict ht⟩,?_⟩,
    hc.clean,_,hj,P.safe.mono fun A hs => ConcentratesAll.restrict (hc.concentrates A hs) ht⟩,?_⟩
  · rwa [hd]
  rw [hc.center]
end Hilbert16.Elimination.Flagged.SliceMap
end
end -- module Hilbert16.Flags.ModelInput
section -- module Hilbert16.Flags.ModelJoint
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {i : Fin (n+1)}
  {T : L.Moving m A B U p} [m.NeBot] {ord : β × ℂ → Y}
namespace Model
variable (P : L.Model bg J)
lemma outer_value (h : T.Inputs bg J K ord) (hs : P.Safe A) :
    ∀ᶠ x in T.points 0 (T.zone P.r), AnalyticAt ℂ P.endpt (P.action (T.point ord x),ord x) := by
  obtain ⟨_,hC⟩ := P.ordinary h
  have hb := hC.restrict (T.zone_le (Fin.zero_le P.r) 0)
  have ho := h.band.higher (Fin.zero_le P.r)
  have hq := T.action_domain P.c hs.1 hs.2.2.1 hb.bound
  obtain ⟨⟨_,hd⟩,_⟩ := P.endpoint ord _ hq ⟨K,h.subset,ho.compact,ho.mem⟩
  exact hd.mono fun _ h => h.1
lemma outer (hs : P.Safe A) : L.OuterAll A bg J P.value := by
  intro β m _ B U p T ord K h
  have ho := h.band.higher (Fin.zero_le (Fin.last n))
  filter_upwards [ho.mem,(P.outer_value h hs).filter_mono (T.zone_le (Fin.le_last _) 0)] with x hx ha
  have hp (j : Fin (n+1)) : AnalyticAt ℂ (fun u : Point n Y => u.1 j) (T.point ord x) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt _).comp analyticAt_fst
  have hf : AnalyticAt ℂ P.action (T.point ord x) :=
    (analyticAt_const.mul (hp P.r)).add ((Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul (hp j))).add
      ((P.affine _ (h.subset hx)).comp_of_eq analyticAt_snd rfl))
  exact ha.comp_of_eq (hf.prod analyticAt_snd) rfl
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
lemma joint_value (h : T.Inputs bg J K ord) (hs : P.Safe A) (hi : P.r ≤ i) : T.Joint ord i P.value := by
  have ho := h.band.higher (Fin.zero_le i)
  have hl := (T.layer_hol P.c (Finset.Iio P.r) (fun _ h _ => (Finset.mem_Iio.mp h).le.trans hi) 0).filter_mono
    (T.sectors 0 _)
  filter_upwards [ho.mem,(P.outer_value h hs).filter_mono (T.zone_le hi 0),hl,
    (T.Z_hol hi 0).filter_mono (T.sectors 0 _)] with x hx ha hl hz
  have hh : AnalyticAt ℂ (T.loose P.action x.1) (x.2,ord x) :=
    (analyticAt_const.mul (hz.comp_of_eq analyticAt_fst rfl)).add
      ((hl.comp_of_eq analyticAt_fst rfl).add ((P.affine _ (h.subset hx)).comp_of_eq analyticAt_snd rfl))
  have hv : AnalyticAt ℂ (T.loose P.value x.1) (x.2,ord x) := ha.comp_of_eq (hh.prod analyticAt_snd) rfl
  exact hv.restrictScalars.contDiffAt
omit [m.NeBot] in
lemma smooth_row {z : ℂ × Y} {x : β} (v : ℕ) (hy : z.2 ∈ J)
    (hw : ContDiffAt ℝ 1 (fun w : ℂ × Y => ‖T.Z P.r (x,w.1)‖) z)
    (hc : AnalyticAt ℂ (T.loose (P.charge (Finset.Iic i)) x) z)
    (ha : AnalyticAt ℂ (T.loose P.action x) z) (hn : T.loose P.action x z ≠ 0) :
    ContDiffAt ℝ 1 (T.loose (P.row i v) x) z := by
  let Q := T.loose P.action x
  let V := fun w : ℂ × Y => (P.E v).δ * ‖T.Z P.r (x,w.1)‖
  let G := fun u j (w : ℂ × Y) => P.g v u j w.2 / (Q w)^j
  have he : T.loose (P.row i v) x = fun w =>
      Complex.exp ((-((v:ℝ)*P.γ):ℝ) * T.loose (P.charge (Finset.Iic i)) x w) *
      ∑ u ∈ Finset.range (v+1), (Q w)^u * Gevrey.realize V (G u) w := by
    funext w
    simp only [Moving.loose,row,One.child,One.row,Pi.mul_apply,Pi.pow_apply,Finset.sum_apply]
    rfl
  rw [he]
  have hh : AnalyticAt ℂ (fun w => Complex.exp ((-((v:ℝ)*P.γ):ℝ) *
      T.loose (P.charge (Finset.Iic i)) x w)) z := (analyticAt_const.mul hc).cexp
  refine hh.restrictScalars.contDiffAt.mul (ContDiffAt.sum fun u hu => ?_)
  obtain ⟨d,hd⟩ := exists_nat_gt (V z)
  refine (ha.pow u).restrictScalars.contDiffAt.mul (Gevrey.smooth (N := 1) (contDiffAt_const.mul hw) hd ?_)
  intro j _
  have hf : AnalyticAt ℂ (G u j) z := ((P.analytic _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)) _
    _ hy).comp_of_eq analyticAt_snd rfl).div (ha.pow j) (pow_ne_zero _ hn)
  exact hf.restrictScalars.contDiffAt
lemma joint_row [l.NeBot] (h : T.Inputs bg J K ord) (hs : P.Safe A)
    (hi : L.child P.r ≤ i) (hr : i < P.r) (v : ℕ) : T.Joint ord i (P.row i v) := by
  obtain ⟨_,_,_,he,_⟩ := P.passage h hs
  have H := he.intermediate hi hr
  have hd := H.shape P.rate (he.ordinary hi).bound
  have ha := H.analytic (k := 0) (G := 0) (Eventually.of_forall fun _ => analyticAt_const) P.ρ
  have hl := (T.layer_hol P.c (Finset.Iic i) (fun _ h _ => Finset.mem_Iic.mp h) 0).filter_mono (T.sectors 0 _)
  filter_upwards [(h.band.higher (Fin.zero_le i)).mem,hl,hd,ha,
    T.dependent_log (k := 0) P.dep hi H.holo] with x hx hl hd ha hw
  have hg := P.affine _ (h.subset hx)
  have hh : AnalyticAt ℂ (T.loose (P.charge (Finset.Iic i)) x.1) (x.2,ord x) :=
    (hl.comp_of_eq analyticAt_fst rfl).add (hg.comp_of_eq analyticAt_snd rfl)
  have hq : AnalyticAt ℂ (T.loose P.action x.1) (x.2,ord x) := by
    have he : T.loose P.action x.1 = fun z : ℂ × Y => T.action P.c P.r P.ρ 0 (x.1,z.1)+P.a z.2 := by
      funext z
      change _+(_+P.a z.2) = (_+(_+0))+P.a z.2
      rw [add_zero,add_assoc]
      rfl
    rw [he]
    exact (ha.comp_of_eq analyticAt_fst rfl).add (hg.comp_of_eq analyticAt_snd rfl)
  have hn : T.loose P.action x.1 (x.2,ord x) ≠ 0 :=
    norm_pos_iff.mp ((mul_pos (half_pos P.rate) (Real.exp_pos _)).trans_le hd.1)
  refine P.smooth_row v (h.subset hx) ?_ hh hq hn
  simp only [← T.modulus_eq]
  have hf : AnalyticAt ℂ (fun u : ℂ × Y => T.logScale P.r (x.1,u.1)) (x.2,ord x) :=
    hw.1.comp_of_eq analyticAt_fst rfl
  exact (Complex.reCLM.contDiff.contDiffAt.comp _ hf.restrictScalars.contDiffAt).exp
end Model
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ModelJoint
section -- module Hilbert16.Flags.ModelFamily
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {A B U p : ℝ}
namespace Moving
variable {β : Type} {m : Filter β} (T : L.Moving m A B U p) {ord : β × ℂ → Y}
  {V : Point n Y → ℂ} {h : q+1 ≤ n+1} {I : Type}
omit [NormedSpace ℂ Y] in
lemma joint_index_row (Q : Index I) {G : I → Tree n Y q} (hv : T.JointRow ord (top h) V)
    (hg : ∀ t, T.JointRows ord (G t) ((Nat.le_succ _).trans h)) : T.JointRows ord (Q.node G V) h := by
  refine ⟨hv,fun t => ?_⟩
  change T.JointRows ord (Q.next G t) _
  unfold Index.next
  split
  · exact hg _
  exact T.joint_zero _
omit [NormedSpace ℂ Y] in
lemma joint_index (Q : Index I) {G : I → Tree n Y q} (hv : T.Joint ord (top h) V)
    (hg : ∀ t, T.JointRows ord (G t) ((Nat.le_succ _).trans h)) : T.JointRows ord (Q.node G V) h :=
  T.joint_index_row Q hv.row hg
omit [NormedSpace ℂ Y] in
lemma joint_collect_row {G : I → Tree n Y (q+1)} (Q : Tree.Local G) (hv : T.JointRow ord (top h) V)
    (hg : ∀ t, T.JointRows ord (G t) h) : T.JointRows ord (Q.collect V) h :=
  ⟨hv,fun t => T.joint_sum _ (fun j _ => (hg j).2 t)⟩
omit [NormedSpace ℂ Y] in
lemma joint_collect {G : I → Tree n Y (q+1)} (Q : Tree.Local G) (hv : T.Joint ord (top h) V)
    (hg : ∀ t, T.JointRows ord (G t) h) : T.JointRows ord (Q.collect V) h :=
  T.joint_collect_row Q hv.row hg
end Moving
namespace Model
variable [IsScalarTower ℝ ℂ Y] [l.NeBot] (P : L.Model bg J) {i : Fin (n+1)}
lemma coefficient_joint (v k) (h : P.Safe A) : L.JointAll A bg J (P.coefficient v k) (L.child P.r).isLt := by
  intro β m _ B U p T ord K hi
  exact T.joint_generated _ _ h.1 h.2.2.2 hi.band fun _ hy u =>
    analytic_rowFn _ _ _ P.rate (P.affine _ (hi.subset hy))
      (fun i => P.background i _ (hi.subset hy)) (P.analytic _ _ (Nat.le_of_lt_succ u.isLt) _ _ (hi.subset hy))
lemma released_joint (v) (hs : P.Safe A) : L.JointAll A bg J (P.released v) (L.child P.r).isLt := by
  intro β m _ B U p T ord K hi
  exact T.joint_collect _ (P.joint_row hi hs le_rfl (L.child_lt P.dep) v) (fun k => P.coefficient_joint v k hs T hi)
public structure Checked (v : ℕ) (V : Point n Y → ℂ) (D : Tree n Y q) (h : q ≤ n+1) : Prop where
  eq : D.root = V
  legal : D.Legal J
  fits : ∀ A, P.Safe A → L.FitsAll A bg J D h
  joint : ∀ A, P.Safe A → L.JointAll A bg J D h
  center : v = 0 → P.Centered D h
public def Builds (v : ℕ) (i : Fin (n+1)) (V : Point n Y → ℂ) := ∃ D : Tree n Y (i.val+1), P.Checked v V D i.isLt
omit [IsScalarTower ℝ ℂ Y] [l.NeBot] in
lemma lower_checked {v V} (hi : i ≠ 0) (hc : P.Builds v (prev i) V) :
    ∃ D : Tree n Y i.val, P.Checked v V D i.isLt.le := by
  have ht : (prev i).val+1 = i.val := by have h : i.val ≠ 0 := fun h => hi (Fin.ext h); unfold prev; simp only; omega
  have h : ∀ q (hq : q ≤ n+1), (prev i).val+1 = q → ∃ D : Tree n Y q, P.Checked v V D hq := by
    rintro q hq rfl
    exact hc
  exact h _ _ ht
lemma checked_released (v : ℕ) : P.Checked v (P.row (L.child P.r) v) (P.released v) (L.child P.r).isLt := by
  refine ⟨rfl,P.released_legal v,fun _ h => P.released_fits v h,fun _ h => P.released_joint v h,?_⟩
  rintro rfl
  exact P.centered_step P.clean_released.1 ⟨P.released_next.clean,P.released_next.center,
    fun _ _ => concentrates_stationary P.released_next P.analytic_base _⟩ (P.near_row le_rfl)
lemma checked_row_nodes (v : ℕ) (hi : L.child P.r < i) (hr : i < P.r) (D : Tree n Y i.val)
    (hd : P.Checked v (P.row (prev i) v) D i.isLt.le) :
    P.Checked v (P.row i v) ((Index.single ((v:ℝ)*P.γ*P.c i)).node (fun _ => D) (P.row i v)) i.isLt := by
  have hz := ((Fin.zero_le _).trans_lt hi).ne'
  let t := (v:ℝ)*P.γ*P.c i
  let Q := Index.single t
  refine ⟨rfl,Q.node_legal _ (fun _ => hd.legal),?_,?_,?_⟩
  · intro A h β m _ B U p T ord K H
    obtain ⟨_,_,_,he,_⟩ := P.passage H h
    refine T.fits_single H.band H.subset hd.legal (hd.fits _ h T H) ?_ t ?_
    · rw [P.row_read]; exact he.row_regular hi.le hr v
    rw [hd.eq,P.row_read,P.row_read]
    exact T.peel hz
  · intro A h β m _ B U p T ord K H
    exact T.joint_index _ (P.joint_row H h hi.le hr v) (fun _ => hd.joint _ h T H)
  rintro rfl
  simp only [Nat.cast_zero,zero_mul]
  exact P.centered_single (hd.center rfl) (P.near_row hi.le)
lemma checked_row (v : ℕ) (hi : L.child P.r ≤ i) (hr : i < P.r) : P.Builds v i (P.row i v) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl | hi
    · exact ⟨_,P.checked_released v⟩
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    have hp := prev_lt hz
    obtain ⟨D,hd⟩ := P.lower_checked hz (ih _ hp (le_prev hi) (hp.trans hr))
    exact ⟨_,P.checked_row_nodes v hi hr D hd⟩
omit [l.NeBot] in
lemma checked_rate_nodes (D : ℕ → Tree n Y P.r.val)
    (hd : ∀ v, P.Checked v (P.row (prev P.r) v) (D v) P.r.isLt.le) :
    P.Checked 0 P.value ((Index.actions P.pos P.rate).node D P.value) P.r.isLt := by
  let Q := Index.actions P.pos P.rate
  have h₀ : Q.rate 0 = 0 := by simp [Q,Index.actions,Moving.frequency]
  refine ⟨rfl,Q.node_legal D (fun u => (hd u).legal),?_,?_,?_⟩
  · intro A h β m _ B U p T ord K H
    obtain ⟨_,_,C,he,hb⟩ := P.passage H h
    refine T.fits_index Q D H.band H.subset (fun u => (hd u).legal) (fun u => (hd u).fits _ h T H)
      (.of_hol (hb.mono fun _ h => h.1) (.bounded (hb.mono fun _ h => h.2))) ?_
    intro d ε he'
    have ht := (tendsto_natCast_atTop_atTop.atTop_mul_const P.pos).atTop_mul_const P.rate
    obtain ⟨v,hv⟩ := (ht.eventually_gt_atTop d).exists
    have hv' : d < Moving.frequency P.γ P.ρ (v+1) := hv.trans (Moving.frequency_strict P.pos P.rate (Nat.lt_succ_self _))
    refine ⟨Finset.range (v+1),fun k hk => ?_,?_⟩
    · exact Finset.mem_range.mpr ((Moving.frequency_strict P.pos P.rate).lt_iff_lt.mp
        (((Q.mem_cut _ _).mp hk).trans_lt hv'))
    have heq := fun u => (hd u).eq
    simp only [heq,P.row_read]
    exact he.extraction he' hv'
  · intro A h β m _ B U p T ord K H
    exact T.joint_index _ (P.joint_value H h le_rfl) (fun u => (hd u).joint _ h T H)
  intro _
  refine P.centered_step ?_ ?_ (P.near_value le_rfl)
  · rintro _ ⟨v,rfl⟩
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) P.pos.le) P.rate.le
  change P.Centered (Q.next D 0) _
  rw [← h₀,Index.next_rate]
  exact (hd 0).center rfl
lemma checked_rate : P.Builds 0 P.r P.value := by
  have hl := L.child_lt P.dep
  have hz := ((Fin.zero_le _).trans_lt hl).ne'
  choose D hd using (fun v => P.lower_checked hz (P.checked_row v (le_prev hl) (prev_lt hz)))
  exact ⟨_,P.checked_rate_nodes D hd⟩
omit [l.NeBot] in
lemma checked_above_nodes (hi : P.r < i) (D : Tree n Y i.val) (hd : P.Checked 0 P.value D i.isLt.le) :
    P.Checked 0 P.value ((Index.single 0).node (fun _ => D) P.value) i.isLt := by
  let Q := Index.single 0
  refine ⟨rfl,Q.node_legal _ (fun _ => hd.legal),?_,?_,
    fun _ => P.centered_single (hd.center rfl) (P.near_value hi.le)⟩
  · intro A h β m _ B U p T ord K H
    obtain ⟨_,_,_,_,hb⟩ := P.passage H h
    have he := hb.filter_mono (T.zone_le hi.le 0)
    refine T.fits_single H.band H.subset hd.legal (hd.fits _ h T H)
      (.of_hol (he.mono fun _ h => h.1) (.bounded (he.mono fun _ h => h.2))) 0 ?_
    rw [hd.eq]
    funext x
    simp [Expansion.weight]
  intro A h β m _ B U p T ord K H
  exact T.joint_index _ (P.joint_value H h hi.le) (fun _ => hd.joint _ h T H)
lemma checked_above (hi : P.r ≤ i) : P.Builds 0 i P.value := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · exact P.checked_rate
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    obtain ⟨D,hd⟩ := P.lower_checked hz (ih _ (prev_lt hz) (le_prev hi))
    exact ⟨_,P.checked_above_nodes hi D hd⟩
theorem family : ∃ D, L.Family bg J D ∧ D.root = P.value ∧ D.centerValue = P.base := by
  obtain ⟨D,hd⟩ := P.checked_above (Fin.le_last P.r)
  have hc := hd.center rfl
  refine ⟨D,⟨⟨hd.legal,P.safe.mono fun _ h => hd.fits _ h⟩,hc.clean,P.safe.mono (fun _ h => hc.concentrates _ h),
    P.safe.mono (fun _ h => hd.joint _ h),?_⟩,hd.eq,hc.center⟩
  rw [hd.eq]
  exact P.safe.mono fun _ h => P.outer h
theorem germ {y : Y} (hj : J ∈ 𝓝 y) : L.GermValue bg y P.value P.base := by
  obtain ⟨D,hD,hv,hc⟩ := P.family
  exact ⟨D,⟨J,hj,hD⟩,EventuallyEq.of_eq hv,EventuallyEq.of_eq hc⟩
end Model
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ModelFamily
section -- module Hilbert16.Flags.BranchFlank
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion
variable {α β : Type} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {i : Fin (n+1)} {k d : ℕ} {G : β × ℂ → ℂ}
  {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {s t : ℝ} {I : Finset ℝ} {w : List ℝ}
  (hg : T.Passable R i k w G) (hb : T.Budget R i w t I) (h : T.Expands R)
include hg hb h
theorem Passable.flank_earlier [Driven drift] (hi : i ≠ 0) (hs : s ∈ I) (ht : s < t) :
    Decays (T.flank i (k+3*I.card+3)) (T.V i) (child R w s) := by
  obtain ⟨ε,he,hp⟩ := ((TestPath.small_parameters one_pos).and
    (hg.advance_eventually hi (hb.lower hs ht.le) h)).exists
  have hf := hp.flat h (hb.earlier hi _ hs ht)
  obtain ⟨a,ha,C,hc⟩ := hp.regular.decays hi hf
  let j := k+3*I.card+3
  have hv := (T.flank_le i j).trans (T.sectors j i)
  refine ⟨a,ha,C,?_⟩
  filter_upwards [hc.filter_mono hv,T.flank_patch i j he (F := child R w s) (G := weight (T.Z i) s * G)] with x hx he
  rwa [he] at hx
theorem Passable.flank_arbitrary [Driven drift] (hi : i ≠ 0) (hs : s ∈ I) (ht : s < t) (r : ℝ) :
    Expansion.Estimate (T.flank i (k+3*I.card+3)) (T.re i) (weight (T.Z i) (-s) * child R w s) r := by
  have hf := T.flank_decay (hg.flank_earlier hb h hi hs ht) (r-s)
  have hu : Expansion.Estimate (T.flank i (k+3*I.card+3)) (T.re i) (weight (T.Z i) (-s)) s :=
    weight_bound (Eventually.of_forall fun _ => le_rfl)
  simpa only [add_sub_cancel] using hu.mul hf
theorem Passable.collar_arbitrary [Driven drift] (hs : s ∈ I) (ht : s < t) (r : ℝ) (hr : s < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Expansion.Estimate (T.points (k+3*I.card+3) (T.collar i ε)) (T.re i)
      (weight (T.Z i) (-s) * child R w s) r := by
  let j := k+3*I.card
  have ha := (hg.later (show k ≤ j by unfold j; omega)).earlier hb h hs ht (hg.isolate (hb.lower hs ht.le) h)
  filter_upwards [Collars.earlier ha hr] with ε hh
  obtain ⟨c,hc,C,hC⟩ := hh
  refine ⟨C,?_⟩
  filter_upwards [hC,(T.v_large i (j+3) _).eventually_ge_atTop 0] with x hx hv
  change ‖(weight (T.Z i) (r-s) * child R w s) x‖ ≤ Real.exp (C-c*T.V i x) at hx
  rw [Pi.mul_apply,norm_mul,norm_weight] at hx ⊢
  have he := mul_le_mul_of_nonneg_left hx (Real.exp_nonneg (-r * T.re i x))
  rw [← mul_assoc,← Real.exp_add,← Real.exp_add] at he
  change Real.exp (-s * T.re i x) * _ ≤ _
  rw [show -r * T.re i x + (r-s) * (T.Z i x).re = -s * T.re i x by unfold re; ring] at he
  exact he.trans (Real.exp_le_exp.mpr (by linarith [mul_nonneg hc.le hv]))
omit hb
variable {μ : Fin (n+1) → ℝ} {c c' : ℂ}
theorem Leaf.flank_child [Driven drift] (hl : T.Leaf R μ c c' i w d) (hi : i ≠ 0) :
    Tendsto (T.factors μ (prev i) * child R w (μ i)) (T.flank i (k+d)) (𝓝 c) := by
  cases hl with
  | terminal => exact (hi rfl).elim
  | step i w I hi hb d ht =>
    obtain ⟨ε,he,hP⟩ := ((TestPath.small_parameters one_pos).and (hg.advance_eventually hi hb h)).exists
    have hm := (ht.normalized h hP).2
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega]
    refine (hm.mono_left ((T.flank_le i _).trans ((T.sectors _ i).trans (sector_in_core hi)))).congr' ?_
    exact EventuallyEq.mul .rfl (T.flank_patch _ _ he)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.BranchFlank
section -- module Hilbert16.Flags.GermDerivative
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type} {X Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y}
lemma nested_eventual {A B : Type} {m : Filter A} {k : Filter B} {P : A × B → Prop}
    (h : ∀ᶠ x in m ×ˢ k, P x) : ∀ᶠ a in m, ∀ᶠ b in k, P (a,b) := by
  obtain ⟨s,hs,t,ht,he⟩ := mem_prod_iff.mp h
  exact Filter.Eventually.mono hs fun _ ha => Filter.Eventually.mono ht fun _ hb => he ⟨ha,hb⟩
variable {b : ℂ} {r : ℝ}
private lemma kernel_ne_zero (hr : 0 < r) {t : ℂ} (ht : t ∈ sphere b r) : (t-b)^2 ≠ 0 := by
  refine pow_ne_zero 2 (sub_ne_zero.mpr ?_)
  rintro rfl
  exact hr.ne' (ht.symm.trans (dist_self _))
private lemma mean_derivative (hr : 0 < r) {H : ℂ → ℂ} (hh : AnalyticOnNhd ℂ H (closedBall b r)) :
    mean (contour b hr.le) (fun t => H t / (t-b)^2) = deriv H b := by
  have hc : ContinuousOn (fun t => H t / (t-b)^2) (sphere b r) :=
    (hh.continuousOn.mono sphere_subset_closedBall).div ((continuous_id.sub continuous_const).pow 2).continuousOn
      (fun _ ht => kernel_ne_zero hr ht)
  rw [mean_eq _ hc]; unfold RootContour.integral
  have he : (fun t => H t / (t-b)^2) = (fun t => (1 / (t-b)^2) • H t) := by
    funext t; rw [smul_eq_mul,one_div,div_eq_mul_inv,mul_comm]
  rw [he,hh.differentiableOn.deriv_eq_smul_circleIntegral hr,inv_smul_smul₀]
  exact Complex.two_pi_I_ne_zero
theorem GermValue.derivative {F : Point n (Y × ℂ) → ℂ} {g : Y × ℂ → ℂ}
    (h : L.GermValue (liftBG bg ℂ) (y,b) F g) :
    L.GermValue bg y (fun w => deriv (fun t => F (append (w,t))) b)
      (fun u => deriv (fun t => g (u,t)) b) := by
  obtain ⟨D,⟨J,hJ,hD⟩,hf,hg⟩ := h
  obtain ⟨r,hr,hj⟩ := near_disc hJ
  let H : Tree n (Y × ℂ) (n+1) := Tree.atom le_rfl 0 (fun u => (u.2-b)^2)
  have hH : L.Family (liftBG bg ℂ) J H :=
    Family.atom le_rfl (fun _ _ => (analyticAt_snd.sub analyticAt_const).pow 2)
  have hx (x) : fiber H x = fun t => (t-b)^2 := by
    funext t; simp [fiber,H,Tree.atom_root,Tree.atomFn,append]
  have hy (u) : baseFiber H u = fun t => (t-b)^2 := by funext t; simp [baseFiber,H,Tree.center_atom]
  have hn : ∀ t ∈ sphere b r, H.centerValue (y,t) ≠ 0 := by
    intro t ht
    change baseFiber H y t ≠ 0
    rw [hy]; exact kernel_ne_zero hr ht
  obtain ⟨P,hP,hp,hp'⟩ := Family.averageDivision hr (fun _ ht => hj _ (sphere_subset_closedBall ht)) hH hD hn
  refine ⟨P,hP,?_,?_⟩
  · filter_upwards [hD.analytic_fiber hj,nested_eventual (hf.comp_tendsto (L.ambient_append bg y b))] with w ha he
    rw [hp,hx,mean_derivative hr ha]
    exact Filter.EventuallyEq.deriv_eq he
  rw [nhds_prod_eq] at hg
  filter_upwards [uniform (closedBall b r) (P := fun u t => (u,t) ∈ J) hj,nested_eventual hg] with u hu he
  have ha : AnalyticOnNhd ℂ (baseFiber D u) (closedBall b r) :=
    fun _ ht => (hD.analytic_center _ (hu _ ht)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  rw [hp',hy,mean_derivative hr ha]
  exact Filter.EventuallyEq.deriv_eq he
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.GermDerivative
section -- module Hilbert16.Flags.GermSolution
noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (bg : Fin (n+1) → Y → ℂ) (y : Y) (b : E)
public def below (x : Point n (Y × E)) : Point n Y := (x.1,x.2.1)
public def insertArg (v : Point n Y → E) (x : Point n Y) : Point n (Y × E) := append (x,v x)
public def graphArg (v : Y → E) (x : Y) := (x,v x)
lemma ambient_below [CompleteSpace Y] :
    Tendsto below (L.ambient (liftBG bg E) (y,b)) (L.ambient bg y) :=
  L.ambient_map bg (x := (y,b)) analyticAt_fst
lemma ambient_arg : Tendsto (fun x => x.2.2) (L.ambient (liftBG bg E) (y,b)) (𝓝 b) :=
  continuous_snd.continuousAt.tendsto.comp (L.ambient_snd (liftBG bg E) (y,b))
lemma ambient_insert [LocallyCompactSpace E] {v : Point n Y → E}
    (hv : Tendsto v (L.ambient bg y) (𝓝 b)) :
    Tendsto (insertArg v) (L.ambient bg y) (L.ambient (liftBG bg E) (y,b)) :=
  (L.ambient_append bg y b).comp (tendsto_id.prodMk hv)
variable [NormedSpace ℝ Y] [NormedSpace ℝ E]
public structure Solution (F : Point n (Y × E) → E) (g : Y × E → E) where
  value : Point n Y → E
  center : Y → E
  limit : Tendsto value (L.ambient bg y) (𝓝 b)
  base : center y = b
  analytic : AnalyticAt ℂ center y
  unique : ∀ᶠ x in L.ambient (liftBG bg E) (y,b), F x = 0 ↔ value (below x) = x.2.2
  central : ∀ᶠ x in 𝓝 (y,b), g x = 0 ↔ center x.1 = x.2
  eval : ∀ {H h}, L.GermValue (liftBG bg E) (y,b) H h →
    L.GermValue bg y (H ∘ insertArg value) (h ∘ graphArg center)
variable {L bg y b} {F : Point n (Y × E) → E} {g : Y × E → E}
namespace Solution
variable (s : L.Solution bg y b F g)
lemma lift [LocallyCompactSpace E] :
    Tendsto (insertArg s.value) (L.ambient bg y) (L.ambient (liftBG bg E) (y,b)) :=
  L.ambient_insert bg y b s.limit
lemma liftCenter : Tendsto (graphArg s.center) (𝓝 y) (𝓝 (y,b)) := by
  have ha := s.analytic.continuousAt.tendsto
  rw [s.base] at ha
  exact tendsto_id.prodMk_nhds ha
lemma solves [LocallyCompactSpace E] : ∀ᶠ x in L.ambient bg y, F (insertArg s.value x) = 0 :=
  (s.lift.eventually s.unique).mono fun _ h => h.mpr rfl
lemma solves_center : ∀ᶠ x in 𝓝 y, g (graphArg s.center x) = 0 :=
  (s.liftCenter.eventually s.central).mono fun _ h => h.mpr rfl
lemma evalMap [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Point n (Y × E) → Z} {h : Y × E → Z}
    (hu : L.GermMap (liftBG bg E) (y,b) H h) :
    L.GermMap bg y (H ∘ insertArg s.value) (h ∘ graphArg s.center) := fun p => s.eval (hu p)
lemma presented [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E] : L.GermMap bg y s.value s.center :=
  fun p => s.eval (GermValue.ordinary ((p.analyticAt _).comp analyticAt_snd))
end Solution
variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] {F : Point n (Y × ℂ) → ℂ} {g : Y × ℂ → ℂ} {b : ℂ}
theorem GermValue.solve (h : L.GermValue (liftBG bg ℂ) (y,b) F g)
    (hz : g (y,b) = 0) (hd : deriv (fun z => g (y,z)) b ≠ 0) :
    Nonempty (L.Solution bg y b F g) := by
  obtain ⟨D,hD,hf,hg⟩ := h
  have he : baseFiber D y =ᶠ[𝓝 b] (fun z => g (y,z)) :=
    hg.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)
  rw [← he.deriv_eq] at hd
  obtain ⟨v⟩ := hD.implicit_branch (hg.self_of_nhds.trans hz) hd
  refine ⟨⟨v.value,v.center,v.limit,v.base,v.analytic,?_,?_,?_⟩⟩
  · have hh := ((L.ambient_below bg y b).prodMk (L.ambient_arg bg y b)).eventually v.uniqueness
    filter_upwards [hf,hh] with x hf hh
    rw [← hf]; exact hh
  · filter_upwards [hg,continuous_fst.continuousAt.tendsto.eventually v.central,
      continuous_snd.continuousAt.tendsto.eventually (ball_mem_nhds b v.pos)] with x hg hv ht
    rw [← hg]
    change baseFiber D x.1 x.2 = 0 ↔ v.center x.1 = x.2
    exact ⟨fun hz => (hv.unique _ (ball_subset_closedBall ht) hz).symm,fun he => by rw [← he]; exact hv.zero⟩
  intro H u hu
  obtain ⟨E,hE,hh,hc⟩ := hu
  obtain ⟨G,hG,hr,ht⟩ := v.evaluate hD hE
  have hb := v.analytic.continuousAt.tendsto
  rw [v.base] at hb
  exact ⟨G,hG,hr.trans (hh.comp_tendsto (L.ambient_insert bg y b v.limit)),
    ht.trans (hc.comp_tendsto (tendsto_id.prodMk_nhds hb))⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.GermSolution
section -- module Hilbert16.Flags.SolveTransform
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n)
public def Solvable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] :=
  ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [CompleteSpace Y] {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : E}
    {F : Point n (Y × E) → E} {g : Y × E → E},
    L.GermMap (liftBG bg E) (y,b) F g → g (y,b) = 0 →
      HasFDerivAt (fun t => g (y,t)) (ContinuousLinearMap.id ℂ E) b → Nonempty (L.Solution bg y b F g)
lemma solvable_scalar : L.Solvable ℂ := by
  intro Y _ _ _ _ _ bg y b F g h hz hd
  exact h.scalar.solve hz (by rw [hd.hasDerivAt.deriv]; exact one_ne_zero)
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [CompleteSpace E]
lemma solvable_subsingleton [Subsingleton E] : L.Solvable E := by
  intro Y _ _ _ _ _ bg y b F g _ _ _
  refine ⟨⟨fun _ => b,fun _ => b,tendsto_const_nhds,rfl,analyticAt_const,?_,?_,?_⟩⟩
  · exact Eventually.of_forall fun _ => iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · exact Eventually.of_forall fun _ => iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  intro H h hu
  exact hu.pull (r := fun u : Y => (u,b)) (analyticAt_id.prod analyticAt_const)
variable {L} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
  [CompleteSpace Z] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  [CompleteSpace Y] {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : E}
  {F : Point n (Y × E) → E} {g : Y × E → E}
theorem Solvable.transform (h : L.Solvable Z) (P : Z ≃L[ℂ] E) (Q : E ≃L[ℂ] Z)
    (hf : L.GermMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : HasFDerivAt (fun t => Q (g (y,P t))) (ContinuousLinearMap.id ℂ Z) (P.symm b)) :
    Nonempty (L.Solution bg y b F g) := by
  let r := fun x : Y × Z => (x.1,P x.2)
  let t := fun x : Y × E => (x.1,P.symm x.2)
  have hr : AnalyticAt ℂ r (y,P.symm b) := analyticAt_fst.prod ((P.analyticAt _).comp analyticAt_snd)
  have ht : AnalyticAt ℂ t (y,b) := analyticAt_fst.prod ((P.symm.analyticAt _).comp analyticAt_snd)
  have he : r (y,P.symm b) = (y,b) := by simp [r]
  let G := Q ∘ F ∘ Prod.map id r
  let u := Q ∘ g ∘ r
  have hg : L.GermMap (liftBG bg Z) (y,P.symm b) G u := by
    rw [← he] at hf
    exact (hf.pull hr).map Q.toContinuousLinearMap
  have hu : u (y,P.symm b) = 0 := by simp [u,he,hz]
  obtain ⟨v⟩ := h hg hu hd
  refine ⟨⟨P ∘ v.value,P ∘ v.center,?_,?_,(P.analyticAt _).comp v.analytic,?_,?_,?_⟩⟩
  · simpa using P.continuous.continuousAt.tendsto.comp v.limit
  · simp [v.base]
  · have hh := (L.ambient_map (liftBG bg Z) ht).eventually v.unique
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
theorem Solvable.equiv (h : L.Solvable Z) (P : Z ≃L[ℂ] E) : L.Solvable E := by
  intro Y _ _ _ _ _ bg y b F g hf hz hd
  apply h.transform P P.symm hf hz
  have hv : HasFDerivAt (fun t => g (y,t)) (ContinuousLinearMap.id ℂ E) (P (P.symm b)) := by rwa [P.apply_symm_apply]
  have hu := P.symm.hasFDerivAt.comp (P.symm b) (hv.comp _ P.hasFDerivAt)
  have he : P.symm.toContinuousLinearMap ∘L (ContinuousLinearMap.id ℂ E ∘L P.toContinuousLinearMap) =
      ContinuousLinearMap.id ℂ Z := by ext; simp
  rw [he] at hu
  exact hu
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SolveTransform
section -- module Hilbert16.Flags.SolveBlocks
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z]
omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z] in
private lemma block_iff {f : E × Z → E × Z} {k : E → Z} {s t : E} {z : Z}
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
theorem Solvable.blocks [LocallyCompactSpace E] (he : L.Solvable E) (hz : L.Solvable Z) :
    L.Solvable (E × Z) := by
  rintro Y _ _ _ _ _ bg y ⟨a,b⟩ F g hf h0 hd
  let r := fun w : (Y × E) × Z => (w.1.1,w.1.2,w.2)
  let t := fun w : Y × (E × Z) => ((w.1,w.2.1),w.2.2)
  have hr : AnalyticAt ℂ r ((y,a),b) := (analyticAt_fst.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have ht : AnalyticAt ℂ t (y,a,b) :=
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)
  let G := F ∘ Prod.map id r
  let k := g ∘ r
  let c := liftBG bg E
  have hc : L.GermMap (liftBG c Z) ((y,a),b) G k := hf.pull (r := r) (x := ((y,a),b)) hr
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
  have hH : L.GermMap c (y,a) H h := v.evalMap (hc.map P)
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
  · have ha := L.ambient_map (liftBG c Z) ht
    have hb := (L.ambient_below c (y,a) b).comp ha
    filter_upwards [ha.eventually v.unique,hb.eventually u.unique] with w hv hu
    exact block_iff (f := fun p => F (w.1,w.2.1,p)) (k := fun t => v.value (w.1,w.2.1,t))
      (s := u.value (below w)) (t := w.2.2.1) (z := w.2.2.2) hu hv
  · have ha := ht.continuousAt.tendsto
    have hb := continuous_fst.continuousAt.tendsto.comp ha
    filter_upwards [ha.eventually v.central,hb.eventually u.central] with w hv hu
    exact block_iff (f := fun p => g (w.1,p)) (k := fun t => v.center (w.1,t))
      (s := u.center w.1) (t := w.2.1) (z := w.2.2) hu hv
  intro F f hf
  exact u.eval (v.eval (hf.pull (r := r) (x := ((y,a),b)) hr))
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SolveBlocks
section -- module Hilbert16.Insertion.Product
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} (f : Frame α)
public def lift : (α → ℝ) ↪ (α × ℝ → ℝ) :=
  ⟨fun x => x ∘ Prod.fst,fun _ _ h => funext fun a => congrFun h (a,0)⟩
public def product : Frame (α × ℝ) := ⟨f.scales.map lift,f.dependent.map lift,f.ordinary.map lift⟩
theorem free : (product f).free = f.free.map lift := by simp [Frame.free,product,Finset.map_sdiff]
theorem nodes : (product f).nodes = f.nodes.map lift := by simp [Frame.nodes,product,Finset.map_union]
theorem coords : (product f).coords = f.coords.map lift := by
  unfold Frame.coords
  rw [free,Finset.map_union]
  rfl
variable {f} {l : Filter (α × ℝ)}
theorem valid (h : f.Valid (map Prod.fst l)) : (product f).Valid l := by
  have hs : Separated l (product f).scales := by
    constructor
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
      exact (h.scales.grows v hv).comp tendsto_map
    · intro x hx y hy hn
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hy
      exact (h.scales.order v hv w hw (fun h => hn (congrArg lift h))).imp
        (fun h => h.comp_tendsto tendsto_map) (fun h => h.comp_tendsto tendsto_map)
  refine ⟨hs,?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨v,h.dep hv,rfl⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨a,ha⟩ := h.ordinary v hv
    exact ⟨a,ha.comp tendsto_map⟩
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
  let P := Submodule.span ℝ ((product f).lower l (lift v))
  suffices ∀ z ∈ Submodule.span ℝ (f.lower (map Prod.fst l) v), lift z ∈ P from this _ (h.triangular v hv)
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    apply Submodule.subset_span
    rcases hz with (⟨hz,he⟩ | hz) | rfl
    · exact .inl (.inl ⟨Finset.mem_map.mpr ⟨_,hz,rfl⟩,he.comp_tendsto tendsto_map⟩)
    · exact .inl (.inr (Finset.mem_map.mpr ⟨_,hz,rfl⟩))
    exact .inr rfl
  | zero => exact P.zero_mem
  | add x y _ _ hx hy => exact P.add_mem hx hy
  | smul a x _ hx => exact P.smul_mem _ hx
theorem decided (h : f.Decided (map Prod.fst l)) : (product f).Decided l := by
  intro x hx y hy n
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hy
  exact h _ hv _ hu n
theorem heights (h : f.HeightOrder (map Prod.fst l)) : (product f).HeightOrder l := by
  intro x hx y hy n
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hy
  exact h _ hv _ hu n
theorem saturated (h : f.Saturated (map Prod.fst l)) : (product f).Saturated l := by
  intro d hd x hx he
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hd
  rw [free] at hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
  exact (h v hv u hu he).comp_tendsto tendsto_map
theorem extend {a : ℕ → α} {n} (M : Layout f (map a atTop) n) (w : ℕ → ℝ) :
    ∃ (σ : ℕ → ℕ) (g : Frame (α × ℝ)) (k : ℕ), StrictMono σ ∧ (product f).Extends g Prod.snd ∧
      Nonempty (Layout g (map (fun i => (a (σ i),w (σ i))) atTop) k) := by
  let b := fun i => (a i,w i)
  have he : map Prod.fst (map b atTop) = map a atTop := by rw [map_map]; rfl
  obtain ⟨σ,g,hσ,hh,hv,hs,hd⟩ := Frame.extend_heights b Prod.snd (valid (he.symm ▸ M.valid))
    (saturated (he.symm ▸ M.saturation)) (heights (he.symm ▸ M.heights))
  obtain ⟨k,hk⟩ := hv.layout hs hd
    ⟨lift (M.scale 0),hh.scales (Finset.mem_map.mpr ⟨_,(M.index 0).property,rfl⟩)⟩
  exact ⟨σ,g,k,hσ,hh,hk⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Product
section -- module Hilbert16.Insertion.Coordinates
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} (f : Frame α) {l : Filter α}
public abbrev X := ↥f.free → ℝ
public abbrev Y := ↥f.ordinary → ℝ
public abbrev Space := X f × Y f
public def read (a : α) : Space f := (fun i => i.val a,fun i => i.val a)
public def active := {a : α | ∀ x ∈ f.dependent, 0 < x a}
public def Full (l : Filter α) : Prop := ∀ᶠ a in l, read f '' active f ∈ 𝓝 (read f a)
public def Represents (z : α → ℝ) (u : Space f → ℝ) : Prop :=
  (∀ y, AnalyticAt ℝ u y) ∧ ∀ a ∈ active f, u (read f a) = z a
public def functions : Submodule ℝ (α → ℝ) where
  carrier := {z | ∃ u, Represents f z u}
  zero_mem' := ⟨0,fun _ => analyticAt_const,fun _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,he⟩ ⟨v,hv,hg⟩
    exact ⟨u+v,fun _ => (hu _).add (hv _),fun a ha => congrArg₂ (· + ·) (he a ha) (hg a ha)⟩
  smul_mem' := by
    rintro t _ ⟨u,hu,he⟩
    exact ⟨t • u,fun _ => (hu _).const_smul,fun a ha => congrArg (t • ·) (he a ha)⟩
public def freeCoord (i : ↥f.free) : Space f →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst _ _ _)
public def ordinary (i : ↥f.ordinary) : Space f →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd _ _ _)
variable {f} [l.NeBot]
theorem dim (hf : f.Valid l) : Module.finrank ℝ (Space f) = f.coords.card := by
  rw [hf.coords_card]
  simp [Space,X,Y,Module.finrank_prod]
omit [l.NeBot] in
theorem late (hf : f.Valid l) : ∀ᶠ a in l, a ∈ active f :=
  f.dependent.eventually_all.mpr fun z hz => (hf.scales.grows z (hf.dep hz)).eventually_gt_atTop 0
theorem representatives (hf : f.Valid l) :
    Submodule.span ℝ (↑f.nodes : Set (α → ℝ)) ≤ functions f := by
  refine hf.back_substitute _ ⟨1,fun _ => analyticAt_const,fun _ _ => rfl⟩ ?_ ?_
  · intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact ⟨freeCoord f ⟨z,h⟩,(freeCoord f _).analyticAt,fun _ _ => rfl⟩
    exact ⟨ordinary f ⟨z,h⟩,(ordinary f _).analyticAt,fun _ _ => rfl⟩
  · rintro z hz ⟨u,hu,he⟩
    exact ⟨Real.exp ∘ u,fun _ => (hu _).rexp,fun a ha =>
      (congrArg Real.exp (he a ha)).trans (Real.exp_log (ha z hz))⟩
theorem Full.unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Full f l) {u v : Space f → E} (hu : ∀ y, AnalyticAt ℝ u y) (hv : ∀ y, AnalyticAt ℝ v y)
    (he : ∀ a ∈ active f, u (read f a) = v (read f a)) : u = v := by
  obtain ⟨a,ha⟩ := h.exists
  have hg : u =ᶠ[𝓝 (read f a)] v := by
    filter_upwards [ha] with z hz
    obtain ⟨b,hb,rfl⟩ := hz
    exact he b hb
  have ht : AnalyticOnNhd ℝ u univ := fun y _ => hu y
  exact funext fun y => ht.eqOn_of_preconnected_of_eventuallyEq (fun x _ => hv x)
    isPreconnected_univ (mem_univ _) hg (mem_univ y)
theorem initial {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Elimination.Flagged a) :
    Full C.frame (map (a ∘ C.σ) atTop) := by
  have h : read C.frame '' active C.frame = univ := eq_univ_of_forall fun q =>
    ⟨C.back q,C.back_mem q,C.coords_back q⟩
  exact Eventually.of_forall fun _ => by rw [h]; exact univ_mem
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Coordinates
section -- module Hilbert16.Insertion.Backward
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} {l : Filter (α × ℝ)} {f : Frame α} {g : Frame (α × ℝ)}
public def before (f : Frame α) (a : α × ℝ) := (read f a.1,a.2)
public abbrev Addition (f : Frame α) (g : Frame (α × ℝ)) := (product f).Extends g Prod.snd
namespace Addition
variable (h : Addition f g)
public def oldX (i : ↥f.free) : ↥g.free :=
  ⟨lift i.val,h.free (by rw [free]; exact Finset.mem_map.mpr ⟨_,i.2,rfl⟩)⟩
public def oldY (i : ↥f.ordinary) : ↥g.ordinary := ⟨lift i.val,h.ordinary (Finset.mem_map.mpr ⟨_,i.2,rfl⟩)⟩
public def first : X g →L[ℝ] X f := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (h.oldX i)
public def second : Y g →L[ℝ] Y f := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (h.oldY i)
public def old : Space g →L[ℝ] Space f :=
  (h.first.comp (ContinuousLinearMap.fst _ _ _)).prod (h.second.comp (ContinuousLinearMap.snd _ _ _))
theorem project (a : α × ℝ) : h.old (read g a) = read f a.1 := rfl
include h in
theorem active_fst {a : α × ℝ} (ha : a ∈ active g) : a.1 ∈ active f :=
  fun z hz => ha (lift z) (h.dependent (Finset.mem_map.mpr ⟨_,hz,rfl⟩))
variable [l.NeBot] (hg : g.Valid l)
public def logWidth : Space g → ℝ := Classical.choose (representatives hg h.equation)
theorem log_spec : Represents g Prod.snd (h.logWidth hg) := Classical.choose_spec (representatives hg h.equation)
public def back (u : Space g) := (h.old u,h.logWidth hg u)
theorem analytic (u : Space g) : AnalyticAt ℝ (h.back hg) u :=
  (h.old.analyticAt _).prod ((h.log_spec hg).1 _)
theorem recover {a : α × ℝ} (ha : a ∈ active g) : h.back hg (read g a) = before f a :=
  Prod.ext rfl ((h.log_spec hg).2 a ha)
include h hg in
theorem count {k : Filter α} [k.NeBot] (hf : f.Valid k) :
    Module.finrank ℝ (Space g) ≤ Module.finrank ℝ (Space f × ℝ) := by
  rw [dim hg,Module.finrank_prod,dim hf,Module.finrank_self]
  simpa only [coords,Finset.card_map] using Frame.Extends.count h
end Addition
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Backward
section -- module Hilbert16.Insertion.Forward
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} {l : Filter α} [l.NeBot] {f : Frame α} {g : Frame (α × ℝ)}
public def forwardSpace (f : Frame α) (a : α × ℝ) : Submodule ℝ (α × ℝ → ℝ) where
  carrier := {z | ∃ u : Space f × ℝ → ℝ, AnalyticAt ℝ u (before f a) ∧
    ∀ x, x.1 ∈ active f → u (before f x) = z x}
  zero_mem' := ⟨0,analyticAt_const,fun _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,he⟩ ⟨v,hv,hg⟩
    exact ⟨u+v,hu.add hv,fun a ha => congrArg₂ (· + ·) (he a ha) (hg a ha)⟩
  smul_mem' := by
    rintro t _ ⟨u,hu,he⟩
    exact ⟨t • u,hu.const_smul,fun a ha => congrArg (t • ·) (he a ha)⟩
namespace Addition
variable (h : Addition f g) (hf : f.Valid l) {a : α × ℝ}
include h hf
theorem formulas (ha : a ∈ active g) : ∀ z ∈ g.nodes, z ∈ forwardSpace f a := by
  refine h.forward _ ?_ ⟨Prod.snd,analyticAt_snd,fun _ _ => rfl⟩ ?_
  · intro z hz
    rw [nodes] at hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨u,hu,he⟩ := representatives hf (Submodule.subset_span hx)
    exact ⟨u ∘ Prod.fst,(hu _).comp analyticAt_fst,fun y hy => he y.1 hy⟩
  rintro z hz ⟨u,hu,he⟩
  have hp : 0 < u (before f a) := (he _ (h.active_fst ha)).symm ▸ ha z hz
  exact ⟨Real.log ∘ u,(analyticAt_log hp).comp hu,fun x hx => congrArg Real.log (he x hx)⟩
theorem forward_map (ha : a ∈ active g) :
    ∃ u : Space f × ℝ → Space g, AnalyticAt ℝ u (before f a) ∧
      ∀ x : α × ℝ, x.1 ∈ active f → u (before f x) = read g x := by
  have he (z : ↥g.nodes) := h.formulas hf ha _ z.2
  choose F hF hl using he
  let i : ↥g.free → ↥g.nodes := fun z => ⟨z,Finset.mem_union_left _ (Finset.mem_sdiff.mp z.2).1⟩
  let j : ↥g.ordinary → ↥g.nodes := fun z => ⟨z,Finset.mem_union_right _ z.2⟩
  exact ⟨fun t => (fun v => F (i v) t,fun v => F (j v) t),
    (AnalyticAt.pi fun z => hF (i z)).prod (AnalyticAt.pi fun z => hF (j z)),
    fun x hx => Prod.ext (funext fun z => hl (i z) _ hx) (funext fun z => hl (j z) _ hx)⟩
theorem admissible {k : Filter (α × ℝ)} (hg : g.Valid k) (ha : a ∈ active g)
    (ho : read f '' active f ∈ 𝓝 (read f a.1)) : before f '' active g ∈ 𝓝 (before f a) := by
  have hb : ∀ᶠ t in 𝓝 (before f a), ∀ x : α × ℝ, x.1 ∈ active f → before f x = t → x ∈ active g := by
    have he : ∀ᶠ t in 𝓝 (before f a), ∀ z ∈ g.dependent, ∀ x : α × ℝ,
        x.1 ∈ active f → before f x = t → 0 < z x := by
      apply g.dependent.eventually_all.mpr
      intro z hz
      obtain ⟨u,hu,he⟩ := h.formulas hf ha z (Finset.mem_union_left _ (hg.dep hz))
      have hp : 0 < u (before f a) := (he _ (h.active_fst ha)).symm ▸ ha z hz
      filter_upwards [hu.continuousAt.eventually (lt_mem_nhds hp)] with t ht x hx he'
      rwa [← he',he x hx] at ht
    exact he.mono fun _ hi x hx he z hz => hi z hz x hx he
  filter_upwards [hb,continuousAt_fst.eventually ho] with t hb ht
  obtain ⟨x,hx,he⟩ := ht
  have hp : before f (x,t.2) = t := Prod.ext he rfl
  exact ⟨_,hb _ hx hp,hp⟩
end Addition
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Forward
section -- module Hilbert16.Insertion.Open
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.Addition
open Flags
variable {α : Type} {l : Filter α} [l.NeBot] {k : Filter (α × ℝ)} [k.NeBot]
  {f : Frame α} {g : Frame (α × ℝ)} (h : Addition f g) (hf : f.Valid l) (hg : g.Valid k) {a : α × ℝ}
include h hf hg
theorem at_point (ha : a ∈ active g) (ho : read f '' active f ∈ 𝓝 (read f a.1)) :
    Module.finrank ℝ (Space g) = Module.finrank ℝ (Space f × ℝ) ∧
    read g '' active g ∈ 𝓝 (read g a) ∧ Bijective (fderiv ℝ (h.back hg) (read g a)) := by
  let x := before f a
  let y := read g a
  obtain ⟨u,hu,he⟩ := h.forward_map hf ha
  have hu' : u x = y := he a (h.active_fst ha)
  have ha' := h.admissible hf hg ha ho
  have hi : id =ᶠ[𝓝 x] h.back hg ∘ u := by
    filter_upwards [ha'] with q hq
    obtain ⟨b,hb,rfl⟩ := hq
    exact ((congrArg (h.back hg) (he b (h.active_fst hb))).trans (h.recover hg hb)).symm
  let J := fderiv ℝ u x
  let K := fderiv ℝ (h.back hg) y
  have hh : K.comp J = ContinuousLinearMap.id ℝ (Space f × ℝ) := by
    have hb : HasFDerivAt (h.back hg) K (u x) := by
      rw [hu']
      exact (h.analytic hg _).differentiableAt.hasFDerivAt
    exact ((hb.comp x hu.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hi).unique (hasFDerivAt_id _)
  have hr : LeftInverse K J := DFunLike.congr_fun hh
  have hd := le_antisymm (h.count hg hf) (LinearMap.finrank_le_finrank_of_injective (f := J.toLinearMap) hr.injective)
  have hv : Bijective J := ⟨hr.injective,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd.symm
    (f := J.toLinearMap)).mp hr.injective⟩
  have hk : Bijective K := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := K.toLinearMap)).mpr hr.surjective,hr.surjective⟩
  let M := (LinearEquiv.ofBijective J.toLinearMap hv).toContinuousLinearEquiv
  have hm : HasStrictFDerivAt u (M : (Space f × ℝ) →L[ℝ] Space g) x := hu.hasStrictFDerivAt
  refine ⟨hd,?_,hk⟩
  change read g '' active g ∈ 𝓝 y
  rw [← hu',← hm.map_nhds_eq_of_equiv]
  change ∀ᶠ z in 𝓝 x, u z ∈ read g '' active g
  filter_upwards [ha'] with z hz
  obtain ⟨b,hb,rfl⟩ := hz
  exact ⟨b,hb,(he b (h.active_fst hb)).symm⟩
theorem regular (ha : Tendsto Prod.fst k l) (ho : Full f l) :
    Module.finrank ℝ (Space g) = Module.finrank ℝ (Space f × ℝ) ∧ Full g k ∧
      ∀ᶠ a in k, Bijective (fderiv ℝ (h.back hg) (read g a)) := by
  have ht := ((late hg).and (ha.eventually ho)).mono fun a hi => h.at_point hf hg hi.1 hi.2
  obtain ⟨_,hh⟩ := ht.exists
  exact ⟨hh.1,ht.mono fun _ h => h.2.1,ht.mono fun _ h => h.2.2⟩
theorem ordinary_count (ha : Tendsto Prod.fst k l) (ho : Full f l) :
    Module.finrank ℝ (Y g) ≤ Module.finrank ℝ (Y f) + 1 := by
  have hd := (h.regular hf hg ha ho).1
  have he := Finset.card_le_card h.free
  rw [free,Finset.card_map] at he
  simp only [Module.finrank_prod,dim hg,dim hf,Module.finrank_self,hg.coords_card,hf.coords_card] at hd
  simp only [Y,Module.finrank_fintype_fun_eq_card,Fintype.card_coe]
  omega
end Hilbert16.Insertion.Addition
end
end -- module Hilbert16.Insertion.Open
section -- module Hilbert16.Insertion.Layout
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} {f : Frame α}
theorem affine {u : α → ℝ} (hu : u ∈ Submodule.span ℝ (insert 1 (↑f.ordinary : Set (α → ℝ)))) :
    ∃ (L : Y f →L[ℝ] ℝ) (b : ℝ), ∀ a, u a = L (read f a).2 + b := by
  induction hu using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | hz
    · exact ⟨0,1,fun _ => by simp⟩
    exact ⟨ContinuousLinearMap.proj (⟨z,hz⟩ : ↥f.ordinary),0,fun _ => (add_zero _).symm⟩
  | zero => exact ⟨0,0,fun _ => by simp⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨L,b,h⟩ := ha
    obtain ⟨M,c,k⟩ := hb
    exact ⟨L+M,b+c,fun _ => by simp only [Pi.add_apply,h,k,add_apply]; ring⟩
  | smul a _ _ hz =>
    obtain ⟨L,b,h⟩ := hz
    exact ⟨a • L,a*b,fun _ => by simp only [Pi.smul_apply,h,smul_apply,smul_eq_mul]; ring⟩
public structure System (α : Type) where
  f : Frame α
  x : ℕ → α
  n : ℕ
  M : Layout f (map x atTop) n
  full : Full f (map x atTop)
namespace System
variable (D : System α)
public def start {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Elimination.Flagged a) : System (ι → ℝ) :=
  ⟨C.frame,a ∘ C.σ,C.n,C.layout,initial C⟩
public def F := read D.f ∘ D.x
public def node (j : Fin (D.n+1)) := (representatives D.M.valid (Submodule.subset_span
  (Finset.mem_union_left D.f.ordinary (D.M.index j).2))).choose
theorem spec (i) : Represents D.f (D.M.scale i) (D.node i) := Classical.choose_spec
  (representatives D.M.valid (Submodule.subset_span (Finset.mem_union_left _ (D.M.index i).2)))
theorem affine_bg (i) :
    ∃ (L : Y D.f →L[ℝ] ℝ) (b : ℝ), ∀ a, D.M.background i a = L (read D.f a).2 + b := by
  apply affine
  unfold Layout.background
  split
  · exact (D.M.eqn _ _).affine
  · exact Submodule.zero_mem _
public def bg (i : Fin (D.n+1)) (y : Y D.f) :=
  (D.affine_bg i).choose y + (D.affine_bg i).choose_spec.choose
theorem bg_analytic (i) (y) : AnalyticAt ℝ (D.bg i) y := ((D.affine_bg i).choose.analyticAt y).add analyticAt_const
theorem bg_value (i) (a) : D.bg i (read D.f a).2 = D.M.background i a :=
  ((D.affine_bg i).choose_spec.choose_spec a).symm
variable {i : Fin (D.n+1)}
public def index (h : ¬ D.M.dep i) : ↥D.f.free := ⟨D.M.scale i,Finset.mem_sdiff.mpr ⟨(D.M.index i).2,h⟩⟩
theorem free_node (h : ¬ D.M.dep i) : D.node i = freeCoord D.f (D.index h) :=
  D.full.unique (D.spec i).1 (freeCoord _ _).analyticAt (D.spec i).2
theorem dependent (h : D.M.dep i) (z : Space D.f) :
    D.node i z = Real.exp ((∑ j, D.M.coeff i j * D.node j z) + D.bg i z.2) := by
  let u := fun z : Space D.f => Real.exp ((∑ j, D.M.coeff i j * D.node j z) + D.bg i z.2)
  have hu (z) : AnalyticAt ℝ u z :=
    ((Finset.univ.analyticAt_fun_sum fun j _ => analyticAt_const.mul ((D.spec j).1 z)).add
      ((D.bg_analytic i z.2).comp analyticAt_snd)).rexp
  refine congrFun (D.full.unique (D.spec i).1 hu ?_) z
  intro a ha
  have hj (j) := (D.spec j).2 a ha
  simp only [u,hj,bg_value]
  have he := congrFun (D.M.relation h) a
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  exact (Real.exp_log (ha _ h)).symm.trans (congrArg Real.exp he)
end System
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Layout
section -- module Hilbert16.Insertion.Scales
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion.System
open Flags Elimination
variable {α : Type} (D : System α)
theorem nonempty : Nonempty ↥D.f.free := ⟨D.index D.M.zero_free⟩
theorem converges : ∃ b, Tendsto (fun i => (D.F i).2) atTop (𝓝 b) := by
  choose b hb using fun i : ↥D.f.ordinary => D.M.valid.ordinary i.1 i.2
  exact ⟨b,tendsto_pi_nhds.mpr fun j => (hb j).comp tendsto_map⟩
public abbrev box : Box :=
  letI := D.nonempty
  let x := fun i => (D.F i).1
  { X := X D.f, Y := Y D.f, free := map x atTop,
    x := x, y := fun i => (D.F i).2, b := D.converges.choose,
    hx := tendsto_map, hy := D.converges.choose_spec }
theorem image (y : D.box.Y) : D.box.free ×ˢ 𝓝 y = map D.box.slice (atTop ×ˢ 𝓝 y) :=
  prod_map_left _ _ _
public def background (i : Fin (D.n+1)) (q : ℕ × D.box.Y) := D.bg i q.2
theorem bounded (y : D.box.Y) (i) (_h : D.M.dep i) :
    D.background i =O[atTop ×ˢ 𝓝 y] fun _ => (1:ℝ) :=
  isBigO_const_of_tendsto ((D.bg_analytic i y).continuousAt.tendsto.comp tendsto_snd) one_ne_zero
public def ray (y : D.box.Y) : D.M.Ray ((atTop : Filter ℕ) ×ˢ 𝓝 y) :=
  D.M.perturb (tendsto_map.comp tendsto_fst) D.background (D.bounded y)
theorem ray_scales (y : D.box.Y) (j : Fin (D.n+1)) :
    (D.ray y).Z j =ᶠ[atTop ×ˢ 𝓝 y] D.node j ∘ D.box.slice := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : D.M.dep j
    · have he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 y, ∀ k, k < j →
          (D.ray y).Z k p = D.node k (D.box.slice p) := by
        refine eventually_all.mpr fun k => ?_
        by_cases hk : k < j
        · exact (ih k hk).mono fun _ h _ => h
        exact Eventually.of_forall fun _ h => (hk h).elim
      filter_upwards [he] with p hp
      have hf := congrFun ((D.ray y).eq_dep hj) p
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hf
      change Real.exp ((D.ray y).F j p) = D.node j (D.box.slice p)
      rw [hf,D.dependent hj]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : D.M.coeff j k = 0
      · simp [hk]
      rw [hp k ((D.M.coeff_le_child hk).trans_lt (D.M.child_lt hj))]
    rw [D.free_node hj]
    exact D.M.perturb_free (tendsto_map.comp tendsto_fst) D.background (D.bounded y) hj
public def W : Scales D.box (D.n+1) where
  Z := fun i => D.node i.rev
  grows := by
    intro y i
    rw [D.image,tendsto_map'_iff]
    exact ((D.ray y).Z_grows _).congr' (D.ray_scales _ _)
  separated := by
    intro y i j h
    have he := ((D.ray y).Z_separated (Fin.rev_lt_rev.mpr h)).congr' (D.ray_scales _ _) (D.ray_scales _ _)
    rw [D.image]
    exact IsLittleO.of_bound fun _ hc => he.bound hc
public abbrev chart : Chart := ⟨D.box,D.n+1,D.W⟩
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)
theorem start_box : (start C).box = C.box := rfl
theorem start_node (j) : (start C).node j = C.scales j :=
  funext fun q => by
    have h := ((start C).spec j).2 (C.back q) (C.back_mem q)
    change (start C).node j (C.coords (C.back q)) = _ at h
    exact (congrArg ((start C).node j) (C.coords_back q).symm).trans h
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Insertion.Scales
section -- module Hilbert16.Flags.SystemSites
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion.System
open Flags Layout Elimination
variable {α : Type} (C : System α) {y : C.box.Y}
public abbrev Site := ℕ × C.box.X × C.box.Y
public abbrev sample (y : C.box.Y) := (atTop : Filter ℕ) ×ˢ 𝓝 y
public def around (y : C.box.Y) : Filter C.Site :=
  (C.sample y).bind fun x => map (fun v => (x.1,v)) (𝓝 (C.box.slice x))
public def ordinaryAt (x : C.Site) := (x.1,x.2.2)
public def resetAt (x : C.Site) := (x.2.1,C.box.y x.1)
public def pick (q : Space C.f) := if h : q ∈ read C.f '' active C.f then h.choose else C.x 0
public def reset (x : C.Site) := C.pick (C.resetAt x)
lemma pick_at {q : Space C.f} (h : q ∈ read C.f '' active C.f) :
    C.pick q ∈ active C.f ∧ read C.f (C.pick q) = q := by
  rw [pick,dif_pos h]; exact h.choose_spec
lemma map_site (y : C.box.Y) : map Prod.snd (C.around y) = (C.box.free ×ˢ 𝓝 y).bind 𝓝 := by
  rw [C.image]
  ext s
  change (∀ᶠ x in C.around y, x.2 ∈ s) ↔ ∀ᶠ x in (map C.box.slice (C.sample y)).bind 𝓝, x ∈ s
  rw [around,eventually_bind,eventually_bind]
  rfl
lemma ordinaryAround (y : C.box.Y) : Tendsto C.ordinaryAt (C.around y) (C.sample y) := by
  have h₁ : Tendsto (fun x : C.Site => x.1) (C.around y) atTop := by
    intro s hs
    change ∀ᶠ x in C.around y, x.1 ∈ s
    refine eventually_bind.mpr ?_
    filter_upwards [tendsto_fst.eventually hs] with x hx
    change ∀ᶠ v in 𝓝 (C.box.slice x), x.1 ∈ s
    exact Eventually.of_forall (fun _ => hx)
  have h₂ : Tendsto (fun x : C.Site => x.2.2) (C.around y) (𝓝 y) := by
    intro s hs
    change ∀ᶠ x in C.around y, x.2.2 ∈ s
    obtain ⟨V,hv,ho,hy⟩ := mem_nhds_iff.mp hs
    refine eventually_bind.mpr ?_
    filter_upwards [tendsto_snd.eventually (ho.mem_nhds hy)] with x hx
    change ∀ᶠ v in 𝓝 (C.box.slice x), v.2 ∈ s
    exact continuousAt_snd (mem_of_superset (ho.mem_nhds hx) hv)
  exact h₁.prodMk h₂
lemma tendsto_resetAt (y : C.box.Y) : Tendsto C.resetAt (C.around y) ((map C.F atTop).bind 𝓝) := by
  intro s hs
  have he : ∀ᶠ i in atTop, s ∈ 𝓝 (C.F i) := eventually_bind.mp hs
  change ∀ᶠ x in C.around y, C.resetAt x ∈ s
  refine eventually_bind.mpr ?_
  filter_upwards [tendsto_fst.eventually he] with x hx
  change ∀ᶠ v in 𝓝 (C.box.slice x), (v.1,C.box.y x.1) ∈ s
  have ht : ContinuousAt (fun v : Space C.f => (v.1,C.box.y x.1)) (C.box.slice x) :=
    continuousAt_fst.prodMk continuousAt_const
  exact ht hx
lemma reset_spec (y : C.box.Y) :
    ∀ᶠ x in C.around y, C.reset x ∈ active C.f ∧ read C.f (C.reset x) = C.resetAt x :=
  ((C.tendsto_resetAt y).eventually (eventually_bind.mpr C.full)).mono fun _ hx => C.pick_at hx
public def values (a : α) (j : ↥C.f.nodes) := j.val a
public abbrev topology : TopologicalSpace α := TopologicalSpace.induced C.values inferInstance
lemma pick_tendsto {a : α} (ha : a ∈ active C.f) (hf : read C.f '' active C.f ∈ 𝓝 (read C.f a)) :
    letI := C.topology
    Tendsto C.pick (𝓝 (read C.f a)) (𝓝 a) := by
  let _ := C.topology
  rw [nhds_induced C.values,tendsto_comap_iff]
  refine tendsto_pi_nhds.mpr fun j => ?_
  obtain ⟨u,hu,he⟩ := representatives C.M.valid (Submodule.subset_span j.2)
  have ht := (hu (read C.f a)).continuousAt.tendsto
  rw [he a ha] at ht
  refine ht.congr' ?_
  filter_upwards [hf] with z hz
  obtain ⟨hp,hq⟩ := C.pick_at hz
  exact (congrArg u hq.symm).trans (he _ hp)
theorem reset_nearby {m : Filter C.Site} (hm : m ≤ C.around y) :
    letI := C.topology
    Nearby C.f (map C.x atTop) (map C.reset m) := by
  let _ := C.topology
  refine ⟨?_,fun z hz => ?_⟩
  · have ht : Tendsto C.pick ((map C.F atTop).bind 𝓝) ((map C.x atTop).bind 𝓝) := by
      intro s hs
      change ∀ᶠ v in (map C.F atTop).bind 𝓝, C.pick v ∈ s
      refine eventually_bind.mpr ?_
      change ∀ᶠ a in map C.x atTop, ∀ᶠ v in 𝓝 (read C.f a), C.pick v ∈ s
      filter_upwards [late C.M.valid,C.full,eventually_bind.mp hs] with a ha hf h
      exact C.pick_tendsto ha hf h
    exact (ht.comp (C.tendsto_resetAt y)).mono_left hm
  have hc : Continuous C.values := continuous_induced_dom
  exact Eventually.of_forall fun a => ((continuous_apply (⟨z,hz⟩ : ↥C.f.nodes)).comp hc).continuousAt
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Flags.SystemSites
section -- module Hilbert16.Flags.SystemTests
noncomputable section
open Function Filter Asymptotics Set Topology
namespace Hilbert16.Insertion.System
open Flags Layout Elimination
variable {α : Type} (C : System α) {y : C.box.Y} {M A B U p : ℝ}
lemma ordinary_holo (y : C.box.Y) (B : ℝ) :
    ∃ Y, ∀ᶠ x in C.sample y, C.M.Holo (B+1) Y ((C.ray y).test x) := by
  have h (i : Fin (C.n+1)) : ∃ K : ℝ, ∀ᶠ x in C.sample y, C.M.dep i → ‖C.background i x‖ ≤ K := by
    by_cases hi : C.M.dep i
    · obtain ⟨K,hK⟩ := (C.bounded y _ hi).bound
      exact ⟨K,hK.mono fun x h _ => by simpa using h⟩
    · exact ⟨0,Eventually.of_forall fun _ h => (hi h).elim⟩
  choose K hK using h
  obtain ⟨Y,hY⟩ := (finite_range K).bddAbove
  refine ⟨max Y 0,?_⟩
  filter_upwards [eventually_all.mpr hK] with x h
  change C.M.Holo (B+1) (max Y 0) (fun i _ => (C.background i x:ℂ))
  refine ⟨fun _ _ _ _ => analyticAt_const,by simp,fun _ _ i hi => ?_,by simp⟩
  rw [Complex.norm_real]
  exact (h i hi).trans ((hY (mem_range_self i)).trans (le_max_left _ _))
variable {m : Ultrafilter C.Site}
public def resetLayout (hm : (m : Filter C.Site) ≤ C.around y) :
    Layout C.f (map C.reset m) C.n :=
  letI := C.topology
  (C.reset_nearby hm).layout C.M (C.f.decided_ultra (m.map C.reset))
lemma reset_rule (hm : (m : Filter C.Site) ≤ C.around y) : (C.resetLayout hm).SameRule C.M :=
  ⟨rfl,rfl,rfl⟩
public def resetRay (hm : (m : Filter C.Site) ≤ C.around y) : (C.resetLayout hm).Ray (m : Filter C.Site) :=
  (C.resetLayout hm).perturb tendsto_map (fun i => C.background i ∘ C.ordinaryAt)
    (fun i hi => (C.bounded y i hi).comp_tendsto ((C.ordinaryAround y).mono_left hm))
theorem reset_scales (hm : (m : Filter C.Site) ≤ C.around y) (j : Fin (C.n+1)) :
    (C.resetRay hm).Z j =ᶠ[(m : Filter C.Site)] C.node j ∘ Prod.snd := by
  let G := C.resetLayout hm
  let R := C.resetRay hm
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : C.M.dep j
    · have he : ∀ᶠ x in (m : Filter C.Site), ∀ k, k < j → R.Z k x = C.node k x.2 := by
        refine eventually_all.mpr fun k => ?_
        by_cases hk : k < j
        · exact (ih k hk).mono fun _ h _ => h
        exact Eventually.of_forall fun _ h => (hk h).elim
      filter_upwards [he] with x hx
      have h := congrFun (R.eq_dep hj) x
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
      change R.F j x = (∑ k, C.M.coeff j k * R.Z k x) + C.background j (C.ordinaryAt x) at h
      change Real.exp (R.F j x) = C.node j x.2
      rw [h,C.dependent hj]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : C.M.coeff j k = 0
      · simp [hk]
      rw [hx k ((C.M.coeff_le_child hk).trans_lt (C.M.child_lt hj))]
    have he : R.Z j =ᶠ[(m : Filter C.Site)] G.scale j ∘ C.reset :=
      G.perturb_free tendsto_map (fun i => C.background i ∘ C.ordinaryAt)
        (fun i hi => (C.bounded y _ hi).comp_tendsto ((C.ordinaryAround y).mono_left hm)) hj
    filter_upwards [he,(C.reset_spec y).filter_mono hm] with x hx hr
    change R.Z j x = C.M.scale j (C.reset x) at hx
    change R.Z j x = C.node j x.2
    rw [hx,C.free_node hj]
    exact congrFun (congrArg Prod.fst hr.2) (C.index hj)
public def resetBefore (hm : (m : Filter C.Site) ≤ C.around y) (B : ℝ) : (C.resetLayout hm).Ray (m : Filter C.Site) :=
  { C.resetRay hm with
    height := fun _ => 1-B
    far := .inl tendsto_map
    backstep := B
    lower := Eventually.of_forall fun _ => by linarith
    real := fun _ _ _ => rfl
    bounded := (C.resetRay hm).bounded }
theorem near_tests (hm : (m : Filter C.Site) ≤ C.around y) (H : C.M.Fixed M) (hA : M ≤ A)
    (hp : p ∈ Icc 2 U) (d : ℕ) (hd' : 10*d+1 ≤ B) :
    ∃ T : C.M.Moving (m : Filter C.Site) A B U p, (∀ x, T.stage d x ≤ 0) ∧
      (∀ᶠ x in (m : Filter C.Site), T.b x = (C.ray y).test (C.ordinaryAt x)) ∧
      ∀ᶠ x in (m : Filter C.Site), ∀ i, (T.D x).scale i 0 = C.W.Z i.rev x.2 := by
  let h := C.reset_rule hm
  obtain ⟨Y,hY⟩ := C.ordinary_holo y B
  have hh : ∀ᶠ x in (m : Filter C.Site), (C.resetLayout hm).Holo (B+1) Y ((C.resetRay hm).test x) := by
    filter_upwards [((C.ordinaryAround y).mono_left hm).eventually hY] with x hx
    exact ⟨hx.analytic,hx.symmetric,hx.bounded,hx.rate⟩
  obtain ⟨T,_,hd,hT⟩ := (h.symm.fixed H).moving hA hp (C.resetBefore hm B)
    (fun _ => show -B < 1-B by linarith) tendsto_map hh
  refine ⟨h.moving T,?_,hT.mono (fun _ hx => hx.2),?_⟩
  · intro x
    rw [Moving.stage]
    change T.d x + 10*d ≤ 0
    rw [hd]
    change 1-B + 10*d ≤ 0
    linarith
  filter_upwards [hT,eventually_all.mpr (C.reset_scales hm)] with x hx he i
  change Real.exp (C.M.realPath (T.a x) (T.b x) i 0) = C.node i.rev.rev x.2
  rw [← h.realPath,hx.1,hx.2,Fin.rev_rev]
  exact he i
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Flags.SystemTests
section -- module Hilbert16.Flags.SystemReading
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (C : System α) {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ} {J : Set C.box.Y}
  {D : Tree C.n Y (C.n+1)} {g : C.box.Scalar} {y : C.box.Y}
public def pointAt (ξ : C.box.Y → Y) (w : C.box.X × C.box.Y) : Point C.n Y :=
  (fun i => (C.W.Z i.rev w:ℂ),ξ w.2)
public structure Reading (ξ : C.box.Y → Y) (bg : Fin (C.n+1) → Y → ℂ) (J : Set C.box.Y)
    (D : Tree C.n Y (C.n+1)) : Prop where
  isOpen : IsOpen J
  conn : IsPreconnected J
  mem : C.box.b ∈ J
  analytic : AnalyticOnNhd ℝ ξ J
  background : ∀ y ∈ J, ∀ i, C.M.dep i → bg i (ξ y) = C.bg i y
  tree : C.M.Certified bg (ξ '' J) D le_rfl
  holo : ∀ᶠ A in atTop, C.M.HoloAll A bg (ξ '' J) D.root
public def ordAt (ξ : C.box.Y → Y) (w : C.Site × ℂ) := ξ w.1.2.2
variable {C} (h : C.Reading ξ bg J D)
include h
lemma Reading.probe (hy : y ∈ J) (m : Ultrafilter C.Site) (hm : (m : Filter C.Site) ≤ C.around y)
    (d : ℕ) :
    ∃ (A B : ℝ) (T : C.M.Moving (m : Filter C.Site) A B 2 2) (K : Set Y),
      C.M.FitsAll A bg (ξ '' J) D le_rfl ∧ C.M.HoloAll A bg (ξ '' J) D.root ∧
      T.Inputs bg (ξ '' J) K (C.ordAt ξ) ∧ Tendsto (C.ordAt ξ) (T.points 0 (T.zone 0)) (𝓝 (ξ y)) ∧
      (∀ᶠ w in (m : Filter C.Site), T.eval (C.ordAt ξ) D.root (w,0) = D.root (C.pointAt ξ w.2)) ∧
      (∀ w, T.stage d w ≤ 0) ∧
      ∀ᶠ w in (m : Filter C.Site), ∀ i, (T.D w).scale i 0 = C.W.Z i.rev w.2 := by
  obtain ⟨M,hM⟩ := C.M.exists_fixed
  obtain ⟨A,hA,hf,hh⟩ := ((eventually_ge_atTop M).and (h.tree.fits.and h.holo)).exists
  let B := 10*(d:ℝ)+1
  obtain ⟨T,hs,he,hc⟩ := C.near_tests hm hM hA (B := B) (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩ d le_rfl
  obtain ⟨W,hW,hW',hj⟩ := exists_compact_subset h.isOpen hy
  obtain ⟨P,hP⟩ := C.ordinary_holo y B
  have ho := (C.ordinaryAround y).mono_left hm
  have ht : Tendsto (fun w : C.Site × ℂ => w.1.2.2) (T.points 0 (T.zone 0)) (𝓝 y) :=
    (tendsto_snd.comp ho).comp (T.anchor _ _)
  have hz := ht.eventually (mem_interior_iff_mem_nhds.mp hW')
  refine ⟨A,B,T,ξ '' W,hf,hh,?_,(h.analytic _ hy).continuousAt.tendsto.comp ht,?_,hs,hc⟩
  · refine ⟨image_mono hj,⟨hW.image_of_continuousOn (h.analytic.continuousOn.mono hj),
      hz.mono (fun _ hw => mem_image_of_mem _ hw),Eventually.of_forall fun w =>
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ξ w.1.2.2) w.2)⟩,?_,P,?_⟩
    · filter_upwards [hz,(T.anchor _ _).eventually he] with w hw he i hi
      rw [he]
      exact h.background _ (hj hw) _ hi
    filter_upwards [he,ho.eventually hP] with w he hP
    rw [he]
    exact hP.on_smaller (by linarith)
  filter_upwards [hc] with w hc
  have he : T.point (C.ordAt ξ) (w,0) = C.pointAt ξ w.2 := by
    refine Prod.ext (funext fun i => ?_) rfl
    exact ((T.D w).scale_ray _ ((T.back d w).le.trans (hs w))).trans (congrArg Complex.ofReal (hc i))
  exact congrArg D.root he
theorem Reading.null_near (hn : D.Null (ξ '' J)) (hy : y ∈ J) :
    ∀ᶠ w in (C.box.free ×ˢ 𝓝 y).bind 𝓝, D.root (C.pointAt ξ w) = 0 := by
  rw [← C.map_site y,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨A,B,T,K,hf,hh,hi,_,hv,hs,_⟩ := h.probe hy m hm 0
  exact le_principal_iff.mpr ((hv.and (hf.null_origin h.tree.legal hi hh hn (Eventually.of_forall hs))).mono
    fun _ he => he.1.symm.trans he.2)
theorem Reading.diagonal (v : Exponent (C.n+1)) (f : Bool → Y → ℂ) (d : ℕ)
    (hf : Tree.Lead (ξ '' J) D v f d) (ha : ∀ σ,AnalyticOnNhd ℂ (f σ) (ξ '' J)) :
    EqOn (f false) (f true) (ξ '' J) := by
  rintro _ ⟨y,hy,rfl⟩
  let l := (C.box.free ×ˢ 𝓝 y).bind 𝓝
  have hu : C.box.free ×ˢ 𝓝 y ≤ l := fun _ hj => (eventually_bind.mp hj).mono fun _ hx => hx.self_of_nhds
  have : l.NeBot := ((C.box.hx.prodMk (tendsto_const_nhds (x := y))).mono_right hu).neBot
  suffices hh : ∀ᶠ _ in l, f false (ξ y) = f true (ξ y) from hh.exists.choose_spec
  rw [show l = _ from (C.map_site y).symm,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨A,B,T,K,hf',_,hi,ht,_,hs,_⟩ := h.probe hy m hm d
  have hl := (hf' T hi).lateral_leaf h.tree.legal hi.subset hi.band ht
    (fun σ => (ha σ _ (mem_image_of_mem _ hy)).continuousAt) hf
  have hr := (hf' T hi).regular
  rw [← (T.match_bands D (ξ '' J) (C.ordAt ξ)).root] at hr
  have he := (hl.limit (hf'.expands h.tree.legal hi) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) (Eventually.of_forall hs)).1.symm
  exact le_principal_iff.mpr (Eventually.of_forall fun _ => he)
theorem Reading.norm_near {e : Exponent (C.n+1)} {f : Y → ℂ} {d : ℕ}
    (hf : Tree.First (ξ '' J) D e f d) (hy : y ∈ J) (ha : ContinuousAt f (ξ y)) :
    Tendsto (fun w => D.root (C.pointAt ξ w) / C.W.monomial e w)
      ((C.box.free ×ˢ 𝓝 y).bind 𝓝) (𝓝 (f (ξ y))) := by
  rw [← C.map_site y,tendsto_map'_iff,Tendsto,map_le_iff_le_comap,le_iff_ultrafilter]
  intro m hm
  rw [← map_le_iff_le_comap]
  obtain ⟨A,B,T,K,hf',_,hi,ht,hv,hs,hc⟩ := h.probe hy m hm d
  let R := T.bands (C.ordAt ξ) (ξ '' J) D
  have hR := (T.match_bands D (ξ '' J) (C.ordAt ξ)).root
  have hl := (hf' T hi).leaf h.tree.legal hi.subset hi.band ht ha hf
  have hr := (hf' T hi).regular
  rw [← hR] at hr hv
  obtain ⟨_,hu⟩ := hl.limit (hf'.expands h.tree.legal hi) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) (Eventually.of_forall hs)
  refine hu.congr' ?_
  filter_upwards [hv,hc] with w hv hc
  change (R w).band [] 0 = _ at hv
  change T.factors (Moving.coefficients e) _ (w,((0:ℝ):ℂ)) * (R w).band [] _ = _
  rw [T.factors_match _ _ ((T.back _ _).le.trans (hs w)) hc,Complex.ofReal_zero,hv]
  exact (div_eq_inv_mul _ _).symm
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Flags.SystemReading
section -- module Hilbert16.Flags.SystemOrder
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open Flags Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {D : Tree n Y q} {J : Set Y}
lemma Clean.first_zero (h : D.Clean) (hl : D.Legal J) : ∃ d, First J D 0 D.centerValue d := by
  induction D with
  | pair f => exact ⟨0,First.pair f (fun _ _ => congrFun h _)⟩
  | step V S H ih =>
    obtain ⟨d,hd⟩ := ih 0 h.2 (hl.2 0)
    have he t (ht : t < 0) : (H t).Null J := by
      rw [hl.1 t (fun hs => ht.not_ge (h.1 hs))]
      intro w y _ σ
      rw [zero_sideArray]; rfl
    refine ⟨3*(budget S 0).card+1+d,?_⟩
    rw [← cons_zero]
    exact First.step he hd
end Hilbert16.Transfer.Tree
namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {C : System α} {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ} {J : Set C.box.Y}
  {D : Tree C.n Y (C.n+1)} {g : C.box.Scalar} {y : C.box.Y}
  (h : C.Reading ξ bg J D)
include h
theorem Reading.center_limit (hd : D.Clean) :
    Tendsto (fun w => D.root (C.pointAt ξ w)) C.box.nearby (𝓝 (D.centerValue (ξ C.box.b))) := by
  obtain ⟨d,hf⟩ := hd.first_zero h.tree.legal
  have ha := h.tree.legal.analytic_array (0 : Exponent (C.n+1)).toList _ (mem_image_of_mem _ h.mem)
  rw [← Tree.center_array] at ha
  have ht := h.norm_near hf h.mem ha.continuousAt
  simp only [Scales.one,Pi.one_apply,Complex.ofReal_one,div_one] at ht
  exact ht
variable (hv : ∀ᶠ w in C.box.nearby, D.root (C.pointAt ξ w) = g w)
include hv
theorem Reading.null_local (hn : D.Null (ξ '' J)) : g =ᶠ[C.box.nearby] 0 := by
  filter_upwards [h.null_near hn h.mem,hv] with w hw he
  exact Complex.ofReal_eq_zero.mp (he.symm.trans hw)
theorem Reading.normalized {e : Exponent (C.n+1)} {f : Y → ℂ} {d : ℕ}
    (hf : Tree.First (ξ '' J) D e f d) (ha : AnalyticOnNhd ℂ f (ξ '' J)) :
    ∀ᶠ y in 𝓝 C.box.b, (f (ξ y)).im = 0 ∧
      Tendsto (C.W.normalize e g) ((C.box.free ×ˢ 𝓝 y).bind 𝓝) (𝓝 (f (ξ y)).re) := by
  filter_upwards [h.isOpen.eventually_mem h.mem,Box.ordinary_near (eventually_bind.mp hv)] with y hy he
  let l := (C.box.free ×ˢ 𝓝 y).bind 𝓝
  have ht : Tendsto (fun w => (C.W.normalize e g w:ℂ)) l (𝓝 (f (ξ y))) := by
    refine (h.norm_near hf hy (ha _ (mem_image_of_mem _ hy)).continuousAt).congr' ?_
    filter_upwards [eventually_bind.mpr he] with w hw
    rw [hw,Scales.normalize,Pi.div_apply,Complex.ofReal_div]
  have hu : C.box.free ×ˢ 𝓝 y ≤ l := fun _ hj => (eventually_bind.mp hj).mono fun _ hx => hx.self_of_nhds
  have : l.NeBot := ((C.box.hx.prodMk (tendsto_const_nhds (x := y))).mono_right hu).neBot
  exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp ht) tendsto_const_nhds,
    Complex.continuous_re.continuousAt.tendsto.comp ht⟩
variable [IsScalarTower ℝ ℂ Y]
omit hv in
public def Reading.series := D.formal (Read.slice h.analytic h.mem)
omit hv in
theorem Reading.series_zero : h.series = 0 ↔ D.Null (ξ '' J) :=
  Tree.formal_slice_zero h.tree.legal h.analytic h.isOpen h.conn h.mem h.diagonal
theorem Reading.first (hn : h.series ≠ 0) :
    ∃ P : C.W.First g, IsLeast {e | h.series.coeff e ≠ 0} P.order ∧
      h.series.coeff P.order = AnalyticGerm.of (fun y => (P.coeff y : ℂ))
        ((Complex.ofRealCLM.analyticAt _).comp P.analytic) ∧
      ∀ᶠ y in 𝓝 C.box.b, Tendsto (C.W.normalize P.order g) ((C.box.free ×ˢ 𝓝 y).bind 𝓝) (𝓝 (P.coeff y)) := by
  obtain ⟨v,f,d,hf,ha,y,hy,hne⟩ := h.tree.legal.first (mt h.series_zero.mpr hn) h.diagonal
  let a := fun y => (f (ξ y)).re
  have hh : AnalyticOnNhd ℝ (f ∘ ξ) J := Read.analytic_slice h.analytic ha
  have ht := h.normalized hv hf ha
  have hb : ¬ a =ᶠ[𝓝 C.box.b] 0 := by
    intro hz
    obtain ⟨z,hz',rfl⟩ := hy
    have he : f ∘ ξ =ᶠ[𝓝 C.box.b] 0 := (hz.and ht).mono fun _ h => Complex.ext h.1 h.2.1
    exact hne (hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero h.conn h.mem he hz')
  have hl : C.box.Converges (C.W.normalize v g) a := by
    filter_upwards [ht] with y ht
    exact ht.2.mono_left (fun _ hj => (eventually_bind.mp hj).mono fun _ hx => hx.self_of_nhds)
  let P : C.W.First g := ⟨v,a,(Complex.reCLM.analyticAt _).comp (hh _ h.mem),hb,hl⟩
  have he : h.series.coeff v = (Read.slice h.analytic h.mem).map f := by
    rw [Reading.series,Tree.formal_coeff _ h.tree.legal,hf.at_order]
  refine ⟨P,⟨?_,?_⟩,?_,ht.mono (fun _ h => h.2)⟩
  · intro hz
    have hz' := (Read.slice_eq_zero h.analytic h.isOpen h.conn h.mem ha).mp (he.symm.trans hz)
    exact hne (hz' hy)
  · intro t hne
    by_contra! hl
    apply hne
    rw [Reading.series,Tree.formal_coeff _ h.tree.legal]
    exact (Read.slice_eq_zero h.analytic h.isOpen h.conn h.mem (h.tree.legal.analytic_array _)).mpr (hf.before t hl)
  refine he.trans ?_
  rw [Read.slice_eq h.analytic h.mem ha]
  refine (AnalyticGerm.of_eq (hh _ h.mem) ((Complex.ofRealCLM.analyticAt _).comp P.analytic)).mpr ?_
  exact ht.mono fun _ ht => Complex.ext rfl ht.1
theorem Reading.zero_iff : h.series = 0 ↔ g =ᶠ[C.box.nearby] 0 := by
  refine ⟨fun hz => h.null_local hv (h.series_zero.mp hz),fun he => ?_⟩
  by_contra hn
  obtain ⟨P,_⟩ := h.first hv hn
  exact P.not_zero (he.filter_mono C.box.ranges_le_nearby)
theorem Reading.identity_or_first : C.box.Identical g ∨ Nonempty (C.W.First g) := by
  by_cases hz : h.series = 0
  · exact Or.inl (Box.identical_of_nearby ((h.zero_iff hv).mp hz))
  obtain ⟨P,_⟩ := h.first hv hz
  exact Or.inr ⟨P⟩
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Flags.SystemOrder
section -- module Hilbert16.Flags.SystemFamily
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (C : System α) {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ} {y : C.box.Y}
public structure Slice (ξ : C.box.Y → Y) (bg : Fin (C.n+1) → Y → ℂ) (y : C.box.Y) : Prop where
  analytic : AnalyticAt ℝ ξ y
  background : ∀ᶠ w in 𝓝 y, ∀ i, C.M.dep i → bg i (ξ w) = C.bg i w
variable {C} [CompleteSpace Y]
theorem Slice.ambient (h : C.Slice ξ bg y) :
    Tendsto (C.pointAt ξ) ((C.box.free ×ˢ 𝓝 y).bind 𝓝) (C.M.ambient bg (ξ y)) := by
  rintro s ⟨J,hJ,hA⟩
  change ∀ᶠ w in (C.box.free ×ˢ 𝓝 y).bind 𝓝, C.pointAt ξ w ∈ s
  rw [← C.map_site y,eventually_map,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro m hm
  obtain ⟨M,hM⟩ := C.M.exists_fixed
  obtain ⟨A,ha,hA⟩ := ((eventually_ge_atTop M).and hA).exists
  obtain ⟨T,hs,he,hc⟩ := C.near_tests hm hM ha (B := 1) (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩ 0 (by norm_num)
  have ht := (h.analytic.continuousAt.tendsto.eventually hJ).and (h.analytic.eventually_analyticAt.and h.background)
  obtain ⟨W,hW,hW',hj⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr ht)
  have hw := hj.trans interior_subset
  obtain ⟨P,hP⟩ := C.ordinary_holo y 1
  have ho := (C.ordinaryAround y).mono_left hm
  have hy : Tendsto (fun w : C.Site × ℂ => w.1.2.2) (T.points 0 (T.zone 0)) (𝓝 y) :=
    (tendsto_snd.comp ho).comp (T.anchor _ _)
  have hz := hy.eventually (mem_interior_iff_mem_nhds.mp hW')
  have hi : T.Inputs bg J (ξ '' W) (C.ordAt ξ) := by
    refine ⟨image_subset_iff.mpr (fun _ ht => (hw ht).1),
      ⟨hW.image_of_continuousOn (fun _ ht => (hw ht).2.1.continuousAt.continuousWithinAt),
        hz.mono (fun _ ht => mem_image_of_mem _ ht),Eventually.of_forall fun w =>
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ξ w.1.2.2) w.2)⟩,?_,P,?_⟩
    · filter_upwards [hz,(T.anchor _ _).eventually he] with w ht he i hi
      rw [he]
      exact (hw ht).2.2 _ hi
    filter_upwards [he,ho.eventually hP] with w he hP
    rw [he]
    exact hP.on_smaller (by linarith)
  apply le_principal_iff.mpr
  filter_upwards [hc,T.every.mp (hA T hi)] with w hc ha
  have hh := (T.back 0 w).le.trans (hs w)
  have he : T.point (C.ordAt ξ) (w,0) = C.pointAt ξ w.2 := by
    refine Prod.ext (funext fun i => ?_) rfl
    exact ((T.D w).scale_ray _ hh).trans (congrArg Complex.ofReal (hc i))
  change C.pointAt ξ w.2 ∈ s
  rw [← he]
  exact ha 0 ((T.D w).ray_zone _ hh) (hs w)
theorem Slice.reading (h : C.Slice ξ bg C.box.b) {J : Set Y} (hj : J ∈ 𝓝 (ξ C.box.b))
    {D : Tree C.n Y (C.n+1)} (hd : C.M.Family bg J D) : ∃ W, C.Reading ξ bg W D := by
  have ht := (h.analytic.continuousAt.tendsto.eventually hj).and (h.analytic.eventually_analyticAt.and h.background)
  obtain ⟨r,hr,hj⟩ := Metric.mem_nhds_iff.mp ht
  have hu := hd.restrict (image_subset_iff.mpr (fun _ hx => (hj hx).1))
  exact ⟨_,Metric.isOpen_ball,(convex_ball _ _).isPreconnected,Metric.mem_ball_self hr,
    fun _ hx => (hj hx).2.1,fun _ hx => (hj hx).2.2,hu.tree,hu.holo⟩
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Flags.SystemFamily
section -- module Hilbert16.Flags.ImplicitFamily
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
lemma solvable_fin (d : ℕ) : L.Solvable (Fin d → ℂ) := by
  induction d with
  | zero => exact L.solvable_subsingleton
  | succ d ih =>
    let P : ((Fin d → ℂ) × ℂ) ≃L[ℂ] (Fin (d+1) → ℂ) := (LinearEquiv.ofFinrankEq ((Fin d → ℂ) × ℂ) (Fin (d+1) → ℂ)
      (show Module.finrank ℂ _ = _ by simp [Module.finrank_prod])).toContinuousLinearEquiv
    have H : L.Solvable ((Fin d → ℂ) × ℂ) := ih.blocks L.solvable_scalar
    intro Y _ _ _ _ _ bg y b F g hf hz hd
    exact H.equiv P hf hz hd
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
public def coordinates : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
  (LinearEquiv.ofFinrankEq E _ (by simp)).toContinuousLinearEquiv
lemma solvable_finite [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] : L.Solvable E := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  intro Y _ _ _ _ _ bg y b F g hf hz hd
  exact Solvable.equiv (L.solvable_fin (Module.finrank ℂ E)) (coordinates (E := E)).symm hf hz hd
variable {L} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {F : Point n Y → E} {g : Y → E}
  (h : L.GermMap bg y F g)
include h
theorem GermMap.analytic : AnalyticAt ℂ g y := by
  let P := coordinates (E := E)
  have ha : AnalyticAt ℂ (P ∘ g) y := AnalyticAt.pi fun i =>
    ((h.map P.toContinuousLinearMap) (ContinuousLinearMap.proj i)).analytic
  have he : P.symm ∘ P ∘ g = g := funext fun _ => P.symm_apply_apply _
  rw [← he]
  exact (P.symm.analyticAt _).comp ha
theorem GermMap.limit : Tendsto F (L.ambient bg y) (𝓝 (g y)) := by
  let P := coordinates (E := E)
  have ha : Tendsto (P ∘ F) (L.ambient bg y) (𝓝 (P (g y))) := tendsto_pi_nhds.mpr fun i =>
    ((h.map P.toContinuousLinearMap) (ContinuousLinearMap.proj i)).limit
  have he : P.symm ∘ P ∘ F = F := funext fun _ => P.symm_apply_apply _
  simpa only [he,ContinuousLinearEquiv.symm_apply_apply] using P.symm.continuous.continuousAt.tendsto.comp ha
omit h
variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {b : E} {F : Point n (Y × E) → E} {g : Y × E → E}
theorem GermMap.solve (hf : L.GermMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : (fderiv ℂ (fun t => g (y,t)) b).IsInvertible) : Nonempty (L.Solution bg y b F g) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨D,hD⟩ := hd
  let P := ContinuousLinearEquiv.refl ℂ E
  apply Solvable.transform (L.solvable_finite (E := E)) P D.symm hf hz
  have ha : AnalyticAt ℂ (fun t => g (y,t)) b := hf.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hu := D.symm.hasFDerivAt.comp b ha.differentiableAt.hasFDerivAt
  have he : D.symm.toContinuousLinearMap ∘L D.toContinuousLinearMap = ContinuousLinearMap.id ℂ E := by ext; simp
  rw [← hD,he] at hu
  exact hu
end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.System
open Flags Layout Transfer Elimination
variable {α Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [IsScalarTower ℝ ℂ Y] {C : System α} {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ}
  {F : Point C.n Y → ℂ} {g : Y → ℂ} {u : C.box.Scalar}
theorem Slice.classify (h : C.Slice ξ bg C.box.b) (hf : C.M.GermValue bg (ξ C.box.b) F g)
    (hu : ∀ᶠ w in C.box.nearby, F (C.pointAt ξ w) = u w) :
    C.box.Identical u ∨ Nonempty (C.W.First u) := by
  obtain ⟨D,⟨J,hj,hd⟩,he,_⟩ := hf
  obtain ⟨W,hW⟩ := h.reading hj hd
  apply hW.identity_or_first
  filter_upwards [h.ambient.eventually he,hu] with w he hu
  exact he.trans hu
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Flags.ImplicitFamily
section -- module Hilbert16.Flags.StrongValue
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E I : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)
public def shiftPoint (x : Point n (Y × Point n Y)) : Point n Y := below x + x.2.2
public def shiftOrd (p : Y × Point n Y) : Y := p.1 + p.2.2
public def StrongValue (F : Point n Y → ℂ) (g : Y → ℂ) :=
  L.GermValue (liftBG bg (Point n Y)) (y,0) (F ∘ shiftPoint) (g ∘ shiftOrd)
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
public def StrongMap (F : Point n Y → E) (g : Y → E) :=
  L.GermMap (liftBG bg (Point n Y)) (y,0) (F ∘ shiftPoint) (g ∘ shiftOrd)
variable {L bg y} {F : Point n Y → ℂ} {g : Y → ℂ}
theorem StrongValue.operation [Fintype I] [DecidableEq I]
    {F : Point n Y → I → ℂ} {g : Y → I → ℂ} {u : (I → ℂ) → ℂ}
    (h : ∀ i, L.StrongValue bg y (fun x => F x i) (fun x => g x i)) (ha : AnalyticAt ℂ u (g y)) :
    L.StrongValue bg y (u ∘ F) (u ∘ g) :=
  GermValue.operation (F := F ∘ shiftPoint) (g := g ∘ shiftOrd) h
    (by simpa [shiftOrd] using ha)
lemma StrongMap.scalar (h : L.StrongMap bg y F g) : L.StrongValue bg y F g := GermMap.scalar h
lemma StrongValue.toMap (h : L.StrongValue bg y F g) : L.StrongMap bg y F g := GermValue.toMap h
lemma StrongMap.pi [Fintype I] [DecidableEq I] {F : Point n Y → I → ℂ} {g : Y → I → ℂ}
    (h : ∀ i, L.StrongValue bg y (fun x => F x i) (fun x => g x i)) :
    L.StrongMap bg y F g := GermMap.pi h
variable [IsScalarTower ℝ ℂ Y]
lemma StrongValue.ordinary (hg : AnalyticAt ℂ g y) : L.StrongValue bg y (g ∘ Prod.snd) g := by
  have ha : AnalyticAt ℂ (shiftOrd : Y × Point n Y → Y) (y,0) :=
    analyticAt_fst.add (analyticAt_snd.comp analyticAt_snd)
  exact GermValue.ordinary (hg.comp_of_eq ha (add_zero y))
variable [CompleteSpace Y]
lemma StrongValue.germ (h : L.StrongValue bg y F g) : L.GermValue bg y F g := by
  have ha : AnalyticAt ℂ (fun t : Y => (t,(0 : Point n Y))) y := analyticAt_id.prod analyticAt_const
  have hd := GermValue.pull (r := fun t : Y => (t,(0 : Point n Y))) (x := y) h ha
  refine hd.congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro x; exact congrArg F (add_zero x)
  intro u; exact congrArg g (add_zero u)
lemma StrongMap.germ {F : Point n Y → E} {g : Y → E} (h : L.StrongMap bg y F g) :
    L.GermMap bg y F g := fun p => StrongValue.germ (h p)
theorem StrongValue.line (h : L.StrongValue bg y F g) (v : Point n Y) :
    L.StrongValue bg y (fun x => lineDeriv ℂ F x v) (fun t => lineDeriv ℂ g t v.2) := by
  let r := fun t : (Y × Point n Y) × ℂ => (t.1.1,t.1.2 + t.2 • v)
  have hr : AnalyticAt ℂ r ((y,0),0) := (analyticAt_fst.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).add (analyticAt_snd.smul analyticAt_const))
  have he : r ((y,0),0) = (y,0) := by simp [r]
  unfold StrongValue at h
  rw [← he] at h
  have hp := h.pull hr
  change L.GermValue (liftBG (liftBG bg (Point n Y)) ℂ) _ _ _ at hp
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
theorem StrongValue.analytic [LocallyCompactSpace Y] (h : L.StrongValue bg y F g) :
    ∀ᶠ x in L.ambient bg y, AnalyticAt ℂ F x := by
  obtain ⟨D,hd,he,_⟩ := h
  have ht := L.ambient_append bg y (0 : Point n Y)
  filter_upwards [nested_eventual (ht.eventually hd.ambient_analytic),nested_eventual (ht.eventually he)] with x ha he
  have hu : AnalyticAt ℂ (fun v : Point n Y => (x.1,x.2,v)) 0 :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have hh : AnalyticAt ℂ (fun v => F (x+v)) 0 := (ha.self_of_nhds.comp_of_eq hu rfl).congr he
  have hv : AnalyticAt ℂ (fun w : Point n Y => w-x) x := analyticAt_id.sub analyticAt_const
  exact (hh.comp_of_eq hv (sub_self x)).congr (Eventually.of_forall fun z => congrArg F ((add_comm x (z-x)).trans (sub_add_cancel z x)))
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.StrongValue
section -- module Hilbert16.Flags.StrongModel
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {J : Set Y}
lemma analytic_shiftOrd (u : Y × Point n Y) : AnalyticAt ℂ shiftOrd u :=
  analyticAt_fst.add (analyticAt_snd.comp analyticAt_snd)
public def shiftDomain (n : ℕ) (J : Set Y) : Set (Y × Point n Y) := Prod.fst ⁻¹' J ∩ shiftOrd ⁻¹' J
lemma shiftDomain_mem (hj : J ∈ 𝓝 y) : shiftDomain n J ∈ 𝓝 (y,0) := by
  have hs := (analytic_shiftOrd (y,(0 : Point n Y))).continuousAt.tendsto
  simp only [shiftOrd,Prod.snd_zero,add_zero] at hs
  exact inter_mem (continuous_fst.continuousAt.tendsto hj) (hs hj)
namespace Model
variable (P : L.Model bg J)
public def offset (u : Y × Point n Y) := P.action (u.2.1,shiftOrd u)
lemma analytic_offset {u : Y × Point n Y} (hu : u ∈ shiftDomain n J) : AnalyticAt ℂ P.offset u := by
  have ht (j : Fin (n+1)) : AnalyticAt ℂ (fun p : Y × Point n Y => p.2.1 j) u :=
    ((ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp
      (analyticAt_fst.comp analyticAt_snd)
  exact (analyticAt_const.mul (ht _)).add ((Finset.analyticAt_fun_sum _ fun j _ =>
    analyticAt_const.mul (ht j)).add ((P.affine _ hu.2).comp (analytic_shiftOrd u)))
public def shift : L.Model (liftBG bg (Point n Y)) (shiftDomain n J) where
  r := P.r
  c := P.c
  γ := P.γ
  ρ := P.ρ
  pos := P.pos
  rate := P.rate
  dep := P.dep
  support := P.support
  a := P.offset
  endpt := fun w => P.endpt (w.1,shiftOrd w.2)
  g := fun v u m => P.g v u m ∘ shiftOrd
  E := P.E
  background j u hu := (P.background j _ hu.1).comp analyticAt_fst
  affine _ hu := P.analytic_offset hu
  analytic v u h m t ht := (P.analytic v u h m _ ht.2).comp (analytic_shiftOrd t)
  bound v u h m _ ht := P.bound v u h m _ ht.2
  endpoint u Q hq hk := by
    obtain ⟨K,hK,hc,hm⟩ := hk
    have hs : shiftOrd '' K ⊆ J := by rintro _ ⟨x,hx,rfl⟩; exact (hK hx).2
    obtain ⟨⟨C,hC⟩,ha⟩ := P.endpoint (shiftOrd ∘ u) Q hq
      ⟨_,hs,hc.image (continuous_iff_continuousAt.mpr fun t => (analytic_shiftOrd t).continuousAt),
        hm.mono fun _ hx => mem_image_of_mem _ hx⟩
    refine ⟨⟨C,?_⟩,ha⟩
    filter_upwards [hC] with t ht
    have hu : AnalyticAt ℂ (fun w : ℂ × (Y × Point n Y) => (w.1,shiftOrd w.2)) (Q t,u t) :=
      analyticAt_fst.prod ((analytic_shiftOrd (u t)).comp_of_eq analyticAt_snd rfl)
    exact ⟨ht.1.comp_of_eq hu rfl,ht.2⟩
lemma shift_action (x : Point n (Y × Point n Y)) : P.shift.action x = P.action (shiftPoint x) := by
  simp only [action,charge,shift,offset,shiftPoint,shiftOrd,below,Prod.fst_add,Prod.snd_add,
    Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring
theorem strong [l.NeBot] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (hj : J ∈ 𝓝 y) : L.StrongValue bg y P.value P.base := by
  refine (P.shift.germ (shiftDomain_mem hj)).congr (Eventually.of_forall fun x => ?_) .rfl
  rw [value,P.shift_action]
  rfl
end Model
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.StrongModel
section -- module Hilbert16.Flags.StrongInput
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] {b : E} {bg : Fin (n+1) → Y → ℂ} {y : Y}
public def inputPoint (x : Point n ((Y × Point n Y) × E)) := append (shiftPoint (below x),x.2.2)
public def inputOrd (t : (Y × Point n Y) × E) := (shiftOrd t.1,t.2)
omit [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] in
@[simp] lemma inputOrd_at (y : Y) (t : E) : inputOrd (n := n) ((y,0),t) = (y,t) := by
  simp [inputOrd,shiftOrd]
public def fillInput (t : (Y × Point n Y) × E) : (Y × E) × Point n (Y × E) :=
  ((t.1.1,t.2),t.1.2.1,t.1.2.2,0)
lemma StrongValue.input {F : Point n (Y × E) → ℂ} {g : Y × E → ℂ}
    (h : L.StrongValue (liftBG bg E) (y,b) F g) :
    L.GermValue (liftBG (liftBG bg (Point n Y)) E) ((y,0),b) (F ∘ inputPoint) (g ∘ inputOrd) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have ha : AnalyticAt ℂ (fillInput (n := n)) ((y,0),b) :=
    ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod
      ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)).prod
        ((analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_const))
  have he : fillInput (n := n) ((y,0),b) = ((y,b),0) := rfl
  unfold StrongValue at h
  rw [← he] at h
  refine (h.pull ha).congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro x
    change F (_,_,x.2.2 + 0) = F (_,_,x.2.2)
    rw [add_zero]; rfl
  intro t
  change g (_,t.2 + 0) = g (_,t.2)
  rw [add_zero]; rfl
lemma StrongMap.input [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {F : Point n (Y × E) → Z} {g : Y × E → Z}
    (h : L.StrongMap (liftBG bg E) (y,b) F g) :
    L.GermMap (liftBG (liftBG bg (Point n Y)) E) ((y,0),b) (F ∘ inputPoint) (g ∘ inputOrd) :=
  fun p => StrongValue.input (F := p ∘ F) (g := p ∘ g) (h p)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.StrongInput
section -- module Hilbert16.Flags.StrongSolve
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  {b : E} {bg : Fin (n+1) → Y → ℂ} {y : Y}
  {F : Point n (Y × E) → E} {g : Y × E → E}
public def Solution.Strong (s : L.Solution bg y b F g) :=
  ∀ {H h}, L.StrongValue (liftBG bg E) (y,b) H h →
    L.StrongValue bg y (H ∘ insertArg s.value) (h ∘ graphArg s.center)
variable [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E]
lemma Solution.Strong.presented {s : L.Solution bg y b F g} (hs : s.Strong) :
    L.StrongMap bg y s.value s.center :=
  fun p => hs (StrongValue.ordinary ((p.analyticAt _).comp analyticAt_snd))
variable [CompleteSpace Y] [FiniteDimensional ℂ E]
omit [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] in
public def Solution.replace (s : L.Solution bg y b F g) (u : Point n Y → E) (he : s.value =ᶠ[L.ambient bg y] u) :
    L.Solution bg y b F g where
  value := u
  center := s.center
  limit := s.limit.congr' he
  base := s.base
  analytic := s.analytic
  unique := by
    filter_upwards [s.unique,(L.ambient_below bg y b).eventually he] with x hx hu
    rw [← hu]; exact hx
  central := s.central
  eval {H h} hh := (s.eval hh).congr (he.mono fun x hx => congrArg (fun v => H (append (x,v))) hx) .rfl
omit [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ Y] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
lemma unshift_eventual {P : Point n Y → Prop}
    (h : ∀ᶠ x in L.ambient (liftBG bg (Point n Y)) (y,0), P (shiftPoint x)) :
    ∀ᶠ x in L.ambient bg y, P x := by
  have ha : AnalyticAt ℂ (fun t : Y => (t,(0 : Point n Y))) y := analyticAt_id.prod analyticAt_const
  filter_upwards [(L.ambient_map (liftBG bg (Point n Y)) ha).eventually h] with w hw
  change P (w+0) at hw
  rwa [add_zero] at hw
theorem StrongMap.solve_shifted (hf : L.StrongMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : (fderiv ℂ (fun t => g (y,t)) b).IsInvertible) :
    ∃ s : L.Solution bg y b F g, s.Strong ∧
      ∀ᶠ x in L.ambient (liftBG bg (Point n Y)) (y,0), F (insertArg s.value (shiftPoint x)) = 0 := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨v⟩ := hf.germ.solve hz hd
  obtain ⟨w⟩ := hf.input.solve (by simpa only [comp_apply,inputOrd_at] using hz)
    (by simpa only [comp_apply,inputOrd_at] using hd)
  let k := L.ambient (liftBG bg (Point n Y)) (y,0)
  have hu : ∀ᶠ p in k ×ˢ 𝓝 b, F (append (shiftPoint p.1,p.2)) = 0 ↔ w.value p.1 = p.2 :=
    (L.ambient_append _ _ b).eventually w.unique
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp hu
  let u (x : Point n Y) := Classical.epsilon (fun t => t ∈ V ∧ F (append (x,t)) = 0)
  have he : w.value =ᶠ[k] u ∘ shiftPoint := by
    filter_upwards [hU,w.limit.eventually hV,w.solves] with x hx hm hs
    have hb : u (shiftPoint x) ∈ V ∧ F (append (shiftPoint x,u (shiftPoint x))) = 0 :=
      (Classical.epsilon_spec (show ∃ t ∈ V, F (append (shiftPoint x,t)) = 0 from ⟨w.value x,hm,hs⟩))
    exact (h (a := (x,u (shiftPoint x))) ⟨hx,hb.1⟩).mp hb.2
  have hq : ∀ᶠ x in L.ambient bg y, ∀ t ∈ V, F (append (x,t)) = 0 ↔ u x = t := by
    apply unshift_eventual
    filter_upwards [hU,he] with x hx he t ht
    rw [← show w.value x = u (shiftPoint x) from he]
    exact h (a := (x,t)) ⟨hx,ht⟩
  have hv : v.value =ᶠ[L.ambient bg y] u := by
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
theorem StrongMap.solve (hf : L.StrongMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : (fderiv ℂ (fun t => g (y,t)) b).IsInvertible) :
    ∃ s : L.Solution bg y b F g, s.Strong := by
  obtain ⟨s,hs,_⟩ := hf.solve_shifted hz hd
  exact ⟨s,hs⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.StrongSolve
section -- module Hilbert16.Flags.StrongCharacter
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → Y → ℂ} {y : Y} {e : Exponent (n+1)}
public def powerFn (e : Exponent (n+1)) : Point n Y → ℂ :=
  Generated.character (fun i x => x.1 (down le_rfl i)) (.ofAdd e)
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma analytic_powerFn (x : Point n Y) (e : Exponent (n+1)) : AnalyticAt ℂ (powerFn e) x := by
  change AnalyticAt ℂ (fun z : Point n Y => Complex.exp (-∑ i, (ofLex e i:ℂ)*z.1 (down le_rfl i))) x
  refine (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ?_).neg.cexp
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (down le_rfl i)).analyticAt _).comp analyticAt_fst
omit [NormedSpace ℂ Y] in
lemma shift_powerFn (x : Point n (Y × Point n Y)) (e : Exponent (n+1)) :
    powerFn e (shiftPoint x) = powerFn e x * powerFn e x.2.2 := by
  change Complex.exp (-∑ i, ofLex e i • (x.1 (down le_rfl i) + x.2.2.1 (down le_rfl i))) = _
  simp only [smul_add,Finset.sum_add_distrib,neg_add,Complex.exp_add]
  rfl
lemma StrongValue.power [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (he : 0 < e) :
    L.StrongValue bg y (powerFn e) 0 := by
  let a : Y × Point n Y → ℂ := powerFn e ∘ Prod.snd
  let D : Tree n (Y × Point n Y) (n+1) := Tree.atom le_rfl e a
  have hd : L.Family (liftBG bg (Point n Y)) univ D :=
    Family.atom he.le (fun _ _ => (analytic_powerFn _ _).comp analyticAt_snd)
  refine ⟨D,⟨univ,univ_mem,hd⟩,Eventually.of_forall ?_,?_⟩
  · intro x
    rw [show D = _ from rfl,Tree.atom_root,Tree.atomFn,comp_apply,shift_powerFn]
    rfl
  simp [D,Tree.center_atom,he.ne]
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.StrongCharacter
section -- module Hilbert16.Flags.CoreRecovery
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {ord : β × ℂ → Y} {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {D : Tree n Y (n+1)} {e : Exponent (n+1)} {d : ℕ}
lemma Moving.factors_inverse (e : Exponent (n+1)) (x : β × ℂ) :
    T.factors (Moving.coefficients e) (Fin.last n) x = (powerFn e (T.point ord x))⁻¹ := by
  have he : Finset.Iic (Fin.last n) = Finset.univ := by ext j; simp [Fin.le_last]
  rw [factors,he]
  change (∏ i : Fin (n+1), Complex.exp ((ofLex e i.rev:ℂ)*T.Z i x)) =
    (Complex.exp (-∑ i : Fin (n+1), (ofLex e i:ℂ) * T.Z i.rev x))⁻¹
  rw [Complex.exp_neg,inv_inv,Complex.exp_sum]
  have h := Equiv.prod_comp Fin.revPerm (fun j : Fin (n+1) => Complex.exp ((ofLex e j:ℂ)*T.Z j.rev x))
  change (∏ i : Fin (n+1), Complex.exp ((ofLex e i.rev:ℂ)*T.Z i.rev.rev x)) = _ at h
  simpa only [Fin.rev_rev] using h
public def residualValue (D : Tree n Y (n+1)) (e : Exponent (n+1)) (x : Point n Y) :=
  D.root x / powerFn e x - D.array e.toList x.2
lemma residual_eq (D : Tree n Y (n+1)) (e : Exponent (n+1)) (x : Point n Y) :
    residualValue D e x = (powerFn e x)⁻¹ * (D.eraseAt le_rfl e).root x := by
  have hn : powerFn e x ≠ 0 := Complex.exp_ne_zero _
  rw [Tree.eraseAt,Tree.plus_root,Tree.atom_root]
  change D.root x / powerFn e x - D.array e.toList x.2 =
    (powerFn e x)⁻¹ * (D.root x + powerFn e x * -(D.array e.toList x.2))
  rw [mul_add,inv_mul_cancel_left₀ hn,div_eq_inv_mul,sub_eq_add_neg]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma Certified.eraseAt (h : L.Certified bg J D le_rfl) (e : Exponent (n+1)) :
    L.Certified bg J (D.eraseAt le_rfl e) le_rfl :=
  h.plus (certified_atom _ _ (fun _ hx => (h.legal.analytic_array _ _ hx).neg))
theorem FitsAll.core_zero {T : L.Moving m A B U p} [m.NeBot] (hf : L.FitsAll A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) (he : Tree.First J D e 0 d) :
    Tendsto (T.eval ord (fun x => (powerFn e x)⁻¹ * D.root x)) (T.points d (T.core (Fin.last n) 1)) (𝓝 0) := by
  let R := T.bands ord J D
  have hr : T.Passable R (Fin.last n) 0 [] (Moving.raw R []) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,?_,Eventually.of_forall fun _ _ _ _ => rfl⟩
    rw [(T.match_bands D J ord).root]
    exact (hf T hi).regular
  have hh : ∀ σ, T.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
    fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
  have ht := ((hf T hi).leaf_uniform hl hi.subset hi.band hh he).normalized (hf.expands hl hi) hr
  rw [zero_add,(T.match_bands D J ord).root] at ht
  refine ht.2.congr' (.of_forall fun x => ?_)
  rw [Pi.mul_apply,Moving.factors_inverse (ord := ord)]
  rfl
theorem Certified.recovery (h : L.Certified bg J D le_rfl) (hv : D.Cleared J e) :
    ∃ d, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
      Tendsto (T.eval ord (residualValue D e)) (T.points d (T.core (Fin.last n) 1)) (𝓝 0) := by
  obtain ⟨d,hd⟩ := hv.erased_first le_rfl
  have hc := h.eraseAt e
  refine ⟨d,?_⟩
  filter_upwards [hc.fits] with A hf β m _ B U p T ord K hi
  exact (hf.core_zero hc.legal hi hd).congr' (Eventually.of_forall fun x => (residual_eq D e _).symm)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.CoreRecovery
section -- module Hilbert16.Flags.FlankMatch
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {Y : Type} {ord : β × ℂ → Y} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)}
  {w : List ℝ} {hq : q+1 ≤ n+1} {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {S : Support}
  {G : β × ℂ → ℂ} {k d : ℕ} {t : ℝ}
omit [m.NeBot] in
@[simp] lemma factors_null (i : Fin (n+1)) : T.factors 0 i = 1 := by
  funext x; simp [factors,weight]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (hm : T.Match ord R w (.step V S H)) (hl : Tree.Legal J (.step V S H))
  (hf : T.Fits ord (.step V S H) hq) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
  (hg : T.Passable R (top hq) k w G) (h : T.Expands R)
  (hv : Tree.Cleared J (.step V S H) 0)
include hm hl hf hk ho hg h hv
lemma Match.negative_row [Driven drift] (hs : t ∈ S.cut 0) (ht : t < 0) (r : ℝ) :
    Expansion.Estimate (T.flank (top hq) (k+3*(Tree.budget S 0).card+3)) (T.re (top hq))
      (weight (T.Z (top hq)) (-t) * T.eval ord (H t).root) r := by
  have he : ∀ t < 0, (H t).Null J := fun _ ht => hv.below ht
  have hb := hm.budget hl hf hk ho he
  by_cases hi : top hq = 0
  · have heq : q = 0 := congrArg Fin.val hi
    subst q
    refine ⟨0,?_⟩
    have ht' := he t ht []
    have hq' := (T.flank_le 0 (k+3*(Tree.budget S 0).card+3)).trans (T.later (Nat.zero_le _))
    filter_upwards [ho.mem.filter_mono hq'] with x hx
    have hz : T.eval ord (H t).root x = 0 := by
      cases he : H t with
      | pair F => rw [he] at ht'; exact ht' _ (hk hx) (Tree.sign (T.point ord x))
    simp [hz,Real.exp_nonneg]
  rw [← hm.child]
  have ht' : t ∈ Tree.budget S 0 :=
    Finset.mem_insert_of_mem (Support.mem_cut.mpr ⟨(Support.mem_cut.mp hs).1,ht.le.trans (le_add_of_nonneg_right zero_le_one)⟩)
  exact hg.flank_arbitrary hb h hi ht' ht r
omit hv in
lemma Match.zero_child [Driven drift] (hv : Tree.First J (.step V S H) 0 0 d) :
    Tendsto (T.eval ord (H 0).root) (T.flank (top hq) (k+d)) (𝓝 0) := by
  by_cases hi : top hq = 0
  · have heq : q = 0 := congrArg Fin.val hi
    subst q
    have he := hv.at_order
    rw [Exponent.toList_succ,Tree.array_next] at he
    change (H 0).array [] = 0 at he
    obtain ⟨d',hh⟩ := hv.cleared.next.first
    change Tree.First J (H 0) 0 ((H 0).array []) d' at hh
    rw [he] at hh
    have hb := hh.terminal.1
    refine tendsto_const_nhds.congr' ?_
    have hq' := (T.flank_le 0 (k+d)).trans (T.later (Nat.zero_le _))
    exact (ho.mem.filter_mono hq').mono fun x hx => (hb (T.point ord x) (hk hx)).symm
  have ha : ∀ σ, T.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
    fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
  have he := hm.leaf_uniform (μ := 0) hl hf hk ho ha hv (fun _ => rfl)
  have ht := he.flank_child hg h hi
  simpa only [factors_null,Pi.zero_apply,one_mul,hm.child] using ht
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.FlankMatch
section -- module Hilbert16.Flags.WholeRecovery
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {Y : Type} (ord : β × ℂ → Y) (D : Tree n Y (q+1)) (hq : q+1 ≤ n+1)
public def sideError (c : ℝ) := T.eval ord D.root - T.partialSum ord (top hq) (D.support.cut c) D.next
public def SideLimit := Tendsto (T.sideError ord D hq 0) (T.flank (top hq) 0) (𝓝 0)
variable {T ord D hq} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)}
  {w : List ℝ} {G : β × ℂ → ℂ} {k d : ℕ}
theorem Match.whole [Driven drift] (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.Fits ord D hq)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (hg : T.Passable R (top hq) k w G) (h : T.Expands R)
    (hv : Tree.First J D 0 0 d) (hs : T.SideLimit ord D hq)
    (he : G =ᶠ[T.flank (top hq) k] T.eval ord D.root) :
    Tendsto G (T.points (k+d+3*(Tree.budget D.support 0).card+3) (T.zone (top hq))) (𝓝 0) := by
  cases D with
  | step V S H =>
    let i := top hq
    let a := k+d+3*(Tree.budget S 0).card+3
    have h₁ : k+d ≤ a := by unfold a; omega
    have h₂ : k+3*(Tree.budget S 0).card+3 ≤ a := by unfold a; omega
    have hrow : ∀ s ∈ S.cut 0,
        Tendsto (weight (T.Z i) (-s) * T.eval ord (H s).root) (T.flank i a) (𝓝 0) := by
      intro s hs
      rcases (Support.mem_cut.mp hs).2.eq_or_lt with rfl|ht
      · have hz : weight (T.Z i) (-0) = 1 := by funext x; simp [weight]
        rw [hz,one_mul]
        exact (hm.zero_child hl hf hk ho hg h hv).mono_left (T.flank_later _ h₁)
      have hu := hm.negative_row hl hf hk ho hg h hv.cleared hs ht 1
      have hd : Decays _ _ _ := ⟨1,one_pos,hu⟩
      exact (hd.tendsto ((T.re_large i _).mono_left (T.flank_le _ _))).mono_left (T.flank_later _ h₂)
    have ht : Tendsto (T.partialSum ord i (S.cut 0) H) (T.flank i a) (𝓝 0) := by
      have he := tendsto_finsetSum (S.cut 0) hrow
      rw [Finset.sum_const_zero] at he
      exact he.congr' (.of_forall fun x => (Finset.sum_apply ..).symm)
    have hside : Tendsto G (T.flank i a) (𝓝 0) := by
      have hu := (hs.mono_left (T.flank_later _ (Nat.zero_le a))).add ht
      rw [zero_add] at hu
      refine hu.congr' ?_
      filter_upwards [he.filter_mono (T.flank_later i (show k ≤ a by omega))] with x hx
      exact (sub_add_cancel _ _).trans hx.symm
    have ha : ∀ σ, T.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
      fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
    have hh := hm.leaf_uniform (μ := 0) hl hf hk ho ha hv (fun _ => rfl)
    refine tendsto_def.mpr fun s hs => T.flank_join (hside.eventually hs) fun δ hd => ?_
    have hu := hh.fixed_margin h hg hd
    rw [factors_null,one_mul] at hu
    exact (hu.mono_left (T.later h₁)).eventually hs
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.WholeRecovery
section -- module Hilbert16.Flags.SideError
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Transfer Generated
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {Y : Type} {ord : β × ℂ → Y} {D E : Tree n Y (q+1)} (hq : q+1 ≤ n+1) (c : ℝ)
lemma sideError_atom (e : Exponent (q+1)) (g : Y → ℂ) :
    T.sideError ord (Tree.atom hq e g) hq c =
      if Exponent.head e ≤ c then 0 else T.eval ord (Tree.atom hq e g).root := by
  let D := Tree.atom hq e g
  have he : D.support.set = {Exponent.head e} := by
    change range (fun _ : Unit => Exponent.head e) = _
    exact range_const
  change T.eval ord D.root - T.partialSum ord (top hq) (D.support.cut c) D.next = _
  split
  · rename_i hc
    have hu : D.support.cut c = {Exponent.head e} := by
      ext t; simp only [Support.mem_cut,he,mem_singleton_iff,Finset.mem_singleton]
      exact ⟨And.left,fun h => ⟨h,h.trans_le hc⟩⟩
    rw [hu,partialSum,Finset.sum_singleton,sub_eq_zero]
    dsimp only [D]
    rw [Tree.atom_next,if_pos rfl,T.atom_eval,T.atom_eval,split_character _ e,
      T.first_character,remaining_character,T.stack_tail,mul_assoc]
  rename_i hc
  have hu : D.support.cut c = ∅ := by
    ext t; simp [Support.mem_cut,he]; rintro rfl; exact lt_of_not_ge hc
  rw [hu,partialSum,Finset.sum_empty,sub_zero]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
lemma sideError_sum {I : Type} (s : Finset I) {D : I → Tree n Y (q+1)} (h : ∀ i ∈ s, (D i).Legal J) :
    T.sideError ord (Tree.sum s D) hq c = ∑ i ∈ s, T.sideError ord (D i) hq c := by
  unfold sideError
  rw [Tree.sum_root,T.eval_sum,Finset.sum_sub_distrib]
  congr 1
  exact T.partialSum_collect s (D := D) (S := Support.unions s fun i => (D i).support)
    (H := fun t => Tree.sum s fun i => (D i).next t)
    (fun i hi => Support.cut_subset s (fun i => (D i).support) hi c)
    (fun i hi => (h i hi).unroll.1) (fun _ _ => Tree.sum_root _ _)
lemma sideError_plus (h : D.Legal J) (k : E.Legal J) :
    T.sideError ord (D.plus E) hq c = T.sideError ord D hq c + T.sideError ord E hq c := by
  unfold Tree.plus
  rw [T.sideError_sum hq c _ (J := J) (by intro i _; cases i <;> assumption)]
  simp
lemma sideError_clear (h : D.Legal J) :
    T.sideError ord (D.eraseAt hq 0) hq 0 = T.sideError ord D hq 0 := by
  rw [Tree.eraseAt,T.sideError_plus _ _ h (Tree.legal_atom _ _ (fun _ he => (h.analytic_array _ _ he).neg)),
    T.sideError_atom,if_pos (show Exponent.head 0 ≤ 0 from le_rfl),add_zero]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.SideError
section -- module Hilbert16.Flags.ZoneRecovery
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {D : Tree n Y (n+1)} {d : ℕ}
lemma eraseAt_zero (D : Tree n Y (n+1)) :
    (D.eraseAt le_rfl 0).root = D.root - D.centerValue ∘ Prod.snd := by
  rw [Tree.eraseAt,Tree.plus_root,Tree.atom_root,Tree.center_array]
  funext x
  simp [Tree.atomFn,sub_eq_add_neg]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
theorem FitsAll.zone_zero [m.NeBot] (hf : L.FitsAll A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) (he : Tree.First J D 0 0 d) (hs : T.SideLimit ord D le_rfl) :
    Tendsto (T.eval ord D.root) (T.points (d+3*(Tree.budget D.support 0).card+3) (T.zone (Fin.last n))) (𝓝 0) := by
  let R := T.bands ord J D
  have hm := T.match_bands D J ord
  have hr : T.Passable R (Fin.last n) 0 [] (T.eval ord D.root) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,(hf T hi).regular,?_⟩
    rw [hm.root]
    exact Eventually.of_forall fun _ _ _ _ => rfl
  have hu := hm.whole hl (hf T hi) hi.subset hi.band hr (hf.expands hl hi) he hs .rfl
  rw [zero_add] at hu
  exact hu
theorem Certified.zone_recovery (h : L.Certified bg J D le_rfl) (hv : D.Cleared J 0) :
    ∃ d, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → T.SideLimit ord D le_rfl →
      Tendsto (T.eval ord D.root - D.centerValue ∘ ord) (T.points d (T.zone (Fin.last n))) (𝓝 0) := by
  obtain ⟨d,hd⟩ := hv.erased_first le_rfl
  have hc := h.eraseAt 0
  refine ⟨d+3*(Tree.budget (D.eraseAt le_rfl 0).support 0).card+3,?_⟩
  filter_upwards [hc.fits] with A hf β m _ B U p T ord K hi hs
  have ha : T.SideLimit ord (D.eraseAt le_rfl 0) le_rfl := by
    rw [Moving.SideLimit,T.sideError_clear le_rfl h.legal]
    exact hs
  have ht := hf.zone_zero hc.legal hi hd ha
  rw [eraseAt_zero] at ht
  exact ht
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ZoneRecovery
section -- module Hilbert16.Flags.SideFilter
noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (i : Fin (n+1))
public def sideFilter : Filter (Point n Y) where
  sets := {s | ∃ k, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
    (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
      ∀ᶠ x in T.flank i k, T.point ord x ∈ s}
  univ_sets := ⟨0,Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ _ => univ_mem⟩
  sets_of_superset := by
    rintro s t ⟨k,h⟩ ht
    refine ⟨k,?_⟩
    filter_upwards [h] with A h β m _ B U p T ord K hi
    exact (h T hi).mono fun _ hx => ht hx
  inter_sets := by
    rintro s t ⟨j,h⟩ ⟨k,g⟩
    refine ⟨max j k,?_⟩
    filter_upwards [h,g] with A h g β m _ B U p T ord K hi
    exact ((h T hi).filter_mono (T.flank_later _ (le_max_left j k))).and ((g T hi).filter_mono (T.flank_later _ (le_max_right j k)))
public def coord (i : Fin (n+1)) (w : Point n Y) := w.1 i
public def height (i : Fin (n+1)) (w : Point n Y) := (w.1 i).re
lemma side_mem : ∀ᶠ w in L.sideFilter bg J i, w.2 ∈ J := by
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  exact (((hi.band.higher (Fin.zero_le _)).mem.filter_mono (T.flank_le _ _))).mono fun _ hx => hi.subset hx
lemma side_mono {K : Set Y} (h : K ⊆ J) : L.sideFilter bg K i ≤ L.sideFilter bg J i := by
  rintro s ⟨d,hs⟩
  refine ⟨d,?_⟩
  filter_upwards [hs] with A hs β m _ B U p T ord W hi
  exact hs T (hi.mono h)
lemma side_large {j : Fin (n+1)} (hj : j ≤ i) : Tendsto (height j) (L.sideFilter bg J i) atTop := by
  intro s hs
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  exact ((T.re_large _ _).mono_left ((T.flank_le _ _).trans (T.zone_le hj 0))).eventually hs
theorem side_separated {j k : Fin (n+1)} (hj : j < k) (hk : k ≤ i) :
    height j =o[L.sideFilter bg J i] height k := by
  apply IsLittleO.of_bound
  intro c hc
  refine ⟨0,?_⟩
  filter_upwards [eventually_ge_atTop (1/c)] with A hA β m _ B U p T ord K hi
  have ht := (T.flank_le i 0).trans (T.zone_le hk 0)
  have hn : ∀ᶠ x in T.points 0 (T.zone k), ∀ u ∈ Finset.Iio k, 0 ≤ T.re u x :=
    (eventually_all_finset _).mpr fun u hu => ((T.re_large u 0).eventually_ge_atTop 0).filter_mono
      (T.zone_le (Finset.mem_Iio.mp hu).le 0)
  have ha : 0 < A := (one_div_pos.mpr hc).trans_le hA
  have hb : 1/A ≤ c := (div_le_iff₀ ha).mpr (by rw [mul_comm]; exact (div_le_iff₀ hc).mp hA)
  filter_upwards [hn.filter_mono ht,(T.buffer k 0).filter_mono ht,((T.re_large k 0).eventually_ge_atTop 0).filter_mono ht]
    with x hn hbuf hpos
  change ‖T.re j x‖ ≤ c * ‖T.re k x‖
  rw [Real.norm_of_nonneg (hn _ (Finset.mem_Iio.mpr hj)),Real.norm_of_nonneg hpos]
  refine (Finset.single_le_sum hn (Finset.mem_Iio.mpr hj)).trans (?_ : _ ≤ c * T.re k x)
  apply le_trans _ (mul_le_mul_of_nonneg_right hb hpos)
  rw [one_div_mul_eq_div,le_div_iff₀ ha,mul_comm]
  exact hbuf
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideFilter
section -- module Hilbert16.Flags.Delay
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
variable {α : Type} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift) (d : ℕ)
public def delay : L.Moving m A B U p drift :=
  { T with
    d := T.stage d
    start := T.back d
    large i := T.stage_large i d
    gaps i j hj := tendsto_atTop_mono (fun x => ((T.D x).gapRate hj).mono (convex_Ici _)
      (T.start x).le (T.back d x).le (T.stage_start d x)) (T.gaps i j hj) }
lemma delay_stage (k) : (T.delay d).stage k = T.stage (d+k) := by
  funext x
  change T.d x+10*(d:ℝ)+10*(k:ℝ) = T.d x+10*((d+k:ℕ):ℝ)
  push_cast; ring
lemma delay_points (k O) : (T.delay d).points k O = T.points (d+k) O := by
  unfold points area
  rw [T.delay_stage]
lemma delay_flank (i k) : (T.delay d).flank i k = T.flank i (d+k) := by
  ext s
  change (∃ ε > (0:ℝ), ∀ᶠ x in (T.delay d).points k (T.zone i), (T.D x.1).margin i x.2 < ε → x ∈ s) ↔ _
  rw [T.delay_points]
  rfl
lemma delay_le (k O) : (T.delay d).points k O ≤ T.points k O := by
  rw [T.delay_points]
  exact T.later (by omega)
@[simp] lemma delay_zero : T.delay 0 = T := by
  have he : T.stage 0 = T.d := by funext x; simp [stage]
  unfold delay
  simp only [he]
lemma delay_delay (k) : (T.delay d).delay k = T.delay (d+k) := by
  unfold delay
  congr 1
  exact T.delay_stage d k
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ}
  {J K : Set Y} {ord : β × ℂ → Y} {T}
lemma Inputs.delay (h : T.Inputs bg J K ord) : (T.delay d).Inputs bg J K ord :=
  ⟨h.subset,⟨h.band.compact,h.band.mem.filter_mono (T.delay_le _ _ _),
    h.band.hol.filter_mono (T.delay_le _ _ _)⟩,h.background.filter_mono (T.delay_le _ _ _),h.control⟩
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Delay
section -- module Hilbert16.Flags.SideFit
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Support
lemma right_gap (S : Support) (r : ℝ) : ∃ c > r, S.cut c = S.cut r := by
  have ht : ∀ᶠ c in 𝓝[>] r, ∀ t ∈ S.cut (r+1), r < t → c < t := by
    refine (eventually_all_finset _).mpr fun t _ => ?_
    by_cases h : r < t
    · exact ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
    exact Eventually.of_forall fun _ ht => (h ht).elim
  have hh : ∀ᶠ c in 𝓝[>] r, r < c ∧ c < r+1 :=
    Filter.Eventually.and self_mem_nhdsWithin ((eventually_lt_nhds (lt_add_one r)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨c,ht,hc,hr⟩ := (ht.and hh).exists
  refine ⟨c,hc,?_⟩
  ext t
  simp only [mem_cut]
  refine ⟨fun h => ⟨h.1,le_of_not_gt fun he => ?_⟩,fun h => ⟨h.1,h.2.trans hc.le⟩⟩
  exact (ht _ (mem_cut.mpr ⟨h.1,h.2.trans hr.le⟩) he).not_ge h.2
end Hilbert16.Transfer.Support
namespace Hilbert16.Flags.Layout
open Expansion Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) {D : Tree n Y (q+1)} {i : Fin (n+1)}
public def sidePiece (i : Fin (n+1)) (D : Tree n Y (q+1)) (t : ℝ) :=
  weight (coord i) (-t) * (D.next t).root
public def sideTail (i : Fin (n+1)) (D : Tree n Y (q+1)) (r : ℝ) :=
  D.root - ∑ t ∈ D.support.cut r, sidePiece i D t
lemma Moving.sideTail_eq {drift : Option ℝ} {β : Type} {m : Filter β} {A B U p : ℝ} (T : L.Moving m A B U p drift)
    (ord : β × ℂ → Y) (hq : q+1 ≤ n+1) (r : ℝ) :
    T.eval ord (sideTail (top hq) D r) = T.sideError ord D hq r := by
  funext x
  simp only [sideTail,sidePiece,eval,sideError,partialSum,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply]
  rfl
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] (bg : Fin (n+1) → Y → ℂ) (J : Set Y)
public structure SideFit (D : Tree n Y (q+1)) (i : Fin (n+1)) : Prop where
  transition : Support.Transitions (L.sideFilter bg J i) (height i) D.root D.support (sidePiece i D)
  order : Support.Orders (L.sideFilter bg J i) (height i) D.support (sidePiece i D)
variable {L bg J}
lemma SideFit.surplus (h : L.SideFit bg J D i) (r : ℝ) :
    ∃ c > r, Expansion.Estimate (L.sideFilter bg J i) (height i) (sideTail i D r) c := by
  obtain ⟨c,hc,he⟩ := D.support.right_gap r
  refine ⟨c,hc,?_⟩
  unfold sideTail
  rw [← he]
  exact h.transition c
theorem SideFit.limits {hq : q+1 ≤ n+1} (h : L.SideFit bg J D (top hq)) :
    ∃ k, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
      (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → (T.delay k).SideLimit ord D hq := by
  obtain ⟨c,hc,C,k,hC⟩ := h.surplus 0
  refine ⟨k,?_⟩
  filter_upwards [hC] with A ha β m _ B U p T ord K hi
  have he : Decays (T.flank (top hq) k) (T.re (top hq)) (T.eval ord (sideTail (top hq) D 0)) :=
    ⟨c,hc,C,ha T hi⟩
  unfold Moving.SideLimit
  rw [← Moving.sideTail_eq,T.delay_flank,add_zero]
  exact he.tendsto ((T.re_large _ _).mono_left (T.flank_le _ _))
theorem Certified.side_recovery {D : Tree n Y (n+1)} (h : L.Certified bg J D le_rfl)
    (hv : D.Cleared J 0) (hs : L.SideFit bg J D (Fin.last n)) :
    ∃ d, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
      Tendsto (T.eval ord D.root - D.centerValue ∘ ord) (T.points d (T.zone (Fin.last n))) (𝓝 0) := by
  obtain ⟨d,hd⟩ := h.zone_recovery hv
  obtain ⟨k,hk⟩ := SideFit.limits (hq := le_rfl) hs
  refine ⟨k+d,?_⟩
  filter_upwards [hd,hk] with A ha hs β m _ B U p T ord K hi
  have he := ha (T.delay k) (hi.delay k) (hs T hi)
  rw [T.delay_points] at he
  exact he
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideFit
section -- module Hilbert16.Flags.SideAlgebra
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Support
lemma left_gap (S : Support) {t b : ℝ} (ht : t ∈ S.set) (hb : b < t) :
    ∃ c ∈ Ioo b t, S.cut t = insert t (S.cut c) := by
  have hu : ∀ᶠ c in 𝓝[<] t, ∀ u ∈ S.cut t, u < t → u < c := by
    refine (eventually_all_finset _).mpr fun u _ => ?_
    by_cases h : u < t
    · exact ((eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
    exact Eventually.of_forall fun _ ht => (h ht).elim
  have hh : ∀ᶠ c in 𝓝[<] t, b < c ∧ c < t :=
    ((eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨c,hu,hc⟩ := (hu.and hh).exists
  refine ⟨c,hc,?_⟩
  ext u
  simp only [Finset.mem_insert,mem_cut]
  refine ⟨fun h => ?_,fun h => h.elim (fun e => e.symm ▸ ⟨ht,le_rfl⟩) (fun h => ⟨h.1,h.2.trans hc.2.le⟩)⟩
  rcases h.2.eq_or_lt with he|he
  · exact .inl he
  exact .inr ⟨h.1,(hu _ (mem_cut.mpr h) he).le⟩
lemma Transitions.orders {X : Type} {l : Filter X} {V : X → ℝ} {F : X → ℂ}
    {S : Support} {P : ℝ → X → ℂ} (h : Transitions l V F S P) (hv : ∀ᶠ x in l, 0 ≤ V x) :
    Orders l V S P := by
  intro t ht b hb
  obtain ⟨c,hc,he⟩ := S.left_gap ht hb
  have hn : t ∉ S.cut c := fun h => hc.2.not_ge (mem_cut.mp h).2
  have hz := ((h c).weaken hv hc.1.le).add ((h t).weaken hv hb.le).neg
  rw [he,Finset.sum_insert hn,show F - ∑ u ∈ S.cut c, P u + -(F - (P t + ∑ u ∈ S.cut c,P u)) = P t by abel] at hz
  exact hz
end Hilbert16.Transfer.Support
namespace Hilbert16.Flags.Layout
open Expansion Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {D E : Tree n Y (q+1)} {i : Fin (n+1)}
lemma side_product_partial (d : ℝ) :
    (∑ t ∈ (D.product E).support.cut d, sidePiece i (D.product E) t) =
      ∑ a ∈ D.support.below E.support d, sidePiece i D a.1 * sidePiece i E a.2 := by
  rw [Support.below,Finset.sum_biUnion (D.support.disjoint E.support d)]
  refine Finset.sum_congr rfl fun t _ => ?_
  change weight (coord i) (-t) *
    (Tree.sum (D.support.pairs E.support t) fun u => (D.next u.1).product (E.next u.2)).root = _
  rw [Tree.sum_root,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he := ((D.support.mem_pairs E.support).mp ha).2.2
  rw [Tree.product_root,← he,neg_add,← weight_mul]
  exact mul_mul_mul_comm _ _ _ _
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
namespace SideFit
lemma make (h : ∀ d, Expansion.Estimate (L.sideFilter bg J i) (height i) (sideTail i D d) d) :
    L.SideFit bg J D i :=
  ⟨h,Support.Transitions.orders h ((L.side_large bg J i le_rfl).eventually_ge_atTop 0)⟩
lemma mono {U : Set Y} (h : L.SideFit bg J D i) (hu : U ⊆ J) : L.SideFit bg U D i := by
  refine make fun d => ?_
  obtain ⟨C,hC⟩ := h.transition d
  exact ⟨C,hC.filter_mono (L.side_mono bg J i hu)⟩
theorem product (h : L.SideFit bg J D i) (k : L.SideFit bg J E i) : L.SideFit bg J (D.product E) i := by
  refine make fun d => ?_
  rw [sideTail,side_product_partial,Tree.product_root]
  exact h.transition.product k.transition h.order k.order ((L.side_large bg J i le_rfl).eventually_ge_atTop 0) d
theorem sum {I : Type} (s : Finset I) {D : I → Tree n Y (q+1)}
    (hl : ∀ t ∈ s, (D t).Legal J) (h : ∀ t ∈ s, L.SideFit bg J (D t) i) :
    L.SideFit bg J (Tree.sum s D) i := by
  refine make fun d => ?_
  have he : sideTail i (Tree.sum s D) d = ∑ t ∈ s, sideTail i (D t) d := by
    unfold sideTail
    rw [Tree.sum_root,Finset.sum_sub_distrib]
    congr 1
    have hx (x : ℝ) : sidePiece i (Tree.sum s D) x = ∑ t ∈ s,sidePiece i (D t) x := by
      change weight (coord i) (-x) * (Tree.sum s fun t => (D t).next x).root = _
      rw [Tree.sum_root,Finset.mul_sum]
      rfl
    simp_rw [hx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    symm
    refine Finset.sum_subset (Support.cut_subset s (fun t => (D t).support) ht d) fun x hx he => ?_
    have hu : x ∉ (D t).support.set := fun hu => he (Support.mem_cut.mpr ⟨hu,(Support.mem_cut.mp hx).2⟩)
    rw [sidePiece,(hl t ht).unroll.1 _ hu,Tree.zero_root,mul_zero]
  rw [he]
  exact Expansion.Estimate.sum fun t ht => (h t ht).transition d
theorem plus (h : L.SideFit bg J D i) (k : L.SideFit bg J E i) (hd : D.Legal J) (he : E.Legal J) :
    L.SideFit bg J (D.plus E) i := by
  unfold Tree.plus
  apply sum <;> intro t _ <;> cases t <;> assumption
end SideFit
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideAlgebra
section -- module Hilbert16.Flags.SideAtom
noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) {J : Set Y}
lemma side_ordinary (i : Fin (n+1)) {v : Y → ℂ} (hv : ContinuousOn v J) :
    Expansion.Subexponential (L.sideFilter bg J i) (height i) (v ∘ Prod.snd) := by
  intro a ha
  refine ⟨0,?_⟩
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  obtain ⟨C,hC⟩ := hi.band.compact.exists_bound_of_continuousOn (hv.mono hi.subset)
  have h := Real.tendsto_exp_atTop.comp (((T.re_large i 0).mono_left (T.flank_le i 0)).const_mul_atTop ha)
  filter_upwards [h.eventually_ge_atTop C,(hi.band.higher (Fin.zero_le i)).mem.filter_mono (T.flank_le i 0)] with x hx hy
  change ‖v (ord x)‖ ≤ Real.exp (0 - -a * T.re i x)
  rw [neg_mul,zero_sub,neg_neg]
  exact (hC _ hy).trans hx
lemma side_character (hq : q+1 ≤ n+1) (e : Exponent (q+1)) {r : ℝ} (hr : r < Exponent.head e) :
    Expansion.Estimate (L.sideFilter bg J (top hq)) (height (top hq))
      (character (fun j => coord (down hq j)) (.ofAdd e)) r := by
  let k := L.sideFilter bg J (top hq)
  let Z := fun j => coord (Y := Y) (down hq j)
  have he : Generated.heights Z 0 = height (top hq) := by
    change height (down hq 0) = _
    rw [down_zero]
  have hj (j : Fin (q+1)) (hj : j ≠ 0) (_ : ofLex e j ≠ 0) : Generated.heights Z j =o[k] Generated.heights Z 0 :=
    L.side_separated bg J (top hq) (down_lt hq (pos_iff_ne_zero.mpr hj)) (down_le _ _)
  have ho := dominant_sum (b := 0) (isLittleO_zero _ _) hj
  rw [add_zero,← charge_re,he] at ho
  refine ⟨0,?_⟩
  filter_upwards [ho.bound (sub_pos.mpr hr),(L.side_large bg J (top hq) le_rfl).eventually_ge_atTop 0] with w hw h₀
  change ‖(charge Z e w).re - Exponent.head e * height (top hq) w‖ ≤ _ at hw
  rw [Real.norm_eq_abs,Real.norm_of_nonneg h₀] at hw
  change ‖Complex.exp (-charge Z e w)‖ ≤ _
  rw [Complex.norm_exp,Complex.neg_re,Real.exp_le_exp]
  linarith only [(abs_le.mp hw).1]
theorem SideFit.atom (hq : q+1 ≤ n+1) (e : Exponent (q+1)) {g : Y → ℂ} (hg : ContinuousOn g J) :
    L.SideFit bg J (Tree.atom hq e g) (top hq) := by
  refine SideFit.make fun r => ?_
  by_cases hr : Exponent.head e ≤ r
  · refine ⟨0,?_⟩
    refine ⟨0,?_⟩
    filter_upwards [] with A β m _ B U p T ord K hi
    have he := T.sideTail_eq L (D := Tree.atom hq e g) ord hq r
    rw [T.sideError_atom,if_pos hr] at he
    refine .of_forall fun x => ?_
    change ‖T.eval ord (sideTail (top hq) (Tree.atom hq e g) r) x‖ ≤ _
    rw [he,Pi.zero_apply,norm_zero]
    exact (Real.exp_pos _).le
  obtain ⟨s,hs,ht⟩ := exists_between (lt_of_not_ge hr)
  have h : Expansion.Estimate (L.sideFilter bg J (top hq)) (height (top hq)) (Tree.atom hq e g).root r := by
    rw [Tree.atom_root]
    change Expansion.Estimate _ _ (character (fun j => coord (down hq j)) (.ofAdd e) * (g ∘ Prod.snd)) _
    rw [mul_comm]
    exact (L.side_character bg hq e ht).mul_subexponential (L.side_ordinary bg _ hg) hs
  apply h.mono
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  have he := T.sideTail_eq L (D := Tree.atom hq e g) ord hq r
  rw [T.sideError_atom,if_neg hr] at he
  exact .of_forall fun x => le_of_eq (congrArg norm (congrFun he x))
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideAtom
section -- module Hilbert16.Flags.SideRates
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
lemma Moving.flank_narrow {β : Type} {m : Filter β} [m.NeBot] {A B U p δ : ℝ}
    (T : L.Moving m A B U p) (i k) (hd : 0 < δ) :
    ∀ᶠ x in T.flank i k, T.re i x ≤ δ * T.modulus i x := by
  have h := T.flank_le i k
  have hr := h.trans (T.sectors k i)
  filter_upwards [(T.here _ _).filter_mono h,T.flank_ratio i k one_pos,(T.log_error i k).filter_mono hr,
    ((T.val_large i k _).eventually_ge_atTop (2*Real.exp 1/δ)).filter_mono h] with x hx hs hw hv
  let D := T.D x.1
  have hu := (T.back _ _).le.trans hx.2
  let d := L.rate (T.a x.1) (T.b x.1) i x.2.re
  have hp : 0 < d := D.rate_pos i hu
  have hv' : T.val i x / 2 ≤ d := (D.logRate i).lower _ hu
  rw [div_le_iff₀ hd] at hv
  have ht : Real.exp 1 ≤ δ * d := by linarith only [hv,mul_le_mul_of_nonneg_right hv' hd.le]
  have hm : Real.exp (T.val i x) ≤ Real.exp 1 * T.modulus i x := by
    rw [Moving.modulus,← Real.exp_add,Real.exp_le_exp]
    linarith [(abs_le.mp hw).1]
  rw [one_mul] at hs
  refine hs.trans ?_
  change Real.exp (T.val i x)/d ≤ _
  rw [div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ T.modulus i x from (Real.exp_pos _).le),hm]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} (P : L.Model bg J)
theorem Model.side_rates : One.Rates (L.sideFilter bg J P.r) (height P.r)
    (fun w => ‖coord P.r w‖) P.action P.ρ := by
  let k := L.sideFilter bg J P.r
  have hq : ∀ᶠ w in k, P.ρ/2*‖coord P.r w‖ ≤ ‖P.action w‖ ∧ ‖P.action w‖ ≤ 2*P.ρ*‖coord P.r w‖ := by
    refine ⟨0,?_⟩
    filter_upwards [] with A β m _ B U p T ord K hi
    obtain ⟨C,hC⟩ := P.ordinary hi
    have he := T.action_shape P.c P.rate (T.sectors 0 P.r) (hC.bound.filter_mono (T.zone_le (Fin.zero_le P.r) 0))
    filter_upwards [he.filter_mono (T.flank_le P.r 0)] with x hx
    rw [← P.action_read,T.modulus_eq] at hx
    exact hx
  refine ⟨P.rate,L.side_large bg J _ le_rfl,hq,?_,?_,?_⟩
  · intro c hc
    refine ⟨0,?_⟩
    let M := ∑ j ∈ Finset.Iio P.r, |P.c j|
    filter_upwards [eventually_gt_atTop (M/(P.ρ-c)),eventually_gt_atTop 0] with A ha hA β m _ B U p T ord K hi
    have ht : c + M/A < P.ρ := by
      have hs : M/A < P.ρ-c := (div_lt_iff₀ hA).mpr (by rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hc)).mp ha)
      linarith
    obtain ⟨C,hC⟩ := P.ordinary hi
    exact (T.action_lower P.c hA ht (hC.bound.filter_mono (T.zone_le (Fin.zero_le P.r) 0))).filter_mono (T.flank_le _ _)
  · intro a ha
    refine ⟨2*P.ρ,?_⟩
    have he : ∀ᶠ w in k, ‖coord P.r w‖ ≤ Real.exp (a * height P.r w) := by
      refine ⟨0,?_⟩
      filter_upwards [] with A β m _ B U p T ord K hi
      filter_upwards [(T.log_small P.r 0 ha).filter_mono (T.flank_le _ _)] with x hx
      change ‖T.Z P.r x‖ ≤ Real.exp (a*T.re P.r x)
      rw [← T.modulus_eq]
      exact Real.exp_le_exp.mpr hx
    filter_upwards [hq,he] with x h he
    rw [neg_mul,sub_neg_eq_add,Real.exp_add]
    exact h.2.trans (mul_le_mul (by linarith [Real.add_one_le_exp (2*P.ρ)]) he (norm_nonneg _) (Real.exp_pos _).le)
  intro d hd
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  filter_upwards [T.flank_narrow P.r 0 hd] with x hx
  rw [T.modulus_eq] at hx
  exact hx
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideRates
section -- module Hilbert16.Flags.SideModel
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
lemma sideTail_index {I : Type} (Q : Index I) (D : I → Tree n Y q) (F : Point n Y → ℂ) (i : Fin (n+1)) (d : ℝ) :
    sideTail i (Q.node D F) d = F - ∑ u ∈ Q.cut d, Expansion.weight (coord i) (-(Q.rate u)) * (D u).root := by
  change F - ∑ t ∈ Q.support.cut d, Expansion.weight (coord i) (-t) * (Q.next D t).root = _
  rw [Q.support_cut,Finset.sum_image Q.injective.injOn]
  simp only [Index.next_rate]
lemma index_cut_initial (Q : Index ℕ) (hq : StrictMono Q.rate) {d : ℝ} (hd : Q.rate 0 ≤ d) :
    ∃ v, Q.cut d = Finset.range (v+1) ∧ d < Q.rate (v+1) := by
  have hn : (Q.cut d).Nonempty := ⟨0,(Q.mem_cut _ _).mpr hd⟩
  let v := (Q.cut d).max' hn
  have hv := (Q.mem_cut _ _).mp (Finset.max'_mem _ hn)
  refine ⟨v,?_,lt_of_not_ge fun he => (Nat.lt_succ_self v).not_ge (Finset.le_max' _ _ ((Q.mem_cut _ _).mpr he))⟩
  ext t
  rw [Finset.mem_range,Nat.lt_succ_iff]
  exact ⟨Finset.le_max' _ _,fun h => (Q.mem_cut _ _).mpr ((hq.monotone h).trans hv)⟩
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} (P : L.Model bg J)
public def Model.restrict {K : Set Y} (hk : K ⊆ J) : L.Model bg K :=
  ⟨P.r,P.c,P.γ,P.ρ,P.pos,P.rate,P.dep,P.support,P.a,P.endpt,P.g,P.E,
    fun j _ h => P.background j _ (hk h),fun _ h => P.affine _ (hk h),
    fun v u hu m _ h => P.analytic v u hu m _ (hk h),
    fun v u hu m _ h => P.bound v u hu m _ (hk h),fun u Q h ⟨S,hs,hc,he⟩ =>
      P.endpoint u Q h ⟨S,hs.trans hk,hc,he⟩⟩
lemma Model.side_value {i : Fin (n+1)} (hi : P.r ≤ i) :
    Expansion.Subexponential (L.sideFilter bg J i) (height i) P.value := by
  intro a ha
  refine ⟨0,?_⟩
  refine ⟨0,?_⟩
  filter_upwards [P.safe] with A h β m _ B U p T ord K hu
  obtain ⟨_,_,C,_,hC⟩ := P.passage hu h
  have ht := Real.tendsto_exp_atTop.comp (((T.re_large i 0).mono_left (T.flank_le i 0)).const_mul_atTop ha)
  filter_upwards [ht.eventually_ge_atTop C,hC.filter_mono ((T.flank_le i 0).trans (T.zone_le hi 0))] with x hx hy
  change ‖T.eval ord P.value x‖ ≤ Real.exp (0 - -a * T.re i x)
  rw [neg_mul,zero_sub,neg_neg]
  exact hy.2.trans hx
lemma SideFit.single_zero {i : Fin (n+1)} {F : Point n Y → ℂ} (D : Tree n Y q)
    (he : D.root = F) (hg : Expansion.Subexponential (L.sideFilter bg J i) (height i) F) :
    L.SideFit bg J ((Index.single 0).node (fun _ => D) F) i := by
  refine make fun d => ?_
  rw [sideTail_index]
  by_cases h : 0 ≤ d
  · have ht : (Index.single 0).cut d = {()} := by ext t; cases t; simp [Index.mem_cut,Index.single,h]
    rw [ht,Finset.sum_singleton,he]
    refine ⟨0,Eventually.of_forall fun w => ?_⟩
    simp [Expansion.weight,Index.single,(Real.exp_pos _).le]
  have ht : (Index.single 0).cut d = ∅ := by ext t; simp [Index.mem_cut,Index.single,h]
  rw [ht,Finset.sum_empty,sub_zero]
  simpa only [neg_neg] using hg (-d) (neg_pos.mpr (lt_of_not_ge h))
theorem Model.side_actions [l.NeBot] (hc : IsCompact J) (D : ℕ → Tree n Y q)
    (hd : ∀ v, (D v).root = P.row (prev P.r) v) :
    L.SideFit bg J ((Index.actions P.pos P.rate).node D P.value) P.r := by
  let Q := Index.actions P.pos P.rate
  have h₀ : Q.rate 0 = 0 := by simp [Q,Index.actions,Moving.frequency]
  have hm : StrictMono Q.rate := Moving.frequency_strict P.pos P.rate
  refine SideFit.make fun d => ?_
  rw [sideTail_index Q]
  by_cases h : 0 ≤ d
  swap
  · have ht : Q.cut d = ∅ := by
      ext t
      simp only [Q.mem_cut,Finset.notMem_empty,iff_false]
      exact fun ht => h (h₀ ▸ (hm.monotone (Nat.zero_le _)).trans ht)
    rw [ht,Finset.sum_empty,sub_zero]
    simpa only [neg_neg] using P.side_value le_rfl (-d) (neg_pos.mpr (lt_of_not_ge h))
  obtain ⟨v,hv,hv'⟩ := index_cut_initial Q hm (h₀.trans_le h)
  rw [hv]
  simp only [hd]
  let k := L.sideFilter bg J P.r
  obtain ⟨_,ha⟩ := P.endpoint Prod.snd P.action P.side_rates.domain ⟨J,Subset.rfl,hc,L.side_mem _ _ _⟩
  have hg : One.Bounded k P.E (P.columns Prod.snd) := fun v u hu =>
    (L.side_mem bg J P.r).mono fun w hw j => P.bound v u hu j _ hw
  have he : d < ((v:ℝ)+1)*P.γ*P.ρ := by simpa [Q,Index.actions,Moving.frequency] using hv'
  have hs := P.side_rates.extract P.pos hg ha he
  have hz := ((Fin.zero_le _).trans_lt (L.child_lt P.dep)).ne'
  have hu : ∀ w, P.action w = (P.ρ:ℂ)*coord P.r w + P.charge (Finset.Iic (prev P.r)) w := by
    intro w
    unfold Model.action
    rw [Moving.iio_prev hz]
    rfl
  rw [One.rows_split hu] at hs
  exact hs
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideModel
section -- module Hilbert16.Flags.SideTree
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] (bg : Fin (n+1) → Y → ℂ) (J : Set Y)
public def SideTree : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => (∀ K ⊆ J, IsCompact K → L.SideFit bg K D (top h)) ∧
    ∀ t, SideTree (D.next t) ((Nat.le_succ _).trans h)
namespace SideTree
lemma zero (h : q ≤ n+1) : L.SideTree bg J 0 h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K _ _ => SideFit.make fun d => ?_,fun _ => ih _⟩
    change Expansion.Estimate _ _ (0 - ∑ t ∈ (0:Support).cut d, _) _
    rw [Support.zero_cut,Finset.sum_empty,sub_zero]
    exact ⟨0,.of_forall fun _ => by simpa using (Real.exp_pos _).le⟩
lemma atom (h : q ≤ n+1) (e : Exponent q) {g : Y → ℂ} (hg : ContinuousOn g J) :
    L.SideTree bg J (Tree.atom h e g) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk _ => SideFit.atom _ _ _ _ (hg.mono hk),fun t => ?_⟩
    rw [Tree.atom_next]
    split
    · exact ih _ _
    exact zero _ _ _ _
variable {L bg J} {D E : Tree n Y q} {h : q ≤ n+1}
lemma mono (hd : L.SideTree bg J D h) {K : Set Y} (hk : K ⊆ J) : L.SideTree bg K D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨fun U hu hc => hd.1 U (hu.trans hk) hc,fun t => ih (hd.2 t)⟩
lemma index {I : Type} (Q : Index I) {F : Point n Y → ℂ} {D : I → Tree n Y q} {h : q+1 ≤ n+1}
    (ht : ∀ K ⊆ J, IsCompact K → L.SideFit bg K (Q.node D F) (top h))
    (hd : ∀ t, L.SideTree bg J (D t) ((Nat.le_succ _).trans h)) : L.SideTree bg J (Q.node D F) h := by
  refine ⟨ht,fun t => ?_⟩
  change L.SideTree bg J (Q.next D t) _
  unfold Index.next
  split
  · exact hd _
  exact zero _ _ _ _
theorem sum {I : Type} (s : Finset I) {D : I → Tree n Y q}
    (hl : ∀ t ∈ s, (D t).Legal J) (hd : ∀ t ∈ s, L.SideTree bg J (D t) h) :
    L.SideTree bg J (Tree.sum s D) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk hc => SideFit.sum _ (fun t ht => (hl t ht).restrict hk)
      (fun t ht => (hd t ht).1 K hk hc),fun t => ?_⟩
    exact ih (fun u hu => (hl u hu).unroll.2 t) (fun u hu => (hd u hu).2 t)
theorem product (hd : L.SideTree bg J D h) (he : L.SideTree bg J E h) (hv : D.Legal J) (hw : E.Legal J) :
    L.SideTree bg J (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk hc => (hd.1 K hk hc).product (he.1 K hk hc),fun t => ?_⟩
    exact sum _ (fun u _ => (hv.unroll.2 _).product (hw.unroll.2 _))
      (fun u _ => ih (hd.2 _) (he.2 _) (hv.unroll.2 _) (hw.unroll.2 _))
theorem plus (hd : L.SideTree bg J D h) (he : L.SideTree bg J E h) (hv : D.Legal J) (hw : E.Legal J) :
    L.SideTree bg J (D.plus E) h := by
  unfold Tree.plus
  apply sum <;> intro t _ <;> cases t <;> assumption
end SideTree
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideTree
section -- module Hilbert16.Flags.SideGenerated
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
public def rawStack (h : q ≤ n+1) := fun j => coord (Y := Y) (down h j)
lemma rawStack_tail (h : q+1 ≤ n+1) :
    Fin.tail (rawStack (Y := Y) h) = rawStack ((Nat.le_succ _).trans h) := by
  funext j
  exact congrArg coord (down_succ h j)
lemma raw_first (h : q+1 ≤ n+1) (a : ℝ) :
    character (rawStack (Y := Y) h) (.ofAdd (Exponent.cons a 0)) = Expansion.weight (coord (top h)) (-a) := by
  funext x
  change Complex.exp (-∑ j, ofLex (Exponent.cons a 0) j • rawStack h j x) = _
  rw [Fin.sum_univ_succ]
  simp [Exponent.cons,Expansion.weight,Complex.real_smul,rawStack,down_zero]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {P I : Type} [Fintype P] [Fintype I]
  {H : P → Space Y I ℂ → ℂ}
lemma generated_root (h : q ≤ n+1) (a : Generators q P I) :
    (Tree.generated h a H).root = fun x => a.read (character (rawStack h)) H x.2 x := by
  cases q with
  | zero =>
    have he : IsEmpty I := ⟨fun i => by
      have ht := a.pos i
      rw [Subsingleton.elim (a.step i) 0] at ht
      exact lt_irrefl _ ht⟩
    funext x
    change (∑ u, H u (x.2,0)) = ∑ u, character (rawStack h) (.ofAdd (a.shift u)) x *
      H u (x.2,a.inputs (character (rawStack h)) x)
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Subsingleton.elim (a.shift u) 0,Subsingleton.elim (a.inputs _ x) 0]
    simp
  | succ q => rfl
lemma side_generated_tail (h : q+1 ≤ n+1) (a : Generators (q+1) P I) (d : ℝ) :
    sideTail (top h) (Tree.generated h a H) d = fun x =>
      a.read (character (rawStack h)) H x.2 x - a.truncate (character (rawStack h)) H d x.2 x := by
  funext x
  unfold sideTail
  rw [Pi.sub_apply,generated_root,Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  change (Expansion.weight (coord (Y := Y) (top h)) (-t) *
    (if t ∈ range a.level then Tree.generated ((Nat.le_succ _).trans h) (a.child t) (a.fn H t) else 0).root) x = _
  simp only [if_pos (a.mem_cut.mp ht).1,generated_root,Pi.mul_apply,Generators.term,
    remaining_character,rawStack_tail,raw_first]
variable (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) {J : Set Y}
lemma side_stack (h : q+1 ≤ n+1) : Generated.Separated (rawStack h) (L.sideFilter bg J (top h)) :=
  ⟨fun j => L.side_large bg J _ (down_le h j),fun j _ hj => L.side_separated bg J _ (down_lt _ hj) (down_le h j)⟩
theorem SideFit.generated (h : q+1 ≤ n+1) (a : Generators (q+1) P I)
    (ha : ∀ y ∈ J, ∀ p, AnalyticAt ℂ (H p) (y,0)) (hc : IsCompact J) :
    L.SideFit bg J (Tree.generated h a H) (top h) := by
  refine make fun d => ?_
  let e := Exponent.cons d (0 : Exponent q)
  have ht := a.transition_compact (character (rawStack h)) (L.side_stack bg h).small
    ha hc (L.side_mem bg J (top h)) d e le_rfl
  have hn : -e = Exponent.cons (-d) 0 := by
    apply neg_eq_of_add_eq_zero_left
    simp [e,← Exponent.cons_add]
  rw [hn,raw_first,neg_neg] at ht
  rw [side_generated_tail]
  refine ⟨0,?_⟩
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ one_pos)] with x hx
  rw [dist_zero_right,norm_mul,Expansion.norm_weight] at hx
  rw [Real.exp_sub,Real.exp_zero,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hx.le
theorem SideTree.generated (h : q ≤ n+1) (a : Generators q P I)
    (ha : ∀ y ∈ J, ∀ p, AnalyticAt ℂ (H p) (y,0)) : L.SideTree bg J (Tree.generated h a H) h := by
  induction q generalizing P I with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk hc => SideFit.generated _ _ _ _ (fun _ hy => ha _ (hk hy)) hc,fun t => ?_⟩
    simp only [Tree.generated,Tree.next]
    split
    · exact ih _ _ fun _ hy => a.fn_analytic (ha _ hy) t
    exact SideTree.zero _ _ _ _
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideGenerated
section -- module Hilbert16.Flags.SideLinear
noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] (bg : Fin (n+1) → Y → ℂ)
  {J : Set Y} {i r : Fin (n+1)}
public def sideForm (c : Fin (n+1) → ℝ) (a : Y → ℂ) : Point n Y → ℝ :=
  (∑ j, c j • height j) + fun w => (a w.2).re
lemma side_linear {c : Fin (n+1) → ℝ} {a : Y → ℂ} (h : ∀ j, c j ≠ 0 → j ≤ i) (ha : ContinuousOn a J) :
    (sideForm c a - c i • height i) =o[L.sideFilter bg J i] height i := by
  apply dominant_sum _ fun j hj hc => L.side_separated bg J i ((h j hc).lt_of_ne hj) le_rfl
  apply IsLittleO.of_bound
  intro b hb
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  obtain ⟨C,hC⟩ := hi.band.compact.exists_bound_of_continuousOn (ha.mono hi.subset)
  have h := ((T.re_large i 0).mono_left (T.flank_le i 0)).const_mul_atTop hb
  filter_upwards [h.eventually_ge_atTop C,(hi.band.higher (Fin.zero_le i)).mem.filter_mono (T.flank_le i 0)] with x hx hy
  change |(a (ord x)).re| ≤ b * |T.re i x|
  exact ((Complex.abs_re_le_norm _).trans (hC _ hy)).trans (hx.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hb.le))
lemma side_exp_link (hr : L.dep r) :
    ∀ᶠ w in L.sideFilter bg J i, ‖coord r w‖ = Real.exp (sideForm (L.coeff r) (bg r) w) := by
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  filter_upwards [hi.background.filter_mono ((T.flank_le i 0).trans (T.zone_le (Fin.zero_le i) 0))] with x hx
  change ‖T.Z r x‖ = _
  rw [← T.modulus_eq,Moving.modulus,T.log_rewrite hr,Complex.add_re,T.layer_re,← hx _ hr]
  simp only [sideForm,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl
theorem side_faster (hr : L.dep r) (hi : L.child r ≤ i) (ha : ContinuousOn (bg r) J) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ w in L.sideFilter bg J i,
      Real.exp ((L.coeff r i - c)*height i w) ≤ ‖coord r w‖ ∧
      ‖coord r w‖ ≤ Real.exp ((L.coeff r i + c)*height i w) := by
  have ho := L.side_linear bg (c := L.coeff r) (fun _ h => (L.coeff_le_child h).trans hi) ha
  filter_upwards [L.side_exp_link bg hr,ho.bound hc,(L.side_large bg J i le_rfl).eventually_ge_atTop 0] with w hw hb hp
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg hp,abs_le] at hb
  rw [hw,Real.exp_le_exp,Real.exp_le_exp]
  constructor <;> linarith
variable {L bg} (P : L.Model bg J)
lemma Model.side_charge (i : Fin (n+1)) :
    ((fun w => (P.charge (Finset.Iic i) w).re) - P.c i • height i) =o[L.sideFilter bg J i] height i := by
  let c := fun j => if j ≤ i then P.c j else 0
  have h := L.side_linear bg (c := c) (i := i) (by intro j hj; by_contra hn; exact hj (if_neg hn)) P.affine.continuousOn
  have hi : c i = P.c i := if_pos le_rfl
  rw [hi] at h
  have he : (fun w => (P.charge (Finset.Iic i) w).re) = sideForm c P.a := by
    funext x
    simp only [Model.charge,sideForm,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Complex.re_sum,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,height,c,
      ite_mul,← Finset.sum_filter]
    rw [show Finset.univ.filter (fun j => j ≤ i) = Finset.Iic i by ext; simp]
  rwa [he]
lemma Model.side_charge_order (i : Fin (n+1)) (v : ℕ) {d : ℝ} (hd : d < (v:ℝ)*P.γ*P.c i) :
    Expansion.Estimate (L.sideFilter bg J i) (height i) (Expansion.weight (P.charge (Finset.Iic i)) (-((v:ℝ)*P.γ))) d := by
  apply Expansion.weight_bound
  let a := (v:ℝ)*P.γ
  have ho := (P.side_charge i).const_mul_left a
  filter_upwards [ho.bound (sub_pos.mpr hd),(L.side_large bg J i le_rfl).eventually_ge_atTop 0] with w hw hp
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg hp,abs_le] at hw
  dsimp only [a] at hw
  linarith only [hw.1]
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideLinear
section -- module Hilbert16.Flags.SideIntermediate
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Model
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  (P : L.Model bg J) {i : Fin (n+1)}
public def size (w : Point n Y) := ‖coord P.r w‖
public def smoothed := One.smooth P.E P.size P.action (P.columns Prod.snd)
lemma side_column_bound (v u : ℕ) (hu : u ≤ v) :
    (P.E v).Bounds (L.sideFilter bg J i) (P.columns Prod.snd v u) :=
  (L.side_mem bg J i).mono fun _ h k => P.bound _ _ hu k _ h
variable [l.NeBot] (hi : L.child P.r ≤ i) (hr : i < P.r)
include hi hr
lemma side_shape : ∀ᶠ w in L.sideFilter bg J i, P.ρ/2*P.size w ≤ ‖P.action w‖ ∧ ‖P.action w‖ ≤ 2*P.ρ*P.size w := by
  refine ⟨0,?_⟩
  filter_upwards [P.safe] with A h β m _ B U p T ord K hu
  obtain ⟨_,_,_,H,_⟩ := P.passage hu h
  filter_upwards [((H.intermediate hi hr).shape P.rate (H.ordinary hi).bound).filter_mono (T.flank_le _ _)] with x hx
  rw [← P.action_read,T.modulus_eq] at hx
  exact hx
omit [l.NeBot] in
lemma side_size : Tendsto P.size (L.sideFilter bg J i) atTop := by
  intro s hs
  refine ⟨0,?_⟩
  filter_upwards [P.safe] with A h β m _ B U p T ord K hu
  obtain ⟨_,_,_,H,_⟩ := P.passage hu h
  filter_upwards [(((H.intermediate hi hr).large 0).eventually hs).filter_mono (T.flank_le _ _)] with x hx
  rw [T.modulus_eq] at hx
  exact hx
lemma side_action_order {d : ℝ} (hd : d < -L.coeff P.r i) :
    Expansion.Estimate (L.sideFilter bg J i) (height i) P.action d := by
  have hl : 0 < -d-L.coeff P.r i := by linarith
  refine ⟨2*P.ρ,?_⟩
  filter_upwards [P.side_shape hi hr,L.side_faster bg P.dep hi (P.background P.r).continuousOn hl] with w hw he
  rw [show L.coeff P.r i + (-d-L.coeff P.r i) = -d by ring] at he
  rw [sub_eq_add_neg,Real.exp_add,← neg_mul]
  exact hw.2.trans (mul_le_mul (by linarith [Real.add_one_le_exp (2*P.ρ)]) he.2 (norm_nonneg _) (Real.exp_pos _).le)
lemma side_smooth_bound (v u : ℕ) (hu : u ≤ v) :
    ∃ C, ∀ᶠ w in L.sideFilter bg J i, ‖P.smoothed v u w‖ ≤ C := by
  have ht := (P.E v).fixed P.rate (P.side_size hi hr) ((P.side_shape hi hr).mono fun _ h => h.1)
    (P.side_column_bound v u hu) 0
  simp only [Gevrey.sum_zero,sub_zero,pow_zero,div_one] at ht
  exact ⟨_,ht⟩
omit hi in
lemma side_row_order (hi' : L.child P.r < i) (v : ℕ) {d : ℝ} (hd : d < (v:ℝ)*P.γ*P.c i) :
    Expansion.Estimate (L.sideFilter bg J i) (height i) (P.row i v) d := by
  have hz := (L.head_child P.dep).2 i hi'
  have hs : Expansion.Subexponential (L.sideFilter bg J i) (height i) P.action :=
    fun s hs => P.side_action_order hi'.le hr (by rw [hz]; linarith)
  have hv := (L.side_large bg J i le_rfl).eventually_ge_atTop 0
  have hp : Expansion.Subexponential (L.sideFilter bg J i) (height i) (One.row P.action P.smoothed v) := by
    refine fun b hb => Expansion.Estimate.sum fun u hu => ?_
    obtain ⟨C,hC⟩ := P.side_smooth_bound hi'.le hr v u (Nat.le_of_lt_succ (Finset.mem_range.mp hu))
    exact ((hs.pow hv u).mul (.bounded hC hv)) b hb
  obtain ⟨a,ha,ha'⟩ := exists_between hd
  change Expansion.Estimate _ _ (Expansion.weight _ _ * One.row P.action P.smoothed v) _
  rw [mul_comm]
  exact (P.side_charge_order i v ha').mul_subexponential hp ha
omit hi in
theorem side_peel (hi' : L.child P.r < i) (v : ℕ) (D : Tree n Y q) (he : D.root = P.row (prev i) v) :
    L.SideFit bg J ((Index.single ((v:ℝ)*P.γ*P.c i)).node (fun _ => D) (P.row i v)) i := by
  let t := (v:ℝ)*P.γ*P.c i
  refine SideFit.make fun d => ?_
  rw [sideTail_index]
  by_cases h : t ≤ d
  swap
  · have ht : (Index.single t).cut d = ∅ := by ext; simp [Index.mem_cut,Index.single,h]
    rw [ht,Finset.sum_empty,sub_zero]
    exact P.side_row_order hr hi' v (lt_of_not_ge h)
  have ht : (Index.single t).cut d = {()} := by ext u; cases u; simp [Index.mem_cut,Index.single,h]
  rw [ht,Finset.sum_singleton,he]
  refine ⟨0,?_⟩
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hu
  refine .of_forall fun x => ?_
  change ‖(T.eval ord (P.row i v) - Expansion.weight (T.Z i) (-t) * T.eval ord (P.row (prev i) v)) x‖ ≤ _
  rw [P.row_read,P.row_read,T.peel ((Fin.zero_le _).trans_lt hi').ne',sub_self,Pi.zero_apply,norm_zero]
  exact (Real.exp_pos _).le
end Hilbert16.Flags.Layout.Model
end
end -- module Hilbert16.Flags.SideIntermediate
section -- module Hilbert16.Flags.SideRelease
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Model
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  (P : L.Model bg J) {i : Fin (n+1)}
public def cutRow (v N : ℕ) :=
  One.child P.γ (P.charge (Finset.Iic (L.child P.r))) P.action
    (fun k j x => Gevrey.sum (fun a => One.Cutoff.term P.action (P.columns Prod.snd k j) a x) N) v
variable [l.NeBot]
lemma side_row_eq (v N : ℕ) : (∑ a ∈ Finset.range N, (P.coefficient v a).root) =ᶠ[L.sideFilter bg J (L.child P.r)]
    P.cutRow v N := by
  let i := L.child P.r
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  filter_upwards [hi.background.filter_mono ((T.flank_le i 0).trans (T.zone_le (Fin.zero_le i) 0))] with x hx
  have ht := P.coefficient_sum T ord v N hx
  simp only [Finset.sum_apply,Moving.finiteRow,One.child,One.row,Pi.mul_apply,Pi.pow_apply] at ht
  simp only [Finset.sum_apply,cutRow,One.child,One.row,Pi.mul_apply,Pi.pow_apply]
  exact ht
lemma side_release_column (v u N : ℕ) (hu : u ≤ v) :
    Expansion.Estimate (L.sideFilter bg J (L.child P.r)) (height (L.child P.r))
      (P.smoothed v u - fun x => Gevrey.sum (fun a => One.Cutoff.term P.action (P.columns Prod.snd v u) a x) N)
      ((N:ℝ)*(L.coeff P.r (L.child P.r)/2)) := by
  let i := L.child P.r
  let b := L.coeff P.r i/2
  have hp : 0 < b := half_pos (L.coeff_pos P.dep)
  have hr := L.child_lt P.dep
  have ht := (P.E v).fixed P.rate (P.side_size le_rfl hr) ((P.side_shape le_rfl hr).mono fun _ h => h.1)
    (P.side_column_bound v u hu) N
  let C := 2*Gevrey.major (P.E v).C ((P.E v).K/(P.ρ/2)) N
  refine ⟨C,?_⟩
  filter_upwards [ht,L.side_faster bg P.dep le_rfl (P.background P.r).continuousOn hp] with w hw hb
  have he : Real.exp (b*height i w) ≤ P.size w := by
    rw [show L.coeff P.r (L.child P.r)-b = b by dsimp [i,b]; ring] at hb
    exact hb.1
  refine hw.trans ?_
  change C / P.size w ^ N ≤ Real.exp (C - (N:ℝ)*b*height i w)
  rw [Real.exp_sub,mul_assoc,Real.exp_nat_mul]
  exact div_le_div₀ (Real.exp_pos _).le (by linarith [Real.add_one_le_exp C]) (by positivity)
    (pow_le_pow_left₀ (Real.exp_pos _).le he N)
lemma side_power_order (u : ℕ) : ∃ d, Expansion.Estimate
    (L.sideFilter bg J (L.child P.r)) (height (L.child P.r)) (P.action^u) d := by
  induction u with
  | zero => exact ⟨0,0,.of_forall fun w => by simp⟩
  | succ u ih =>
    obtain ⟨d,h⟩ := ih
    rw [pow_succ]
    exact ⟨_,h.mul (P.side_action_order le_rfl (L.child_lt P.dep) (sub_one_lt _))⟩
theorem side_release (v : ℕ) (d : ℝ) : ∀ᶠ N : ℕ in atTop,
    Expansion.Estimate (L.sideFilter bg J (L.child P.r)) (height (L.child P.r))
      (P.row (L.child P.r) v - ∑ a ∈ Finset.range N, (P.coefficient v a).root) d := by
  let i := L.child P.r
  let Q := P.action
  let W := Expansion.weight (P.charge (Finset.Iic i)) (-((v:ℝ)*P.γ))
  let R := fun N u => P.smoothed v u -
    fun x => Gevrey.sum (fun a => One.Cutoff.term Q (P.columns Prod.snd v u) a x) N
  let k := L.sideFilter bg J i
  have hs : Tendsto (fun N : ℕ => (N:ℝ)*(L.coeff P.r i/2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos (L.coeff_pos P.dep))
  have he : ∀ᶠ N : ℕ in atTop, ∀ u ∈ Finset.range (v+1), Expansion.Estimate k (height i) (W * Q^u * R N u) d := by
    refine (eventually_all_finset _).mpr fun u hu => ?_
    obtain ⟨s,hh⟩ := P.side_power_order u
    have hg := (P.side_charge_order i v (sub_one_lt _)).mul hh
    filter_upwards [hs.eventually_ge_atTop (d-((v:ℝ)*P.γ*P.c i-1+s))] with N hN
    exact (hg.mul (P.side_release_column v u N (Nat.le_of_lt_succ (Finset.mem_range.mp hu)))).weaken
      ((L.side_large bg J i le_rfl).eventually_ge_atTop 0) (by linarith)
  filter_upwards [he] with N ht
  have h : Expansion.Estimate k (height i) (P.row i v - P.cutRow v N) d := by
    dsimp only [row,cutRow,One.child,One.row]
    rw [← mul_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
    simp_rw [← mul_sub,← mul_assoc]
    exact Expansion.Estimate.sum ht
  exact h.mono ((P.side_row_eq v N).mono fun x hx => by simp only [Pi.sub_apply,hx,i,le_refl])
end Hilbert16.Flags.Layout.Model
end
end -- module Hilbert16.Flags.SideRelease
section -- module Hilbert16.Flags.SideCollect
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α I : Type} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  {i : Fin (n+1)} {h : q+1 ≤ n+1} {D : I → Tree n Y (q+1)} {F : Point n Y → ℂ}
lemma sideTail_collect (Q : Tree.Local D) (hl : ∀ t, (D t).Legal J) {d : ℝ} {s : Finset I}
    (hs : Q.index d ⊆ s) :
    sideTail i (Q.collect F) d = F - ∑ t ∈ s,(D t).root + ∑ t ∈ s,sideTail i (D t) d := by
  have he (x : ℝ) (hx : x ∈ Q.parents.cut d) :
      sidePiece i (Q.collect F) x = ∑ t ∈ s,sidePiece i (D t) x := by
    change Expansion.weight (coord i) (-x) * (Q.children x).root = _
    rw [Q.children_root x s ((Q.mono_index (Support.mem_cut.mp hx).2).trans hs)
      (fun j => (hl j).unroll.1 x),Finset.mul_sum]
    rfl
  unfold sideTail
  rw [Finset.sum_sub_distrib,sub_add_sub_cancel]
  change F - ∑ x ∈ Q.parents.cut d, sidePiece i (Q.collect F) x = _
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  symm
  refine Finset.sum_subset (Q.cut_subset t d) fun x hx hn => ?_
  have hu : x ∉ (D t).support.set := fun ht => hn (Support.mem_cut.mpr ⟨ht,(Support.mem_cut.mp hx).2⟩)
  rw [sidePiece,(hl t).unroll.1 _ hu,Tree.zero_root,mul_zero]
theorem SideFit.collect (Q : Tree.Local D) (hl : ∀ t, (D t).Legal J) (hh : ∀ t, L.SideFit bg J (D t) i)
    (hp : ∀ d, ∃ s, Q.index d ⊆ s ∧ Expansion.Estimate (L.sideFilter bg J i) (height i)
      (F - ∑ u ∈ s,(D u).root) d) : L.SideFit bg J (Q.collect F) i := by
  refine SideFit.make fun d => ?_
  obtain ⟨s,hs,hp⟩ := hp d
  rw [sideTail_collect Q hl hs]
  exact hp.add (Expansion.Estimate.sum fun u _ => (hh u).transition d)
theorem SideTree.collect (Q : Tree.Local D) (hl : ∀ t, (D t).Legal J) (hh : ∀ t, L.SideTree bg J (D t) h)
    (hp : ∀ K ⊆ J, IsCompact K → ∀ d, ∃ s, Q.index d ⊆ s ∧
      Expansion.Estimate (L.sideFilter bg K (top h)) (height (top h)) (F - ∑ u ∈ s,(D u).root) d) :
    L.SideTree bg J (Q.collect F) h :=
  ⟨fun K hk hc => SideFit.collect Q (fun u => (hl u).restrict hk) (fun u => (hh u).1 _ hk hc) (hp K hk hc),
    fun t => SideTree.sum _ (fun u _ => (hl u).unroll.2 t) (fun u _ => (hh u).2 t)⟩
namespace Model
variable [l.NeBot] (P : L.Model bg J)
theorem side_coefficient (v k : ℕ) : L.SideTree bg J (P.coefficient v k) (L.child P.r).isLt :=
  SideTree.generated _ _ _ _ fun _ hy u => analytic_rowFn _ _ _ P.rate (P.affine _ hy)
    (fun i => P.background i _ hy) (P.analytic _ _ (Nat.le_of_lt_succ u.isLt) _ _ hy)
theorem side_released (v : ℕ) : L.SideTree bg J (P.released v) (L.child P.r).isLt := by
  let t := P.locally_finite v
  refine SideTree.collect t (P.coefficient_legal v) (P.side_coefficient v) fun K hk _ d => ?_
  have ht : ∀ᶠ N : ℕ in atTop, t.index d ⊆ Finset.range N :=
    (eventually_all_finset _).mpr fun k _ => (eventually_gt_atTop k).mono fun _ h => Finset.mem_range.mpr h
  obtain ⟨N,hN,C,hC⟩ := (ht.and (P.side_release v d)).exists
  exact ⟨Finset.range N,hN,C,hC.filter_mono (L.side_mono bg J _ hk)⟩
end Model
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideCollect
section -- module Hilbert16.Flags.SideFamily
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
namespace Model
variable (P : L.Model bg J)
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [l.NeBot] {i : Fin (n+1)}
public def BuildsSide (v : ℕ) (i : Fin (n+1)) (F : Point n Y → ℂ) : Prop :=
  ∃ D : Tree n Y (i.val+1), P.Checked v F D i.isLt ∧ L.SideTree bg J D i.isLt
omit [IsScalarTower ℝ ℂ Y] [l.NeBot] in
lemma lower_side {v F} (hi : i ≠ 0) (hc : P.BuildsSide v (prev i) F) :
    ∃ D : Tree n Y i.val, P.Checked v F D i.isLt.le ∧ L.SideTree bg J D i.isLt.le := by
  have ht : (prev i).val+1 = i.val := by have h : i.val ≠ 0 := fun h => hi (Fin.ext h); unfold prev; simp only; omega
  have h : ∀ q (hq : q ≤ n+1), (prev i).val+1 = q → ∃ D : Tree n Y q, P.Checked v F D hq ∧ L.SideTree bg J D hq := by
    rintro q hq rfl
    exact hc
  exact h _ _ ht
lemma checked_side_row (v : ℕ) (hi : L.child P.r ≤ i) (hr : i < P.r) : P.BuildsSide v i (P.row i v) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl | hi
    · exact ⟨_,P.checked_released v,P.side_released v⟩
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    have hp := prev_lt hz
    obtain ⟨D,hd,hs⟩ := P.lower_side hz (ih _ hp (le_prev hi) (hp.trans hr))
    exact ⟨_,P.checked_row_nodes v hi hr D hd,SideTree.index _ (fun _ hk _ => (P.side_peel hr hi v D hd.eq).mono hk)
      (fun _ => hs)⟩
lemma checked_side (hi : P.r ≤ i) : P.BuildsSide 0 i P.value := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · have hl := L.child_lt P.dep
      have hz := ((Fin.zero_le _).trans_lt hl).ne'
      choose D hd hs using (fun v => P.lower_side hz (P.checked_side_row v (le_prev hl) (prev_lt hz)))
      exact ⟨_,P.checked_rate_nodes D hd,
        SideTree.index _ (fun K hk hc => (P.restrict hk).side_actions hc D (fun v => (hd v).eq)) hs⟩
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    obtain ⟨D,hd,hs⟩ := P.lower_side hz (ih _ (prev_lt hz) (le_prev hi))
    exact ⟨_,P.checked_above_nodes hi D hd,
      SideTree.index _ (fun _ hk _ => (SideFit.single_zero D hd.eq (P.side_value hi.le)).mono hk) (fun _ => hs)⟩
theorem side_family : ∃ D, L.Family bg J D ∧ D.root = P.value ∧ D.centerValue = P.base ∧
    L.SideTree bg J D le_rfl := by
  obtain ⟨D,hd,hs⟩ := P.checked_side (Fin.le_last P.r)
  have hc := hd.center rfl
  refine ⟨D,⟨⟨hd.legal,P.safe.mono fun _ h => hd.fits _ h⟩,hc.clean,P.safe.mono (fun _ h => hc.concentrates _ h),
    P.safe.mono (fun _ h => hd.joint _ h),?_⟩,hd.eq,hc.center,hs⟩
  rw [hd.eq]
  exact P.safe.mono fun _ h => P.outer h
end Model
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideFamily
section -- module Hilbert16.Flags.SideIncrement
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  {i : Fin (n+1)} {h : q+1 ≤ n+1} {D : Tree n Y (q+1)} {E : Tree n Y q}
lemma SideFit.lift (he : Expansion.Subexponential (L.sideFilter bg J (top h)) (height (top h)) E.root) :
    L.SideFit bg J E.lift (top h) := by
  refine make fun d => ?_
  have heq : sideTail (top h) E.lift d =ᶠ[L.sideFilter bg J (top h)] if 0 ≤ d then 0 else E.root := by
    refine ⟨0,?_⟩
    filter_upwards [] with A β m _ B U p T ord K hi
    have hh := T.sideTail_eq L (D := E.lift) ord h d
    rw [Moving.sideError,T.partial_lift] at hh
    refine .of_forall fun x => ?_
    split
    · rename_i h'
      rw [if_pos h',show E.lift.root=E.root from rfl,sub_self] at hh
      exact congrFun hh x
    rename_i h'
    rw [if_neg h',sub_zero] at hh
    exact congrFun hh x
  have ht : Expansion.Estimate (L.sideFilter bg J (top h)) (height (top h)) (if 0 ≤ d then 0 else E.root) d := by
    split
    · exact ⟨0,.of_forall fun _ => by simp [Real.exp_nonneg]⟩
    exact .of_subexponential he (lt_of_not_ge ‹_›)
  exact ht.mono (heq.mono fun _ e => (congrArg norm e).le)
lemma SideFit.center (hd : L.SideFit bg J D i) (hl : D.Legal J) :
    Expansion.Subexponential (L.sideFilter bg J i) (height i) (D.next 0).root := by
  intro c hc
  by_cases h : 0 ∈ D.support.set
  · have he : sidePiece i D 0 = (D.next 0).root := by ext w; simp [sidePiece,Expansion.weight]
    rw [← he]
    exact hd.order 0 h (-c) (neg_lt_zero.mpr hc)
  rw [hl.unroll.1 0 h,Tree.zero_root]
  exact ⟨0,.of_forall fun _ => by simp [Real.exp_nonneg]⟩
lemma SideFit.increment (hd : L.SideFit bg J D (top h)) (hl : D.Legal J) :
    L.SideFit bg J D.increment (top h) := by
  refine make fun d => ?_
  have ht := (hd.transition d).sub ((SideFit.lift (hd.center hl)).transition d)
  apply ht.mono
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  have he : T.eval ord (sideTail (top h) D.increment d) =
      T.eval ord (sideTail (top h) D d) - T.eval ord (sideTail (top h) (D.next 0).lift d) := by
    simp only [T.sideTail_eq,Moving.sideError,T.partial_increment hl]
    change T.eval ord D.root - T.eval ord (D.next 0).root - _ = T.eval ord D.root - _ - (T.eval ord (D.next 0).root - _)
    abel
  exact .of_forall fun x => (congrArg norm (congrFun he x)).le
lemma SideFit.gap (hd : L.SideFit bg J D i) {a b : ℝ} (ha : a ∈ lowerBounds D.support.set) (hb : b < a) :
    Expansion.Estimate (L.sideFilter bg J i) (height i) D.root b := by
  have he : D.support.cut b = ∅ := by
    ext t
    simp only [Support.mem_cut,Finset.notMem_empty,iff_false]
    exact fun h => hb.not_ge ((ha h.1).trans h.2)
  simpa only [he,Finset.sum_empty,sub_zero] using hd.transition b
lemma SideTree.lift (hd : L.SideTree bg J E ((Nat.le_succ _).trans h))
    (he : ∀ K ⊆ J, IsCompact K → Expansion.Subexponential (L.sideFilter bg K (top h)) (height (top h)) E.root) :
    L.SideTree bg J E.lift h := by
  refine ⟨fun K hk hc => SideFit.lift (he K hk hc),fun t => ?_⟩
  simp only [Tree.lift,Tree.next]
  split <;> first | exact hd | exact SideTree.zero _ _ _ _
lemma SideTree.increment (hd : L.SideTree bg J D h) (hl : D.Legal J) :
    L.SideTree bg J D.increment h := by
  refine ⟨fun K hk hc => (hd.1 K hk hc).increment (hl.restrict hk),fun t => ?_⟩
  simp only [Tree.increment,Tree.next]
  split <;> first | exact hd.2 t | exact SideTree.zero _ _ _ _
lemma SideTree.mixed {I : Type} {D : I → Tree n Y (q+1)}
    (hd : ∀ j, L.SideTree bg J (D j) h) (hl : ∀ j, (D j).Legal J)
    (he : L.SideTree bg J E ((Nat.le_succ _).trans h)) (hv : E.Legal J)
    (hb : ∀ K ⊆ J, IsCompact K → Expansion.Subexponential (L.sideFilter bg K (top h)) (height (top h)) E.root)
    (w : List I) : L.SideTree bg J (Tree.mixed D E w) h := by
  induction w with
  | nil => exact he.lift hb
  | cons i w ih => exact ((hd i).increment (hl i)).product ih (hl i).increment (Tree.legal_mixed _ hl hv w)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideIncrement
section -- module Hilbert16.Flags.SideFeed
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type} {Y I : Type} {l : Filter α} {f : Frame α} {n q : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] (bg : Fin (n+1) → Y → ℂ) (J : Set Y)
  (S : Set (I → ℂ))
public def SideFeed : {q : ℕ} → (I → Tree n Y q) → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => (∀ K ⊆ J, IsCompact K → ∃ V ⊆ S, IsCompact V ∧
      ∀ᶠ w in L.sideFilter bg K (top h), Tree.feed (Tree.centers D) w ∈ V) ∧
    SideFeed (Tree.centers D) ((Nat.le_succ _).trans h)
variable {L bg J S} {D : I → Tree n Y q} {h : q ≤ n+1}
lemma side_feed_child {D : I → Tree n Y (q+1)} {h : q+1 ≤ n+1} {K : Set Y} (hk : K ⊆ J) (hc : IsCompact K)
    (hcD : ∀ i,(D i).Clean) (hl : ∀ i, (D i).Legal J) (hd : ∀ᶠ A in atTop, ∀ i, L.ConcentratesAll A bg J (D i) h)
    (ht : MapsTo (Tree.tipFeed D) J S) (hs : IsOpen S) :
    ∃ V ⊆ S, IsCompact V ∧ ∀ᶠ w in L.sideFilter bg K (top h), Tree.feed (Tree.centers D) w ∈ V := by
  let a := Tree.tipFeed D
  have ha : ContinuousOn a K := (Tree.analytic_tipFeed D hl).continuousOn.mono hk
  obtain ⟨V,hV,hK,hv⟩ := exists_compact_between (hc.image_of_continuousOn ha) hs
    (image_subset_iff.mpr fun _ hy => ht (hk hy))
  refine ⟨V,hv,hV,?_⟩
  cases q with
  | zero =>
    filter_upwards [L.side_mem bg K (top h)] with w hw
    rw [Tree.feed_tip (Tree.centers D) (fun i => (hcD i).2)]
    exact interior_subset (hK (mem_image_of_mem _ hw))
  | succ q =>
    refine ⟨0,?_⟩
    filter_upwards [hd] with A hd β m _ B U p T ord W hi
    let j := top h
    have hj : j ≠ 0 := by intro e; have hv := congrArg Fin.val e; simp [j,top] at hv
    have hW := (hi.band.higher (Fin.zero_le j)).mem.filter_mono (T.flank_le j 0)
    refine eventually_compact hi.band.compact hW fun k hk' y hy ho => ?_
    have hp := hk'.trans ((T.flank_rim hj 0).trans (T.rim_annulus j 0))
    have he : Tendsto (fun x => Tree.feed (Tree.centers D) (T.point ord x)) k (𝓝 (Tree.tipFeed D y)) := by
      rw [Tree.center_feed]
      exact tendsto_pi_nhds.mpr fun i => (hd i T (hi.mono hk)).2.1 hp y hy ho
    exact he.eventually (mem_interior_iff_mem_nhds.mp (hK (mem_image_of_mem _ (hi.subset hy))))
theorem side_feed (hcD : ∀ i,(D i).Clean) (hl : ∀ i, (D i).Legal J) (hd : ∀ᶠ A in atTop, ∀ i, L.ConcentratesAll A bg J (D i) h)
    (ht : MapsTo (Tree.tipFeed D) J S) (hs : IsOpen S) : L.SideFeed bg J S D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk hc => side_feed_child hk hc hcD hl hd ht hs,
      ih (fun i => (hcD i).2) (fun i => (hl i).unroll.2 0) ?_ ht⟩
    filter_upwards [hd] with A hd i β m _ B U p T ord K hi
    exact (hd i T hi).2
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideFeed
section -- module Hilbert16.Flags.SideOperation
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated TrialSegment
variable {α : Type} {Y I : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] [DecidableEq I] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  {S : Set (I → ℂ)} {D : I → Tree n Y q} {h : q ≤ n+1} {F : (I → ℂ) → ℂ}
theorem SideTree.operation (hl : ∀ i, (D i).Legal J) (hd : ∀ i, (D i).Clean) (hf : ∀ i, L.SideTree bg J (D i) h)
    (ht : MapsTo (Tree.tipFeed D) J S) (hc : L.SideFeed bg J S D h) (hF : AnalyticOnNhd ℂ F S) :
    L.SideTree bg J (Tree.operation D hd F) h := by
  induction q generalizing F with
  | zero => trivial
  | succ q ih =>
    let D₀ := Tree.centers D
    have hl₀ (j) : (D₀ j).Legal J := (hl j).unroll.2 0
    have hd₀ (j) : (D₀ j).Clean := (hd j).2
    have hf₀ (j) : L.SideTree bg J (D₀ j) ((Nat.le_succ _).trans h) := (hf j).2 0
    let H := fun w => Tree.operation D₀ hd₀ (divided F w)
    let Q := Tree.terms D H
    have hQ : Tree.Local Q := Tree.local_terms D H hd
    have hv (w) : (H w).Legal J := Tree.legal_operation D₀ hd₀ _ hl₀ ht (analytic_divided hF w)
    let i := top h
    have hh (w) : L.SideTree bg J (Q w) h := by
      refine SideTree.mixed hf hl (ih hl₀ hd₀ hf₀ ht hc.2 (analytic_divided hF w)) (hv w) ?_ w
      intro K hk hK
      obtain ⟨M,hM,hm,hu⟩ := hc.1 K hk hK
      obtain ⟨C,hC⟩ := hm.exists_bound_of_continuousOn ((analytic_divided hF w).continuousOn.mono hM)
      rw [Tree.operation_root]
      exact .bounded (hu.mono fun _ h => hC _ h) ((L.side_large bg K i le_rfl).eventually_ge_atTop 0)
    change L.SideTree bg J (hQ.collect (F ∘ Tree.feed D)) h
    refine SideTree.collect hQ (fun w => Tree.legal_mixed _ hl (hv w) w) hh ?_
    intro K hk hK d
    obtain ⟨a,ha,hgap⟩ := Tree.exists_gap D hd
    obtain ⟨N,hN⟩ := exists_nat_gt (d / (a/2/2))
    have hN' : d < N * (a/2/2) := (div_lt_iff₀ (by positivity)).mp hN
    refine ⟨short I N,?_,?_⟩
    · intro w hw
      obtain ⟨t,ht,hd⟩ := (hQ.mem_index d w).mp hw
      exact Tree.terms_short D H hgap ha (hN'.trans_le (by gcongr; linarith)) ht hd
    let b := Tree.feed D₀
    let z := fun x j => (D j).increment.root x
    let g := L.sideFilter bg K i
    obtain ⟨V,hv,hc',hb⟩ := hc.1 K hk hK
    have hv' : Tendsto (height i) g atTop := L.side_large bg K i le_rfl
    have hz (j) : Expansion.Estimate g (height i) (fun x => z x j) (a/2) :=
      (((hf j).increment (hl j)).1 K hk hK).gap (hgap j) (half_lt_self ha)
    have hs := taylor_estimate (b := b) (z := z) hv' hc' (hF.mono hv) hb (half_pos ha) hz hN'
    have he₀ (x) : b x + z x = Tree.feed D x := by
      ext j
      exact add_sub_cancel _ _
    have he₁ (x) : taylor F (b x) (z x) N = (∑ w ∈ short I N, (Q w).root) x := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Q,Tree.terms,Tree.mixed_root,H,Tree.operation_root,comp_apply]
      rfl
    simp only [he₀,he₁] at hs
    exact hs
theorem SideTree.apply [NormedSpace ℝ Y] {D : I → Tree n Y (n+1)}
    (hd : ∀ i, L.Family bg J (D i)) (hs : ∀ i, L.SideTree bg J (D i) le_rfl)
    (hf : ∀ y ∈ J, AnalyticAt ℂ F (Tree.tipFeed D y)) :
    L.SideTree bg J (Tree.operation D (fun i => (hd i).clean) F) le_rfl := by
  let S := {u | AnalyticAt ℂ F u}
  have ht : MapsTo (Tree.tipFeed D) J S := hf
  have hl := fun i => (hd i).tree.legal
  exact operation hl _ hs ht
    (side_feed (fun i => (hd i).clean) hl (eventually_all.mpr fun i => (hd i).concentrates) ht (isOpen_analyticAt ℂ F)) (fun _ h => h)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideOperation
section -- module Hilbert16.Flags.SideMap
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {bg : Fin (n+1) → Y → ℂ} {J : Set X} {K : Set Y} {i : Fin (n+1)} {g : X → Y}
lemma sideTail_mapOrd (D : Tree n Y (q+1)) (d : ℝ) :
    sideTail i (Tree.mapOrd g D) d = sideTail i D d ∘ Prod.map id g := by
  cases D
  funext x
  simp only [sideTail,Tree.mapOrd,Tree.support,Tree.next,sidePiece,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,
    Tree.mapOrd_root,Function.comp_apply]
  rfl
variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma side_pull (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J K) :
    Tendsto (Prod.map id g) (L.sideFilter (fun i => bg i ∘ g) J i) (L.sideFilter bg K i) := by
  rintro s ⟨k,hs⟩
  refine ⟨k,?_⟩
  filter_upwards [hs] with A ha β m _ B U p T ord W hi
  exact ha T (hi.compose hg hm)
lemma SideFit.mapOrd {D : Tree n Y (q+1)} (hd : L.SideFit bg K D i)
    (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J K) : L.SideFit (fun i => bg i ∘ g) J (Tree.mapOrd g D) i := by
  refine make fun d => ?_
  rw [sideTail_mapOrd]
  obtain ⟨C,hC⟩ := hd.transition d
  exact ⟨C,(side_pull hg hm).eventually hC⟩
theorem SideTree.mapOrd {D : Tree n Y q} {h : q ≤ n+1} (hd : L.SideTree bg K D h)
    (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J K) :
    L.SideTree (fun i => bg i ∘ g) J (Tree.mapOrd g D) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨fun U hu hc => ?_,fun t => ih t (hd.2 t)⟩
    exact (hd.1 _ (image_subset_iff.mpr fun _ hx => hm (hu hx))
      (hc.image_of_continuousOn (hg.continuousOn.mono hu))).mapOrd (hg.mono hu) (mapsTo_image _ _)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideMap
section -- module Hilbert16.Flags.SideAverage
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer CompactJet
variable {α : Type} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X] {S : Set X} {J K : Set Y}
  {bg : Fin (n+1) → Y → ℂ} {D : Tree n (Y × X) q} {h : q ≤ n+1}
namespace Moving
lemma flank_packaged [m.NeBot] (T : L.Moving m A B U p) {ord : β × ℂ → Y} {h : q+1 ≤ n+1}
    (hl : D.Legal (K ×ˢ S)) (ho : T.OnBand ord K 0)
    (hv : (T.wide S).JointRows (pairOrd ord) D ((Nat.le_succ _).trans h)) :
    ∀ᶠ x in T.flank (top h) 0, ∀ t : S, T.packaged S ord D.root x t = (T.wide S).eval (pairOrd ord) D.root (pack x t.val) := by
  cases D with
  | pair f =>
    filter_upwards [(ho.higher (Fin.zero_le _)).mem.filter_mono (T.flank_le _ _)] with x hx t
    exact CompactJet.apply S (fun u hu => (hl (Tree.sign (T.point ord x)) (ord x,u) ⟨hx,hu⟩).continuousAt) t
  | step V I H => exact (T.packaged_joint hv.1).filter_mono ((T.flank_rim_all (top h) 0).trans (T.rim_annulus _ _))
end Moving
variable [CompactSpace S] [Nonempty S] (M : C(S,ℂ) →L[ℂ] ℂ)
theorem SideTree.average (hl : D.Legal (J ×ˢ S)) (hd : L.SideTree (fun i => bg i ∘ Prod.fst) (J ×ˢ S) D h)
    (hv : ∀ᶠ A in atTop, L.JointAll A (fun i => bg i ∘ Prod.fst) (J ×ˢ S) D h) :
    L.SideTree bg J (Tree.average M D) h := by
  have hs : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have : (𝓟 S).NeBot := principal_neBot_iff.mpr (nonempty_subtype.mp inferInstance)
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨fun K hk hc => SideFit.make fun d => ?_,fun t => ih t (hl.2 t) (hd.2 t) ?_⟩
    swap
    · filter_upwards [hv] with A hv β m _ B U p T ord W hi
      exact (hv T hi).2 t
    let i := top h
    obtain ⟨C,k,hC⟩ := (hd.1 (K ×ˢ S) (Set.prod_mono hk Subset.rfl) (hc.prod hs)).transition d
    refine ⟨‖M‖+C,k,?_⟩
    filter_upwards [hC,hv] with A hC hv β m _ B U p T ord W hi
    have hw := (hi.mono hk).wide S hs
    have hj := hv _ hw
    have he := hC _ (hi.wide S hs)
    change ∀ᶠ x in (T.wide S).flank i k,
      ‖(T.wide S).eval (Moving.pairOrd ord) (sideTail (top h) (.step V I H) d) x‖ ≤ Real.exp (C-d*(T.wide S).re i x) at he
    rw [Moving.sideTail_eq] at he
    have hr := (T.packaged_joint hj.1).filter_mono (T.flank_annulus i 0)
    have ht := (eventually_all_finset (I.cut d)).mpr fun j _ =>
      T.flank_packaged (h := h) ((hl.2 j).restrict hw.subset) hi.band (hj.2 j)
    change ∀ᶠ x in T.flank i k,
      ‖T.eval ord (sideTail (top h) (Tree.average M (.step V I H)) d) x‖ ≤ Real.exp (‖M‖+C-d*T.re i x)
    rw [Moving.sideTail_eq]
    have hk' := T.flank_later i (Nat.zero_le k)
    filter_upwards [hr.filter_mono hk',ht.filter_mono hk',T.wide_flank S he] with x hr ht hC
    obtain ⟨v,hv,ht⟩ := T.averaged_cutoff M (i := i) (V := V) hr ht
    change ‖T.eval ord (Tree.meanRow M V) x-T.partialSum ord i (I.cut d) (fun j => Tree.average M (H j)) x‖ ≤ _
    rw [hv,add_sub_assoc,Real.exp_add]
    exact mean_norm M (Real.exp_pos _).le fun t => by rw [ht]; exact hC _ t.property
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SideAverage
section -- module Hilbert16.Flags.ActiveBand
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {δ ε : ℝ}
public def active (i : Fin (n+1)) (δ : ℝ) (x : β) :=
  {z ∈ T.zone i x | ∀ j, i < j → z ∉ T.core j δ x}
@[simp] lemma active_last (δ) : T.active (Fin.last n) δ = T.zone (Fin.last n) := by
  ext x z
  exact ⟨And.left,fun hz => ⟨hz,fun _ hj => ((Fin.le_last _).not_gt hj).elim⟩⟩
lemma active_zone (i δ k) : T.points k (T.active i δ) ≤ T.points k (T.zone i) :=
  T.points_le le_rfl ((T.here _ _).mono fun _ h => h.1.1)
lemma active_mono (i k) (he : ε ∈ Ioc (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) 1) (h : ε ≤ δ) :
    T.points k (T.active i ε) ≤ T.points k (T.active i δ) :=
  T.points_le le_rfl ((T.here _ _).mono fun x hx =>
    ⟨hx.1.1,fun j hj hz => hx.1.2 j hj ((T.D x.1).core_antitone hd he h hz)⟩)
lemma outside_higher (x : β × ℂ) (h : i ≤ j) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hz : x.2 ∉ T.core i δ x.1) : x.2 ∉ T.core j δ x.1 := by
  rcases h.eq_or_lt with rfl|h
  · exact hz
  intro hj
  exact hz ((T.D x.1).core_antitone ⟨one_pos,le_rfl⟩ hd hd.2
    ((T.D x.1).core_nested h ((T.D x.1).core_sector _ hd hj)))
lemma fringe_active (i k) (hd : δ ∈ Ioc (0:ℝ) 1) :
    T.points k (T.fringe i δ) ≤ T.points k (T.active (prev i) δ) := by
  refine T.points_le le_rfl ((T.here _ _).mono fun x hx => ⟨hx.1.1,fun j hj => T.outside_higher x ?_ hd hx.1.2⟩)
  change i.val-1 < j.val at hj
  omega
lemma active_fringe (hi : i ≠ 0) (δ k) : T.points k (T.active (prev i) δ) ≤ T.points k (T.fringe i δ) :=
  T.points_le le_rfl ((T.here _ _).mono fun _ hx => ⟨hx.1.1,hx.1.2 _ (prev_lt hi)⟩)
lemma active_annulus (i k) (hd : δ ∈ Ioc (0:ℝ) 1) :
    T.points k (T.active i δ) ≤ T.points k (T.annulus i) := by
  by_cases h : i = Fin.last n
  · simp [h]
  have hp : i.val < n := by have hh := (Fin.le_last i).lt_of_ne h; exact hh
  let j : Fin (n+1) := ⟨i.val+1,by omega⟩
  have hj : j ≠ 0 := by intro he; have hv := congrArg Fin.val he; simp [j] at hv
  exact (T.active_fringe hj δ k).trans ((T.fringe_rim j k hd).trans (T.rim_annulus j k))
lemma flank_active (i k) (hd : δ ∈ Ioc (0:ℝ) 1) : T.flank i k ≤ T.points k (T.active i δ) := by
  have hl := T.flank_le i k
  refine le_inf (hl.trans inf_le_left) (le_principal_iff.mpr ?_)
  filter_upwards [(T.here _ _).filter_mono hl,T.flank_out i k hd] with x hx he
  exact ⟨⟨hx.1,fun j hj => T.outside_higher x hj.le hd he⟩,hx.2⟩
lemma flank_child_active [m.NeBot] (i k) (hd : δ ∈ Ioc (0:ℝ) 1) :
    T.flank i k ≤ T.points k (T.active (prev i) δ) := by
  refine le_trans ?_ (T.fringe_active i k hd)
  have hl := (T.flank_le i k).trans (T.zone_le (show prev i ≤ i from Nat.sub_le _ _) k)
  refine le_inf (hl.trans inf_le_left) (le_principal_iff.mpr ?_)
  filter_upwards [(T.here _ _).filter_mono hl,T.flank_out i k hd] with x hx he
  exact ⟨⟨hx.1,he⟩,hx.2⟩
lemma collar_active_of [m.NeBot] (hj : j ≤ i) (hi : i.val ≤ j.val+1) (k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (he : ε ∈ Ioc (0:ℝ) (δ/2)) : T.points k (T.collar i ε) ≤ T.points k (T.active j δ) := by
  have ht := (T.collar_zone i k ⟨he.1,by linarith [he.2,hd.2]⟩).trans (T.zone_le hj k)
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _,(T.here _ _).filter_mono ht] with x hx hu
  exact ⟨hu.1,fun a ha => (T.D x.1).collar_outside (by omega) hd he.2 hx.1⟩
lemma collar_active [m.NeBot] (i k) (hd : δ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), T.points k (T.collar i ε) ≤ T.points k (T.active i δ) :=
  (TestPath.small_parameters (half_pos hd.1)).mono fun _ he => T.collar_active_of le_rfl (by omega) k hd he
lemma collar_child_active [m.NeBot] (i k) (hd : δ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), T.points k (T.collar i ε) ≤ T.points k (T.active (prev i) δ) :=
  (TestPath.small_parameters (half_pos hd.1)).mono fun _ he =>
    T.collar_active_of (show prev i ≤ i from Nat.sub_le _ _) (by change i.val ≤ i.val-1+1; omega) k hd he
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.ActiveBand
section -- module Hilbert16.Flags.ActiveRows
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Gluing CauchyGreen
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i : Fin (n+1)} {δ : ℝ} {G F : β × ℂ → ℂ} {k : ℕ}
public structure ActiveRow (i : Fin (n+1)) (δ : ℝ) (G : β × ℂ → ℂ) : Prop where
  pole : T.PoleRegular i 0 (T.active i δ) G
  outer : i = Fin.last n → T.Growth i 0 (T.active i δ) G
public def NearRow (i : Fin (n+1)) (G : β × ℂ → ℂ) := ∀ᶠ δ in 𝓝[>] (0:ℝ), T.ActiveRow i δ G
variable {T}
lemma RowRegular.near (h : T.RowRegular i G) : T.NearRow i G := by
  filter_upwards [TestPath.small_parameters one_pos] with δ hd
  exact ⟨h.pole.restrict (T.active_annulus i 0 hd),fun hi => (h.outer hi).restrict (T.active_annulus i 0 hd)⟩
lemma NearRow.whole (h : T.NearRow (Fin.last n) G) : T.Regular (Fin.last n) 0 (T.zone (Fin.last n)) G := by
  obtain ⟨δ,hδ⟩ := h.exists
  rw [← T.active_last δ]
  exact ⟨hδ.pole.smooth,hδ.outer rfl,hδ.pole.costs⟩
lemma NearRow.delay (h : T.NearRow i G) (d : ℕ) : (T.delay d).NearRow i G := by
  filter_upwards [h] with δ h
  have hh := T.delay_le d 0 (T.active i δ)
  refine ⟨⟨h.pole.smooth.filter_mono hh,?_,?_⟩,fun hi => ?_⟩
  · obtain ⟨N,H,hH,K,hK,hg⟩ := h.pole.growth
    exact ⟨N,H,hH,K,hK,hg.filter_mono hh⟩
  · obtain ⟨ε,he,r,hr,hg⟩ := h.pole.costs
    exact ⟨ε,he,r,hr,hg.filter_mono hh⟩
  obtain ⟨H,hH,K,hK,hg⟩ := h.outer hi
  exact ⟨H,hH,K,hK,hg.filter_mono hh⟩
lemma NearRow.zero : T.NearRow i 0 := RowRegular.zero.near
variable [m.NeBot]
lemma Costs.active_mul (hd : δ ∈ Ioc (0:ℝ) 1) (hg : T.Costs i k (T.active i δ) G) (hf : T.PoleGrowth i k (T.active i δ) F) :
    T.Costs i k (T.active i δ) (F*G) := by
  obtain ⟨ε,he,r,hr,hg⟩ := hg
  obtain ⟨N,C,hc,K,hk,hf⟩ := hf
  have hq : 0 < r/4 := by positivity
  refine ⟨ε,he,r/2,half_pos hr,?_⟩
  filter_upwards [hg,hf,T.cost i k _ he hq (add_nonneg hc hk),(T.height_cost i k N he hq).filter_mono (T.active_annulus _ _ hd),
    (T.val_large i k _).eventually_ge_atTop 0] with x hg hf ht hh hv
  rcases hg with hz | ⟨W,hW,hg⟩
  · exact .inl (by simp [hz])
  obtain ⟨_,hz,_,ht⟩ := ht W hW
  have hu := spend_height (norm_nonneg _) (hh W hW) hf
  refine .inr ⟨W,hW,?_⟩
  rw [Pi.mul_apply,norm_mul]
  refine (mul_le_mul hu hg (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,re]
  linarith [mul_nonneg hk hz,mul_nonneg (add_nonneg hc hk) hv]
lemma ActiveRow.add (hg : T.ActiveRow i δ G) (hf : T.ActiveRow i δ F) : T.ActiveRow i δ (G+F) := by
  refine ⟨⟨?_,hg.pole.growth.add hf.pole.growth (T.active_zone i δ 0),(hg.pole.costs.add hf.pole.costs).congr ?_⟩,?_⟩
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf using hg.add hf
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf
    exact (dbar_add (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)).symm
  exact fun hi => (hg.outer hi).add (hf.outer hi) (((T.re_large _ _).eventually_ge_atTop 0).filter_mono (T.active_zone _ _ _))
lemma ActiveRow.mul (hd : δ ∈ Ioc (0:ℝ) 1) (hg : T.ActiveRow i δ G) (hf : T.ActiveRow i δ F) : T.ActiveRow i δ (G*F) := by
  refine ⟨⟨?_,hg.pole.growth.mul hf.pole.growth,
    ((hf.pole.costs.active_mul hd hg.pole.growth).add (hg.pole.costs.active_mul hd hf.pole.growth)).congr ?_⟩,?_⟩
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf using hg.mul hf
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf
    exact (dbar_mul (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)).symm
  exact fun hi => (hf.outer hi).mul (hg.outer hi)
lemma NearRow.add (hg : T.NearRow i G) (hf : T.NearRow i F) : T.NearRow i (G+F) :=
  (hg.and hf).mono fun _ h => h.1.add h.2
lemma NearRow.mul (hg : T.NearRow i G) (hf : T.NearRow i F) : T.NearRow i (G*F) := by
  filter_upwards [TestPath.small_parameters one_pos,hg,hf] with δ hd hg hf
  exact hg.mul hd hf
lemma NearRow.sum {ι : Type} {s : Finset ι} {g : ι → β × ℂ → ℂ}
    (h : ∀ j ∈ s, T.NearRow i (g j)) : T.NearRow i (∑ j ∈ s,g j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.ActiveRows
section -- module Hilbert16.Flags.ActivePatch
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {i : Fin (n+1)} {F : β × ℂ → ℂ}
lemma NearRow.fringe (hh : T.NearRow (prev i) F) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), T.PoleRegular (prev i) 0 (T.fringe i (3*ε)) F := by
  obtain ⟨δ,hd,h⟩ := ((TestPath.small_parameters one_pos).and hh).exists
  filter_upwards [TestPath.small_parameters (by linarith [hd.1] : 0 < δ/3)] with ε he
  have hu : 3*ε ∈ Ioc (0:ℝ) 1 := by constructor <;> linarith [he.1,he.2,hd.2]
  exact h.pole.restrict ((T.fringe_active i 0 hu).trans (T.active_mono _ _ hu hd (by linarith [he.2])))
variable [m.NeBot]
lemma NearRow.lower (hh : T.NearRow (prev i) F) (hi : i ≠ 0) (k : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Subexponential (T.points k (T.collar i ε)) (T.re i) F := by
  filter_upwards [hh.fringe,TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)] with ε hf he
  exact (hf.growth.restrict (T.later (Nat.zero_le k))).lower (prev_lt hi) (TestPath.full he) (T.collar_fringe hi k he)
theorem NearRow.patchable (hh : T.NearRow (prev i) F) (hi : i ≠ 0) : T.Patchable i F := by
  refine ⟨fun k => ?_,?_⟩
  · filter_upwards [hh.lower hi k,TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)] with ε h he c hc
    obtain ⟨K,hK⟩ := h c hc
    refine ⟨K,?_⟩
    filter_upwards [hK,T.collar_size i k ε] with x hx hv
    have hu : T.re i x ≤ T.V i x := hv.2.2.trans (mul_le_of_le_one_left hv.1 (by linarith [he.2]))
    exact hx.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hu hc.le]))
  filter_upwards [hh.fringe] with ε hf k G he hg hs
  exact T.poles_fringe hi he hg (hf.restrict (T.later (Nat.zero_le k))) hs
end Hilbert16.Flags.Layout.Moving
namespace Hilbert16.Flags.Layout.TestPath
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {D : L.TestPath a b A B U p drift} {i : Fin (n+1)} {F : ℂ → ℂ}
theorem patchable_of_moving (h : D.moving.Patchable i (F ∘ Prod.snd)) : D.Patchable i F := by
  refine ⟨?_,?_⟩
  · filter_upwards [h.growth 0] with ε he c hc
    obtain ⟨K,hK⟩ := he c hc
    obtain ⟨x,hx⟩ := (D.moving.fixed hK).exists
    exact ⟨K,hx⟩
  filter_upwards [h.extend] with ε hf G he hg hs
  obtain ⟨c,hc,K,hs⟩ := hs
  have ht := hf he hg.moving ⟨c,hc,K,D.moving_lift hs⟩
  obtain ⟨x,hx⟩ := ht.fixed.exists
  exact hx
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Flags.ActivePatch
section -- module Hilbert16.Flags.NearFits
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α : Type} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift) {ord : β × ℂ → Y}
  {i : Fin (n+1)} {F : β × ℂ → ℂ} {d : ℝ}
public def narrow (i : Fin (n+1)) (k : ℕ) : Filter (β × ℂ) where
  sets := {s | ∀ᶠ ε in 𝓝[>] (0:ℝ), s ∈ T.points k (T.collar i ε)}
  univ_sets := by
    change ∀ᶠ ε in 𝓝[>] (0:ℝ), _
    filter_upwards [] with ε; exact univ_mem
  sets_of_superset h hs := by
    change ∀ᶠ ε in 𝓝[>] (0:ℝ), _
    filter_upwards [h] with ε he; exact mem_of_superset he hs
  inter_sets h g := by
    change ∀ᶠ ε in 𝓝[>] (0:ℝ), _
    filter_upwards [h,g] with ε he hg; exact inter_mem he hg
lemma narrow_delay (d i k) : (T.delay d).narrow i k = T.narrow i (d+k) := by
  ext s
  change (∀ᶠ ε in 𝓝[>] (0:ℝ), s ∈ (T.delay d).points k (T.collar i ε)) ↔ _
  simp only [T.delay_points]
  rfl
lemma narrow_later (i) {h k} (hk : h ≤ k) : T.narrow i k ≤ T.narrow i h := by
  intro s hs
  change ∀ᶠ ε in 𝓝[>] (0:ℝ), _
  filter_upwards [hs] with ε he
  exact T.later hk he
lemma narrow_child [m.NeBot] (i k) {δ} (hd : δ ∈ Ioc (0:ℝ) 1) : T.narrow i k ≤ T.points k (T.active (prev i) δ) :=
  fun _ h => (T.collar_child_active i k hd).mono fun _ he => he h
lemma narrow_zone [m.NeBot] (i k) : T.narrow i k ≤ T.points k (T.zone i) :=
  fun _ h => tiny.mono fun _ he => T.collar_zone i k he h
lemma narrow_large [m.NeBot] (i k) : Tendsto (T.re i) (T.narrow i k) atTop :=
  (T.re_large i k).mono_left (T.narrow_zone i k)
lemma narrow_estimate [m.NeBot] {k : ℕ} {c : ℝ} (hd : d < c)
    (he : ∀ᶠ ε in 𝓝[>] (0:ℝ), Expansion.Estimate (T.points k (T.collar i ε)) (T.re i) F c) :
    Expansion.Estimate (T.narrow i k) (T.re i) F d := by
  refine ⟨0,?_⟩
  change ∀ᶠ ε in 𝓝[>] (0:ℝ), _
  filter_upwards [he,tiny] with ε he hε
  change ∀ᶠ x in T.points k (T.collar i ε), ‖F x‖ ≤ Real.exp (0-d*T.re i x)
  simpa only [zero_sub,neg_mul] using he.absorb ((T.re_large i k).mono_left (T.collar_zone i k hε)) hd
public def NearFits (ord : β × ℂ → Y) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => T.NearRow (top h) (T.eval ord D.root) ∧
    (∀ t, NearFits ord (D.next t) ((Nat.le_succ _).trans h)) ∧
    ∀ d, Expansion.Estimate (T.narrow (top h) 0) (T.re (top h)) (T.sideError ord D h d) d
variable {T} {D : Tree n Y q} {h : q ≤ n+1} {S : Support} {V : Point n Y → ℂ}
  {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
lemma NearFits.delay (hD : T.NearFits ord D h) (d : ℕ) : (T.delay d).NearFits ord D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨hD.1.delay d,fun t => ih (hD.2.1 t),fun r => ?_⟩
    rw [T.narrow_delay]
    obtain ⟨C,hC⟩ := hD.2.2 r
    exact ⟨C,hC.filter_mono (T.narrow_later _ (Nat.zero_le _))⟩
lemma NearFits.extract (hf : T.NearFits ord (.step V S H) hq) (ho : ∀ t ∉ S.set, H t = 0)
    {d t : ℝ} (ht : t ≤ d) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Expansion.Estimate (T.points 0 (T.collar (top hq) ε)) (T.re (top hq))
      (T.eval ord V - T.partialSum ord (top hq) (insert t (S.cut d)) H) d := by
  rw [← T.off_cut ho (Finset.subset_insert _ _) (by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ht
    exact (Support.mem_cut.mp hu).2)]
  obtain ⟨C,hC⟩ := hf.2.2 d
  filter_upwards [hC] with ε he
  exact ⟨C,he⟩
variable [m.NeBot]
theorem Fits.near (hd : T.Fits ord D h) : T.NearFits ord D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨hd.row.near,fun t => ih (hd.unroll.2.1 t),fun d => ?_⟩
    obtain ⟨c,hc,he⟩ := D.support.right_gap d
    refine T.narrow_estimate hc (tiny.mono fun ε hε => ?_)
    unfold sideError
    rw [← he]
    exact hd.unroll.2.2 c ε hε
lemma NearFits.incoming (hd : T.NearFits ord D ((Nat.le_succ q).trans hq))
    (hi : top hq ≠ 0) : T.Patchable (top hq) (T.eval ord D.root) := by
  cases q with
  | zero => exact (hi rfl).elim
  | succ q => exact NearRow.patchable hd.1 hi
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.NearFits
section -- module Hilbert16.Flags.NearBudget
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α : Type} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift} {ord : β × ℂ → Y}
  {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {D : Tree n Y q}
  {S : Support} {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1} {t : ℝ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma Match.locate_near {b : ℕ} {h : q ≤ n+1} (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.NearFits ord D h)
    (u : List ℝ) (hu : u.length+b=q) :
    ∃ (d : Tree n Y b) (hh : b ≤ n+1), T.Match ord R (w++u) d ∧ d.Legal J ∧ T.NearFits ord d hh := by
  induction u generalizing q w with
  | nil =>
    simp only [List.length_nil,zero_add] at hu
    subst b
    rw [List.append_nil]
    exact ⟨D,h,hm,hl,hf⟩
  | cons t u ih =>
    cases D with
    | pair F => simp at hu
    | step V S H =>
      obtain ⟨d,hh,hm,hl,hf⟩ := ih (hm.next t) (hl.2 t) (hf.2.1 t) (by simp only [List.length_cons] at hu; omega)
      rw [List.append_assoc] at hm
      exact ⟨d,hh,hm,hl,hf⟩
variable [m.NeBot]
lemma Match.near_budget (hm : T.Match ord R w (.step V S H)) (hl : Tree.Legal J (.step V S H))
    (hf : T.NearFits ord (.step V S H) hq) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hz : ∀ s < t, (H s).Null J) : T.Budget R (top hq) w t (Tree.budget S t) := by
  refine ⟨Finset.mem_insert_self _ _,⟨t+1,lt_add_one _,?_⟩,?_,?_,?_,?_⟩
  · filter_upwards [hf.extract hl.1 (lt_add_one t).le] with ε he
    rw [hm.remainder]
    exact he
  · intro hi s _
    rw [hm.child]
    exact ⟨Eventually.of_forall fun x => hm.valid x [s], NearFits.incoming (hf.2.1 s) hi⟩
  · exact fun _ s _ ht => (hm.next s).zero (hz _ ht)
  · intro hi s _
    have h : q = 0 := congrArg Fin.val hi
    subst q
    exact (hm.next s).bounded (hl.2 s) hk ho
  intro hi s _ ht
  have h : q = 0 := congrArg Fin.val hi
  subst q
  exact (hm.next s).terminal_zero hk ho (hz _ ht [])
theorem Match.near_leaf {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Y → ℂ} {d : ℕ}
    {μ : Fin (n+1) → ℝ} {c : ℂ}
    (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.NearFits ord D hq)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hg : ∀ σ, T.Lateral (g ∘ ord) σ c) (hv : Tree.First J D v g d)
    (hμ : ∀ u, μ (down hq u) = ofLex v u) :
    T.Leaf R μ c c (top hq) w d := by
  induction q generalizing w d with
  | zero =>
    cases hv with
    | @step q V H S s v F e hz hv =>
      obtain ⟨he,rfl⟩ := hv.terminal
      have hs : μ 0 = s := hμ 0
      have hb := hm.near_budget hl hf hk ho hz
      have hu : ∀ σ, T.Lateral (Moving.child R w s) σ c := by
        intro σ
        rw [hm.child]
        filter_upwards [tiny,hg σ] with ε hε ht
        refine ht.congr' ?_
        exact (ho.mem.filter_mono (inf_le_left.trans (T.collar_zone 0 0 hε))).mono fun x hx => (he (T.point ord x) (hk hx)).symm
      subst s
      exact .terminal _ _ hb (hu _) (hu _)
  | succ q ih =>
    cases hv with
    | @step j V H S s v F e hz hv =>
      have hi : top hq ≠ 0 := by intro h; have h := congrArg Fin.val h; change q+1=0 at h; omega
      have hs : μ (top hq) = s := by simpa [down_zero,Exponent.cons] using hμ 0
      have hu : ∀ u : Fin (q+1), μ (down ((Nat.le_succ _).trans hq) u) = ofLex v u := by
        intro u
        simpa [down_succ,Exponent.cons] using hμ u.succ
      have ha := ih (hm.next s) (hl.2 s) (hf.2.1 s) hv hu
      have hb := hm.near_budget hl hf hk ho hz
      subst s
      exact .step _ _ _ hi hb _ ha
theorem NearFits.leaf {D : Tree n Y (n+1)} {v : Exponent (n+1)} {g : Y → ℂ} {d : ℕ} {c : ℂ}
    (hf : T.NearFits ord D le_rfl) (hl : D.Legal J) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hg : ∀ σ, T.Lateral (g ∘ ord) σ c)
    (hv : Tree.First J D v g d) :
    T.Leaf (T.bands ord J D) (coefficients v) c c (Fin.last n) [] d := by
  refine (T.match_bands D J ord).near_leaf hl hf hk ho hg hv ?_
  intro u
  change ofLex v (u.rev.rev) = _
  rw [Fin.rev_rev]
theorem Match.near_lateral_leaf {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Bool → Y → ℂ} {d : ℕ}
    {μ : Fin (n+1) → ℝ} {y : Y}
    (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.NearFits ord D hq)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (ht : Tendsto ord (T.points 0 (T.zone 0)) (𝓝 y))
    (hg : ∀ σ,ContinuousAt (g σ) y) (hv : Tree.Lead J D v g d)
    (hμ : ∀ u, μ (down hq u) = ofLex v u) :
    T.Leaf R μ (g true y) (g false y) (top hq) w d := by
  induction q generalizing w d with
  | zero =>
    cases hv with
    | @step q V H S s v F e hz hv =>
      obtain ⟨he,rfl⟩ := lead_pair hv
      have hs : μ 0 = s := hμ 0
      have hb := hm.near_budget hl hf hk ho hz
      have hu (σ : Bool) : T.Lateral (Moving.child R w s) (if σ then 1 else -1) (g σ y) := by
        rw [hm.child,he]
        exact T.lateral_pair σ ht (hg σ)
      subst s
      exact .terminal _ _ hb (hu true) (hu false)
  | succ q ih =>
    cases hv with
    | @step j V H S s v F e hz hv =>
      have hi : top hq ≠ 0 := by intro h; have h := congrArg Fin.val h; change q+1=0 at h; omega
      have hs : μ (top hq) = s := by simpa [down_zero,Exponent.cons] using hμ 0
      have hu : ∀ u : Fin (q+1), μ (down ((Nat.le_succ _).trans hq) u) = ofLex v u := by
        intro u
        simpa [down_succ,Exponent.cons] using hμ u.succ
      have ha := ih (hm.next s) (hl.2 s) (hf.2.1 s) hv hu
      have hb := hm.near_budget hl hf hk ho hz
      subst s
      exact .step _ _ _ hi hb _ ha
theorem NearFits.lateral_leaf {D : Tree n Y (n+1)} {v : Exponent (n+1)} {g : Bool → Y → ℂ} {d : ℕ} {y : Y}
    (hf : T.NearFits ord D le_rfl) (hl : D.Legal J) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (ht : Tendsto ord (T.points 0 (T.zone 0)) (𝓝 y)) (hg : ∀ σ,ContinuousAt (g σ) y)
    (hv : Tree.Lead J D v g d) :
    T.Leaf (T.bands ord J D) (coefficients v) (g true y) (g false y) (Fin.last n) [] d := by
  refine (T.match_bands D J ord).near_lateral_leaf hl hf hk ho ht hg hv ?_
  intro u
  change ofLex v (u.rev.rev) = _
  rw [Fin.rev_rev]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.NearBudget
section -- module Hilbert16.Flags.NearTree
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) (k : ℕ) {i : Fin (n+1)} {F : ℂ → ℂ}
lemma Regular.delayed {D : L.TestPath a b A B U p drift} {O : Set ℂ} {G : ℂ → ℂ} (h : D.Regular i O G) :
    (D.moving.delay k).Regular i 0 (fun _ => O) (G ∘ Prod.snd) := by
  let T := D.moving
  have hl := T.delay_le k 0 (fun _ => O)
  have hr := h.moving
  obtain ⟨C,hC,K,hK,hg⟩ := hr.growth
  obtain ⟨ε,he,r,hr',hc⟩ := hr.costs
  exact ⟨hr.smooth.filter_mono hl,⟨C,hC,K,hK,hg.filter_mono hl⟩,ε,he,r,hr',hc.filter_mono hl⟩
theorem patchable_delayed (h : (D.moving.delay k).Patchable i (F ∘ Prod.snd)) : D.Patchable i F := by
  refine ⟨?_,?_⟩
  · filter_upwards [h.growth 0] with ε he c hc
    obtain ⟨K,hK⟩ := he c hc
    obtain ⟨x,hx⟩ := ((D.moving.delay k).fixed hK).exists
    exact ⟨K,hx⟩
  filter_upwards [h.extend] with ε hf G he hg hs
  obtain ⟨c,hc,K,hs⟩ := hs
  have ht := hf he (hg.delayed k) ⟨c,hc,K,(D.moving_lift hs).filter_mono (D.moving.delay_le _ _ _)⟩
  obtain ⟨x,hx⟩ := ht.fixed.exists
  exact hx
open Transfer
variable {q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {ord : ℂ → Y}
  {S : Support} {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
  {J K : Set Y} {R : Bands (J → ℂ)} {w : List ℝ}
lemma raw_budget_near (hm : (D.moving.delay k).Match (fun x => ord x.2) (fun _ => R) w (.step V S H))
    (hl : Tree.Legal J (.step V S H)) (hf : (D.moving.delay k).NearFits (fun x => ord x.2) (.step V S H) hq)
    (hk : K ⊆ J) (ho : (D.moving.delay k).OnBand (fun x => ord x.2) K 0) (t : ℝ) :
    D.RawBudget R (top hq) w t (t+1) (Tree.budget S t) := by
  let T := D.moving.delay k
  let i := top hq
  let I := Tree.budget S t
  refine ⟨Finset.mem_insert_self _ _,lt_add_one _,?_,fun s _ => ?_⟩
  · filter_upwards [hf.extract hl.1 (lt_add_one t).le] with ε hs
    rw [← hm.remainder] at hs
    obtain ⟨C,hC⟩ := hs
    obtain ⟨u,hu⟩ := (T.fixed hC).exists
    refine ⟨C,?_⟩
    filter_upwards [hu] with z hz
    simp only [Expansion.Collars.remainder,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply] at hz ⊢
    exact hz
  refine ⟨fun hi => ?_,fun hi => ?_,fun hi hz => ?_⟩
  · have ht := Moving.NearFits.incoming (hf.2.1 s) hi
    rw [Tree.next,← hm.child] at ht
    exact ⟨hm.valid 0 [s],D.patchable_delayed k ht⟩
  · have hu : q = 0 := congrArg Fin.val hi
    subst q
    filter_upwards [(hm.next s).bounded (hl.2 s) hk ho] with ε he
    obtain ⟨C,hC⟩ := he
    obtain ⟨u,hu⟩ := (T.fixed hC).exists
    exact ⟨C,hu⟩
  have hu : q = 0 := congrArg Fin.val hi
  subst q
  have ht : ∀ y ∈ J, ∀ σ,(H s).sideArray σ [] y = 0 := by
    intro y hy
    have he := hm.array 0 [s] ⟨y,hy⟩
    rw [hz] at he
    exact Tree.marked_eq_zero.mp he.symm
  filter_upwards [(hm.next s).terminal_zero hk ho ht] with ε he
  obtain ⟨u,hu⟩ := (T.fixed he).exists
  exact hu
theorem expands_near {F : Tree n Y (n+1)} (hl : F.Legal J)
    (hf : (D.moving.delay k).NearFits (fun x => ord x.2) F le_rfl) (hk : K ⊆ J)
    (ho : (D.moving.delay k).OnBand (fun x => ord x.2) K 0) : D.Expands (D.treeBands ord J F) := by
  have hm := (D.moving.delay k).match_bands F J (fun x => ord x.2)
  intro i w hw _ _ t _
  obtain ⟨Q,hq,hm,hl,hf⟩ := hm.locate_near hl hf w (b := i.val+1) (by omega)
  cases Q with
  | step V S H =>
    refine ⟨t,t+1,Tree.budget S t,le_rfl,?_⟩
    exact D.raw_budget_near k hm hl hf hk ho t
end Hilbert16.Flags.Layout.TestPath
namespace Hilbert16.Flags.Layout
open Set Filter Topology Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n q : ℕ} (L : Layout f l n)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
public def NearAll (k : ℕ) (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y q) (h : q ≤ n+1) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → (T.delay k).NearFits ord D h
public structure NearTree (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y q) (h : q ≤ n+1) : Prop where
  legal : D.Legal J
  fits : ∃ k, ∀ᶠ A in atTop, L.NearAll k A bg J D h
variable {L} {β : Type} {m : Filter β} {k : ℕ} {A B U p : ℝ} {T : L.Moving m A B U p}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y q} {h : q ≤ n+1} {ord : β × ℂ → Y}
lemma NearAll.later (hd : L.NearAll k A bg J D h) {s : ℕ} (hk : k ≤ s) : L.NearAll s A bg J D h := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  intro β m _ B U p T ord K hi
  rw [← T.delay_delay]
  exact (hd T hi).delay _
theorem Certified.near (hd : L.Certified bg J D h) : L.NearTree bg J D h := by
  refine ⟨hd.legal,0,?_⟩
  filter_upwards [hd.fits] with A ha β m _ B U p T ord K hi
  rw [Moving.delay_zero]
  exact (ha T hi).near
theorem NearAll.expands {D : Tree n Y (n+1)} (hf : L.NearAll k A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) : T.Expands (T.bands ord J D) := by
  filter_upwards [hi.fixed] with x hx
  exact (T.D x).expands_near k hl (hf _ hx) hi.subset (hx.delay k).band
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.NearTree
end
namespace H16_SM
open scoped Classical Topology
public def m7 : Prop := type_of% @Hilbert16.Flags.Layout.residual_eq
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m7
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 => h2 hc a1 a2 a5 a6 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
